/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import PoincareCore.Part214
import PoincareCore.Part178
import PoincareCore.Part212
import PoincareCore.Part213
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => AddCircle
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => Continuous
local notation:max "Qi" => DecidableEq
local notation:max "Qj" => SimpleGraph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
inductive beu (v : E3) (A : Finset Real) : (S2 -> E3) -> Type
  | leaf {f : S2 -> E3}
      (embedding : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
      (avoids : ∀ c ∈ A, ∀ p, inner Real v (f p) ≠ c) : beu v A f
  | branch {f : S2 -> E3} {c R : Real}
      (ceZ : c ∈ A)
      (separated : ∀ k ∈ A, k ≠ c -> R < |k - c|)
      (step : aAp f v c R)
      (minus : beu v A step.ayM)
      (plus : beu v A step.ay8) : beu v A f
namespace beu
variable {v : E3} {A : Finset Real} {f : S2 -> E3}
def leaves : {g : S2 -> E3} -> beu v A g -> List (S2 -> E3)
  | _, .leaf (f := g) _ _ => [g]
  | _, .branch _ _ _ minus plus => minus.leaves ++ plus.leaves
def aIS (B : Set Real) : {g : S2 -> E3} -> beu v A g -> Prop
  | _, .leaf _ _ => True
  | _, .branch (c := c) (R := R) _ _ _ minus plus =>
      (∀ k ∈ B, R < |k - c|) ∧ minus.aIS B ∧ plus.aIS B
theorem bhS (tree : beu v A f)
    {g : S2 -> E3} (hg : g ∈ tree.leaves) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g := by
  induction tree with
  | leaf hf _ =>
    simp only [leaves, List.mem_singleton] at hg
    subst g
    exact hf
  | branch _ _ _ _ _ ihM ihP =>
    rcases List.mem_append.mp hg with hm | hp
    · exact ihM hm
    · exact ihP hp
theorem qzV (tree : beu v A f)
    {g : S2 -> E3} (hg : g ∈ tree.leaves) :
    ∀ c ∈ A, ∀ p, inner Real v (g p) ≠ c := by
  induction tree with
  | leaf _ hav =>
    simp only [leaves, List.mem_singleton] at hg
    subst g
    exact hav
  | branch _ _ _ _ _ ihM ihP =>
    rcases List.mem_append.mp hg with hm | hp
    · exact ihM hm
    · exact ihP hp
theorem zTU (tree : beu v A f)
    (P : (S2 -> E3) -> Prop)
    (aSm : ∀ g ∈ tree.leaves, P g)
    (hstep : ∀ {g c R}, c ∈ A ->
      (∀ k ∈ A, k ≠ c -> R < |k - c|) ->
      ∀ step : aAp g v c R, P step.ayM -> P step.ay8 -> P g) : P f := by
  induction tree with
  | leaf hf hav => exact aSm _ (by simp [leaves])
  | branch hc hsep step minus plus ihM ihP =>
    apply hstep hc hsep step
    · exact ihM (fun g hg => aSm g (List.mem_append_left _ hg))
    · exact ihP (fun g hg => aSm g (List.mem_append_right _ hg))
end beu
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem qzQ (x : E2) : |inner Real v (S.aKt x) - c| < R := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (S.iH5 x)
  exact abs_lt.mpr ⟨by linarith [S.a_pos, S.eeV],
    by linarith [S.a_pos, S.eeV]⟩
theorem qzR (x : E2) : |inner Real v (S.aKs x) - c| < R := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (S.iH6 x)
  exact abs_lt.mpr ⟨by linarith [S.a_pos, S.eeV],
    by linarith [S.a_pos, S.eeV]⟩
theorem j8G {k : Real} (hk : R < |k - c|) (x : E2) :
    inner Real v (S.aKt x) ≠ k := by
  intro heq
  have hb := S.qzQ x
  rw [heq] at hb
  exact (not_lt_of_ge hk.le) hb
theorem j8H {k : Real} (hk : R < |k - c|) (x : E2) :
    inner Real v (S.aKs x) ≠ k := by
  intro heq
  have hb := S.qzR x
  rw [heq] at hb
  exact (not_lt_of_ge hk.le) hb
theorem zU7 {k : Real} (hk : R < |k - c|)
    (l7 : ∀ p, inner Real v (f p) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0) :
    (∀ p, inner Real v (S.ayM p) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ayM q)) p ≠ 0) ∧
    (∀ p, inner Real v (S.ay8 p) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ay8 q)) p ≠ 0) := by
  have qzS : ∀ p, inner Real v (S.D (f p)) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.D (f q))) p ≠ 0 := by
    rw [S.gO1]
    simpa only [S.ccF] using l7
  exact ⟨j8x (fun p => S.D (f p)) S.ayM v k
      S.ap9 S.aWH S.cDi S.ez0 S.aKt
      S.dsd S.cKX (fun x _ => S.j8G hk x) qzS,
    j8x (fun p => S.D (f p)) S.ay8 v k
      S.apw S.aWI S.cDj S.ez1 S.aKs
      S.dsf S.cKY (fun x _ => S.j8H hk x) qzS⟩
private def qzT {X Y : Type*} [Qb X] [Qb Y]
    (H : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y :=
  (H.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    have aiS : H ⁻¹' {y} = {H.symm y} := by ext x; exact H.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton).toEquiv
theorem zU8 {k : Real} (hk : R < |k - c|)
    [Finite (ConnectedComponents ((fun p => inner Real v (f p)) ⁻¹' {k}))] :
    let bge := (fun p => inner Real v (S.ayM p)) ⁻¹' {k}
    let bBf := (fun p => inner Real v (S.ay8 p)) ⁻¹' {k}
    let L := (fun p => inner Real v (f p)) ⁻¹' {k}
    Finite (ConnectedComponents bge) ∧ Finite (ConnectedComponents bBf) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) =
        Nat.card (ConnectedComponents L) := by
  let L := (fun p => inner Real v (f p)) ⁻¹' {k}
  let U : Set L := Subtype.val ⁻¹' (S.ap9 '' ball 0 1)
  let V : Set L := Subtype.val ⁻¹' (S.apw '' ball 0 1)
  let bge := (fun p => inner Real v (S.ayM p)) ⁻¹' {k}
  let bBf := (fun p => inner Real v (S.ay8 p)) ⁻¹' {k}
  have haε : S.a < S.ε := by linarith [S.bgd, S.ε_pos]
  have hak : S.a < |k - c| := by linarith [S.a_pos, S.eeV]
  obtain ⟨hU, hV, hcard⟩ := zSA
    (h := fun p => inner Real v (f p))
    haε hak S.T S.eZe S.ap9 S.apw S.cDi S.cDj
    S.eeW S.f3r
  let : Finite (ConnectedComponents U) := hU
  let : Finite (ConnectedComponents V) := hV
  have aec := j8w
    (fun p => S.D (f p)) S.ayM v k S.ap9 S.aWH S.cDi S.ez0
    S.aKt S.dsd S.cKX (fun x _ => S.j8G hk x)
  have aeB := j8w
    (fun p => S.D (f p)) S.ay8 v k S.apw S.aWI S.cDj S.ez1
    S.aKs S.dsf S.cKY (fun x _ => S.j8H hk x)
  dsimp only at aec aeB
  rw [S.gO1] at aec aeB
  obtain ⟨dRM, _⟩ := aec
  obtain ⟨cbc, _⟩ := aeB
  let gOZ : ConnectedComponents bge ≃ ConnectedComponents U := qzT dRM
  let gO0 : ConnectedComponents bBf ≃ ConnectedComponents V := qzT cbc
  let : Finite (ConnectedComponents bge) := Finite.of_equiv _ gOZ.symm
  let : Finite (ConnectedComponents bBf) := Finite.of_equiv _ gO0.symm
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact (congrArg₂ (fun m n : Nat => m + n)
    (Nat.card_congr gOZ) (Nat.card_congr gO0)).trans hcard
theorem zU9 {A : Set Real}
    (bCO : ∀ k ∈ A, k ≠ c → R < |k - c|)
    (l7 : ∀ k ∈ A, ∀ p, inner Real v (f p) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p ≠ 0) :
    (∀ k ∈ A, ∀ p, inner Real v (S.ayM p) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ayM q)) p ≠ 0) ∧
    (∀ k ∈ A, ∀ p, inner Real v (S.ay8 p) = k →
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ay8 q)) p ≠ 0) := by
  have hboth (k : Real) (hk : k ∈ A) :
      (∀ p, inner Real v (S.ayM p) = k →
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ayM q)) p ≠ 0) ∧
      (∀ p, inner Real v (S.ay8 p) = k →
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (S.ay8 q)) p ≠ 0) := by
    by_cases hkc : k = c
    · subst k
      exact S.zTE (l7 c hk)
    · exact S.zU7 (bCO k hk hkc) (l7 k hk)
  exact ⟨fun k hk => (hboth k hk).1, fun k hk => (hboth k hk).2⟩
end Poincare.Manifold.kG.aAp
end
end
section
open Set amA
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.m0Z
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qf F)
    (hne : F.Nonempty) (j8 : Y ∩ frontier K = F) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ U ⊆ Y ∧
      ∃ H : (F × Ioo (-1 : ℝ) 1) ≃ₜ U,
        (∀ x, (H (aT1 x) : X) = (x : X)) ∧
        (∀ z, (H z : X) ∈ K ↔ 0 ≤ (z.2 : ℝ)) ∧
        ∀ z, (H z : X) ∈ F ↔ (z.2 : ℝ) = 0 := by
  have hFY : F ⊆ Y := j8.symm.subset.trans inter_subset_left
  obtain ⟨N, hN, hFN, hNY, d7⟩ :=
    OpenPartialHomeomorph.rd7
      e hK.cover hK.compatible hF hY hFY
  let : TopologicalSpace.MetrizableSpace N := d7
  let : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  have mML : N ∩ frontier K = F := by
    apply Subset.antisymm
    · intro x hx
      exact j8.subset ⟨hNY hx.1, hx.2⟩
    · intro x hx
      exact ⟨hFN hx, (j8.symm.subset hx).2⟩
  obtain ⟨d, hP, _, _, _, _, _, cW, _, _, _, _, _⟩ :=
    rd4 hK hN mML
  have hrange : F ⊆ _root_.Set.range (Subtype.val : N → X) := by
    simpa only [Subtype.range_coe] using hFN
  have hcompact : Qf (frontier ((Subtype.val : N → X) ⁻¹' K)) := by
    rw [cW]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hF hrange
  have hnonempty : (frontier ((Subtype.val : N → X) ⁻¹' K)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨x, hFN hx⟩, ?_⟩
    rw [cW]
    exact hx
  obtain ⟨U0, hU0, dJF, H0, hbase, kH, hzero⟩ :=
    hP.abvO hcompact hnonempty
  let T : frontier ((Subtype.val : N → X) ⁻¹' K) ≃ₜ F :=
    (Homeomorph.setCongr cW).trans
      (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange)
  have hT (x : frontier ((Subtype.val : N → X) ⁻¹' K)) :
      (T x : X) = ((x : N) : X) := rfl
  have hTi (x : F) : ((T.symm x : N) : X) = (x : X) := by
    exact (hT (T.symm x)).symm.trans
      (congrArg (Subtype.val : F → X) (T.apply_symm_apply x))
  let U : Set X := (Subtype.val : N → X) '' U0
  let J : U0 ≃ₜ U := Topology.IsEmbedding.subtypeVal.homeomorphImage U0
  let H : (F × Ioo (-1 : ℝ) 1) ≃ₜ U :=
    (T.symm.prodCongr (Homeomorph.refl (Ioo (-1 : ℝ) 1))).trans (H0.trans J)
  refine ⟨U, hN.isOpenMap_subtype_val _ hU0, ?_, ?_, H, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨⟨x, hFN hx⟩, dJF ?_, rfl⟩
    rw [cW]
    exact hx
  · rintro x ⟨y, _, rfl⟩
    exact hNY y.property
  · intro x
    change ((H0 (aT1 (T.symm x)) : N) : X) = (x : X)
    exact (congrArg (Subtype.val : N → X) (hbase (T.symm x))).trans (hTi x)
  · intro z
    change ((H0 (T.symm z.1, z.2) : N) : X) ∈ K ↔ 0 ≤ (z.2 : ℝ)
    exact kH (T.symm z.1, z.2)
  · intro z
    change ((H0 (T.symm z.1, z.2) : N) : X) ∈ F ↔ (z.2 : ℝ) = 0
    have hmem (y : N) :
        y ∈ frontier ((Subtype.val : N → X) ⁻¹' K) ↔ (y : X) ∈ F :=
      Set.ext_iff.mp cW y
    exact (hmem _).symm.trans (hzero (T.symm z.1, z.2))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
attribute [local instance] Classical.propDecidable
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "K2" => Metric.closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X]
  (e : ι → Qa X V3) (D W O : Set X) (j : V2 → X)
  (K : Set X) (s : Finset (D ∪ K : Set X))
local notation "E" => (s → ℝ × V3)
structure c4N where
  agreement : Set X
  f9c : Qf K
  abwS : j3 e K
  dnt : K ⊆ W
  qTP : IsOpen agreement
  mKd : frontier D ∩ W ⊆ agreement
  abwT : K ∩ agreement = W ∩ agreement
  mKe : ∀ x ∈ agreement, x ∈ frontier K ↔ x ∈ frontier W
  abwU : frontier D ∩ K = frontier D ∩ W
  abwV : frontier D ∩ frontier K = frontier D ∩ frontier W
  carrier : Set X
  abwW : Qf carrier
  abwX : D ∪ K ⊆ interior carrier
  stars : SimplicialComplex.azB E
  graph : X → E
  b7Y : Qh graph
  dYd : ∀ i, k7 (graph ∘ (e i).symm) (e i).target
  model : carrier ≃ₜ stars.ambient.space
  dFC : ∀ x : carrier, (model x : E) = graph x
  inverse : E → carrier
  inverse_eq : ∀ z : stars.ambient.space, (inverse z : X) = (model.symm z : X)
  bbs : e5 e (fun z ↦ (inverse z : X)) stars.ambient.space
  inverse_graph : ∀ x ∈ carrier, (inverse (graph x) : X) = x
  aTX : ∀ z ∈ stars.ambient.space, graph (inverse z) = z
  abwY : stars.ambient.space = graph '' carrier
  duF : (stars.marked 0).space = graph '' K
  bM0 : (stars.marked 1).space = graph '' frontier K
  mJJ : (stars.marked 2).space = graph '' (frontier D ∩ W)
  abwZ : (stars.marked 3).space = graph '' (frontier D ∩ frontier W)
  product : E × ℝ → E
  qTM : fF product ((stars.marked 2).space ×ˢ I)
  qS8 : product '' ((stars.marked 2).space ×ˢ I) =
    ⋃ p : (stars.marked 2).vertices, stars.ad3 {(p : E)}
  qTO : ∀ x ∈ (stars.marked 2).space, product (x, 0) = x
  qTR : ∀ z ∈ (stars.marked 2).space ×ˢ I, (inverse (product z) : X) ∈ K
  qTQ : ∀ z ∈ (stars.marked 2).space ×ˢ I,
    (inverse (product z) : X) ∈ D ↔ 0 ≤ z.2
  qTS : ∀ z ∈ (stars.marked 2).space ×ˢ I,
    (inverse (product z) : X) ∈ frontier D ↔ z.2 = 0
  qTT : ∀ z ∈ (stars.marked 2).space ×ˢ I,
    (inverse (product z) : X) ∈ frontier K ↔ (inverse z.1 : X) ∈ frontier K
  iXl : ((stars.marked 2).space ×ˢ I) ≃ₜ
    (⋃ p : (stars.marked 2).vertices, stars.ad3 {(p : E)})
  abw0 : iXl.f8
  abw1 : iXl.symm.f8
  abw2 : ∀ z : ((stars.marked 2).space ×ˢ I),
    (iXl z : E) = product z
  dtF : E → E × ℝ
  abw3 : fF dtF
    (⋃ p : (stars.marked 2).vertices, stars.ad3 {(p : E)})
  abw4 : ∀ z : (⋃ p : (stars.marked 2).vertices, stars.ad3 {(p : E)}),
    (iXl.symm z : E × ℝ) = dtF z
  qS9 : ∀ z ∈ (stars.marked 2).space ×ˢ I,
    dtF (product z) = z
  abw5 : ∀ z ∈ (⋃ p : (stars.marked 2).vertices, stars.ad3 {(p : E)}),
    product (dtF z) = z
  neighborhood : Set X
  a5x : IsOpen neighborhood
  qS6 : frontier D ∩ W ⊆ neighborhood
  iOV : neighborhood ⊆ interior carrier ∩ agreement
  abw6 : ∀ x ∈ neighborhood ∩ W,
    graph x ∈ (⋃ p : (stars.marked 2).vertices, stars.ad3 {(p : E)})
  moh : ∀ x ∈ neighborhood ∩ W,
    (inverse (product (dtF (graph x))) : X) = x
  delta : ℝ
  avI : 0 < delta
  bcC : delta ≤ 1 / 2
  map : V2 × ℝ → X
  map_eq : ∀ z, map z = inverse (product (graph (j z.1), delta * z.2))
  dX5 : e5 e map (K2 ×ˢ I+)
  map_injective : InjOn map (K2 ×ˢ I+)
  gSj : MapsTo map (K2 ×ˢ I+) (D ∩ W ∩ O ∩ agreement)
  f7c : ∀ z ∈ K2, map (z, 0) = j z
  keK : ∀ z ∈ K2 ×ˢ I+, map z ∈ frontier D ↔ z.2 = 0
  qSZ : ∀ z ∈ K2 ×ˢ I+, map z ∈ frontier W ↔ j z.1 ∈ frontier W
  mJK : ∀ z ∈ K2 ×ˢ I+,
    dtF (graph (map z)) = (graph (j z.1), delta * z.2)
omit K s in
theorem aaGo
    [T2Space X]
    (hD : Qf D) (heD : j3 e D) (heW : j3 e W)
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ B : Qa X V3,
        x ∈ B.source ∧ B x = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (∀ y ∈ B.source, y ∈ frontier D ↔ B y 0 = 0) ∧
        ∀ y ∈ B.source, y ∈ frontier W ↔ B y 1 = 0)
    (hj : e5 e j K2) (hji : InjOn j K2)
    (hjD : MapsTo j K2 (frontier D)) (hjW : MapsTo j K2 W)
    (hO : IsOpen O) (hjO : j '' K2 ⊆ O) :
    ∃ (K : Set X) (s : Finset (D ∪ K : Set X)),
      Nonempty (c4N e D W O j K s) := by
  classical
  obtain ⟨K, V, hK, heK, hKW, hV, hSV, hKV, a80, awY, lW, abw7⟩ :=
    heW.abwm hD mD
  have hjK : MapsTo j K2 K := fun z hz ↦ (awY.symm.subset ⟨hjD hz, hjW hz⟩).2
  have hne : (D ∪ K).Nonempty :=
    ⟨j 0, Or.inl (heD.closed.frontier_subset (hjD (by simp)))⟩
  obtain ⟨s, F, C, T, H, g, f, hC, hDC, hFc, hF, hKs, hM0, hM1, hM2, hM3,
    hHF, _, hg, abw, hgi, hleft, hright, hf, hfi, hfA, himage, hf0,
    hfK, hfD, iOX, reT⟩ :=
    qTa hD heD hK heK hne abw7
  obtain ⟨HP, hHP, abw8, m1x⟩ := T.abwN hf hfi himage
  obtain ⟨r, hr, aDn⟩ := abw8
  have cAE (z) (hz : z ∈ (T.marked 2).space ×ˢ I) : r (f z) = z := by
    rw [← m1x ⟨z, hz⟩, ← aDn, HP.symm_apply_apply]
  have ePj (z) (hz : z ∈ ⋃ p : (T.marked 2).vertices,
      T.ad3 {(p : s → ℝ × V3)}) : f (r z) = z := by
    rw [← aDn ⟨z, hz⟩, ← m1x, HP.apply_symm_apply]
  obtain ⟨N, hN, hSN, hNC, _, emR⟩ := T.abwO
    hFc H g (fun x hx ↦ hDC (Or.inr hx)) inter_subset_right hM0 hM2 hHF hg
  let N' := N ∩ V
  have hlocal (x : X) (hx : x ∈ N' ∩ W) :
      F x ∈ (⋃ p : (T.marked 2).vertices, T.ad3 {(p : s → ℝ × V3)}) ∧
      (g (f (r (F x))) : X) = x := by
    have hxK : x ∈ K := (hKV.symm.subset ⟨hx.2, hx.1.2⟩).1
    have hc := emR x ⟨hx.1.1, hxK⟩
    exact ⟨hc.1, (congrArg (fun z ↦ (g z : X)) (ePj (F x) hc.1)).trans hc.2⟩
  have hjS : MapsTo (F ∘ j) K2 (T.marked 2).space :=
    fun z hz ↦ hM2.symm.subset ⟨j z, ⟨hjD hz, hjK hz⟩, rfl⟩
  have hgj : ∀ z ∈ K2, (g (F (j z)) : X) = j z := by
    intro z hz
    exact hleft (j z) (interior_subset (hDC (Or.inl (heD.closed.frontier_subset (hjD hz)))))
  have hjOV : j '' K2 ⊆ O ∩ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hjO ⟨z, hz, rfl⟩, hSV ⟨hjD hz, hjW hz⟩⟩
  obtain ⟨δ, k, hδ, aqC, aCY, hk, hki, lU, hcenter, bhB, aHS⟩ :=
    abwP F (fun z ↦ (g z : X))
      hF abw hgi f hf hfi hfA hf0 hfK hfD iOX reT j hj hji hjS hgj
      (hO.inter hV) hjOV
  refine ⟨K, s, ⟨{
    agreement := V
    f9c := hK
    abwS := heK
    dnt := hKW
    qTP := hV
    mKd := hSV
    abwT := hKV
    mKe := a80
    abwU := awY
    abwV := lW
    carrier := C
    abwW := hC
    abwX := hDC
    stars := T
    graph := F
    b7Y := hFc
    dYd := hF
    model := H
    dFC := hHF
    inverse := g
    inverse_eq := hg
    bbs := abw
    inverse_graph := hleft
    aTX := hright
    abwY := hKs
    duF := hM0
    bM0 := hM1
    mJJ := hM2.trans (congrArg (fun A ↦ F '' A) awY)
    abwZ := hM3.trans (congrArg (fun A ↦ F '' A) lW)
    product := f
    qTM := hf
    qS8 := himage
    qTO := hf0
    qTR := hfK
    qTQ := hfD
    qTS := iOX
    qTT := reT
    iXl := HP
    abw0 := hHP
    abw1 := hHP.symm
    abw2 := m1x
    dtF := r
    abw3 := hr
    abw4 := aDn
    qS9 := cAE
    abw5 := ePj
    neighborhood := N'
    a5x := hN.inter hV
    qS6 := fun x hx ↦ ⟨hSN (awY.symm.subset hx), hSV hx⟩
    iOV := fun _ hx ↦ ⟨hNC hx.1, hx.2⟩
    abw6 := fun x hx ↦ (hlocal x hx).1
    moh := fun x hx ↦ (hlocal x hx).2
    delta := δ
    avI := hδ
    bcC := aqC
    map := k
    map_eq := aCY
    dX5 := hk
    map_injective := hki
    gSj := ?_
    f7c := hcenter
    keK := bhB
    qSZ := ?_
    mJK := ?_ }⟩⟩
  · intro z hz
    exact ⟨⟨⟨(lU hz).1.1, hKW (lU hz).1.2⟩, (lU hz).2.1⟩,
      (lU hz).2.2⟩
  · intro z hz
    exact (a80 (k z) (lU hz).2.2).symm.trans
      ((aHS z hz).trans (a80 (j z.1) (hSV ⟨hjD hz.1, hjW hz.1⟩)))
  · intro z hz
    have ht : δ * z.2 ∈ I := by
      constructor <;> nlinarith [hz.2.1, hz.2.2]
    have u7 : (F (j z.1), δ * z.2) ∈ (T.marked 2).space ×ˢ I := ⟨hjS hz.1, ht⟩
    rw [aCY, hright _ (hfA u7)]
    exact cAE _ u7
end PoincareMT.aY
end
section
open Set Geometry Metric Topology
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem q4H
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N : Set X} {j : (V1 × V2) → X}
    (hN : Qf N) (he : j3 e N)
    (hj : e5 e j source)
    (bQV : Topology.IsEmbedding (fun x : source ↦ j x))
    (hjB : MapsTo j source (frontier N)) :
    ∃ k : (V1 × V2) → X, e5 e k source ∧
      Topology.IsEmbedding (fun x : source ↦ k x) ∧ MapsTo k source N ∧
      EqOn k j (sphere (0 : V1) 1 ×ˢ Q2) ∧
      (∀ x : source, k x ∈ frontier N ↔ (x : V1 × V2) ∈ sphere (0 : V1) 1 ×ˢ Q2) ∧
      ∀ (b : Bool) (u : Q2), k (endpoint b, u) = j (endpoint b, u) := by
  obtain ⟨K, A, hK, hA, hKs, hAs, hAK, hne⟩ := q4F
  obtain ⟨k, bhZ, cLy, hkN, bML, bbt⟩ :=
    abaa K A hK hA hAK hne hN he
      (hKs.symm ▸ hj) (hKs.symm ▸ bQV) (hKs.symm ▸ hjB)
  have hfix : EqOn k j (sphere (0 : V1) 1 ×ˢ Q2) := hAs ▸ bML
  refine ⟨k, hKs ▸ bhZ, hKs ▸ cLy, hKs ▸ hkN, hfix, ?_, ?_⟩
  · intro x
    exact (bbt ⟨x, hKs.symm ▸ x.property⟩).trans (by rw [hAs])
  · intro b u
    exact hfix ⟨aOb b, u.property⟩
end PoincareMT.aY.dO.afx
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
theorem Step.abe5
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {n : ℕ} (face : Fin n → Finset V) (q7 : ∀ i, face i ∈ K.faces)
    (P : ℕ → SimplicialComplex ℝ V) (hmon : Monotone P)
    (hPK : ∀ k ≤ n, P k ≤ K)
    (hsucc : ∀ i : Fin n,
      (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (face i : Set V))
    (R : Set M) (boundary : Set V)
    (Q : Fin n → Qa t.Carrier E)
    (B : Fin n → Qa s.Carrier E)
    (J : Fin n → SimplicialComplex ℝ E)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz E)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz E)
    (hJ : ∀ i, (J i).faces.Finite) (hcv : ∀ i, Convex ℝ (J i).space)
    (hJQ : ∀ i, (J i).space ⊆ (Q i).target)
    (hJB : ∀ i, (J i).space ⊆ (B i).target)
    (lU : ∀ i, (Q i).source ⊆ interior (t.projection ⁻¹' R))
    (N : K.faces → Set t.Carrier) (hN : ∀ a, IsOpen (N a))
    (aeG : ∀ i, N ⟨face i, q7 i⟩ ⊆
      (Q i).source ∩ (Q i) ⁻¹' interior (J i).space)
    (initial : dZd t K N R boundary) :
    ∃ states : ℕ → dZd t K N R boundary,
      states 0 = initial ∧
      (∀ i (hi : i < n),
        ∃ motion : c5y step K (P i) (P (i + 1)) (states i).map
          (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) N R,
          (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
      (∀ i k, i ≤ k → k ≤ n → EqOn (states k).map (states i).map (P i).space) ∧
      ∀ k ≤ n, EqOn (states k).map initial.map (P 0).space := by
  classical
  have c7f : ∀ m (hm : m ≤ n),
      ∃ states : ℕ → dZd t K N R boundary,
        states 0 = initial ∧ ∀ i (hi : i < m),
          ∃ motion : c5y step K (P i) (P (i + 1)) (states i).map
            (Q ⟨i, hi.trans_le hm⟩) (B ⟨i, hi.trans_le hm⟩) (J ⟨i, hi.trans_le hm⟩) N R,
            (states (i + 1)).map = motion.ambient 1 ∘ (states i).map := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨fun _ ↦ initial, rfl, ?_⟩
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      let a : Fin n := ⟨m, hmn⟩
      obtain ⟨states, hzero, bPs⟩ := ih (by omega)
      have hfree : ∀ x ∈ convexHull ℝ (face a : Set V),
          x ∉ (P m).space → Q a ((states m).map x) ∈ interior (J a).space := by
        intro x hx _
        exact (aeG a ((states m).retained ⟨face a, q7 a⟩ hx)).2
      obtain ⟨motion⟩ := step.abe6 K (P m) (P (m + 1)) hK
        (hmon (Nat.le_succ m)) (hPK _ hm) (states m) (face a) (hsucc a)
        (Q a) (B a) (hQ a) (hB a) (J a) (hJ a) (hcv a) (hJQ a) (hJB a)
        hfree (lU a) hN
      let next := (states m).move hK motion
      let f9M : ℕ → dZd t K N R boundary :=
        Function.update states (m + 1) next
      have aap (i : ℕ) (hi : i ≤ m) : f9M i = states i :=
        Function.update_of_ne (a := i) (a' := m + 1) (by omega) next states
      have hnext : f9M (m + 1) = next := Function.update_self _ _ _
      refine ⟨f9M, (aap 0 (Nat.zero_le m)).trans hzero, ?_⟩
      intro i hi
      by_cases him : i = m
      · subst i
        rw [aap m le_rfl, hnext]
        exact ⟨motion, rfl⟩
      · have mWb : i < m := by omega
        rw [aap i (by omega), aap (i + 1) (by omega)]
        exact bPs i mWb
  obtain ⟨states, hzero, bPs⟩ := c7f n le_rfl
  have hprefix : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base =>
      intro _
      exact fun _ _ ↦ rfl
    | succ k hik ih =>
      intro hkn
      obtain ⟨motion, aNA⟩ := bPs k (by omega)
      intro x hx
      have hxk : x ∈ (P k).space := SimplicialComplex.zV (hmon hik) hx
      have hfix : motion.ambient 1 ((states k).map x) = (states k).map x :=
        motion.gVa 1 (mem_image_of_mem (states k).map hxk)
      calc
        (states (k + 1)).map x = motion.ambient 1 ((states k).map x) :=
          congrFun aNA x
        _ = (states k).map x := hfix
        _ = (states i).map x := ih (by omega) hx
  refine ⟨states, hzero, bPs, hprefix, ?_⟩
  intro k hk
  simpa only [hzero] using hprefix 0 k (Nat.zero_le k) hk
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
  {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
  {Q : Qa t.Carrier E} {B : Qa s.Carrier E}
  {J : SimplicialComplex ℝ E} {N : K.faces → Set t.Carrier} {R : Set M}
theorem c5y.e3a
    (motion : c5y step K K₀ K₁ j Q B J N R)
    (hK : K.faces.Finite) {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (hj : e5 t.charts j K.space)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target) :
    ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧
      L.space = Q '' (j '' convexHull ℝ (face : Set V) ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ L.faces, a.card ≤ face.card) ∧
      ∀ a ∈ motion.aJV.faces, a ∉ motion.aH3.faces →
        convexHull ℝ (a : Set E) ⊆ L.space ∧ a.card ≤ face.card := by
  obtain ⟨L, hL, hLs, hbound⟩ := hj.gRN K hK n8 Q hQ J hJ hJQ
  have hcover : motion.aJV.space ⊆ motion.aH3.space ∪ L.space := by
    intro z hz
    have bWP : z ∈ Q '' (j '' K₁.space ∩ Q.source) ∩ J.space := by
      rw [← motion.ayU, ← motion.dux]
      exact hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, fvR⟩, hvalue⟩, c8x⟩ := bWP
    rcases hsucc.subset hx with ajL | iTP
    · left
      rw [motion.bU8, motion.ci5]
      exact ⟨⟨j x, ⟨mem_image_of_mem j ajL, fvR⟩, hvalue⟩, c8x⟩
    · right
      rw [hLs]
      exact ⟨⟨j x, ⟨mem_image_of_mem j iTP, fvR⟩, hvalue⟩, c8x⟩
  refine ⟨L, hL, hLs, hbound, ?_⟩
  intro a ha hnot
  have hsub := motion.aJV.mV9
    motion.aH3 motion.cw5 (L.adC hL).isClosed
    hcover ha hnot
  exact ⟨hsub, motion.aJV.dta
    L hL ha hsub hbound⟩
omit [FiniteDimensional ℝ V] in
theorem c5y.dII
    (motion : c5y step K K₀ K₁ j Q B J N R)
    {ajg : V → t.Carrier} (heq : EqOn ajg j K₀.space) (a : K₀.faces) :
    (motion.targets a).space = B '' (((step.projection ∘ step.inclusion) ∘ ajg) ''
      convexHull ℝ (a.val : Set V) ∩ B.source) ∩ J.space := by
  have himage : ((step.projection ∘ step.inclusion) ∘ ajg) ''
      convexHull ℝ (a.val : Set V) =
      ((step.projection ∘ step.inclusion) ∘ j) '' convexHull ℝ (a.val : Set V) :=
    image_congr (fun x hx ↦ congrArg (step.projection ∘ step.inclusion)
      (heq (K₀.convexHull_subset_space a.property hx)))
  rw [himage]
  exact motion.e3b a
omit [FiniteDimensional ℝ V] in
theorem c5y.c48
    (motion : c5y step K K₀ K₁ j Q B J N R)
    (hJQ : J.space ⊆ Q.target) {ajg : V → t.Carrier}
    (heq : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    {x : V} (hx : x ∈ K₁.space) (hxQ : j x ∈ Q.source) (hxJ : Q (j x) ∈ J.space) :
    Q (ajg x) = motion.coordinates.map 1 (Q (j x)) := by
  have lU : motion.coordinates.map 1 (Q (j x)) ∈ J.space :=
    (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxJ)
  rw [heq hx]
  change Q (motion.ambient 1 (j x)) = motion.coordinates.map 1 (Q (j x))
  rw [motion.dgU 1 hxQ]
  exact Q.right_inv (hJQ lU)
omit [FiniteDimensional ℝ V] in
theorem c5y.f9L
    (motion : c5y step K K₀ K₁ j Q B J N R)
    (old : K₀.faces) {w : E}
    (hsource : w ∈ motion.coordinates.map 1 '' motion.source.space)
    (hfree : w ∉ motion.eDv.space)
    (htarget : w ∈ (motion.targets old).space) :
    ∃ a b : Finset E,
      a ∈ motion.aJV.faces ∧ a ∉ motion.aH3.faces ∧
      b ∈ (motion.targets old).faces ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (motion.coordinates.map 1 '' (a : Set E))) ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set E)) ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) = ⊤ ∧
      b.card ≤ old.val.card ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)) ⊓
        affineSpan ℝ (b : Set E)).direction) + Module.finrank ℝ E =
        (a.card - 1) + (b.card - 1) := by
  have hfinite : motion.aJV.faces.Finite :=
    motion.duy.subset motion.cw6
  have aWW : motion.aJV.n9 (motion.coordinates.map 1) :=
    fun a ha ↦ motion.bQ6 a (motion.cw6 ha)
  have hfix : EqOn (motion.coordinates.map 1) id motion.aH3.space :=
    fun z hz ↦ motion.coordinates.a4Q 1 z (motion.bU8.subset hz)
  have exx : w ∈ motion.coordinates.map 1 '' motion.aJV.space := by
    rw [motion.dux]
    exact hsource
  have fYm : w ∉ motion.aH3.space := fun hw ↦ hfree (motion.bU8.subset hw)
  obtain ⟨a, ha, ha0, hwa, fvS, aM5, hcard, hind⟩ :=
    SimplicialComplex.n9.mWa hfinite aWW
      (motion.coordinates.map 1).injective.injOn motion.aH3 hfix exx fYm
  obtain ⟨b, hb, hwb⟩ := (motion.targets old).aYl
    (motion.cMA old) htarget
  have hspan : affineSpan ℝ
      (motion.coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) = ⊤ := by
    rcases motion.position old a ha ha0 b hb with hspan | hdis
    · exact hspan
    · exact False.elim (disjoint_left.mp hdis hwa (intrinsicInterior_subset hwb))
  have cLP : a.card = (a.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr (motion.aJV.nonempty_of_mem_faces ha)
    omega
  have cpK : b.card = (b.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr ((motion.targets old).nonempty_of_mem_faces hb)
    omega
  have hrange : range ((↑) : fvS → E) =
      motion.coordinates.map 1 '' (a : Set E) := Subtype.range_coe.trans aM5
  have iTQ : Module.finrank ℝ
      (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E))).direction = a.card - 1 := by
    rw [direction_affineSpan]
    have h := hind.finrank_vectorSpan (n := a.card - 1)
      (show Fintype.card fvS = (a.card - 1) + 1 by
        simpa only [Fintype.card_coe] using hcard.trans cLP)
    rw [hrange] at h
    exact h
  have iTR : Module.finrank ℝ (affineSpan ℝ (b : Set E)).direction = b.card - 1 :=
    (motion.targets old).bzb hb cpK
  have hjoin : affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)) ⊔
      affineSpan ℝ (b : Set E) = ⊤ := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have hrank := AffineSubspace.kj4
    (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E))) (affineSpan ℝ (b : Set E))
    (convexHull_subset_affineSpan (s := motion.coordinates.map 1 '' (a : Set E))
      (intrinsicInterior_subset hwa))
    (convexHull_subset_affineSpan (s := (b : Set E)) (intrinsicInterior_subset hwb))
  rw [hjoin, iTQ, iTR] at hrank
  rw [AffineSubspace.direction_top, finrank_top] at hrank
  exact ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, motion.eDw old b hb, hrank⟩
end Geometry.aaU
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => Set.prod Q I
variable {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private theorem q7f {A M : Set E} (a : Cyl ≃ₜ A)
    (ha : a.f8) (hMA : M ⊆ A) (v : I)
    (oW : ∀ x : Cyl, (a x : E) ∈ M ↔ x.val.2 = v) :
    ∃ g : Q ≃ₜ M, g.f8 ∧
      ∀ u : Q, (g u : E) = a ⟨(u, v), u.property, v.property⟩ := by
  obtain ⟨R, g, hg, hRA, hgv, hR⟩ := kj2 a ha v
  have hRM : R = M := by
    ext y
    constructor
    · intro hy
      let x := a.symm ⟨y, hRA hy⟩
      have hx : (a x : E) = y := congrArg Subtype.val (a.apply_symm_apply _)
      exact hx ▸ (oW x).mpr ((hR x).mp (hx.symm ▸ hy))
    · intro hy
      let x := a.symm ⟨y, hMA hy⟩
      have hx : (a x : E) = y := congrArg Subtype.val (a.apply_symm_apply _)
      exact hx ▸ (hR x).mpr ((oW x).mp (hx.symm ▸ hy))
  exact ⟨g.trans (Homeomorph.setCongr hRM), hg.setCongr rfl hRM, hgv⟩
theorem abeN {A S B M₀ M₁ : Set E}
    (a : Cyl ≃ₜ A) (c : Cyl ≃ₜ S) (b : Cyl ≃ₜ B)
    (ha : a.f8) (hc : c.f8) (hb : b.f8)
    (hdis : Disjoint A B) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hac : ∀ x : Cyl, (a x : E) ∈ S ↔ x.val.2 = σ)
    (hca : ∀ x : Cyl, (c x : E) ∈ A ↔ x.val.2 = -1)
    (hcb : ∀ x : Cyl, (c x : E) ∈ B ↔ x.val.2 = 1)
    (hbc : ∀ x : Cyl, (b x : E) ∈ S ↔ x.val.2 = τ)
    (hM₀ : M₀ ⊆ A) (hM₁ : M₁ ⊆ B)
    (haM : ∀ x : Cyl, (a x : E) ∈ M₀ ↔ x.val.2 = 0)
    (hbM : ∀ x : Cyl, (b x : E) ∈ M₁ ↔ x.val.2 = 0) :
    ∃ (T : Set E) (H : m9 8 1 ≃ₜ T), H.f8 ∧
      S ⊆ T ∧ T ⊆ (A ∪ S) ∪ B ∧ M₀ ⊆ T ∧ M₁ ⊆ T ∧
      (∀ x, (H x : E) ∈ M₀ ↔ depth 8 x = -1) ∧
      ∀ x, (H x : E) ∈ M₁ ↔ depth 8 x = 1 := by
  obtain ⟨T, H, q, hH, _, hST, hT, hleft, hright⟩ :=
    abeO a c b ha hc hb hdis σ τ hσ hτ hac hca hcb hbc
  obtain ⟨g, _, hgv⟩ := q7f a ha hM₀ ⟨0, by norm_num⟩ haM
  obtain ⟨f, _, hfv⟩ := q7f b hb hM₁ ⟨0, by norm_num⟩ hbM
  have hgH (u : Q) :
      (H ⟨(u, (-1 : ℝ)), u.property, le_rfl, by norm_num⟩ : E) = g u :=
    (hleft                                       u).trans (hgv u).symm
  have hfH (u : Q) :
      (H ⟨(u, (1 : ℝ)), u.property, by norm_num, le_rfl⟩ : E) = (q.trans f) u :=
    (hright                             u).trans (hfv (q u)).symm
  have hM₀T : M₀ ⊆ T := by
    intro y hy
    obtain ⟨u, hu⟩ := g.surjective ⟨y, hy⟩
    have heq := (hgH u).trans (congrArg Subtype.val hu)
    have hm := (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩).property
    simpa only [heq] using hm
  have hM₁T : M₁ ⊆ T := by
    intro y hy
    obtain ⟨u, hu⟩ := (q.trans f).surjective ⟨y, hy⟩
    have heq := (hfH u).trans (congrArg Subtype.val hu)
    have hm := (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩).property
    simpa only [heq] using hm
  obtain ⟨C, hC, hCv⟩ := egG
  refine ⟨T, C.trans H, hC.trans hH, hST, hT, hM₀T, hM₁T, ?_, ?_⟩
  · intro x
    exact (mV0 H g ⟨-1, by norm_num⟩ hgH (C x)).trans
      (by rw [hCv])
  · intro x
    exact (mV0 H (q.trans f) ⟨1, by norm_num⟩ hfH (C x)).trans
      (by rw [hCv])
end PoincareMT.aY.dO.Annuli
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem mTT
    {E Y X : Type*} {f : E → X} {g : Y → X} {K S : Set E} {T : Set Y}
    (hKS : K ⊆ S) (j : K → Y) (hj : Function.Injective j)
    (hrel : {v : Y × Y | v.1 ∈ T ∧ v.2 ∈ T ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (j v.1, j v.2)) ''
        {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2})
    (hunique : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      f a = f b → f a = f c → a ≠ b → a ≠ c → b = c)
    (a b c : Y) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : g a = g b) (hac : g a = g c) (hnab : a ≠ b) (hnac : a ≠ c) : b = c := by
  have iEE : (a, b) ∈ {v : Y × Y | v.1 ∈ T ∧ v.2 ∈ T ∧
      g v.1 = g v.2 ∧ v.1 ≠ v.2} := ⟨ha, hb, hab, hnab⟩
  have abbz : (a, c) ∈ {v : Y × Y | v.1 ∈ T ∧ v.2 ∈ T ∧
      g v.1 = g v.2 ∧ v.1 ≠ v.2} := ⟨ha, hc, hac, hnac⟩
  obtain ⟨⟨x, y⟩, hxy, heq⟩ := hrel.subset iEE
  obtain ⟨⟨x', z⟩, hxz, heq'⟩ := hrel.subset abbz
  have hxx : x = x' := hj ((congrArg Prod.fst heq).trans (congrArg Prod.fst heq').symm)
  subst x'
  have hyz : (y : E) = z := hunique x (hKS x.property) y (hKS y.property)
    z (hKS z.property) hxy.1 hxz.1 hxy.2 hxz.2
  exact (congrArg Prod.snd heq).symm.trans
    ((congrArg j (Subtype.ext hyz)).trans (congrArg Prod.snd heq'))
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
open PoincareMT.aY.dO PoincareMT.aY.dO.aef
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem abkc
    {X : Type*} {f g : V2 → X} {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).vH) (amM : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).vH) (b71 : ∀ i, Function.Injective (I i))
    (bh7 : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (fwf : Disjoint (closure (P false).inside) (closure (P true).inside))
    (H : closure (I false).inside ≃ₜ closure (I true).inside) (hH : H.f8)
    (j : ((closure (I false).inside ∪ closure (I true).inside) ∪
      (D \ ((P false).inside ∪ (P true).inside)) : Set V2) → V2)
    (facts : bnA f g _ j)
    (hrange : range j = (closure (I false).inside ∪ closure (I true).inside) ∪
      (D \ ((P false).inside ∪ (P true).inside)))
    (hj0 : ∀ x : closure (I false).inside,
      j ⟨x, Or.inl (Or.inl x.property)⟩ = (H x : V2))
    (hj1 : ∀ x : closure (I true).inside,
      j ⟨x, Or.inl (Or.inr x.property)⟩ = (H.symm x : V2))
    (hjO : ∀ x : ↥(D \ ((P false).inside ∪ (P true).inside)), j ⟨x, Or.inr x.property⟩ = x)
    (kO : ∀ x ∈ (closure (I false).inside ∪ closure (I true).inside) ∪
        (D \ ((P false).inside ∪ (P true).inside)),
      x ∈ aac f D → x ∉ (closure (P false).inside \ (I false).inside) ∪
        (closure (P true).inside \ (I true).inside)) :
    Nonempty (dhr f g _ j) := by
  let S := fun i => closure (I i).inside
  let C := fun i => closure (P i).inside \ (I i).inside
  let O := D \ ((P false).inside ∪ (P true).inside)
  let K := (S false ∪ S true) ∪ O
  obtain ⟨hcover, ajN, _, _, _, _, gae, cip, cMw, _, _, _⟩ :=
    kkt P I hP amM hI b71 bh7 hIP fwf
  have aMn (i : Bool) := cET (I i)
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hI i) (b71 i) convex_univ (subset_univ _)
  have lW (i : Bool) : (I i).boundary ℝ = S i \ (I i).inside := by
    rw [← (aMn i).2.2.1, frontier, isClosed_closure.closure_eq, (aMn i).2.1]
  have hbC (i : Bool) : (I i).boundary ℝ ⊆ C i := by
    intro x hx
    rw [lW] at hx
    exact ⟨subset_closure (hIP i hx.1), hx.2⟩
  have hK : Qf K :=
    ((aMn false).1.isCompact.union (aMn true).1.isCompact).union
      ((isCompact_closedBall _ _).of_isClosed_subset cMw sdiff_subset)
  have kS (x : K) (hx : j x ∈ C false ∪ C true) : (x : V2) ∈ C false ∪ C true := by
    rcases x.property with (hx0 | hx1) | hxo
    · have hj : j x = (H ⟨x, hx0⟩ : V2) := hj0 ⟨x, hx0⟩
      rw [hj] at hx
      rcases hx with hc0 | hc1
      · exact False.elim (disjoint_left.mp (gae false) (H ⟨x, hx0⟩).property hc0)
      · have hb : (H ⟨x, hx0⟩ : V2) ∈ (I true).boundary ℝ :=
          ajN true ▸ ⟨(H ⟨x, hx0⟩).property, hc1⟩
        exact Or.inl (hbC false ((iUp
          (aMn false).1 (aMn true).1 H hH ⟨x, hx0⟩).mp hb))
    · have hj : j x = (H.symm ⟨x, hx1⟩ : V2) := hj1 ⟨x, hx1⟩
      rw [hj] at hx
      rcases hx with hc0 | hc1
      · have hb : (H.symm ⟨x, hx1⟩ : V2) ∈ (I false).boundary ℝ :=
          ajN false ▸ ⟨(H.symm ⟨x, hx1⟩).property, hc0⟩
        exact Or.inr (hbC true ((iUp
          (aMn true).1 (aMn false).1 H.symm hH.symm ⟨x, hx1⟩).mp hb))
      · exact False.elim (disjoint_left.mp (gae true) (H.symm ⟨x, hx1⟩).property hc1)
    · exact (show j x = (x : V2) from hjO ⟨x, hxo⟩) ▸ hx
  apply facts.iVg hK
    ((cip false).union (cip true)) ((cip false).union (cip true))
    hcover.symm.subset
  · rw [hrange]
    exact hcover.symm.subset
  · exact kS
  · exact fun x hx => kO x x.property hx
end dO
end
section
open Set Metric Geometry
open PoincareMT.aY.dO PoincareMT.aY.dO.aef
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem abki
    {X : Type*} {f g : V2 → X} {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hI : I.vH) (b71 : Function.Injective I)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (H : closure Q.inside ≃ₜ closure I.inside) (hH : H.f8)
    (j : (closure Q.inside ∪ (D \ P.inside) : Set V2) → V2)
    (facts : bnA f g _ j)
    (hjQ : ∀ x : closure Q.inside, j ⟨x, Or.inl x.property⟩ = (H x : V2))
    (hjO : ∀ x : ↥(D \ P.inside), j ⟨x, Or.inr x.property⟩ = x)
    (kO : ∀ x ∈ closure Q.inside ∪ (D \ P.inside),
      x ∈ aac f D → x ∉ closure P.inside \ Q.inside) :
    Nonempty (dhr f g _ j) := by
  obtain ⟨hcover, ajN, _, _, cip, cMw, _⟩ :=
    gVp P I hP amM hI b71 bh7 hIP
  obtain ⟨bt4, hiQ, hfQ, _⟩ := cET Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ aOO convex_univ (subset_univ _)
  obtain ⟨fuj, _, _, _⟩ := cET I
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hI b71 convex_univ (subset_univ _)
  have f31 : Q.boundary ℝ = closure Q.inside \ Q.inside := by
    rw [← hfQ, frontier, isClosed_closure.closure_eq, hiQ]
  have hK : Qf (closure Q.inside ∪ (D \ P.inside)) :=
    bt4.isCompact.union ((isCompact_closedBall _ _).of_isClosed_subset cMw sdiff_subset)
  have hB : IsClosed (closure P.inside \ Q.inside) :=
    isClosed_closure.sdiff (hiQ ▸ isOpen_interior)
  have e2R : D ⊆ (closure Q.inside ∪ (D \ P.inside)) ∪
      (closure P.inside \ Q.inside) := by
    intro x hx
    by_cases hp : x ∈ P.inside
    · by_cases hq : x ∈ Q.inside
      · exact Or.inl (Or.inl (subset_closure hq))
      · exact Or.inr ⟨subset_closure hp, hq⟩
    · exact Or.inl (Or.inr ⟨hx, hp⟩)
  have dgM : D ⊆ range j ∪ (closure P.inside \ I.inside) := by
    intro x hx
    rcases hcover.symm.subset hx with (hi | hc) | ho
    · let y := H.symm ⟨x, hi⟩
      refine Or.inl ⟨⟨y, Or.inl y.property⟩, (hjQ y).trans ?_⟩
      exact congrArg Subtype.val (H.apply_symm_apply _)
    · exact Or.inr hc
    · exact Or.inl ⟨⟨x, Or.inr ho⟩, hjO ⟨x, ho⟩⟩
  have kS (x : (closure Q.inside ∪ (D \ P.inside) : Set V2))
      (hx : j x ∈ closure P.inside \ I.inside) :
      (x : V2) ∈ closure P.inside \ Q.inside := by
    rcases x.property with hq | ho
    · have hj : j x = (H ⟨x, hq⟩ : V2) := hjQ ⟨x, hq⟩
      have hb : (H ⟨x, hq⟩ : V2) ∈ I.boundary ℝ := ajN ▸
        (show (H ⟨x, hq⟩ : V2) ∈ closure I.inside ∩ (closure P.inside \ I.inside)
          from ⟨(H ⟨x, hq⟩).property, hj ▸ hx⟩)
      have hqb := (iUp bt4 fuj H hH ⟨x, hq⟩).mp hb
      exact ⟨subset_closure (hIP (subset_closure (hQI hq))), (f31 ▸ hqb).2⟩
    · have hj : j x = (x : V2) := hjO ⟨x, ho⟩
      exact ⟨(hj ▸ hx).1, fun hq => ho.2 (hIP (subset_closure (hQI (subset_closure hq))))⟩
  exact facts.iVg hK hB cip e2R dgM
    kS (fun x hx => kO x x.property hx)
end dO
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aa76
    {R : Set V3} (hR : Qf R) (dg8 : R.Nonempty)
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R) :
    ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → V3)
      (D : Set V3) (H : R ≃ₜ D),
      L.faces.Finite ∧ HB.f8 ∧
      fF c (L.space ×ˢ I) ∧ InjOn c (L.space ×ˢ I) ∧
      MapsTo c (L.space ×ˢ I) R ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z ∈ L.space ×ˢ I, c z ∈ frontier R ↔ z.2 = 0) ∧
      H.f8 ∧ D ⊆ interior R ∧
      (∀ x : L.space,
        (H ⟨HB x, he.closed.frontier_subset (HB x).property⟩ : V3) =
          c ((x : s → ℝ × V3), 1 / 2)) ∧
      ∀ z ∈ L.space ×ˢ I, c z ∈ D ↔ (1 / 2 : ℝ) ≤ z.2 := by
  obtain ⟨K, s, L, HB, c, hK, hKs, hL, hc, hi, lU, hbase, cW, hopen⟩ :=
    aa8S hR dg8 he
  let E := s → ℝ × V3
  let z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hz : fF z L.space :=
    (L.wY z).afb hL
  have hzero : fF (fun x : E ↦ c (x, 0)) L.space :=
    hc.comp hz (fun _ hx ↦ ⟨hx, le_rfl, zero_le_one⟩)
  have hHB : HB.f8 := ⟨_, hzero, fun x ↦ (hbase x).symm⟩
  have q3O : MapsTo c (L.space ×ˢ I) K.space :=
    fun _ hz ↦ hKs.symm ▸ lU hz
  have mS2 : IsOpen ((Subtype.val : K.space → V3) ⁻¹'
      (c '' (L.space ×ˢ Ico (0 : ℝ) 1))) := by
    exact hopen.preimage (Homeomorph.setCongr hKs).continuous
  obtain ⟨D, H0, hH0, hDK, anh, _, axY⟩ :=
    keT K L hK hL c hc hi q3O mS2
  let H : R ≃ₜ D := (Homeomorph.setCongr hKs.symm).trans H0
  have hH : H.f8 := hH0.setCongr hKs rfl
  have hDR : D ⊆ R := hDK.trans hKs.subset
  have blO : D ⊆ interior R := by
    intro y hy
    apply (mem_interior_iff_notMem_frontier (hDR hy)).mpr
    intro auv
    obtain ⟨x, hx⟩ := HB.surjective ⟨y, auv⟩
    have hcy : c ((x : E), 0) = y := (hbase x).trans (congrArg Subtype.val hx)
    have hfalse := (axY ((x : E), 0) ⟨x.property, le_rfl, zero_le_one⟩).mp
      (hcy.symm ▸ hy)
    norm_num at hfalse
  refine ⟨s, L, HB, c, D, H, hL, hHB, hc, hi, lU, hbase, cW,
    hH, blO, ?_, axY⟩
  intro x
  have h := anh ((x : E), 0) ⟨x.property, le_rfl, zero_le_one⟩
  have hpoint : (⟨c ((x : E), 0), q3O ⟨x.property, le_rfl, zero_le_one⟩⟩ : K.space) =
      (Homeomorph.setCongr hKs.symm)
        ⟨HB x, he.closed.frontier_subset (HB x).property⟩ := Subtype.ext (hbase x)
  rw [hpoint] at h
  simpa only [zero_add, H, Homeomorph.trans_apply] using h
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aa3A
    {M ι : Type*} [Qb M] [T2Space M]
    {e : ι → Qa M V3} {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (bUO : wS ⊆ frontier R)
    {f : V2 → M} (hf : e5 e f D) (hfR : MapsTo f D R)
    (gamma : C(Q, wS)) (hpair : ∀ x : Q, f x.val = (gamma x : M))
    {base : wS} (p : Path base (gamma ajf))
    (J : Subgroup (FundamentalGroup wS base))
    (abY : p.auX (acZ.map gamma.continuous) ∉ J) :
    ∃ (S : SimplicialComplex ℝ V2) (r : M → ℝ) (C : Set M)
      (s0 st : Stage e S f r C), S.space = D ∧
      Topology.IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      ∃ (j : V2 → st.Carrier) (rim : C(Q, wS)) (q : Path base (rim ajf)),
        e5 st.charts j D ∧
        Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D (st.projection ⁻¹' R) ∧
        (∀ x : Q, st.projection (j x) = (rim x : M)) ∧
        (∀ x : D, j x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q) ∧
        q.auX (acZ.map rim.continuous) ∉ J := by
  classical
  let := ChartedSpace.cwj e he.cover
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V3 M
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨S, hS, hSD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  have hcv : Convex ℝ S.space := hSD.symm ▸ convex_closedBall (0 : V2) 1
  let v0 : S.space := ⟨0, hSD.symm.subset (mem_closedBall_self zero_le_one)⟩
  let : ContractibleSpace S.space := hcv.contractibleSpace ⟨v0, v0.property⟩
  let : LocallyPathConnectedSpace S.space := hcv.locallyPathConnectedSpace
  obtain ⟨r, C, s0, st, hs0, hreach, yP, z, c, N, _, _, bNh, hN, _, _, hDN,
    cW, _, _, a, H, ha, _, s, F, K, A, dgY, g, _, akw, hK, hA,
    _, hAs, _, hJF, _, _, _, _, hg, abw, ac6, _, _⟩ :=
    aa3B e he.compatible he.cover S hS
      (hSD.symm ▸ hf) v0 (hSD.symm ▸ hfR) he.closed he.halfspace
  have heN : PoincareMT.aY.j3 st.charts N :=
    ⟨st.cover, st.compatible, hN.isClosed, cW⟩
  have hNR : N ⊆ st.projection ⁻¹' R := by
    rw [bNh]
    exact fun _ hx => hx.1
  have ehq : ∀ p ∈ K.vertices, ∃ B : Qa st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) := by
    intro p hp
    obtain ⟨B, hmap, _, hPL, hcase⟩ := ac6 p hp
    exact ⟨B, hmap, hPL, hcase⟩
  obtain ⟨j, rim, q, hj, hji, hjR, lW, kZ, hout⟩ :=
    st.aa3C hSD hN heN hDN hNR wS bUO gamma hpair
      a H ha F akw K (A 0) hK (hA 0).1 (hA 0).2.2 dgY g hJF hg abw hAs
      ehq yP p J abY
  exact ⟨S, r, C, s0, st, hSD, hs0, hreach, j, rim, q, hj, hji, hjR, lW,
    kZ, hout⟩
end Geometry.aaU
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
section Original
variable {E X ι κ : Type*} [Qc E] [Qd ℝ E]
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
noncomputable local instance : Qi E := Classical.decEq E
variable
    (B : (M arc).vertices → Qa X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
include hAC hAR hAF hF hH hg abw hMK kL hreg hfr afn aer hB
open Classical in
theorem rbR
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (G : ∀ j, oN ≃ₜ (K.m6 (s j)).space)
    (hG : ∀ j, (G j).f8) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G j x : E) ∈ a8p (K.m6 (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {eiG : Set E} (aGs : I ≃ₜ eiG) (bNg : aGs.f8)
    (gaE : (K.m6 {(v : E)}).space ∩ (M arc).space ⊆ eiG)
    (γ δ : I) (hγδ : γ < δ) (hsub : Icc (γ : ℝ) (δ : ℝ) ⊆ I)
    (axis : Icc (γ : ℝ) (δ : ℝ) ≃ₜ
      ↥((K.m6 {(v : E)}).space ∩ (M arc).space))
    (mJ : ∀ t, (axis t : E) = aGs ⟨t, hsub t.property⟩)
    (avE : ∀ j : Bool, (s j).centroid ℝ id = (aGs (if j then δ else γ) : E)) :
    ∃ map : ↥(oN ×ˢ Icc (γ : ℝ) (δ : ℝ)) ≃ₜ
      ((M reg).m6 {(v : E)}).space,
      map.f8 ∧
      (∀ j (x : oN),
        (map ⟨(x, if j then (δ : ℝ) else (γ : ℝ)), x.property,
          by cases j <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) =
            G j (azU (eta j) x)) ∧
      (∀ t : Icc (γ : ℝ) (δ : ℝ),
        (map ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
      ∀ eps delta (x : ↥(oN ×ˢ Icc (γ : ℝ) (δ : ℝ))),
        (x : P2 × ℝ).1 ∈ ahI eps delta ↔
          (map x : E) ∈ ((M reg).m6 {(v : E)}).space ∩
            {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0} := by
  classical
  obtain ⟨α, β, hlt, hsub', a06, aQT, map, hmap, kF, afzV,
    aFL, aIK, dJA⟩ := aboq
      hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB v bc5 wD s hs hcard hvs hdisj G hG eta hQ hcenter aGs bNg gaE
  obtain ⟨_, cEP⟩ := gaF S K (fun z => (g z : X))
    M hMK reg arc sheet hreg afn aer v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have hZD : (K.m6 {(v : E)}).space ∩ (M arc).space ⊆
      ((M reg).m6 {(v : E)}).space :=
    fun _ hz => (cEP.symm.subset hz).1
  have mY8 := iTj map
    (fun i z => B v (g z) i.castSucc) dJA cEP
  obtain ⟨hα, hβ⟩ := rbd aGs hZD hlt.le hγδ.le
    hsub' hsub map mY8 aIK axis mJ
  have hα' : α = γ := Subtype.ext hα
  have hβ' : β = δ := Subtype.ext hβ
  subst α
  subst β
  cases a06 with
  | false => exact ⟨map, hmap, aFL, aIK, dJA⟩
  | true =>
      let zero : oN := ⟨(0, 0),
        axu 0 false (left_mem_segment ℝ _ _)⟩
      have hzero : azU (eta true) zero = zero :=
        Subtype.ext (e0i _)
      have j6 := aFL false zero
      change (map ⟨(zero, (γ : ℝ)), zero.property, by simpa using
        (show                                          (γ : ℝ) ∈ Icc (γ : ℝ) (δ : ℝ) from ⟨le_rfl, hγδ.le⟩)⟩ : E) =
          G true (azU (eta true) zero) at j6
      rw [hzero, hcenter, avE] at j6
      have he : (aGs γ : E) = aGs δ := (aIK ⟨γ, le_rfl, hγδ.le⟩).symm.trans j6
      exact (hγδ.ne (aGs.injective (Subtype.ext he))).elim
open Classical in
theorem abnZ
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (G : ∀ j, oN ≃ₜ (K.m6 (s j)).space)
    (hG : ∀ j, (G j).f8) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G j x : E) ∈ a8p (K.m6 (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    (aGs : I ≃ₜ (M arc).space) (bNg : aGs.f8)
    (γ δ : I) (hγδ : γ < δ) (hsub : Icc (γ : ℝ) (δ : ℝ) ⊆ I)
    (axis : Icc (γ : ℝ) (δ : ℝ) ≃ₜ
      ↥((K.m6 {(v : E)}).space ∩ (M arc).space))
    (mJ : ∀ t, (axis t : E) = aGs ⟨t, hsub t.property⟩)
    (avE : ∀ j : Bool, (s j).centroid ℝ id = (aGs (if j then δ else γ) : E)) :
    ∃ map : ↥(oN ×ˢ Icc (γ : ℝ) (δ : ℝ)) ≃ₜ
      ((M reg).m6 {(v : E)}).space,
      map.f8 ∧
      (∀ j (x : oN),
        (map ⟨(x, if j then (δ : ℝ) else (γ : ℝ)), x.property,
          by cases j <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) =
            G j (azU (eta j) x)) ∧
      (∀ t : Icc (γ : ℝ) (δ : ℝ),
        (map ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
      ∀ eps delta (x : ↥(oN ×ˢ Icc (γ : ℝ) (δ : ℝ))),
        (x : P2 × ℝ).1 ∈ ahI eps delta ↔
          (map x : E) ∈ ((M reg).m6 {(v : E)}).space ∩
            {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0} := by
  exact rbR
    hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
    hreg hfr afn aer B hB v bc5 wD s hs hcard hvs hdisj G hG eta hQ hcenter
    aGs bNg inter_subset_right γ δ hγδ hsub axis mJ avE
open Classical in
theorem qNf
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (G : ∀ j, oN ≃ₜ (K.m6 (s j)).space)
    (hG : ∀ j, (G j).f8) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G j x : E) ∈ a8p (K.m6 (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id) :
    let Z := (K.m6 {(v : E)}).space ∩ (M arc).space
    let D := ((M reg).m6 {(v : E)}).space
    ∃ (b : I ≃ₜ Z) (map : ↥(oN ×ˢ I) ≃ₜ D),
      b.f8 ∧
      (b ⟨0, le_rfl, zero_le_one⟩ : E) = (s false).centroid ℝ id ∧
      (b ⟨1, zero_le_one, le_rfl⟩ : E) = (s true).centroid ℝ id ∧
      map.f8 ∧
      (∀ j (x : oN),
        (map ⟨(x, if j then (1 : ℝ) else 0), x.property,
          by cases j <;> simp⟩ : E) = G j (azU (eta j) x)) ∧
      (∀ t : I,
        (map ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = b t) ∧
      (∀ eps delta (x : ↥(oN ×ˢ I)),
        (x : P2 × ℝ).1 ∈ ahI eps delta ↔
          (map x : E) ∈ D ∩ {z | ∀ i : Fin 2,
            if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0}) ∧
      (∀ x : ↥(oN ×ˢ I),
        (x : P2 × ℝ).1 = (0, 0) ↔ (map x : E) ∈ Z) ∧
      ∀ i (x : ↥(oN ×ˢ I)),
        (x : P2 × ℝ).1 ∈ alP i ↔ (map x : E) ∈ (M (sheet i)).space := by
  classical
  obtain ⟨hZ, b, hb, hb0, hb1⟩ := abl1
    hAC hAR S K H g hg abw M hMK reg fr arc sheet hreg hfr afn aer
    v (B v) (hB v).1 (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2 wD
    s hs hcard hvs hdisj
  obtain ⟨map, hmap, rP, mJ, aG2⟩ :=
    rbR
      hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB v bc5 wD s hs hcard hvs hdisj G hG eta hQ hcenter
      b hb Subset.rfl ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
      zero_lt_one Subset.rfl b (fun _ => rfl) (by
        intro j
        cases j
        · exact hb0.symm
        · exact hb1.symm)
  obtain ⟨cD6, aIK⟩ := gaF S K
    (fun z => (g z : X)) M hMK reg arc sheet hreg afn aer v (B v)
    (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  refine ⟨b, map, hb, hb0, hb1, hmap, rP, mJ, aG2, ?_, ?_⟩
  · exact iTj map
      (fun i z => B v (g z) i.castSucc) aG2 aIK
  · intro i x
    exact (kjB map
      (fun i z => B v (g z) i.castSucc) aG2 i x).trans
        (cD6 i (map x) (map x).property).symm
open Classical in
theorem rbz
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R)
    (G : oN ≃ₜ (K.m6 s).space)
    (hG : G.f8) (eta : Fin 2 → Bool)
    (hQ : ∀ eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G x : E) ∈ a8p (K.m6 s).space
          (fun i z => B v (g z) i.castSucc) eta eps delta)
    (hcenter : (G ⟨(0, 0), axu 0 false
      (left_mem_segment ℝ _ _)⟩ : E) = s.centroid ℝ id)
    (aGs : I ≃ₜ (M arc).space) (bNg : aGs.f8)
    (γ δ : I) (hγδ : γ < δ) (hsub : Icc (γ : ℝ) (δ : ℝ) ⊆ I)
    (axis : Icc (γ : ℝ) (δ : ℝ) ≃ₜ
      ↥((K.m6 {(v : E)}).space ∩ (M arc).space))
    (mJ : ∀ t, (axis t : E) = aGs ⟨t, hsub t.property⟩)
    (duG : Bool)
    (htime : s.centroid ℝ id = (aGs (if duG then δ else γ) : E)) :
    ∃ (foot : oN ≃ₜ
        ↥((K.m6 {(v : E)}).space ∩ (M fr).space))
      (map : ↥(oN ×ˢ Icc (γ : ℝ) (δ : ℝ)) ≃ₜ
        ((M reg).m6 {(v : E)}).space),
      foot.f8 ∧ map.f8 ∧
      (∀ j (x : oN),
        (map ⟨(x, if j then (δ : ℝ) else (γ : ℝ)), x.property,
          by cases j <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) =
            if j = duG then (G (azU eta x) : E) else foot x) ∧
      (∀ t : Icc (γ : ℝ) (δ : ℝ),
        (map ⟨((0, 0), t), axu 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
      ∀ eps delta (x : ↥(oN ×ˢ Icc (γ : ℝ) (δ : ℝ))),
        (x : P2 × ℝ).1 ∈ ahI eps delta ↔
          (map x : E) ∈ ((M reg).m6 {(v : E)}).space ∩
            {z | ∀ i : Fin 2, if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
              else B v (g z) i.castSucc ≤ 0} := by
  classical
  obtain ⟨foot, α, β, hlt, hsub', a06, map, bSu, hmap, aFL, aIK, dJA⟩ :=
    abmi hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard v hvs wD bc5
      G hG eta hQ hcenter aGs bNg
  obtain ⟨_, cEP⟩ := gaF S K (fun z => (g z : X))
    M hMK reg arc sheet hreg afn aer v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have hZD : (K.m6 {(v : E)}).space ∩ (M arc).space ⊆
      ((M reg).m6 {(v : E)}).space :=
    fun _ hz => (cEP.symm.subset hz).1
  have mY8 := iTj map
    (fun i z => B v (g z) i.castSucc) dJA cEP
  obtain ⟨hα, hβ⟩ := rbd aGs hZD hlt.le hγδ.le
    hsub' hsub map mY8 aIK axis mJ
  have hα' : α = γ := Subtype.ext hα
  have hβ' : β = δ := Subtype.ext hβ
  subst α
  subst β
  let aligned := (azU eta).trans G
  have gaG : (aligned ⟨(0, 0), axu 0 false
      (left_mem_segment ℝ _ _)⟩ : E) = aGs (if duG then δ else γ) := by
    change (G (azU eta _) : E) = _
    have hz : azU eta ⟨(0, 0),
        axu 0 false (left_mem_segment ℝ _ _)⟩ =
      ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ :=
        Subtype.ext (e0i eta)
    rw [hz, hcenter]
    exact htime
  have iVn : ∀ x : oN,
      (map ⟨(x, if !a06 then (δ : ℝ) else (γ : ℝ)), x.property,
        by cases a06 <;> simp [show (γ : ℝ) ≤ δ from hγδ.le]⟩ : E) = aligned x := by
    intro x
    have hh := aFL (!a06) x
    cases a06 <;> exact hh
  have rbS := abm8 aGs hγδ.le hsub map aligned (!a06)
    (if duG then δ else γ) iVn gaG aIK
  have caP : (!a06) = duG := by
    cases a06 with
    | false =>
        cases duG with
        | false => exact (hγδ.ne (Subtype.ext rbS.symm)).elim
        | true => rfl
    | true =>
        cases duG with
        | false => rfl
        | true => exact (hγδ.ne (Subtype.ext rbS)).elim
  subst duG
  refine ⟨foot, map, bSu, hmap, ?_, aIK, dJA⟩
  intro j x
  have hh := aFL j x
  cases a06 <;> cases j <;> exact hh
end Original
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem mG5
    (K : SimplicialComplex ℝ V3) {t : Finset V3}
    (ht : t ∈ K.faces) (ht3 : t.card = 3) :
    ∃ f : V3 →ᴬ[ℝ] V2, InjOn f (affineSpan ℝ (t : Set V3)) := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have jU : ∃ i : Fin 3, u i ≠ v i := by
    by_contra h
    apply huv
    funext i
    exact not_not.mp (fun hi => h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := jU
  let A : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj i).toContinuousAffineMap
  have hA : ∃ x ∈ affineSpan ℝ (t : Set V3),
      ∃ y ∈ affineSpan ℝ (t : Set V3), A x ≠ A y :=
    ⟨u, subset_affineSpan ℝ _ hu, v, subset_affineSpan ℝ _ hv, hi⟩
  obtain ⟨F, _, _, adH⟩ :=
    (affineSpan ℝ (t : Set V3)).eBV (by simp)
      (K.bzb ht ht3) A.toAffineMap hA
      (subset_affineSpan ℝ _ hu)
  let f : V3 →ᴬ[ℝ] V2 :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.comp F.symm.toContinuousAffineMap
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  apply F.symm.injective
  apply Prod.ext
  · exact hxy
  · have hx0 : (F.symm x).2 = 0 := (adH _).mp (by simpa using hx)
    have hy0 : (F.symm y).2 = 0 := (adH _).mp (by simpa using hy)
    exact hx0.trans hy0.symm
private theorem mG6
    (f : V3 →ᴬ[ℝ] V2) {S : Set V3}
    (hf : InjOn f (affineSpan ℝ S)) {x : V3}
    (hx : x ∈ intrinsicInterior ℝ S) :
    f x ∈ intrinsicInterior ℝ (f '' S) := by
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  refine ⟨subset_intrinsicClosure (mem_image_of_mem f (intrinsicInterior_subset hx)), ?_⟩
  intro cW
  have himage : intrinsicFrontier ℝ (f '' S) = f '' intrinsicFrontier ℝ S :=
    f.toAffineMap.dtp S hf
  obtain ⟨y, hy, he⟩ := himage.subset cW
  have hyS : y ∈ affineSpan ℝ S := intrinsicClosure_subset_affineSpan
    (by rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy; exact hy.1)
  have hyx : y = x := hf hyS
    (subset_affineSpan ℝ _ (intrinsicInterior_subset hx)) he
  rw [hyx, ← intrinsicClosure_sdiff_intrinsicInterior] at hy
  exact hy.2 hx
private theorem abmq
    (K L : SimplicialComplex ℝ V3)
    {s a b r t : Finset V3} (hs : s ∈ L.faces)
    (ha : a ∈ L.faces) (hb : b ∈ L.faces)
    (hs2 : s.card = 2) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hsa : s ⊆ a) (hsb : s ⊆ b) (hab : a ≠ b)
    (ht : t ∈ K.faces) (ht3 : t.card = 3) (hrt : r ⊂ t)
    (hat : convexHull ℝ (a : Set V3) ⊆ convexHull ℝ (t : Set V3))
    (hbt : convexHull ℝ (b : Set V3) ⊆ convexHull ℝ (t : Set V3))
    {x : V3} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hxr : x ∈ convexHull ℝ (r : Set V3)) : False := by
  classical
  obtain ⟨f, hfi⟩ := mG5 K ht ht3
  let N : SimplicialComplex ℝ V3 :=
    { faces := {u | u ∈ L.faces ∧
        convexHull ℝ (u : Set V3) ⊆ convexHull ℝ (t : Set V3)}
      indep := fun hu => L.indep hu.1
      isRelLowerSet_faces := by
        intro u hu
        exact ⟨L.nonempty_of_mem_faces hu.1, fun v hv hne =>
          ⟨L.down_closed hu.1 hv hne, (convexHull_mono hv).trans hu.2⟩⟩
      inter_subset_convexHull := fun hu hv => L.inter_subset_convexHull hu.1 hv.1 }
  have hNs : N.space ⊆ convexHull ℝ (t : Set V3) := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := SimplicialComplex.mem_space_iff.mp hy
    exact hu.2 hyu
  have hNa : a ∈ N.faces := ⟨ha, hat⟩
  have hNb : b ∈ N.faces := ⟨hb, hbt⟩
  have raN : s ∈ N.faces := ⟨hs, (convexHull_mono hsa).trans hat⟩
  have abmr : N.space ⊆ affineSpan ℝ (t : Set V3) :=
    hNs.trans (convexHull_subset_affineSpan (s := (t : Set V3)))
  have hNi : InjOn f N.space := hfi.mono abmr
  have hfN : N.n9 f := N.wY f
  let M := hfN.afc hNi
  have hmem (u : Finset V3) (hu : u ∈ N.faces) : u.image f ∈ M.faces :=
    (hfN.aNm hNi (N.subset_space hu)).mpr hu
  have hcard (u : Finset V3) (hu : u ∈ N.faces) : (u.image f).card = u.card :=
    Finset.card_image_iff.mpr (hNi.mono (N.subset_space hu))
  have mG7 : a.image f ≠ b.image f := by
    intro he
    apply hab
    apply Finset.coe_injective
    apply (hNi.image_eq_image_iff (N.subset_space hNa) (N.subset_space hNb)).mp
    exact (Finset.coe_image.symm.trans (congrArg (fun z : Finset V2 => (z : Set V2)) he)).trans
      Finset.coe_image
  have hfs : InjOn f (affineSpan ℝ (convexHull ℝ (s : Set V3))) := by
    rw [affineSpan_convexHull]
    exact hfi.mono (affineSpan_le.mpr
      ((subset_convexHull ℝ (s : Set V3)).trans
        (((convexHull_mono hsa).trans hat).trans
          (convexHull_subset_affineSpan (s := (t : Set V3))))))
  have aIa : f x ∈ intrinsicInterior ℝ (convexHull ℝ (s.image f : Set V2)) := by
    rw [Finset.coe_image, ← hfN.image_convexHull raN]
    exact mG6 f hfs hxs
  have aga := M.iN1
    (by rw [hcard s raN, hs2]; simp [Module.finrank_prod])
    (hmem a hNa) (hmem b hNb)
    (by rw [hcard a hNa, ha3]; simp [Module.finrank_prod])
    (by rw [hcard b hNb, hb3]; simp [Module.finrank_prod])
    (Finset.image_subset_image hsa) (Finset.image_subset_image hsb) mG7 aIa
  have a6E (u : Finset V3) (hu : u ∈ N.faces)
      (hut : convexHull ℝ (u : Set V3) ⊆ convexHull ℝ (t : Set V3)) :
      convexHull ℝ (u.image f : Set V2) ⊆ f '' convexHull ℝ (t : Set V3) := by
    rw [Finset.coe_image, ← hfN.image_convexHull hu]
    exact image_mono hut
  have mG8 : f x ∈ interior (f '' convexHull ℝ (t : Set V3)) :=
    interior_mono (union_subset (a6E a hNa hat) (a6E b hNb hbt)) aga
  have hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) :=
    (K.indep ht).bGV hrt hxr
  have hfT : InjOn f (affineSpan ℝ (convexHull ℝ (t : Set V3))) := by
    rwa [affineSpan_convexHull]
  have ag8 : f x ∈ frontier (f '' convexHull ℝ (t : Set V3)) := by
    apply intrinsicFrontier_subset_frontier (𝕜 := ℝ)
    have he : intrinsicFrontier ℝ (f '' convexHull ℝ (t : Set V3)) =
        f '' intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) :=
      f.toAffineMap.dtp _ hfT
    exact he.symm.subset (mem_image_of_mem f hxf)
  exact ag8.2 mG8
private theorem abms
    (K R : SimplicialComplex ℝ V3) (hR : R.faces.Finite)
    (hRK : R.aqi K) (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {q : V3 → V2} (hq : R.n9 q) (hi : InjOn q R.space)
    {s r : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (hr : r ∈ R.faces) (hr2 : r.card = 2)
    {x : V3} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hxr : x ∈ intrinsicInterior ℝ (convexHull ℝ (r : Set V3)))
    (hint : q x ∈ interior (q '' R.space)) :
    ∃ A B : Finset V3, A ∈ K.faces ∧ B ∈ K.faces ∧
      A.card = 3 ∧ B.card = 3 ∧ s ⊆ A ∧ s ⊆ B ∧ A ≠ B ∧
      ∀ t ∈ K.faces, s ⊆ t → t ⊆ A ∨ t ⊆ B := by
  classical
  let N := hq.afc hi
  have hN : N.faces.Finite := hq.apx hi hR
  have hrN : r.image q ∈ N.faces :=
    (hq.aNm hi (R.subset_space hr)).mpr hr
  have hcard : (r.image q).card = Module.finrank ℝ V2 := by
    rw [Finset.card_image_iff.mpr (hi.mono (R.subset_space hr)), hr2]
    simp [Module.finrank_prod]
  have hqx : q x ∈ convexHull ℝ (r.image q : Set V2) := by
    rw [Finset.coe_image, ← hq.image_convexHull hr]
    exact mem_image_of_mem q (intrinsicInterior_subset hxr)
  have abmt : q x ∈ interior N.space := by
    rw [hq.akX hi]
    exact hint
  have hcount := N.coY
    hN hrN hcard ⟨q x, hqx, abmt⟩
  rw [hq.bYK hi hr,
    R.a7d, hr2] at hcount
  obtain ⟨a, b, hab, hset⟩ := ncard_eq_two.mp hcount
  have ha : a ∈ R.faces ∧ a.card = 3 ∧ r ⊆ a := by
    change a ∈ {u | u ∈ R.faces ∧ u.card = 3 ∧ r ⊆ u}
    rw [hset]
    exact Or.inl rfl
  have hb : b ∈ R.faces ∧ b.card = 3 ∧ r ⊆ b := by
    change b ∈ {u | u ∈ R.faces ∧ u.card = 3 ∧ r ⊆ u}
    rw [hset]
    exact Or.inr rfl
  have k9 : ∀ u ∈ R.faces, r ⊆ u → u ⊆ a ∨ u ⊆ b := by
    intro u hu hru
    have hu3 : u.card ≤ 3 := by
      simpa [Module.finrank_prod] using hq.cwR hi hu
    have hu2 := Finset.card_le_card hru
    by_cases he : u.card = 2
    · have grG : r = u := Finset.eq_of_subset_of_card_le hru (by omega)
      exact Or.inl (grG ▸ ha.2.2)
    · have b0n : u ∈ {v | v ∈ R.faces ∧ v.card = 3 ∧ r ⊆ v} :=
        ⟨hu, by omega, hru⟩
      rw [hset] at b0n
      exact b0n.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
        (fun h => Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨A, hA, haA⟩ := hRK.bDU a ha.1
  obtain ⟨B, hB, hbB⟩ := hRK.bDU b hb.1
  have hsA : s ⊆ A := K.aIr hs hA hxs
    (haA (convexHull_mono ha.2.2 (intrinsicInterior_subset hxr)))
  have hsB : s ⊆ B := K.aIr hs hB hxs
    (hbB (convexHull_mono hb.2.2 (intrinsicInterior_subset hxr)))
  have hA3 : A.card = 3 := by
    have hle := (R.indep ha.1).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (a : Set V3)).trans
        (haA.trans (convexHull_subset_affineSpan (s := (A : Set V3)))))
    have j4 := hbound A hA
    omega
  have hB3 : B.card = 3 := by
    have hle := (R.indep hb.1).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (b : Set V3)).trans
        (hbB.trans (convexHull_subset_affineSpan (s := (B : Set V3)))))
    have j4 := hbound B hB
    omega
  have hAB : A ≠ B := by
    intro he
    have hsA' : s ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsA, by
      intro h
      have hc := congrArg Finset.card h
      omega⟩
    exact abmq K R hr ha.1 hb.1 hr2 ha.2.1 hb.2.1
      ha.2.2 hb.2.2 hab hA hA3 hsA' haA (he.symm ▸ hbB) hxr
      (intrinsicInterior_subset hxs)
  obtain ⟨U, hU, hxU, hRU⟩ :=
    R.dXP hR hr ha.1 hb.1 k9 hxr
  refine ⟨A, B, hA, hB, hA3, hB3, hsA, hsB, hAB, ?_⟩
  intro t ht hst
  obtain ⟨y, hyt, hyU⟩ :=
    (convex_convexHull ℝ (t : Set V3)).cwx hU
      ⟨x, convexHull_mono hst (intrinsicInterior_subset hxs), hxU⟩
  have hyR : y ∈ R.space := hRK.aaN.symm.subset
    (K.convexHull_subset_space ht (intrinsicInterior_subset hyt))
  rcases (hRU y hyU).mp hyR with hya | hyb
  · exact Or.inl (K.aIr ht hA hyt (haA hya))
  · exact Or.inr (K.aIr ht hB hyt (hbB hyb))
private theorem abmv
    (K R : SimplicialComplex ℝ V3) (hR : R.faces.Finite)
    {q : V3 → V2} (hq : Qg q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : V3} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hint : q p ∈ interior (q '' K.space)) :
    ∃ x : V3, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)) ∧
      x ∉ R.vertices ∧ q x ∈ interior (q '' K.space) := by
  classical
  have hpK := K.convexHull_subset_space hs (intrinsicInterior_subset hp)
  let U : Set K.space := (fun x : K.space => q x) ⁻¹' interior (q '' K.space)
  have hU : IsOpen U := isOpen_interior.preimage hq.domRestrict
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have hpU : (⟨p, hpK⟩ : K.space) ∈ U := hint
  have hpW : p ∈ W := hWU.symm.subset hpU
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  have hex : ∃ w ∈ s, w ≠ p := by
    by_cases hup : u = p
    · refine ⟨v, hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      intro hvp
      exact huv (hup.trans hvp.symm)
    · exact ⟨u, hsuv.symm ▸ Finset.mem_insert_self _ _, hup⟩
  obtain ⟨w, hw, hwp⟩ := hex
  let S := convexHull ℝ (s : Set V3)
  let P := affineSpan ℝ S
  let pP : P := ⟨p, subset_affineSpan ℝ S (intrinsicInterior_subset hp)⟩
  have hpP : pP ∈ interior (Subtype.val ⁻¹' S : Set P) := by
    obtain ⟨y, hy, he⟩ := mem_intrinsicInterior.mp hp
    have hyP : y = pP := Subtype.ext he
    exact hyP ▸ hy
  have hdir : w - p ∈ P.direction := P.vsub_mem_direction
    (subset_affineSpan ℝ S (subset_convexHull ℝ (s : Set V3) hw)) pP.property
  let line : ℝ → P := fun r =>
    ⟨r • (w - p) + p, P.vadd_mem_of_mem_direction (P.direction.smul_mem r hdir) pP.property⟩
  let raw : ℝ → V3 := fun r => r • (w - p) + p
  have w8 : Qh line :=
    ((continuous_id.smul continuous_const).add continuous_const).subtype_mk _
  have z8 : Continuous raw := by fun_prop
  have hzero : line 0 = pP := by apply Subtype.ext; simp [line, pP]
  let V := line ⁻¹' interior (Subtype.val ⁻¹' S : Set P) ∩ raw ⁻¹' W
  have hV : IsOpen V := (isOpen_interior.preimage w8).inter (hW.preimage z8)
  have aNU : (0 : ℝ) ∈ V := by
    refine ⟨?_, ?_⟩
    · change line 0 ∈ interior (Subtype.val ⁻¹' S : Set P)
      rwa [hzero]
    · change raw 0 ∈ W
      simpa only [raw, zero_smul, zero_add] using hpW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds aNU)
  have mHa : Function.Injective raw := by
    intro a b hab
    change a • (w - p) + p = b • (w - p) + p at hab
    exact smul_left_injective ℝ (sub_ne_zero.mpr hwp) (add_right_cancel hab)
  have hbad : (raw ⁻¹' R.vertices).Finite :=
    (R.asy hR).preimage mHa.injOn
  obtain ⟨r, hr, f5T⟩ := (Ioo_infinite hε).exists_notMem_finite hbad
  have hrV : r ∈ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
      using hr.2)
  have hxS : raw r ∈ intrinsicInterior ℝ S := ⟨line r, hrV.1, rfl⟩
  refine ⟨raw r, hxS, f5T, ?_⟩
  have hxK : raw r ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hxS)
  exact hWU.subset (show (⟨raw r, hxK⟩ : K.space) ∈ Subtype.val ⁻¹' W from hrV.2)
private theorem raO
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : fF q K.space) (hi : InjOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : V3} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hint : q p ∈ interior (q '' K.space)) :
    ∃ A B : Finset V3, A ∈ K.faces ∧ B ∈ K.faces ∧
      A.card = 3 ∧ B.card = 3 ∧ s ⊆ A ∧ s ⊆ B ∧ A ≠ B ∧
      ∀ t ∈ K.faces, s ⊆ t → t ⊆ A ∨ t ⊆ B := by
  classical
  have aVd := hq.continuousOn
  obtain ⟨T, hT, hTK, hqT⟩ := hq
  obtain ⟨N, hN, hNK, hNT⟩ := K.dgp T hK hT hTK.symm
  let J : SimplicialComplex ℝ V3 :=
    { faces := {u | u ∈ K.faces ∧ u ⊆ s}
      indep := fun hu => K.indep hu.1
      isRelLowerSet_faces := by
        intro u hu
        exact ⟨K.nonempty_of_mem_faces hu.1, fun v hv hne =>
          ⟨K.down_closed hu.1 hv hne, hv.trans hu.2⟩⟩
      inter_subset_convexHull := fun hu hv => K.inter_subset_convexHull hu.1 hv.1 }
  have hJ : J.faces.Finite := hK.subset (fun _ hu => hu.1)
  have hJs : J.space = convexHull ℝ (s : Set V3) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono hu.2 hxu
    · intro hx
      exact SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, Finset.Subset.rfl⟩, hx⟩
  have hJN : J.space ⊆ N.space := fun x hx =>
    hNK.aaN.symm.subset (K.convexHull_subset_space hs (hJs.subset hx))
  obtain ⟨R, L, hR, hRN, hLR, hLs⟩ :=
    N.eCd J hN hJ hJN
  have hRK : R.aqi K := hRN.trans hNK
  have hqR : R.n9 q := hRN.a50 (hNT.a50 hqT)
  have hiR : InjOn q R.space := hi.mono hRK.aaN.subset
  have b2d (u : Finset V3) (hu : u ∈ R.faces) : u.card ≤ 3 := by
    simpa [Module.finrank_prod] using hqR.cwR hiR hu
  have hbound (u : Finset V3) (hu : u ∈ K.faces) : u.card ≤ 3 :=
    K.dta R hR hu
      ((K.convexHull_subset_space hu).trans hRK.aaN.symm.subset) b2d
  obtain ⟨x, hxs, hxnot, hxq⟩ :=
    abmv K R hR aVd hs hs2 hp hint
  have hxL : x ∈ L.space := (hLs.trans hJs).symm.subset (intrinsicInterior_subset hxs)
  obtain ⟨r, hr, hxr⟩ := L.aYl (hR.subset hLR) hxL
  have hrR : r ∈ R.faces := hLR hr
  have aQe : convexHull ℝ (r : Set V3) ⊆ convexHull ℝ (s : Set V3) :=
    (L.convexHull_subset_space hr).trans (hLs.trans hJs).subset
  have bxh : r.card ≤ 2 := by
    have h := (R.indep hrR).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (r : Set V3)).trans
        (aQe.trans (convexHull_subset_affineSpan (s := (s : Set V3)))))
    omega
  have hrpos : 0 < r.card := Finset.card_pos.mpr (L.nonempty_of_mem_faces hr)
  have enj : r.card ≠ 1 := by
    intro hc
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    have hxv : x = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hxr
    have hvR : v ∈ R.vertices := hrR
    exact hxnot (hxv.symm ▸ hvR)
  exact abms K R hR hRK hbound hqR hiR hs hs2
    hrR (by omega) hxs hxr (by rwa [hRK.aaN])
private theorem raP
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ (Fin 2 → ℝ)) (hK : K.faces.Finite)
    {j : (Fin 2 → ℝ) → X} (hj : e5 e j K.space)
    (hi : InjOn j K.space) (Q : Qa X V3)
    (hQ : ∀ k, (e k).symm.trans Q ∈ jz V3)
    (J L : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hL : L.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hLs : L.space = Q '' (j '' K.space ∩ Q.source) ∩ J.space) :
    ∃ q : V3 → V2, fF q L.space ∧ InjOn q L.space ∧
      ∀ x ∈ interior K.space, j x ∈ Q.source → Q (j x) ∈ interior J.space →
        q (Q (j x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) x ∧
          q (Q (j x)) ∈ interior (q '' L.space) := by
  obtain ⟨P, q₀, _hP, hPs, hq₀, _hq₀K, hright, hleft⟩ :=
    hj.egd K hK hi Q hQ J hJ hJQ
  have hLP : L.space = P.space := hLs.trans hPs.symm
  let e₂ := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let q : V3 → V2 := e₂ ∘ q₀
  have hq : fF q L.space :=
    (adV
      e₂.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).afH
        (hq₀.restrict L hL hLP.subset) (mapsTo_univ _ _)
  have hqi : InjOn q L.space := by
    intro z hz w hw heq
    have he : q₀ z = q₀ w := e₂.injective heq
    exact (hright z (hLP.subset hz)).2.symm.trans
      ((congrArg (Q ∘ j) he).trans (hright w (hLP.subset hw)).2)
  refine ⟨q, hq, hqi, ?_⟩
  intro x hx hxQ hxJ
  have abmw : q₀ (Q (j x)) = x :=
    hleft x (interior_subset hx) hxQ (interior_subset hxJ)
  have hvalue : q (Q (j x)) = e₂ x := congrArg e₂ abmw
  refine ⟨hvalue, ?_⟩
  let O := interior K.space ∩ j ⁻¹' Q.source
  have hO : IsOpen O :=
    (hj.continuousOn.mono interior_subset).isOpen_inter_preimage
      isOpen_interior Q.open_source
  have hcomp : Qg (Q ∘ j) O := Q.continuousOn.comp
    (hj.continuousOn.mono (fun _ hy => interior_subset hy.1)) (fun _ hy => hy.2)
  have hN : IsOpen (O ∩ (Q ∘ j) ⁻¹' interior J.space) :=
    hcomp.isOpen_inter_preimage hO isOpen_interior
  have hsub : O ∩ (Q ∘ j) ⁻¹' interior J.space ⊆ q₀ '' L.space := by
    intro y hy
    refine ⟨Q (j y), ?_, hleft y (interior_subset hy.1.1) hy.1.2
      (interior_subset hy.2)⟩
    rw [hLs]
    exact ⟨⟨j y, ⟨mem_image_of_mem j (interior_subset hy.1.1), hy.1.2⟩, rfl⟩,
      interior_subset hy.2⟩
  have aga : x ∈ interior (q₀ '' L.space) :=
    mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hN.mem_nhds ⟨⟨hx, hxQ⟩, hxJ⟩) hsub)
  rw [hvalue]
  have himage : e₂.toHomeomorph '' (q₀ '' L.space) = q '' L.space :=
    image_image e₂ q₀ L.space
  exact interior_mono himage.subset ((e₂.toHomeomorph.image_interior _).subset
    (mem_image_of_mem e₂ aga))
end PoincareMT.aY.dO
namespace Geometry.aaU
open PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
open Classical in
theorem bBs.abmx
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K) (hK₁ : K₁ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces) (dgV : face.card = 3)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j ajg : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space) (gaa : e5 t.charts ajg K.space)
    {Q : Qa t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : Qa s.Carrier V3}
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz V3)
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier} {R wS : Set M}
    {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (fq : boundary = false)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (old : K₀.faces) (e3d : old.val.card = 3)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ ajg)
      (convexHull ℝ (old.val : Set V2)))
    {x y : V2} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (face : Set V2)))
    (ajL : x ∉ K₀.space)
    (hy : y ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V2)))
    (hxy : step.projection (step.inclusion (ajg x)) =
      step.projection (step.inclusion (ajg y))) :
    ∃ (A : SimplicialComplex ℝ V3) (qA qB : V3 → ℝ × ℝ) (a b : Finset V3),
      A.faces.Finite ∧
      A.faces = (fun v => v.image (motion.coordinates.map 1)) '' motion.aJV.faces ∧
      A.space = motion.coordinates.map 1 '' motion.source.space ∧
      fF qA A.space ∧ InjOn qA A.space ∧
      fF qB (motion.targets old).space ∧
      InjOn qB (motion.targets old).space ∧
      a ∈ A.faces ∧ b ∈ (motion.targets old).faces ∧
      Q (ajg x) = B (step.projection (step.inclusion (ajg y))) ∧
      Q (ajg x) ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)) ∧
      Q (ajg x) ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      qA (Q (ajg x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) x ∧
      qB (Q (ajg x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) y ∧
      qA (Q (ajg x)) ∈ interior (qA '' A.space) ∧
      qB (Q (ajg x)) ∈ interior (qB '' (motion.targets old).space) ∧
      affineSpan ℝ ((a : Set V3) ∪ (b : Set V3)) = ⊤ ∧
      ((a.card = 3 ∧ b.card = 3) ∨ (a.card = 2 ∧ b.card = 3) ∨
        (a.card = 3 ∧ b.card = 2)) ∧
      (a.card = 2 → ∃ u v : Finset V3,
        u ∈ A.faces ∧ v ∈ A.faces ∧ u.card = 3 ∧ v.card = 3 ∧
        a ⊆ u ∧ a ⊆ v ∧ u ≠ v ∧
        (∀ z ∈ A.faces, a ⊆ z → z ⊆ u ∨ z ⊆ v) ∧
        ∃ W : Set V3, IsOpen W ∧ Q (ajg x) ∈ W ∧
          ∀ p ∈ W, p ∈ A.space ↔
            p ∈ convexHull ℝ (u : Set V3) ∪ convexHull ℝ (v : Set V3)) ∧
      (b.card = 2 → ∃ u v : Finset V3,
        u ∈ (motion.targets old).faces ∧ v ∈ (motion.targets old).faces ∧
        u.card = 3 ∧ v.card = 3 ∧ b ⊆ u ∧ b ⊆ v ∧ u ≠ v ∧
        (∀ z ∈ (motion.targets old).faces, b ⊆ z → z ⊆ u ∨ z ⊆ v) ∧
        ∃ W : Set V3, IsOpen W ∧ Q (ajg x) ∈ W ∧
          ∀ p ∈ W, p ∈ (motion.targets old).space ↔
            p ∈ convexHull ℝ (u : Set V3) ∪ convexHull ℝ (v : Set V3)) := by
  classical
  have hfree : motion.aJV.faces.Finite :=
    motion.duy.subset motion.cw6
  have a18 : motion.aJV.n9 (motion.coordinates.map 1) :=
    fun u hu => motion.bQ6 u (motion.cw6 hu)
  have hHi : InjOn (motion.coordinates.map 1) motion.aJV.space :=
    (motion.coordinates.map 1).injective.injOn
  let A := a18.afc hHi
  have hA : A.faces.Finite := a18.apx hHi hfree
  have hAs : A.space = motion.coordinates.map 1 '' motion.aJV.space :=
    a18.akX hHi
  have raQ : K₁.faces.Finite := hK.subset hK₁
  have raR := SimplicialComplex.zV hK₁
  have hsource : motion.aJV.space =
      Q '' (j '' K₁.space ∩ Q.source) ∩ motion.support.space :=
    motion.dux.trans motion.ayU
  obtain ⟨q₀, hq₀, f9R, abmy⟩ := raP K₁ raQ
    (hj.restrict_finite K₁ raQ raR) (hji.mono raR) Q hQ
    motion.support motion.aJV motion.duA hfree
    motion.cVO hsource
  have wL : MapsTo (motion.coordinates.map 1).symm A.space
      motion.aJV.space := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hAs.subset hz
    simpa only [(motion.coordinates.map 1).symm_apply_apply] using hw
  let qA : V3 → ℝ × ℝ := q₀ ∘ (motion.coordinates.map 1).symm
  have hqA : fF qA A.space := hq₀.comp
    (motion.coordinates.q8B 1 A hA).2 wL
  have kk7 : InjOn qA A.space := by
    intro z hz w hw heq
    exact (motion.coordinates.map 1).symm.injective (f9R (wL hz) (wL hw) heq)
  have bg8 : qA '' A.space = q₀ '' motion.aJV.space := by
    rw [hAs, image_image]
    congr 1
    funext z
    exact congrArg q₀ ((motion.coordinates.map 1).symm_apply_apply z)
  let bZC := K.ayT (old.val : Set V2)
  have raS : old.val ∈ K.faces := hK₀ old.property
  have cbP : bZC.faces.Finite := K.bUR _ hK
  have iUJ : bZC.space ⊆ K.space :=
    SimplicialComplex.zV (K.ciX _)
  have fwe : bZC.space = convexHull ℝ (old.val : Set V2) :=
    K.fv9 raS
  let lower := (step.projection ∘ step.inclusion) ∘ ajg
  have jG : e5 s.charts lower K.space :=
    gaa.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k z _ => congrFun (step.ci8 k) z)
  obtain ⟨qB, hqB, mYI, abmz⟩ := raP bZC cbP
    (jG.restrict_finite bZC cbP iUJ) (hcell.mono fwe.subset) B hB
    motion.support (motion.targets old) motion.duA (motion.cMA old)
    motion.gac (by
      rw [fwe]
      exact motion.dII hold old)
  have aPb : x ∈ K₁.space := hsucc.symm.subset (Or.inr (intrinsicInterior_subset hx))
  have hxQ := hjQ (intrinsicInterior_subset hx)
  have hxC := motion.ehh x aPb ajL
  have jU := motion.c48 hnext aPb hxQ (interior_subset hxC)
  have abmA : motion.coordinates.map 1 '' interior motion.support.space =
      interior motion.support.space :=
    ((motion.coordinates.map 1).image_interior _).trans
      (congrArg interior (motion.coordinates.carrier 1))
  have cib : Q (ajg x) ∈ interior motion.support.space := by
    rw [jU]
    exact abmA.subset (mem_image_of_mem (motion.coordinates.map 1) hxC)
  have aga : x ∈ interior K₁.space := by
    let c5C := K.ayT (face : Set V2)
    have dWP : c5C.space = convexHull ℝ (face : Set V2) :=
      K.fv9 n8
    have aGG : x ∈ interior c5C.space := c5C.fwq
      (show face ∈ c5C.faces from ⟨n8, fun _ hv => hv⟩)
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using dgV) hx
    exact interior_mono (dWP.subset.trans (fun _ hz => hsucc.symm.subset (Or.inr hz)))
      aGG
  have aB5 : y ∈ interior bZC.space := bZC.fwq
    (show old.val ∈ bZC.faces from ⟨raS, fun _ hv => hv⟩)
    (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using e3d) hy
  obtain ⟨_hxQfinal, hyB, agh, _hwC, _hwsource, _hwfree, _hwtarget⟩ :=
    motion.iUG hK₀ n8 hsucc hji hjQ hval hmaps hold hnext
      old (intrinsicInterior_subset hx) ajL (intrinsicInterior_subset hy) hxy
  obtain ⟨abmB, kkc⟩ := abmy x aga hxQ hxC
  have abmC : qA (Q (ajg x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) x := by
    change q₀ ((motion.coordinates.map 1).symm (Q (ajg x))) = _
    rw [jU, (motion.coordinates.map 1).symm_apply_apply]
    exact abmB
  have raT : qA (Q (ajg x)) ∈ interior (qA '' A.space) := by
    rw [bg8]
    change q₀ ((motion.coordinates.map 1).symm (Q (ajg x))) ∈ _
    rwa [jU, (motion.coordinates.map 1).symm_apply_apply]
  obtain ⟨abmD, abmE⟩ := abmz y aB5 hyB (agh ▸ cib)
  have abmF : qB (Q (ajg x)) = (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) y := by
    rw [agh]
    exact abmD
  have raU : qB (Q (ajg x)) ∈ interior (qB '' (motion.targets old).space) := by
    rw [agh]
    exact abmE
  obtain ⟨a, b, ha, _ha0, hb, hxa, hyb, cLP, cpK, hspan, hrank⟩ :=
    motion.iTV hK hK₀ n8 hsucc hj hji hQ hval hmaps hold hnext
      (intrinsicInterior_subset hx) ajL hxQ old (intrinsicInterior_subset hy) hxy
  have haA : a.image (motion.coordinates.map 1) ∈ A.faces :=
    (a18.aNm hHi (motion.aJV.subset_space ha)).mpr ha
  have hac : (a.image (motion.coordinates.map 1)).card = a.card :=
    Finset.card_image_iff.mpr (motion.coordinates.map 1).injective.injOn
  have f5u : Q (ajg x) ∈ intrinsicInterior ℝ
      (convexHull ℝ (a.image (motion.coordinates.map 1) : Set V3)) := by
    simpa only [Finset.coe_image] using hxa
  have hxb : Q (ajg x) ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) := by
    rw [agh]
    exact hyb
  have abmG : Module.finrank ℝ motion.plane.direction = 3 := by
    rw [motion.gVV fq, AffineSubspace.direction_top, finrank_top]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [abmG] at hrank
  have hcases : (a.card = 3 ∧ b.card = 3) ∨ (a.card = 2 ∧ b.card = 3) ∨
      (a.card = 3 ∧ b.card = 2) := by omega
  refine ⟨A, qA, qB, a.image (motion.coordinates.map 1), b, hA,
    a18.aq0 hHi, hAs.trans (congrArg _ motion.dux),
    hqA, kk7, hqB, mYI, haA, hb, agh, f5u, hxb, abmC, abmF,
    raT, raU, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_image, motion.gVV fq] using hspan
  · rwa [hac]
  · intro ha2
    obtain ⟨u, v, hu, hv, hu3, hv3, hau, hav, huv, aJ2⟩ :=
      raO A hA hqA kk7 haA ha2 f5u raT
    obtain ⟨W, hW, hxW, oL⟩ :=
      A.dXP hA haA hu hv aJ2 f5u
    exact ⟨u, v, hu, hv, hu3, hv3, hau, hav, huv, aJ2, W, hW, hxW, oL⟩
  · intro hb2
    obtain ⟨u, v, hu, hv, hu3, hv3, hbu, hbv, huv, aJ2⟩ :=
      raO (motion.targets old)
        (motion.cMA old) hqB mYI hb hb2 hxb raU
    obtain ⟨W, hW, hxW, oL⟩ := (motion.targets old).dXP
      (motion.cMA old) hb hu hv aJ2 hxb
    exact ⟨u, v, hu, hv, hu3, hv3, hbu, hbv, huv, aJ2, W, hW, hxW, oL⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
theorem anM.fvk (M : anM e f R) :
    aQS f D2 Q2 = {i | (M.pieces i ∩ Q2).Nonempty}.ncard ∧
    aTY f D2 Q2 = {i | Disjoint (M.pieces i) Q2}.ncard := by
  have : Finite M.Index := M.finiteIndex
  exact fvD M.pieces
    (fun i ↦ (M.compact i).isClosed) M.disjoint M.cover M.connected Q2
theorem anM.fwn
    (M : anM e f R) (i : M.Index) :
    c8 ℝ (M.pieces i) (M.pieces i ∩ Q2) ↔
      (M.pieces i ∩ Q2).Nonempty := by
  constructor
  · intro h
    obtain ⟨a, b, _, hab⟩ := h.brT
    rw [hab]
    exact ⟨a, Or.inl rfl⟩
  · intro h
    rcases M.models i with hi | ⟨_, _, _, _, _, hd⟩
    · exact hi
    · exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) h).elim
theorem anM.mSg
    (M : anM e f R)
    (h : 0 < aQS f D2 Q2) :
    ∃ i : M.Index, c8 ℝ (M.pieces i) (M.pieces i ∩ Q2) := by
  have : Finite M.Index := M.finiteIndex
  rw [M.fvk.1] at h
  obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  exact ⟨i, (M.fwn i).mpr hi⟩
theorem anM.abks
    (M : anM e f R)
    (h : 0 < aTY f D2 Q2) :
    ∃ (i : M.Index) (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = M.pieces i ∧ Disjoint (M.pieces i) Q2 := by
  have : Finite M.Index := M.finiteIndex
  rw [M.fvk.2] at h
  obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  rcases M.models i with hball | am5
  · have nZ := (M.fwn i).mp hball
    exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hi) nZ).elim
  · exact ⟨i, am5⟩
theorem anM.abqp
    (M : anM e f R) :
    (aQS f D2 Q2 = 0 ∧
      aTY f D2 Q2 = 0) ↔ aac f D2 = ∅ := by
  have : Finite M.Index := M.finiteIndex
  rw [M.fvk.1, M.fvk.2]
  constructor
  · rintro ⟨hb, hi⟩
    have hb' := (Set.ncard_eq_zero (Set.toFinite _)).mp hb
    have hi' := (Set.ncard_eq_zero (Set.toFinite _)).mp hi
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp (M.cover.symm ▸ hx)
    by_cases nZ : (M.pieces i ∩ Q2).Nonempty
    · exact Set.notMem_empty i (hb' ▸ nZ)
    · have hd : Disjoint (M.pieces i) Q2 :=
        disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp nZ)
      exact Set.notMem_empty i (hi' ▸ hd)
  · intro h
    have hn : ∀ i : M.Index, False := by
      intro i
      obtain ⟨x, hx⟩ := (M.connected i).nonempty
      have hxG : x ∈ aac f D2 := M.cover ▸ mem_iUnion.mpr ⟨i, hx⟩
      exact Set.notMem_empty x (h ▸ hxG)
    constructor <;> apply (Set.ncard_eq_zero (Set.toFinite _)).mpr <;>
      exact Set.eq_empty_iff_forall_notMem.mpr (fun i _ ↦ hn i)
theorem q5n {E Y : Type*} (g : E → Y) (S : Set E) :
    aac g S = ∅ ↔ InjOn g S := by
  constructor
  · intro h x hx y hy hxy
    by_contra hne
    exact Set.notMem_empty x (h ▸ (show x ∈ aac g S from ⟨hx, y, hy, hxy, hne⟩))
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, y, hy, hxy, hne⟩
    exact hne (h hx hy hxy)
theorem anM.abqq [T2Space X]
    (M : anM e f R) (hf : Qg f D2)
    (hb : aQS f D2 Q2 = 0)
    (hi : aTY f D2 Q2 = 0) :
    IsEmbedding (fun x : D2 ↦ f x) := by
  have hinj := (q5n f D2).mp
    (M.abqp.mp ⟨hb, hi⟩)
  exact (hf.domRestrict.isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hinj x.property y.property h))).isEmbedding
theorem anM.aa7l [T2Space X]
    (M : anM e f R) (hf : e5 e f D2)
    (hb : aQS f D2 Q2 = 0)
    (hi : aTY f D2 Q2 = 0) :
    IsEmbedding (fun x : D2 ↦ f x) :=
  M.abqq hf.continuousOn hb hi
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
variable {F X ι : Type*} [Qc F] [Qd ℝ F] [Qb X]
  {e : ι → Qa X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : cEH f Z base G c τ (1 / 4)}
theorem bG8.abqn
    (P : bG8 e D)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    (∀ x ∈ D2, ∀ y ∈ D2, P.gU x = P.gU y → x ≠ y → P.gU x ∉ τ '' iG) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, P.gV x = P.gV y → x ≠ y → P.gV x ∉ τ '' iG) := by
  have akf := mZp c hci D.s0 D.s1
    (by simpa only [inter_comm] using D.gT4) D.gT5.inter_eq
    (by simpa only [inter_comm] using D.gT6)
    (by simpa only [inter_comm] using D.gT7) D.gT8.inter_eq
    (by simpa only [inter_comm] using D.gT9)
  have hbad : aac f D2 ∩ f ⁻¹' (τ '' iG) ⊆
      (c false '' arm 0) ∪ (c true '' arm 0) := by
    intro x hx
    exact (mZo c hcS hdisj hτ kL h0 h1).subset
      ⟨hx.1, kL.subset ⟨hx.1.1, hx.2⟩⟩
  have hKV : Disjoint ((D.A ∪ D.M) ∪ D.C)
      ((c false '' arm 0) ∪ (c true '' arm 0)) :=
    (disjoint_union_left.mpr akf).symm
  have hKU : Disjoint (D.A ∪ D.C) ((c false '' arm 0) ∪ (c true '' arm 0)) :=
    hKV.mono_left (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  exact ⟨fun _ hx _ hy hxy hne ↦ c5i.rcv hbad hKU hx hy hxy hne,
    fun _ hx _ hy hxy hne ↦ cVW.rcv hbad hKV hx hy hxy hne⟩
theorem bG8.abpS
    [T2Space X] (P : bG8 e D)
    (hf : Qg f D2) (hτc : Qg τ iG)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (ae4 : aac f D2 → aac f D2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2)) :
    (∀ x ∈ D2, ∀ y ∈ D2, P.gU x = P.gU y → x ≠ y →
      ∃ W : Set X, IsOpen W ∧ P.gU x ∈ W ∧ P.gU '' D2 ∩ W = f '' D2 ∩ W) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, P.gV x = P.gV y → x ≠ y →
      ∃ W : Set X, IsOpen W ∧ P.gV x ∈ W ∧ P.gV '' D2 ∩ W = f '' D2 ∩ W) := by
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  obtain ⟨abqo, fZU⟩ := P.abqn hci hcS hdisj hτ kL h0 h1 hfZ
  have hMS : D.M ⊆ D2 := fun _ hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hKM : Disjoint (D.A ∪ D.C) D.M :=
    disjoint_union_left.mpr ⟨D.e2w, D.e2v.symm⟩
  have ajU : Qf (τ '' iG) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn hτc
  have hM : Qf (f '' D.M) := D.eC0.isCompact.image_of_continuousOn (hf.mono hMS)
  have bpj : f '' ((c false '' source) ∪ (c true '' source)) ⊆ τ '' iG := by
    rintro _ ⟨z, hz, rfl⟩
    exact (kL.symm.subset hz).2
  have bjv : D2 ⊆ (D.A ∪ D.C) ∪ (D.M ∪ ((c false '' source) ∪ (c true '' source))) := by
    intro z hz
    rcases D.cover.symm.subset hz with ((ha | hm) | hc) | hs
    · exact Or.inl (Or.inl ha)
    · exact Or.inr (Or.inl hm)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (Or.inr hs)
  constructor
  · intro x hx y hy hxy hne
    have hxM : P.gU x ∉ f '' D.M := by
      rintro ⟨z, hz, aB0⟩
      exact disjoint_left.mp hKM
        (c5i.rct ae4 hunique hx hy hxy hne ⟨hMS hz, aB0⟩) hz
    refine ⟨(f '' D.M ∪ τ '' iG)ᶜ, (hM.union ajU).isClosed.isOpen_compl,
      fun h ↦ h.elim hxM (abqo x hx y hy hxy hne), ?_⟩
    apply c5i.rcw bjv P.kh2.1
    apply disjoint_left.mpr
    intro z hz hn
    apply hz
    rcases hn with ⟨a, ha | ha, rfl⟩ | ht
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (bpj ⟨a, ha, rfl⟩)
    · exact Or.inr ht
  · intro x hx y hy hxy hne
    refine ⟨(τ '' iG)ᶜ, ajU.isClosed.isOpen_compl, fZU x hx y hy hxy hne, ?_⟩
    apply cVW.rcw D.cover.symm.subset P.kh2.2
    apply disjoint_left.mpr
    intro z hz hn
    exact hz (hn.elim (fun h ↦ bpj h) id)
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem fwy.q9F {U : Set V2}
    (h : fwy U) : fF (id : V2 → V2) U := by
  rcases h with h | ⟨n, P, _, hP, hPU, _⟩
  · obtain ⟨_, C, _, _, _, e, ⟨f, ⟨K, hK, hKU, _⟩, _⟩, _⟩ := h
    exact ⟨K, hK, hKU, K.wY (ContinuousAffineMap.id ℝ V2)⟩
  · exact ⟨P.aSn hP, P.bew hP,
      (P.a69 hP).trans hPU,
      (P.aSn hP).wY (ContinuousAffineMap.id ℝ V2)⟩
namespace aef
theorem abpU
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (hPL : ∃ J : V2 → V2, fF J K ∧ ∀ x : K, J x = j x)
    (hL : fF (id : V2 → V2) (aac f K))
    (H : aac f K ≃ₜ aac g D2)
    (hH : ∀ x, (H x : V2) = j ⟨x, x.property.1⟩) : H.f8 := by
  obtain ⟨J, hJ, aPL⟩ := hPL
  obtain ⟨L, hLf, hLs, _⟩ := hL
  refine ⟨J, ?_, fun x ↦ (hH x).trans (aPL _).symm⟩
  rw [← hLs]
  exact hJ.restrict L hLf (fun _ hx ↦ (hLs ▸ hx).1)
theorem abpV
    {X : Type*} {f : V2 → X} {K : Set V2} (hKS : K ⊆ D2)
    (p : aac f D2 ≃ₜ aac f D2) (hp : p.f8)
    (hL : fF (id : V2 → V2) (aac f K))
    (q : aac f K ≃ₜ aac f K)
    (hq : ∀ x : aac f K,
      ∃ hx : (x : V2) ∈ aac f D2, (q x : V2) = p ⟨x, hx⟩) :
    q.f8 := by
  obtain ⟨P, hP, dkb⟩ := hp
  obtain ⟨L, hLf, hLs, _⟩ := hL
  have hsub : L.space ⊆ aac f D2 := by
    intro x hx
    obtain ⟨hxK, y, hyK, hxy, hne⟩ := hLs ▸ hx
    exact ⟨hKS hxK, y, hKS hyK, hxy, hne⟩
  refine ⟨P, hLs ▸ hP.restrict L hLf hsub, ?_⟩
  intro x
  obtain ⟨hx, hval⟩ := hq x
  exact hval.trans (dkb _)
theorem abpW
    {X I : Type*} [Finite I] {f : V2 → X} {K : Set V2} (hKS : K ⊆ D2)
    (U : I → Set V2) (mate : I → I)
    (p : aac f D2 → aac f D2)
    (hcover : ⋃ i, U i = aac f D2)
    (oq : ∀ i, fwy (U i))
    (bYS : ∀ x : aac f D2, f x = f (p x))
    (hne : ∀ x : aac f D2, (x : V2) ≠ p x)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2))
    (avi : ∀ (i : I) (x : aac f D2),
      (x : V2) ∈ U i → (p x : V2) ∈ U (mate i))
    (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    fF (id : V2 → V2) (aac f K) := by
  have heq := abpX U mate p rfl
    hcover bYS hne hunique avi hKS oL
  have himage : (Subtype.val : K → V2) ''
      {x : K | ∃ y : K, f x = f y ∧ (x : V2) ≠ y} = aac f K := by
    ext x
    constructor
    · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
      exact ⟨x.property, y, y.property, heq, hne⟩
    · rintro ⟨hx, y, hy, heq, hne⟩
      exact ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, heq, hne⟩, rfl⟩
  rw [himage] at heq
  rw [heq]
  exact fF.iUnion
    (fun i : {i // U i ⊆ K ∧ U (mate i) ⊆ K} ↦ (oq i.val).q9F)
theorem bnA.abpY
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j) (hK : Qf K)
    (hPL : ∃ J : V2 → V2, fF J K ∧ ∀ x : K, J x = j x)
    (hL : fF (id : V2 → V2) (aac f K))
    (p : aac f D2 ≃ₜ aac f D2)
    (bG1 : p.f8) (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x)
    (hfree : ∀ x, (p x : V2) ≠ x)
    (lW : ∀ x, (p x : V2) ∈ sphere (0 : V2) 1 ↔ (x : V2) ∈ sphere (0 : V2) 1)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2)) :
    ∃ q : aac g D2 ≃ₜ aac g D2,
      q.f8 ∧ q.symm.f8 ∧ Function.Involutive q ∧
      (∀ x, g (q x) = g x) ∧ (∀ x, (q x : V2) ≠ x) ∧
      (∀ x, (q x : V2) ∈ sphere (0 : V2) 1 ↔ (x : V2) ∈ sphere (0 : V2) 1) ∧
      (∀ (x : aac g D2) (y : V2), y ∈ D2 →
        g x = g y → (x : V2) ≠ y → y = (q x : V2)) := by
  obtain ⟨q, hq2, bIj, gV4, cMh, eQB⟩ :=
    facts.abpZ hK p hp hvalue hfree lW hunique
  obtain ⟨H, hH⟩ := facts.rcx hK
  have apQ := abpU hPL hL H hH
  obtain ⟨r, _, aDn⟩ := rcy facts.bur p hp hvalue hfree hunique
  have aYp := abpV facts.bur p bG1 hL r aDn
  have heq : q = H.symm.trans (r.trans H) := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    obtain ⟨a, rfl⟩ := H.surjective x
    have aas (z : aac f K) : g (H z) = f z := by
      rw [hH]
      exact facts.keep _
    have eXF : g (H a) = g (H (r a)) := by
      rw [aas, aas]
      obtain ⟨ha, hval⟩ := aDn a
      rw [hval]
      exact (hvalue ⟨a, ha⟩).symm
    have hne' : (H a : V2) ≠ H (r a) := by
      intro h
      have bgS : a = r a := H.injective (Subtype.ext h)
      obtain ⟨ha, hval⟩ := aDn a
      exact hfree ⟨a, ha⟩ (hval.symm.trans (congrArg Subtype.val bgS).symm)
    have avi := eQB (H a) (H (r a)) (H (r a)).property.1 eXF hne'
    simpa using avi.symm
  have akv : q.f8 := heq ▸ apQ.symm.trans (aYp.trans apQ)
  exact ⟨q, akv, akv.symm, hq2, bIj, gV4, cMh, eQB⟩
end aef
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anM.mZF
    {X ι : Type*} [Qb X] {e : ι → Qa X V3}
    {f : V2 → X} {R : Set X} (old : anM e f R)
    (x : aac f D2) :
    ∃ U : Set D2, IsOpen U ∧ (⟨x, x.property.1⟩ : D2) ∈ U ∧
      InjOn (fun y : D2 ↦ f y) U := by
  obtain ⟨C⟩ := old.crossings x x.property.1 (old.ae4 x) (old.ae4 x).property.1
    (Ne.symm (old.dg7 x)) (old.cMq x).symm
  have ajQ (B : Set V2) (hBo : IsOpen ((Subtype.val : D2 → V2) ⁻¹' B))
      (hBi : IsEmbedding (fun y : B ↦ f y)) (hx : (x : V2) ∈ B) :
      ∃ U : Set D2, IsOpen U ∧ (⟨x, x.property.1⟩ : D2) ∈ U ∧
        InjOn (fun y : D2 ↦ f y) U := by
    refine ⟨Subtype.val ⁻¹' B, hBo, hx, ?_⟩
    intro a ha b hb hab
    exact Subtype.ext (congrArg (Subtype.val : B → V2) (hBi.injective
      (show (fun y : B ↦ f y) ⟨a, ha⟩ = (fun y : B ↦ f y) ⟨b, hb⟩ from hab)))
  rcases C.labels with h | h
  · exact ajQ C.left C.bEg C.brY h.1
  · exact ajQ C.right C.bEh C.brZ h.1
theorem anM.iVK
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {A W : Set V2}
    {region : Set X} (old : anM e f region)
    (hf : e5 e f D2) (hA : Qf A)
    (hAG : A ⊆ aac f D2) (hinj : InjOn f A)
    (hW : IsOpen ((Subtype.val : D2 → V2) ⁻¹' W)) (hAW : A ⊆ W) :
    ∃ (P : SimplicialComplex ℝ V2) (U : Set D2),
      P.faces.Finite ∧ P.space ⊆ D2 ∩ W ∧
      IsOpen U ∧ (Subtype.val : D2 → V2) ⁻¹' A ⊆ U ∧
      Subtype.val '' U ⊆ P.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ e5 e f P.space := by
  have hAD : A ⊆ D2 := fun _ hx ↦ (hAG hx).1
  have dtE : (Subtype.val : D2 → V2) '' ((Subtype.val : D2 → V2) ⁻¹' A) = A :=
    image_preimage_eq_iff.mpr (fun x hx ↦ ⟨⟨x, hAD hx⟩, rfl⟩)
  have hAc : Qf ((Subtype.val : D2 → V2) ⁻¹' A) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (dtE.symm ▸ hA)
  have hfc : Qh (fun x : D2 ↦ f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
  have hinj' : InjOn (fun x : D2 ↦ f x) ((Subtype.val : D2 → V2) ⁻¹' A) :=
    fun _ hx _ hy hxy ↦ Subtype.ext (hinj hx hy hxy)
  obtain ⟨V, hVo, hAV, hVi⟩ := hinj'.exists_isOpen_superset hAc
    (fun x _ ↦ hfc.continuousAt) (by
      intro x hx
      obtain ⟨U, hUo, hxU, hUi⟩ := old.mZF ⟨x, hAG hx⟩
      exact ⟨U, hUo.mem_nhds hxU, hUi⟩)
  obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp (hVo.inter hW)
  have hAO : A ⊆ O := by
    intro x hx
    exact hOV.symm.subset ⟨hAV (show (⟨x, hAD hx⟩ : D2) ∈ Subtype.val ⁻¹' A from hx), hAW hx⟩
  obtain ⟨N, hN, hAN, hNO⟩ := SimplicialComplex.a3s hA hOo hAO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Q, hQ, hQs, _⟩, _⟩, _⟩ :=
    (arl : c8 V2 D2 (sphere (0 : V2) 1))
  obtain ⟨P, hP, hPs⟩ := N.a2f Q hN hQ
  have hPD : P.space ⊆ D2 := fun _ hx ↦ hQs ▸ (hPs.subset hx).2
  have hPV (x : P.space) : (⟨x, hPD x.property⟩ : D2) ∈ V ∩ Subtype.val ⁻¹' W :=
    hOV.subset (hNO (hPs.subset x.property).1)
  let U : Set D2 := Subtype.val ⁻¹' interior N.space
  have hUi : Subtype.val '' U ⊆ P.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPs.symm.subset ⟨interior_subset hx, hQs.symm ▸ x.property⟩
  have hPL := hf.restrict_finite P hP hPD
  let : CompactSpace P.space := isCompact_iff_compactSpace.mp (P.adC hP)
  refine ⟨P, U, hP, fun x hx ↦ ⟨hPD hx, (hPV ⟨x, hx⟩).2⟩,
    isOpen_interior.preimage continuous_subtype_val, fun x hx ↦ hAN hx, hUi, ?_, hPL⟩
  have amM : Function.Injective (fun x : P.space ↦ f x) := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : D2 → V2) (hVi (hPV x).1 (hPV y).1 hxy))
  exact ((hPL.continuousOn.comp_continuous continuous_subtype_val
    (fun x ↦ x.property)).isClosedEmbedding amM).isEmbedding
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
theorem anM.aDw
    (M : anM e f R) (i : M.Index) :
    M.pieces i ⊆ aac f D2 := by
  rw [← M.cover]
  exact subset_iUnion _ i
theorem anM.iR4
    (M : anM e f R) (i : M.Index) (x : aac f D2) :
    (x : V2) ∈ M.pieces i ↔ (M.ae4 x : V2) ∈ M.pieces (M.mate i) := by
  constructor
  · exact M.bU3 i x
  · intro hx
    have h := M.bU3 (M.mate i) (M.ae4 x) hx
    simpa only [M.gVD x, M.eDs i] using h
theorem anM.kkH
    [T2Space X] (M : anM e f R)
    (hf : e5 e f D2) (lU : MapsTo f D2 R)
    (afW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hball : c8 ℝ (M.pieces i) (M.pieces i ∩ Q2)) :
    M.mate i ≠ i ∧
      ∃ (alpha : I01 ≃ₜ M.pieces i) (beta : I01 ≃ₜ M.pieces (M.mate i)) (arc : ℝ → X),
        alpha.f8 ∧ beta.f8 ∧
        (∀ u : I01, ∃ hx : (alpha u : V2) ∈ aac f D2,
          (beta u : V2) = (M.ae4 ⟨alpha u, hx⟩ : V2)) ∧
        M.pieces i ∩ Q2 = {(alpha 0 : V2), (alpha 1 : V2)} ∧
        M.pieces (M.mate i) ∩ Q2 = {(beta 0 : V2), (beta 1 : V2)} ∧
        IsEmbedding (fun u : I01 ↦ arc u) ∧ e5 e arc (Icc (0 : ℝ) 1) ∧
        (∀ u : I01, arc u = f (alpha u) ∧ arc u = f (beta u)) ∧
        (∀ x ∈ D2, f x ∈ range (fun u : I01 ↦ arc u) ↔
          x ∈ M.pieces i ∪ M.pieces (M.mate i)) ∧
        (∀ u : I01, arc u ∈ frontier R ↔ u = 0 ∨ u = 1) ∧
        ∀ u : I01, u ≠ 0 → u ≠ 1 → arc u ∈ interior R := by
  have hsub := M.aDw
  have hmem := M.iR4
  have htri : ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧ K.space = M.pieces i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
    exact ⟨K, hK, hKs⟩
  obtain ⟨a, b, hab, aHQ⟩ := hball.brT
  have bkM : c8 ℝ (M.pieces i) {a, b} := by
    simpa only [aHQ] using hball
  obtain ⟨alpha, aal, erx, f0d⟩ := bkM.aDH hab
  let d := M.ae4.aqz (hsub i) (hsub (M.mate i)) (hmem i)
  obtain ⟨K, hK, hKs⟩ := htri
  have hd : d.f8 := M.dI9.aqz
    (hsub i) (hsub (M.mate i)) (hmem i) K hK hKs
  have hne : M.mate i ≠ i := by
    intro heq
    have hm : ∀ x : aac f D2,
        (x : V2) ∈ M.pieces i ↔ (M.ae4 x : V2) ∈ M.pieces i := by
      intro x
      simpa only [heq] using hmem i x
    let d0 := M.ae4.aqz (hsub i) (hsub i) hm
    have hd0 : d0.f8 := M.dI9.aqz (hsub i) (hsub i) hm K hK hKs
    let e0 := alpha.trans (d0.trans alpha.symm)
    obtain ⟨F, hF, aos⟩ := aal.trans (hd0.trans aal.symm)
    have hFI : MapsTo F (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro x hx
      rw [← aos ⟨x, hx⟩]
      exact (e0 ⟨x, hx⟩).property
    obtain ⟨x, hx, hFx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      hF.continuousOn zero_le_one hFI
    have he0 : e0 ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((aos ⟨x, hx⟩).trans hFx)
    have iVt : d0 (alpha ⟨x, hx⟩) = alpha ⟨x, hx⟩ := by
      have h := congrArg alpha he0
      change alpha (alpha.symm (d0 (alpha ⟨x, hx⟩))) = alpha ⟨x, hx⟩ at h
      simpa only [alpha.apply_symm_apply] using h
    exact M.dg7 ⟨alpha ⟨x, hx⟩, hsub i (alpha ⟨x, hx⟩).property⟩
      (congrArg (fun y : M.pieces i ↦ (y : V2)) iVt)
  let beta := alpha.trans d
  have aam : beta.f8 := aal.trans hd
  have ehZ (u : I01) : (beta u : V2) =
      (M.ae4 ⟨alpha u, hsub i (alpha u).property⟩ : V2) := rfl
  have cdg : M.pieces i ∩ Q2 = {(alpha 0 : V2), (alpha 1 : V2)} := by
    have h0 : (alpha (0 : I01) : V2) = a := erx
    have h1 : (alpha (1 : I01) : V2) = b := f0d
    rw [h0, h1]
    exact aHQ
  have iVu : M.pieces (M.mate i) ∩ Q2 = {(beta 0 : V2), (beta 1 : V2)} := by
    ext x
    constructor
    · intro hx
      let y : M.pieces i := d.symm ⟨x, hx.1⟩
      have hdx : (d y : V2) = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hx.1⟩)
      have hyr : (y : V2) ∈ Q2 :=
        (M.gaW ⟨y, hsub i y.property⟩).mp (hdx.symm ▸ hx.2)
      rcases cdg.subset ⟨y.property, hyr⟩ with h0 | h1
      · exact Or.inl (hdx.symm.trans (congrArg (fun z : M.pieces i ↦ (d z : V2))
          (Subtype.ext h0)))
      · exact Or.inr (hdx.symm.trans (congrArg (fun z : M.pieces i ↦ (d z : V2))
          (Subtype.ext h1)))
    · rintro (rfl | rfl)
      · exact ⟨(beta 0).property, (M.gaW ⟨alpha 0, hsub i (alpha 0).property⟩).mpr
          (cdg.symm.subset (Or.inl rfl)).2⟩
      · exact ⟨(beta 1).property, (M.gaW ⟨alpha 1, hsub i (alpha 1).property⟩).mpr
          (cdg.symm.subset (Or.inr rfl)).2⟩
  obtain ⟨l, hl, bfw⟩ := aal
  have hlD : MapsTo l (Icc (0 : ℝ) 1) D2 := by
    intro u hu
    rw [← bfw ⟨u, hu⟩]
    exact (hsub i (alpha ⟨u, hu⟩).property).1
  let arc := f ∘ l
  have afn (u : I01) : arc u = f (alpha u) := congrArg f (bfw u).symm
  have caH (u : I01) : arc u = f (beta u) :=
    (afn u).trans (M.cMq ⟨alpha u, hsub i (alpha u).property⟩).symm
  have fwv : e5 e arc (Icc (0 : ℝ) 1) := by
    obtain ⟨J, hJ, hJs, iVv⟩ := hl
    have h := hf.afH J hJ
      (show fF l J.space from ⟨J, hJ, rfl, iVv⟩)
      (by simpa only [hJs] using hlD)
    simpa only [hJs] using h
  have fLE : Function.Injective (fun u : I01 ↦ arc u) := by
    intro u v huv
    have huG := hsub i (alpha u).property
    have hvG := hsub i (alpha v).property
    by_cases heq : (alpha u : V2) = (alpha v : V2)
    · exact alpha.injective (Subtype.ext heq)
    · have hval : f (alpha u) = f (alpha v) := (afn u).symm.trans (huv.trans (afn v))
      have h := M.dub ⟨alpha u, huG⟩ (alpha v) hvG.1 hval heq
      exact (disjoint_left.mp (M.disjoint hne)
        ((hmem i ⟨alpha u, huG⟩).mp (alpha u).property)
        (h ▸ (alpha v).property)).elim
  have iVw : IsEmbedding (fun u : I01 ↦ arc u) :=
    (fwv.continuousOn.domRestrict.isClosedEmbedding fLE).isEmbedding
  have aHl (x : V2) (hx : x ∈ D2) : f x ∈ range (fun u : I01 ↦ arc u) ↔
      x ∈ M.pieces i ∪ M.pieces (M.mate i) := by
    constructor
    · rintro ⟨u, hu⟩
      by_cases hxu : (alpha u : V2) = x
      · exact Or.inl (hxu ▸ (alpha u).property)
      · have hval : f (alpha u) = f x := (afn u).symm.trans hu
        have h := M.dub ⟨alpha u, hsub i (alpha u).property⟩ x hx hval hxu
        exact Or.inr (h.symm ▸ (hmem i ⟨alpha u, hsub i (alpha u).property⟩).mp
          (alpha u).property)
    · rintro (hxA | hxB)
      · refine ⟨alpha.symm ⟨x, hxA⟩, ?_⟩
        change arc (alpha.symm ⟨x, hxA⟩) = f x
        rw [afn, alpha.apply_symm_apply]
      · refine ⟨beta.symm ⟨x, hxB⟩, ?_⟩
        change arc (beta.symm ⟨x, hxB⟩) = f x
        rw [caH, beta.apply_symm_apply]
  have kZ (u : I01) : arc u ∈ frontier R ↔ u = 0 ∨ u = 1 := by
    rw [afn, afW _ (hsub i (alpha u).property).1]
    constructor
    · intro hu
      rcases cdg.subset ⟨(alpha u).property, hu⟩ with h0 | h1
      · exact Or.inl (alpha.injective (Subtype.ext h0))
      · exact Or.inr (alpha.injective (Subtype.ext h1))
    · rintro (rfl | rfl)
      · exact (cdg.symm.subset (Or.inl rfl)).2
      · exact (cdg.symm.subset (Or.inr rfl)).2
  refine ⟨hne, alpha, beta, arc, ⟨l, hl, bfw⟩, aam,
    fun u ↦ ⟨hsub i (alpha u).property, ehZ u⟩, cdg, iVu,
    iVw, fwv, fun u ↦ ⟨afn u, caH u⟩, aHl, kZ, ?_⟩
  intro u hu0 hu1
  have hin : arc u ∈ R := by
    rw [afn]
    exact lU (hsub i (alpha u).property).1
  have hn : arc u ∉ frontier R := by
    rw [kZ]
    exact not_or.mpr ⟨hu0, hu1⟩
  exact (closure_sdiff_frontier R).subset ⟨subset_closure hin, hn⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anM.isLocallyInjective
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) :
    IsLocallyInjective (fun x : D2 => f x) := by
  classical
  let : Finite old.Index := old.finiteIndex
  have hG : IsClosed (aac f D2) := by
    rw [← old.cover]
    exact (isCompact_iUnion old.compact).isClosed
  intro x
  by_cases hx : (x : V2) ∈ aac f D2
  · obtain ⟨y, hy, hxy, hne⟩ := hx.2
    obtain ⟨C⟩ := old.crossings x x.property y hy hne hxy
    have ajQ (A : Set V2) (hAo : IsOpen ((Subtype.val : D2 → V2) ⁻¹' A))
        (hxA : (x : V2) ∈ A) (he : IsEmbedding (fun z : A => f z)) :
        ∃ U : Set D2, IsOpen U ∧ x ∈ U ∧ InjOn (fun z : D2 => f z) U := by
      refine ⟨Subtype.val ⁻¹' A, hAo, hxA, ?_⟩
      intro z hz w hw hzw
      exact Subtype.ext (congrArg (fun t : A => (t : V2)) (he.injective
        (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw))
    rcases C.labels with h | h
    · exact ajQ C.left C.bEg h.1 C.brY
    · exact ajQ C.right C.bEh h.1 C.brZ
  · refine ⟨Subtype.val ⁻¹' (aac f D2)ᶜ,
      hG.isOpen_compl.preimage continuous_subtype_val, hx, ?_⟩
    intro z hz w hw hzw
    apply Subtype.ext
    by_contra hne
    exact hz ⟨z.property, w, w.property, hzw, hne⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem Step.aa1w
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {J : Subgroup (FundamentalGroup wS base)}
    (new : aSq t R wS base J)
    (hD2 : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : a3z (step.projection ∘ step.inclusion))
        (T : Qa s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    Nonempty (anM s.charts
      (step.projection ∘ step.inclusion ∘ new.map) (s.projection ⁻¹' R)) := by
  classical
  obtain ⟨G, p, hG, hGs, hp, _, hp2, c5r, bGc, bFW, hprim,
    _, _, _, pieces, mate, abpe, _, hcover, hdisj, htop, ayf, avi, hmem, _, _, _⟩ :=
    step.abnS new hD2
  let lower := step.projection ∘ step.inclusion ∘ new.map
  have hGs' : G.space = aac lower D2 := by
    rw [hGs]
    ext x
    simp only [aac, mem_ofPred_eq, lower, Function.comp_apply]
    exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm
  let E := Homeomorph.setCongr hGs'
  have hE : E.f8 := Homeomorph.cD4 hGs' G hG rfl
  let q := E.symm.trans (p.trans E)
  have hq2 : Function.Involutive q := by
    intro x
    change E (p (E.symm (E (p (E.symm x))))) = x
    rw [E.symm_apply_apply, hp2, E.apply_symm_apply]
  refine ⟨{
    Index := G.lJ.pZ.ConnectedComponent
    finiteIndex := abpe
    pieces := pieces
    mate := mate
    eDs := avi
    cover := hcover.symm.trans hGs'
    compact := fun i ↦ (htop i).1
    connected := fun i ↦ (htop i).2.1
    disjoint := hdisj
    models := ayf
    ae4 := q
    dI9 := hE.symm.trans (hp.trans hE)
    gVD := hq2
    cMq := ?_
    dg7 := ?_
    gaW := ?_
    dub := ?_
    bU3 := ?_
    crossings := step.abpf new hD2 }⟩
  · intro x
    exact (bGc (E.symm x)).symm
  · intro x h
    exact c5r (E.symm x) (Subtype.ext h)
  · intro x
    exact hprim (E.symm x)
  · intro x y hy hxy hne
    exact bFW (E.symm x) y hy hne hxy
  · intro i x hx
    exact (hmem i (E.symm x)).mp hx
end Geometry.aaU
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
structure gTE {X : Type*} [Qb X]
    (g : V2 → X) (T : Qa X V3) (c : V3 ≃L[ℝ] C3)
    (J C₀ B : SimplicialComplex ℝ V3) (q : V3 → V2) (ε : ℝ)
    (H : aCl J.space C₀.space ε) where
  ambient : SimplicialComplex ℝ V3
  sheet : SimplicialComplex ℝ V3
  parameter : V3 → V2
  radius : ℝ
  radius_pos : 0 < radius
  mPh : closedBall (0 : V3) radius ⊆ interior J.space
  ci5 : C₀.space = sheet.space \ ball (0 : V3) radius
  ci7 : ambient.faces.Finite
  q0I : ambient.aqi J
  eCK : sheet ≤ ambient
  fuM : sheet.space = T '' (g '' D ∩ T.source) ∩ J.space
  bYV : sheet.n9 parameter
  c49 : InjOn parameter sheet.space
  f8i : MapsTo parameter sheet.space D
  fuN : ∀ z ∈ sheet.space,
    g (parameter z) ∈ T.source ∧ T (g (parameter z)) = z
  f8j : ∀ x ∈ D, g x ∈ T.source → T (g x) ∈ J.space →
    parameter (T (g x)) = x
  fuO : ∀ z ∈ sheet.space, (c z).1.1 = 0 ↔ parameter z ∈ Rim
  fuP : ambient.n9 (H.map 1)
  khk : ∀ u z, (c (H.map u z)).1.1 = (c z).1.1
  mPi : ∀ v ∈ ambient.vertices, (c v).2 ≠ 0 → ∀ u,
    (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
    ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)
  ehi : ∀ face ∈ sheet.faces,
    (∀ v ∈ face, (c (H.map 1 v)).2 = 0) → ∀ v ∈ face, (c v).2 = 0
  f8k : B.faces = (fun face => face.image (H.map 1)) '' sheet.faces
  mPj : q = parameter ∘ (H.map 1).symm
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem q1f
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → P2} (hq : K.n9 q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {face : Finset V3} (hf : face ∈ K.faces)
    (hzero : ∀ v ∈ face, ell v = 0) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (face : Set V3)))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < ell x})) : face.card ≤ 2 := by
  have hbound (s : Finset V3) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    simpa [Module.finrank_prod] using hq.cwR hi hs
  by_contra hnot
  have hcard : face.card = 3 := by have := hbound face hf; omega
  have hmax : ∀ s ∈ K.faces, face ⊆ s → s = face := by
    intro s hs hfs
    exact (Finset.eq_of_subset_of_card_le hfs (by simpa [hcard] using hbound s hs)).symm
  obtain ⟨U, hU, hpU, hKU⟩ := K.eZ0 hK hf hmax hp
  obtain ⟨x, hxU, hxK, hxpos⟩ := mem_closure_iff.mp hpos U hU hpU
  have hspan : affineSpan ℝ (face : Set V3) ≤ ell.ker.toAffineSubspace :=
    affineSpan_le.mpr hzero
  have amE : ell x = 0 := hspan ((hKU x hxU).mp hxK)
  exact hxpos.ne' amE
theorem mOL
    (J K K₀ : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {P₀ : Set V3} {ε : ℝ} (auI : K₀.space = P₀)
    (q : V3 → P2) (hq : K.n9 q) (hi : InjOn q K.space)
    (hint : ∀ x ∈ K.space, x ∈ interior J.space → q x ∈ interior (q '' K.space))
    (ell : V3 →L[ℝ] ℝ) (H : aCl J.space P₀ ε)
    (hH : K.n9 (H.map 1))
    (hzero : ∀ face ∈ K.faces, (∀ v ∈ face, ell (H.map 1 v) = 0) →
      face ∈ K₀.faces ∧ ∀ v ∈ face, ell v = 0)
    (bt7 : ∀ p ∈ P₀, p ∈ interior J.space → ell p = 0 →
      p ∈ closure (K.space ∩ {x | 0 < ell x})) :
    ∃ A : SimplicialComplex ℝ V3,
      A.faces.Finite ∧ A.space = H.map 1 '' K.space ∧
      ∀ p ∈ A.space, p ∈ interior J.space → ell p = 0 →
        (p ∈ K₀.vertices) ∨
        (∃ edge ∈ K₀.faces, edge.card = 2 ∧ (∀ v ∈ edge, ell v = 0) ∧
          p ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3))) ∨
        ∀ O : Set V3, IsOpen O → p ∈ O →
          ∃ T : Qa V3 C3,
            p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
            k7 T T.source ∧
            k7 T.symm T.target ∧
            (∀ x ∈ T.source, x ∈ A.space ↔ (T x).1.1 = 0) ∧
            ∀ x ∈ T.source, ell x = (T x).2 := by
  classical
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hH.afc hHi
  have hA : A.faces.Finite := hH.apx hHi hK
  have hAs : A.space = H.map 1 '' K.space := hH.akX hHi
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ ↦ (H.map 1).symm_apply_apply x
  have u7 := hH.fuV hq hHi hleft
  have dYK := hH.gTO hHi hi hleft
  have mP8 : (q ∘ (H.map 1).symm) '' A.space = q '' K.space := by
    rw [hAs, image_image]
    congr 1
    funext x
    exact congrArg q ((H.map 1).symm_apply_apply x)
  refine ⟨A, hA, hAs, ?_⟩
  intro p hp hpJ hpzero
  let x := (H.map 1).symm p
  have hxK : x ∈ K.space := by
    obtain ⟨y, hy, rfl⟩ := hAs.subset hp
    simpa only [x, (H.map 1).symm_apply_apply] using hy
  have hxp : H.map 1 x = p := (H.map 1).apply_symm_apply p
  have hxJ : x ∈ interior J.space := by
    have hinterior : H.map 1 '' interior J.space = interior J.space :=
      ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨y, hy, hyp⟩ := hinterior.symm.subset hpJ
    have hxy : x = y := (H.map 1).injective (hxp.trans hyp.symm)
    exact hxy.symm ▸ hy
  obtain ⟨face, hf, hxf⟩ := K.aYl hK hxK
  by_cases hz : ∀ v ∈ face, ell (H.map 1 v) = 0
  · obtain ⟨hf₀, hfzero⟩ := hzero face hf hz
    have gRG : x ∈ P₀ := auI.subset
      (K₀.convexHull_subset_space hf₀ (intrinsicInterior_subset hxf))
    have hfix : x = p := (H.a4Q 1 x gRG).symm.trans hxp
    have hcard := q1f K hK hq hi ell hf hfzero hxf
      (bt7 x gRG hxJ (hfix ▸ hpzero))
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hf)
    by_cases hone : face.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
          intrinsicInterior_subset hxf
      exact Or.inl (hfix ▸ hxv.symm ▸ K₀.ala hf₀ (Finset.mem_singleton_self v))
    · exact Or.inr (Or.inl ⟨face, hf₀, by omega, hfzero, hfix ▸ hxf⟩)
  · right; right
    intro O hO hpO
    have hfree (s : Finset V3) (hs : s ∈ A.faces)
        (hps : p ∈ convexHull ℝ (s : Set V3)) : ∃ v ∈ s, ell v ≠ 0 := by
      change s ∈ (hH.afc hHi).faces at hs
      rw [hH.aq0 hHi] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      rw [Finset.coe_image, ← hH.image_convexHull ht] at hps
      obtain ⟨y, hyt, hyp⟩ := hps
      have hxy : x = y := (H.map 1).injective (hxp.trans hyp.symm)
      have hft := K.aIr hf ht hxf (hxy.symm ▸ hyt)
      push Not at hz
      obtain ⟨v, hv, aom⟩ := hz
      exact ⟨H.map 1 v, Finset.mem_image.mpr ⟨v, hft hv, rfl⟩, aom⟩
    have mP9 : (q ∘ (H.map 1).symm) p ∈
        interior ((q ∘ (H.map 1).symm) '' A.space) := by
      rw [mP8]
      exact hint x hxK hxJ
    exact q1g A hA u7 dYK ell hp hpzero
      mP9 hfree hO hpO
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
set_option maxHeartbeats 1600000 in
theorem aa2W
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (edge : Finset V3) (heK : edge ∈ K.faces) (he2 : edge.card = 2)
    (ell : V3 →L[ℝ] ℝ) (as4 : ∀ x ∈ edge, ell x = 0)
    (a₁ b₁ : Finset V3) (u v : V3) (ha₁ : a₁ ∈ K.faces) (hb₁ : b₁ ∈ K.faces)
    (hau : insert u edge = a₁) (hbv : insert v edge = b₁)
    (hu : ell u < 0) (hv : 0 < ell v)
    (aJ2 : ∀ face ∈ K.faces, edge ⊆ face → face ⊆ a₁ ∨ face ⊆ b₁)
    (z : V3) (brH : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (O : Set V3) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ T : Qa V3 C3,
      z ∈ T.source ∧ T.source ⊆ O ∧ T z = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, x ∈ K.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = ell x := by
  classical
  obtain ⟨V, hV, hzV, acP⟩ :=
    K.dXP hK heK ha₁ hb₁ aJ2 brH
  have hz0 : ell z = 0 := by
    apply convexHull_min as4
      ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
      (intrinsicInterior_subset brH)
  have mQe : u ∉ edge := fun h ↦ hu.ne (as4 u h)
  have ha3 : a₁.card = 3 := by
    rw [← hau, Finset.card_insert_of_notMem mQe, he2]
  have fuW : z ∈ convexHull ℝ (a₁ : Set V3) :=
    convexHull_mono (by rw [← hau]; exact Finset.subset_insert _ _)
      (intrinsicInterior_subset brH)
  let plane := affineSpan ℝ (a₁ : Set V3)
  have eho : z ∈ plane := convexHull_subset_affineSpan (s :=
    (a₁ : Set V3)) fuW
  have ehp : u ∈ plane := subset_affineSpan ℝ _
    (hau ▸ Finset.mem_insert_self _ _)
  have hA : ∃ x ∈ plane, ∃ y ∈ plane, ell x ≠ ell y := by
    refine ⟨u, ehp, z, eho, ?_⟩
    intro heq
    apply (ne_of_lt hu)
    exact heq.trans hz0
  obtain ⟨F, avB, f8s, cVo⟩ := plane.eBV
    (by simp) (K.bzb ha₁ ha3) ell.toLinearMap.toAffineMap
    hA eho
  have csZ (x : C3) : ell (F x) = x.1.1 := by
    have h := f8s x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hz0, zero_add] using h
  let swap : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x ↦ ((x.1.1, x.2), x.1.2)
      invFun := fun x ↦ ((x.1.1, x.2), x.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A := F.symm.trans swap.toAffineEquiv.toContinuousAffineEquiv
  have a5e : A z = 0 := by
    change swap (F.symm z) = 0
    rw [← avB, F.symm_apply_apply, map_zero]
  have hAz : (A z).2 = 0 := congrArg Prod.snd a5e
  have cEz (x : V3) : (A x).1.1 = ell x := by
    change (F.symm x).1.1 = ell x
    simpa only [F.apply_symm_apply] using (csZ (F.symm x)).symm
  have daE (x : V3) (hx : x ∈ edge) : (A x).1 = 0 := by
    apply Prod.ext
    · exact (cEz x).trans (as4 x hx)
    · change (F.symm x).2 = 0
      apply (cVo _).mp
      rw [F.apply_symm_apply]
      apply subset_affineSpan ℝ _
      rw [← hau]
      exact Finset.mem_insert_of_mem hx
  obtain ⟨r₀, s₀, hrs, ckZ⟩ := Finset.card_eq_two.mp he2
  have hr₀ : r₀ ∈ edge := ckZ.symm ▸ Finset.mem_insert_self _ _
  have hs₀ : s₀ ∈ edge := ckZ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hAr : A r₀ = (0, (A r₀).2) := Prod.ext (daE r₀ hr₀) rfl
  have hAs : A s₀ = (0, (A s₀).2) := Prod.ext (daE s₀ hs₀) rfl
  obtain ⟨wt, hwt, hsum, hval⟩ := (K.indep heK).e0Y
    brH
  have hmap := Finset.map_affineCombination (s := edge) id wt hsum A.toAffineEquiv.toAffineMap
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply] at hmap
  rw [hval] at hmap
  change A z = ∑ x ∈ edge, wt x • A x at hmap
  have bqz : wt r₀ * (A r₀).2 + wt s₀ * (A s₀).2 = 0 := by
    have h := congrArg Prod.snd hmap.symm
    rw [ckZ, Finset.sum_pair hrs] at h
    change wt r₀ * (A r₀).2 + wt s₀ * (A s₀).2 = (A z).2 at h
    exact h.trans hAz
  have hwr := hwt r₀ hr₀
  have hws := hwt s₀ hs₀
  have biy : (A r₀).2 ≠ (A s₀).2 := fun h ↦
    hrs (A.injective (hAr.trans ((congrArg (fun d : ℝ ↦ ((0 : ℝ × ℝ), d)) h).trans hAs.symm)))
  have mQf : (A r₀).2 ≠ 0 := by
    intro hr0
    have hs0 : (A s₀).2 = 0 := by
      have hprod : wt s₀ * (A s₀).2 = 0 := by simpa only [hr0, mul_zero, zero_add] using bqz
      exact (mul_eq_zero.mp hprod).resolve_left hws.ne'
    exact biy (hr0.trans hs0.symm)
  obtain ⟨r₁, s₁, hr₁, hs₁, mQg, mQh, mQi⟩ :
      ∃ r₁ s₁ : V3, (A r₁).2 < 0 ∧ 0 < (A s₁).2 ∧
        A r₁ = (0, (A r₁).2) ∧ A s₁ = (0, (A s₁).2) ∧ edge = {r₁, s₁} := by
    rcases lt_or_gt_of_ne mQf with hr | hr
    · have hs : 0 < (A s₀).2 := by
        by_contra hn
        have h₁ := mul_neg_of_pos_of_neg hwr hr
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hws.le (not_lt.mp hn)
        linarith
      exact ⟨r₀, s₀, hr, hs, hAr, hAs, ckZ⟩
    · have hs : (A s₀).2 < 0 := by
        by_contra hn
        have h₁ := mul_pos hwr hr
        have h₂ := mul_nonneg hws.le (not_lt.mp hn)
        linarith
      exact ⟨s₀, r₀, hs, hr, hAs, hAr, ckZ.trans (Finset.pair_comm _ _)⟩
  let u' := (A (u)).1
  let v' := (A (v)).1
  let hgt := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hu' : hgt u' < 0 := by change (A (u)).1.1 < 0; rw [cEz]; exact hu
  have hv' : 0 < hgt v' := by change 0 < (A (v)).1.1; rw [cEz]; exact hv
  have mQj : u' ≠ 0 := fun h ↦ hu'.ne (by rw [h, map_zero])
  have f8F : v' ≠ 0 := fun h ↦ hv'.ne' (by rw [h, map_zero])
  obtain ⟨Nu, hNu, mQk, iRf⟩ := dXT mQj hr₁ hs₁
    (A (u)).2
  obtain ⟨Nv, hNv, mQl, f8G⟩ := dXT f8F hr₁ hs₁
    (A (v)).2
  have jU (d : V3) (face : Finset V3)
      (n8 : insert d edge = face) :
      A '' convexHull ℝ (face : Set V3) =
        convexHull ℝ ({(0, (A r₁).2), (0, (A s₁).2), A d} : Set C3) := by
    change A.toAffineEquiv.toAffineMap '' convexHull ℝ (face : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face : Set V3)) = _
    rw [← n8, mQi]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [Set.image_insert_eq, Set.image_pair, mQg, mQh]
    dsimp only
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨axis, mJ, shear, mQm, mQn, ju, iRh, iRi⟩ :=
    hgt.mQo u' v' hu' hv'
  have mQp (x : ℝ × ℝ) :
      ((∃ t : ℝ, 0 ≤ t ∧ x = t • u') ∨ (∃ t : ℝ, 0 ≤ t ∧ x = t • v')) ↔
        (shear x).2 - axis.2 * (shear x).1 = 0 := by
    have b45 : axis.1 = 1 := mJ
    have w8 (y : ℝ × ℝ) : (∃ t : ℝ, y = t • axis) ↔ y.2 - axis.2 * y.1 = 0 := by
      constructor
      · rintro ⟨t, rfl⟩
        change t * axis.2 - axis.2 * (t * axis.1) = 0
        rw [b45]
        ring
      · intro h
        refine ⟨y.1, Prod.ext ?_ ?_⟩
        · change y.1 = y.1 * axis.1
          rw [b45, mul_one]
        · change y.2 = y.1 * axis.2
          linarith
    rw [← w8]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t * hgt u', iRh t ht⟩
      · exact ⟨t * hgt v', iRi t ht⟩
    · rintro ⟨t, ht⟩
      by_cases ht0 : 0 ≤ t
      · have hquot := div_nonneg ht0 hv'.le
        refine Or.inr ⟨t / hgt v', hquot, shear.injective ?_⟩
        rw [ht, iRi _ hquot, div_mul_cancel₀ _ hv'.ne']
      · have hquot := div_nonneg_of_nonpos (lt_of_not_ge ht0).le hu'.le
        refine Or.inl ⟨t / hgt u', hquot, shear.injective ?_⟩
        rw [ht, iRh _ hquot, div_mul_cancel₀ _ hu'.ne]
  let product := shear.prodCongr (Homeomorph.refl ℝ)
  have ad7 : product.toOpenPartialHomeomorph ∈ jz C3 := by
    have hs : k7 shear univ ∧
        k7 shear.symm univ := mQm
    have hid : k7 (id : ℝ → ℝ) univ :=
      adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
    constructor
    · change k7 (Prod.map shear id) univ
      simpa only [univ_prod_univ] using hs.1.prodMap hid
    · change k7 (Prod.map shear.symm id) univ
      simpa only [univ_prod_univ] using hs.2.prodMap hid
  let normalize : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x ↦ ((x.1.2 - axis.2 * x.1.1, x.2), x.1.1)
      invFun := fun x ↦ ((x.2, x.1.1 + axis.2 * x.2), x.1.2)
      left_inv := by
        intro x
        ext
        all_goals dsimp
        all_goals ring
      right_inv := by
        intro x
        ext
        all_goals dsimp
        all_goals ring
      map_add' := by
        intro x y
        ext
        all_goals dsimp
        all_goals ring
      map_smul' := by
        intro r x
        ext
        all_goals dsimp
        all_goals ring }
  let B := normalize.toAffineEquiv.toContinuousAffineEquiv
  let cVT := (A.toHomeomorph.trans product).trans B.toHomeomorph
  have ahv (x : V3) :
      cVT x = (( (shear (A x).1).2 - axis.2 * (shear (A x).1).1,
        (A x).2), (shear (A x).1).1) := rfl
  have mQq : cVT z = 0 := by
    rw [ahv, a5e]
    change (((shear (0 : ℝ × ℝ)).2 - axis.2 * (shear 0).1, 0), (shear 0).1) = 0
    rw [mQn]
    change ((0 - axis.2 * 0, (0 : ℝ)), (0 : ℝ)) = ((0, 0), 0)
    simp
  have mQr (x : V3) : (cVT x).2 = ell x :=
    (ju (A x).1).trans (cEz x)
  have mQs : k7 cVT univ := by
    have h := (adV B.toContinuousAffineMap isOpen_univ).comp
      (ad7.1.comp (adV A.toContinuousAffineMap isOpen_univ))
    change k7 (B ∘ product ∘ A)
      ((univ ∩ A ⁻¹' univ) ∩ (product ∘ A) ⁻¹' univ) at h
    change k7 (B ∘ product ∘ A) univ
    simpa only [preimage_univ, inter_univ] using h
  let eht := O ∩ (V ∩ A ⁻¹' (Nu ∩ Nv))
  have bdQ : IsOpen eht :=
    hO.inter (hV.inter ((hNu.inter hNv).preimage A.continuous))
  have mQt : z ∈ eht :=
    ⟨hzO, hzV, by change A z ∈ Nu ∩ Nv; rw [a5e]; exact ⟨mQk, mQl⟩⟩
  let T := cVT.toOpenPartialHomeomorphOfImageEq eht bdQ
    (cVT '' eht) rfl
  refine ⟨T, mQt, fun _ hx ↦ hx.1, mQq,
    mQs.mono T.open_source (subset_univ _), ?_, fun x _ ↦ mQr x⟩
  intro x hx
  change x ∈ K.space ↔ (cVT x).1.1 = 0
  rw [acP x hx.2.1, ahv]
  have adp (face : Finset V3) :
      A x ∈ A '' convexHull ℝ (face : Set V3) ↔
        x ∈ convexHull ℝ (face : Set V3) := A.injective.mem_set_image
  rw [Set.mem_union, ← adp a₁, ← adp b₁,
    jU u a₁ hau, jU v b₁ hbv]
  have gAd : A u = (u', (A u).2) := rfl
  have fhB : A v = (v', (A v).2) := rfl
  rw [gAd, fhB, iRf _ hx.2.2.1, f8G _ hx.2.2.2]
  exact mQp (A x).1
set_option maxHeartbeats 800000 in
theorem aa2X
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (q : V3 → ℝ × ℝ) (hq : K.n9 q) (hi : InjOn q K.space)
    (edge : Finset V3) (heK : edge ∈ K.faces) (he2 : edge.card = 2)
    (ell : V3 →L[ℝ] ℝ) (as4 : ∀ x ∈ edge, ell x = 0)
    (z : V3) (brH : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hint : q z ∈ interior (q '' K.space))
    (mo : z ∈ closure (K.space ∩ {x | 0 < ell x}))
    (abH : z ∈ closure (K.space ∩ {x | ell x < 0})) :
    ∃ u v : V3, insert u edge ∈ K.faces ∧ insert v edge ∈ K.faces ∧
      ell u < 0 ∧ 0 < ell v ∧
      ∀ face ∈ K.faces, edge ⊆ face →
        face ⊆ insert u edge ∨ face ⊆ insert v edge := by
  classical
  let Kq := hq.afc hi
  have hKq : Kq.faces.Finite := hq.apx hi hK
  have heq : edge.image q ∈ Kq.faces :=
    (hq.aNm hi (K.subset_space heK)).mpr heK
  have mQu : (edge.image q).card = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Finset.card_image_iff.mpr (hi.mono (K.subset_space heK)), he2]
    simp [Module.finrank_prod]
  have hzq : q z ∈ convexHull ℝ (edge.image q : Set (ℝ × ℝ)) := by
    rw [Finset.coe_image, ← hq.image_convexHull heK]
    exact mem_image_of_mem q (intrinsicInterior_subset brH)
  have mQv : q z ∈ interior Kq.space := by
    rw [hq.akX hi]
    exact hint
  have hcount := Kq.coY hKq heq mQu
    ⟨q z, hzq, mQv⟩
  rw [hq.bYK hi heK,
    K.a7d, he2] at hcount
  obtain ⟨a₀, b₀, _hab₀, hset⟩ := ncard_eq_two.mp hcount
  have ha₀ : a₀ ∈ K.faces ∧ a₀.card = 3 ∧ edge ⊆ a₀ := by
    change a₀ ∈ {face | face ∈ K.faces ∧ face.card = 3 ∧ edge ⊆ face}
    rw [hset]
    exact Or.inl rfl
  have hb₀ : b₀ ∈ K.faces ∧ b₀.card = 3 ∧ edge ⊆ b₀ := by
    change b₀ ∈ {face | face ∈ K.faces ∧ face.card = 3 ∧ edge ⊆ face}
    rw [hset]
    exact Or.inr rfl
  have aJ2 (face : Finset V3) (hf : face ∈ K.faces) (hef : edge ⊆ face) :
      face ⊆ a₀ ∨ face ⊆ b₀ := by
    have hhi : face.card ≤ 3 := by
      simpa [Module.finrank_prod] using hq.cwR hi hf
    have hlo := Finset.card_le_card hef
    by_cases htwo : face.card = 2
    · have he : edge = face := Finset.eq_of_subset_of_card_le hef (by omega)
      exact Or.inl (he ▸ ha₀.2.2)
    · have hmem : face ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ edge ⊆ f} :=
        ⟨hf, by omega, hef⟩
      rw [hset] at hmem
      exact hmem.elim (fun h ↦ Or.inl (h ▸ Finset.Subset.rfl))
        (fun h ↦ Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨V, hV, hzV, acP⟩ := K.dXP hK
    heK ha₀.1 hb₀.1 aJ2 brH
  obtain ⟨u₀, _hu₀, hua⟩ := Finset.exists_eq_insert_iff.mpr ⟨ha₀.2.2, by omega⟩
  obtain ⟨v₀, _hv₀, hvb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hb₀.2.2, by omega⟩
  have signed (L : V3 →L[ℝ] ℝ) (heL : ∀ x ∈ edge, L x = 0)
      (hcl : z ∈ closure (K.space ∩ {x | 0 < L x})) :
      0 < L u₀ ∨ 0 < L v₀ := by
    by_contra hn
    have hu : L u₀ ≤ 0 := not_lt.mp (fun h ↦ hn (Or.inl h))
    have hv : L v₀ ≤ 0 := not_lt.mp (fun h ↦ hn (Or.inr h))
    obtain ⟨x, hxV, hxK, hxpos⟩ := _root_.mem_closure_iff.mp hcl V hV hzV
    have half (u : V3) (hu : L u ≤ 0) :
        convexHull ℝ ((insert u edge : Finset V3) : Set V3) ⊆ {x | L x ≤ 0} := by
      apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).linear_preimage L.toLinearMap)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (heL x hx).le
    rcases (acP x hxV).mp hxK with hx | hx
    · have hle : L x ≤ 0 := half u₀ hu (hua.symm ▸ hx)
      exact (not_lt_of_ge hle) hxpos
    · have hle : L x ≤ 0 := half v₀ hv (hvb.symm ▸ hx)
      exact (not_lt_of_ge hle) hxpos
  have hpos := signed ell as4 mo
  have hneg : ell u₀ < 0 ∨ ell v₀ < 0 := by
    have ehu : ∀ x ∈ edge, (-ell) x = 0 := by
      intro x hx
      change -(ell x) = 0
      rw [as4 x hx, neg_zero]
    have mQw : z ∈ closure (K.space ∩ {x | (-ell) x > 0}) := by
      simpa only [neg_apply, neg_pos] using abH
    have h := signed (-ell) ehu mQw
    simpa only [neg_apply, neg_pos] using h
  rcases hneg with hu | hv
  · refine ⟨u₀, v₀, hua.symm ▸ ha₀.1, hvb.symm ▸ hb₀.1, hu,
      hpos.resolve_left hu.not_gt, ?_⟩
    intro face hf hef
    simpa only [hua, hvb] using aJ2 face hf hef
  · refine ⟨v₀, u₀, hvb.symm ▸ hb₀.1, hua.symm ▸ ha₀.1, hv,
      hpos.resolve_right hv.not_gt, ?_⟩
    intro face hf hef
    simpa only [hua, hvb] using (aJ2 face hf hef).symm
open Classical in
theorem khr
    (K N : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (H : V3 → V3) (hH : K.n9 H) (hHi : Function.Injective H)
    (hN : N = hH.afc hHi.injOn)
    (q : V3 → ℝ × ℝ) (hq : K.n9 q) (hi : InjOn q K.space)
    (edge : Finset V3) (heK : edge ∈ K.faces) (he2 : edge.card = 2)
    (ell : V3 →L[ℝ] ℝ) (as4 : ∀ x ∈ edge, ell x = 0)
    (ca4 : ∀ x ∈ edge, ell (H x) = 0)
    (z : V3) (brH : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hint : q z ∈ interior (q '' K.space))
    (mo : z ∈ closure (K.space ∩ {x | 0 < ell x}))
    (abH : z ∈ closure (K.space ∩ {x | ell x < 0}))
    (ajv : ∀ x ∈ K.vertices, ell x ≠ 0 →
      (0 < ell (H x) ↔ 0 < ell x) ∧ (ell (H x) < 0 ↔ ell x < 0))
    (p : V3)
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (edge.image H : Set V3)))
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : Qa V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, x ∈ N.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = ell x := by
  classical
  subst N
  let N := hH.afc hHi.injOn
  obtain ⟨u, v, huK, hvK, hu, hv, aJ2⟩ :=
    aa2X K hK q hq hi edge heK he2 ell as4 z
      brH hint mo abH
  have dez : N.faces.Finite := hH.apx hHi.injOn hK
  have heN : edge.image H ∈ N.faces :=
    (hH.aNm hHi.injOn (K.subset_space heK)).mpr heK
  have heN2 : (edge.image H).card = 2 := by
    rw [Finset.card_image_iff.mpr hHi.injOn, he2]
  have haN : insert (H u) (edge.image H) ∈ N.faces := by
    simpa only [Finset.image_insert] using
      (hH.aNm hHi.injOn (K.subset_space huK)).mpr huK
  have hbN : insert (H v) (edge.image H) ∈ N.faces := by
    simpa only [Finset.image_insert] using
      (hH.aNm hHi.injOn (K.subset_space hvK)).mpr hvK
  have huN : ell (H u) < 0 :=
    ((ajv u (K.ala huK (Finset.mem_insert_self _ _)) hu.ne).2).mpr hu
  have hvN : 0 < ell (H v) :=
    ((ajv v (K.ala hvK (Finset.mem_insert_self _ _)) hv.ne').1).mpr hv
  have iRj : ∀ x ∈ edge.image H, ell x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ca4 y hy
  have mGL (face : Finset V3) (hf : face ∈ N.faces)
      (hef : edge.image H ⊆ face) :
      face ⊆ insert (H u) (edge.image H) ∨ face ⊆ insert (H v) (edge.image H) := by
    obtain ⟨f8p, e2j, dnG, _hcard, rfl⟩ :=
      hH.q1p hHi.injOn heK hf hef rfl
    rcases aJ2 f8p e2j dnG with h | h
    · exact Or.inl (by
        simpa only [Finset.image_insert] using Finset.image_subset_image h)
    · exact Or.inr (by
        simpa only [Finset.image_insert] using Finset.image_subset_image h)
  exact aa2W N dez (edge.image H) heN heN2
    ell iRj (insert (H u) (edge.image H)) (insert (H v) (edge.image H))
    (H u) (H v) haN hbN rfl rfl huN hvN mGL p hp O hO hpO
end Geometry.aaU
end
section
open Set Geometry
namespace bjR
theorem acNQ :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let Q := AddCircle.bBB (4 * (16 : ℝ))
    let A := aAJ Q Q
    let B := aAJ (aNo ℝ) Q
    ∃ (f : (Circle × Circle) × ℝ → (ℝ × Circle) × ℝ)
      (g : Circle × Circle → ℝ × Circle),
      IsLocalHomeomorphOn f (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo f (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      aCq (aAJ A (aNo ℝ)) (aAJ B (aNo ℝ))
        f (univ ×ˢ Ioo (-1) 1) ∧
      IsLocalHomeomorphOn g (cFq (1 / 4)) ∧ aCq A B g (cFq (1 / 4)) ∧
      EqOn f (fun z => (g z.1, z.2)) (cFq (1 / 4) ×ˢ Ioo (-1) 1) ∧
      (∀ z ∈ univ ×ˢ Ioo (-1) 1, |(f z).1.1| ≤ 9) ∧
      (∀ z ∈ cFq (1 / 4), |(g z).1| ≤ 9) ∧
      ∀ r s : ℝ, |r| ≤ 1 / 4 → g ((r : Circle), (s : Circle)) = (r, (s : Circle)) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let Q := AddCircle.bBB (4 * (16 : ℝ))
  let R := aNo ℝ
  let q := AddCircle.br6 (4 * (16 : ℝ)) 1
  let U := arc 1
  have hqS : q.source = Ioo (-1) 1 := AddCircle.d0n _ (by norm_num)
  have hqT : q.target = U := AddCircle.eEt _ (by norm_num)
  obtain ⟨f0, hf0, gSz, _, jvG, acOm, acOn⟩ :=
    kt3.acKf
  have hg0 : IsLocalHomeomorphOn q.symm U := by
    rw [← hqT]
    exact IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn q.symm
  have acOo : aCq Q R q.symm U := by
    rw [← hqT]
    exact AddCircle.rIx _ 1
  have acOp : EqOn f0 (fun z => (q.symm z.1, z.2)) (U ×ˢ Ioo (-1) 1) := by
    rintro z ⟨⟨s, hs, he⟩, ht⟩
    have hz : z = ((s : Circle), z.2) := Prod.ext he.symm rfl
    rw [hz, acOm s (abs_lt.mpr hs).le z.2 ht]
    change (s, z.2) =
      ((AddCircle.br6 (4 * (16 : ℝ)) 1).symm (s : Circle), z.2)
    rw [AddCircle.kua (4 * (16 : ℝ)) (by norm_num) hs]
  have acOq : aCq (aAJ Q R) (aAJ R R) f0 (univ ×ˢ Ioo (-1) 1) := by
    refine ⟨isOpen_univ.prod isOpen_Ioo, hf0.continuousOn, ?_⟩
    intro i j
    have hdom : cFs (aAJ Q R i) (aAJ R R j)
        f0 (univ ×ˢ Ioo (-1) 1) =
        (aAJ Q R i).source ∩ aAJ Q R i ⁻¹' (univ ×ˢ Ioo (-1) 1) := by
      ext x
      change ((x ∈ (aAJ Q R i).source ∧ _) ∧ (f0 (aAJ Q R i x)).1 ∈ univ ∧
        (f0 (aAJ Q R i x)).2 ∈ univ) ↔ _
      simp
    rw [hdom]
    exact acOn i.1
  obtain ⟨w, hwc, hw, hwo, nj9, blT⟩ :=
    rHO (r := (1 / 4 : ℝ)) (R := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  let W := (U ×ˢ (univ : Set Circle)) ∪ (univ ×ˢ arc (1 / 2))
  have kpA : cFq (1 / 2) ⊆ W := by
    intro z hz
    rcases hz with hx | hy
    · exact Or.inl ⟨kuz (by norm_num : (1 / 2 : ℝ) ≤ 1) hx.1, mem_univ _⟩
    · exact Or.inr hy
  have e5Q : cFq (1 / 4) ⊆ W :=
    (njR (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans kpA
  have hidR : aCq R R id univ :=
    i4h (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
  obtain ⟨f, g, hf, aNM, asx, hg, abw, hprod, hgo, _, acOs, acOt⟩ :=
    dKA.rIa (AddCircle.gfk _) hidR
      (AddCircle.fzd _) (dKz ℝ)
      (4 * (16 : ℝ)) (by norm_num) (delta := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      f0 q.symm U (kuA (by norm_num)) hf0 gSz hg0 acOp acOq acOo
      (cFq (1 / 4)) w hwc hw (fun z hz => hwo z (fun h => hz (kpA h))) nj9 blT
  refine ⟨f, g, hf, aNM, asx, hg.mono e5Q,
    abw.mono (njQ (by norm_num)) e5Q, hprod, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, he⟩ := acOs z hz
    rw [he]
    exact jvG (z.1.1, t) ⟨mem_univ _, ht⟩
  · intro z hz
    obtain ⟨t, ht, he⟩ := acOt z (e5Q hz)
    rw [he]
    exact jvG (z.1, t) ⟨mem_univ _, ht⟩
  · intro r s hr
    have hr1 : r ∈ Ioo (-1) 1 := by
      constructor <;> linarith [(abs_le.mp hr).1, (abs_le.mp hr).2]
    have hmem : ((r : Circle), (s : Circle)) ∈ U ×ˢ univ :=
      ⟨⟨r, hr1, rfl⟩, mem_univ _⟩
    rw [hgo hmem]
    change ((AddCircle.br6 (4 * (16 : ℝ)) 1).symm (r : Circle),
      (s : Circle)) = (r, (s : Circle))
    rw [AddCircle.kua (4 * (16 : ℝ)) (by norm_num) hr1]
end bjR
end
section
open Set Metric Geometry
namespace Set.c8
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem aaL0
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {D B U W : Set E} (hD : c8 V3 D B)
    (H : (B ×ˢ J : Set (E × ℝ)) ≃ₜ U) (hH : H.f8) (hUW : U ⊆ W)
    (hbase : ∀ x (hx : x ∈ B),
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x)
    (σ : E × ℝ → E) (aBp : ∀ z, (H z : E) = σ z)
    {η : ℝ} (hη : 0 < η) (eKr : η ≤ 1)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ η →
      IsOpen ((Subtype.val : W → E) ⁻¹' (σ '' (B ×ˢ Ioo (-ε) ε))))
    {p : E} (hp : p ∈ B) :
    ∃ (A q : Set E) (_hAW : A ⊆ W) (Q : Qa W V3)
      (f : E → V3) (g : V3 → E),
      c8 (V2 × ℝ) A q ∧ p ∈ A \ q ∧
      Q.source = (Subtype.val : W → E) ⁻¹' (A \ q) ∧
      Q.target = interior (closedBall (0 : V3) 1) ∧
      fF f A ∧ fF g (closedBall (0 : V3) 1) ∧
      (∀ x : W, Q x = f x) ∧
      (∀ y ∈ closedBall (0 : V3) 1, (Q.symm y : E) = g y) ∧
      MapsTo g (closedBall (0 : V3) 1) A ∧
      LeftInvOn g f A ∧ RightInvOn g f (closedBall (0 : V3) 1) := by
  obtain ⟨A, q, hA, hAW, hpA, mK0⟩ :=
    hD.aaLM H hH hUW hbase σ aBp hη eKr hopen hp
  let c : (V2 × ℝ) ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨Q, f, g, hQs, hQt, hf, hg, hQf, hQg, hgm, hleft, hright⟩ :=
    hA.iPl c hAW mK0
  exact ⟨A, q, hAW, Q, f, g, hA, hpA, hQs, hQt, hf, hg, hQf, hQg, hgm, hleft, hright⟩
theorem aaLQ
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {P D B : Set E} (hD : c8 V3 D B) (hP : IsClosed P)
    (hPD : P ∩ D = B) (c : E × ℝ → E)
    (C : (B ×ˢ I : Set (E × ℝ)) ≃ₜ c '' (B ×ˢ I))
    (hC : C.f8) (aMK : ∀ z, (C z : E) = c z)
    (hcP : MapsTo c (B ×ˢ I) P)
    (hc0 : ∀ x ∈ B, c (x, 0) = x)
    (hcB : ∀ z ∈ B ×ˢ I, c z ∈ B ↔ z.2 = 0)
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 2)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      IsOpen ((Subtype.val : P → E) ⁻¹' (c '' (B ×ˢ Ico 0 ε))))
    {p : E} (hp : p ∈ B) :
    ∃ (A q : Set E) (_hAW : A ⊆ P ∪ D) (Q : Qa ↥(P ∪ D) V3)
      (f : E → V3) (g : V3 → E),
      c8 (V2 × ℝ) A q ∧ p ∈ A \ q ∧
      Q.source = (Subtype.val : ↥(P ∪ D) → E) ⁻¹' (A \ q) ∧
      Q.target = interior (closedBall (0 : V3) 1) ∧
      fF f A ∧ fF g (closedBall (0 : V3) 1) ∧
      (∀ x : ↥(P ∪ D), Q x = f x) ∧
      (∀ y ∈ closedBall (0 : V3) 1, (Q.symm y : E) = g y) ∧
      MapsTo g (closedBall (0 : V3) 1) A ∧
      LeftInvOn g f A ∧ RightInvOn g f (closedBall (0 : V3) 1) := by
  obtain ⟨d, σ, H, hH, aBp, _, hdD, _, _, _, _, hσ0, _, η, hη, hηδ, aaL1⟩ :=
    hD.aaLY hP hPD c C hC aMK hcP hc0 hcB hδ aqC hopen
  have hUW : (c '' (B ×ˢ I)) ∪ d '' (B ×ˢ I) ⊆ P ∪ D := by
    rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact Or.inl (hcP hz)
    · exact Or.inr (hdD hz)
  have hbase (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x :=
    (aBp                   _).trans (hσ0 x hx)
  exact hD.aaL0 H hH hUW hbase σ aBp hη
    (by linarith) aaL1 hp
end Set.c8
end
section
open Set
namespace PoincareMT.aY
private theorem aaKU
    {X Y : Type*} [Qb X] [Qb Y]
    {Q E : Set X} {K : Set Y} (H : Q ≃ₜ K) (f : X → Y)
    (hH : ∀ x : Q, (H x : Y) = f x) (hK : IsClosed K) (hEQ : E ⊆ Q) :
    closure (f '' E) = f '' (Q ∩ closure E) := by
  let g : Q → Y := fun x => H x
  have hg : Topology.IsClosedEmbedding g :=
    hK.isClosedEmbedding_subtypeVal.comp H.isClosedEmbedding
  have himage (A : Set X) : g '' ((Subtype.val : Q → X) ⁻¹' A) = f '' (Q ∩ A) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x.property, hx⟩, (hH x).symm⟩
    · rintro ⟨x, ⟨hxQ, hxA⟩, rfl⟩
      exact ⟨⟨x, hxQ⟩, hxA, hH ⟨x, hxQ⟩⟩
  have hc := hg.closure_image_eq ((Subtype.val : Q → X) ⁻¹' E)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, inter_eq_right.mpr hEQ] at hc
  simpa only [himage, inter_eq_right.mpr hEQ] using hc
theorem aaKV
    {X Y : Type*} [Qb X] [T2Space X]
    [Qb Y] [T2Space Y]
    {R P O : Set X} {K C : Set Y}
    (hR : Qf R) (hRP : R ⊆ interior P)
    (hO : IsOpen O) (hOR : closure O ⊆ interior R)
    (H : (P \ O : Set X) ≃ₜ K) (f : X → Y)
    (hH : ∀ x : (P \ O : Set X), (H x : Y) = f x)
    (hK : IsClosed K) (hC : IsClosed C)
    (aph : C ∩ K ⊆ f '' (interior R \ O)) :
    frontier ((Subtype.val : (K ∪ C : Set Y) → Y) ⁻¹' (f '' (R \ O) ∪ C)) =
      (Subtype.val : (K ∪ C : Set Y) → Y) ⁻¹' (f '' frontier R) ∧
    (Qf C → Qf (f '' (R \ O) ∪ C)) := by
  have hRQ : R \ O ⊆ P \ O := fun _ hx => ⟨interior_subset (hRP hx.1), hx.2⟩
  have hEQ : P \ R ⊆ P \ O := by
    intro x hx
    exact ⟨hx.1, fun xQ => hx.2 (interior_subset (hOR (subset_closure xQ)))⟩
  have hFi : InjOn f (P \ O) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))))
  have hF : Qg f (P \ O) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp H.continuous).congr (fun x => hH x)
  have hAcompact : Qf (f '' (R \ O)) :=
    (hR.diff hO).image_of_continuousOn (hF.mono hRQ)
  have dWw : IsClosed (f '' (R \ O) ∪ C) := hAcompact.isClosed.union hC
  have iPi : f '' (P \ O) = K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hH ⟨x, hx⟩ ▸ (H ⟨x, hx⟩).property
    · intro hy
      exact ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property,
        (hH (H.symm ⟨y, hy⟩)).symm.trans
          (congrArg Subtype.val (H.apply_symm_apply ⟨y, hy⟩))⟩
  have kfh {x : X} (hx : x ∈ closure (P \ R)) : x ∉ interior R := by
    have hh : x ∈ closure Rᶜ := closure_mono (fun _ h => h.2) hx
    simpa only [closure_compl, mem_compl_iff] using hh
  have cW {x : X} : x ∈ frontier R ↔ x ∈ R ∧ x ∈ closure (P \ R) := by
    constructor
    · intro hx
      have hxR := hR.isClosed.frontier_subset hx
      refine ⟨hxR, mem_closure_iff.mpr ?_⟩
      intro V hV hxV
      have cIG : x ∈ closure Rᶜ := by
        simpa only [closure_compl, mem_compl_iff] using hx.2
      obtain ⟨y, hyV, hyR⟩ := mem_closure_iff.mp cIG
        (V ∩ interior P) (hV.inter isOpen_interior) ⟨hxV, hRP hxR⟩
      exact ⟨y, hyV.1, interior_subset hyV.2, hyR⟩
    · rintro ⟨hxR, an3⟩
      rw [hR.isClosed.frontier_eq]
      exact ⟨hxR, kfh an3⟩
  have bQI : frontier R ⊆ R \ O := by
    intro x hx
    exact ⟨hR.isClosed.frontier_subset hx,
      fun xQ => hx.2 (hOR (subset_closure xQ))⟩
  have bMd : (K ∪ C) \ (f '' (R \ O) ∪ C) = f '' (P \ R) := by
    ext y
    constructor
    · rintro ⟨hyK | hyC, hyD⟩
      · obtain ⟨x, hx, rfl⟩ := iPi.symm.subset hyK
        exact ⟨x, ⟨hx.1, fun hxR => hyD (Or.inl ⟨x, ⟨hxR, hx.2⟩, rfl⟩)⟩, rfl⟩
      · exact False.elim (hyD (Or.inr hyC))
    · rintro ⟨x, hx, rfl⟩
      have hxQ := hEQ hx
      have hxK := iPi.subset (mem_image_of_mem f hxQ)
      refine ⟨Or.inl hxK, ?_⟩
      rintro (⟨z, hz, bgZ⟩ | hxC)
      · exact hx.2 ((hFi (hRQ hz) hxQ bgZ) ▸ hz.1)
      · obtain ⟨z, hz, bgZ⟩ := aph ⟨hxC, hxK⟩
        have hzQ : z ∈ P \ O := ⟨interior_subset (hRP (interior_subset hz.1)), hz.2⟩
        exact hx.2 ((hFi hzQ hxQ bgZ) ▸ interior_subset hz.1)
  have hclosure := aaKU H f hH hK hEQ
  have fq : (f '' (R \ O) ∪ C) ∩ closure (f '' (P \ R)) = f '' frontier R := by
    rw [hclosure]
    ext y
    constructor
    · rintro ⟨hyD, x, ⟨hxQ, an3⟩, rfl⟩
      have hxK := iPi.subset (mem_image_of_mem f hxQ)
      rcases hyD with ⟨z, hz, bgZ⟩ | hxC
      · have hxR : x ∈ R := (hFi (hRQ hz) hxQ bgZ) ▸ hz.1
        exact ⟨x, cW.mpr ⟨hxR, an3⟩, rfl⟩
      · obtain ⟨z, hz, bgZ⟩ := aph ⟨hxC, hxK⟩
        have hzQ : z ∈ P \ O := ⟨interior_subset (hRP (interior_subset hz.1)), hz.2⟩
        exact False.elim (kfh an3 ((hFi hzQ hxQ bgZ) ▸ hz.1))
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Or.inl ⟨x, bQI hx, rfl⟩,
        ⟨x, ⟨hRQ (bQI hx), (cW.mp hx).2⟩, rfl⟩⟩
  refine ⟨?_, fun hc => hAcompact.union hc⟩
  have aaKW : (Subtype.val : (K ∪ C : Set Y) → Y) ''
      ((Subtype.val : (K ∪ C : Set Y) → Y) ⁻¹' (f '' (R \ O) ∪ C))ᶜ =
      (K ∪ C) \ (f '' (R \ O) ∪ C) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · rintro ⟨hy, hn⟩
      exact ⟨⟨y, hy⟩, hn, rfl⟩
  rw [frontier_eq_closure_inter_closure,
    (dWw.preimage continuous_subtype_val).closure_eq,
    Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    aaKW, bMd, ← preimage_inter, fq]
theorem aaKX
    {X Y : Type*} [Qb X] [T2Space X]
    [Qb Y] [T2Space Y]
    {R P O : Set X} {K C Z : Set Y}
    (hR : Qf R) (hRP : R ⊆ interior P)
    (hO : IsOpen O) (hOR : closure O ⊆ interior R)
    (H : (P \ O : Set X) ≃ₜ K) (f : X → Y)
    (hH : ∀ x : (P \ O : Set X), (H x : Y) = f x)
    (hK : IsClosed K) (hC : IsClosed C)
    (aph : C ∩ K ⊆ f '' (interior R \ O))
    (hZ : IsClosed Z) (hDZ : Disjoint (f '' (R \ O) ∪ C) Z) :
    frontier ((Subtype.val : ((K ∪ C) \ Z : Set Y) → Y) ⁻¹' (f '' (R \ O) ∪ C)) =
      (Subtype.val : ((K ∪ C) \ Z : Set Y) → Y) ⁻¹' (f '' frontier R) ∧
    (Qf C → Qf ((Subtype.val : ((K ∪ C) \ Z : Set Y) → Y) ⁻¹'
      (f '' (R \ O) ∪ C))) := by
  obtain ⟨cW, hcompact⟩ := aaKV hR hRP hO hOR H f hH hK hC aph
  have hopen : IsOpen ((Subtype.val : (K ∪ C : Set Y) → Y) ⁻¹' ((K ∪ C) \ Z)) := by
    convert hZ.isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : (K ∪ C : Set Y) → Y)) using 1
    ext x
    exact and_iff_right x.property
  have hj := Topology.IsOpenEmbedding.inclusion
    (sdiff_subset : (K ∪ C) \ Z ⊆ K ∪ C) hopen
  refine ⟨?_, ?_⟩
  · have hh := hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous
      ((Subtype.val : (K ∪ C : Set Y) → Y) ⁻¹' (f '' (R \ O) ∪ C))
    rw [cW] at hh
    exact hh.symm
  · intro hc
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' (hcompact hc)
    rw [Subtype.range_coe]
    intro y hy
    refine ⟨?_, fun hz => disjoint_left.mp hDZ hy hz⟩
    rcases hy with ⟨x, hx, rfl⟩ | hy
    · have hxQ : x ∈ P \ O := ⟨interior_subset (hRP hx.1), hx.2⟩
      exact Or.inl (hH ⟨x, hxQ⟩ ▸ (H ⟨x, hxQ⟩).property)
    · exact Or.inr hy
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qNV
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S A : Set X}
    (hS : IsClosed S) (hA : Qf A)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3) (hQT : Q.target = ball (0 : V3) 1)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hAQ : A ⊆ Q.source) (hcenter : Q.symm 0 ∉ S) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ C ⊆ Q.source ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧ Disjoint (F '' S) A := by
  have h0 : (0 : V3) ∈ Q.target := hQT.symm ▸ mem_ball_self zero_lt_one
  have hAc : Qf (Q '' A) := hA.image_of_continuousOn (Q.continuousOn.mono hAQ)
  have aaLu : Q '' A ⊆ ball (0 : V3) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hQT ▸ Q.map_source (hAQ hx)
  obtain ⟨a,⟨ha,ha1⟩,hAa⟩ := exists_pos_lt_subset_ball zero_lt_one hAc.isClosed aaLu
  let b := (a+1)/2
  have hab : a < b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hb : 0 < b := ha.trans hab
  let V := Q '' (Q.source ∩ Sᶜ)
  have hV : IsOpen V := Q.isOpen_image_of_subset_source
    (Q.open_source.inter hS.isOpen_compl) inter_subset_left
  have h0V : (0 : V3) ∈ V :=
    ⟨Q.symm 0,⟨Q.map_target h0,hcenter⟩,Q.right_inv h0⟩
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  let c := min ε b / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hcε : c < ε := by dsimp [c]; have := min_le_left ε b; linarith
  have hcb : c < b := by dsimp [c]; have := min_le_right ε b; linarith
  have jMx : closedBall (0 : V3) c ⊆ V :=
    (closedBall_subset_ball hcε).trans hεV
  obtain ⟨G,anu,anQ,_,a7G⟩ := aaLv ha hab hc hcb
  have atp : EqOn G.symm id (closedBall (0 : V3) b)ᶜ := by
    intro x hx
    have hxb : b ≤ ‖x‖ := (show b < ‖x‖ from by
      simpa only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] using hx).le
    change G.symm x = x
    apply G.injective
    rw [G.apply_symm_apply,anQ x hxb]
  have hbt : closedBall (0 : V3) b ⊆ Q.target := by
    rw [hQT]
    exact closedBall_subset_ball hb1
  obtain ⟨F,hFQ,ayo⟩ := Q.symm.efT G.symm
    (isCompact_closedBall _ _) hbt atp
  have yI (i j : ι) :
      (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈ jz V3 :=
    Q.symm.eZ2 (e i).symm (e j).symm
      G.symm F (isCompact_closedBall _ _) hbt atp hFQ ayo
      ((jz V3).symm anu) (hQ i) (hQ j) (he i j)
  refine ⟨F,Q.symm '' closedBall (0 : V3) b,
    (isCompact_closedBall _ _).image_of_continuousOn (Q.symm.continuousOn.mono hbt),
    fun _ hx => by obtain ⟨z,hz,rfl⟩ := hx; exact Q.map_target (hbt hz),
    ayo,yI,?_,?_⟩
  · intro i j
    have hinv := (jz V3).symm (yI j i)
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using hinv
  · apply disjoint_left.mpr
    rintro y ⟨x,hx,hxy⟩ hy
    have hyQ := hAQ hy
    have hya : ‖Q y‖ ≤ a := (mem_ball_zero_iff.mp (hAa ⟨y,hy,rfl⟩)).le
    have hGy : G (Q y) ∈ closedBall (0 : V3) c :=
      mem_closedBall_zero_iff.mpr ((a7G (Q y)).mp hya)
    obtain ⟨z,⟨hzQ,hzS⟩,hz⟩ := jMx hGy
    have hQz : Q z = G (Q y) := hz
    have hFz : F z = y := by
      have hv := hFQ hzQ
      change F z = Q.symm (G.symm (Q z)) at hv
      rw [hQz,G.symm_apply_apply,Q.left_inv hyQ] at hv
      exact hv
    exact hzS (F.injective (hxy.trans hFz.symm) ▸ hx)
theorem oG.aaK4
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S A : Set X}
    (s : oG e S) (hA : Qf A)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3) (hQT : Q.target = ball (0 : V3) 1)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hAQ : A ⊆ Q.source) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ C ⊆ Q.source ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (F '' S)) ∧ Disjoint (F '' S) A := by
  have h0 : (0 : V3) ∈ Q.target := hQT.symm ▸ mem_ball_self zero_lt_one
  obtain ⟨P,C₁,hC₁,hC₁Q,ba3,bpB,czK,⟨sP⟩,hcenter⟩ :=
    s.aao1 hcover he Q.open_source (Q.map_target h0)
  obtain ⟨G,C₂,hC₂,hC₂Q,atp,anu,apS,hGA⟩ :=
    qNV sP.isCompact.isClosed hA he Q hQT hQ hAQ hcenter
  have yI := b3b e hcover P G bpB anu
  refine ⟨P.trans G,C₁ ∪ C₂,hC₁.union hC₂,union_subset hC₁Q hC₂Q,?_,yI,
    b3b e hcover G.symm P.symm apS czK,
    s.cDU (P.trans G) hcover yI,?_⟩
  · intro x hx
    change G (P x) = x
    rw [ba3 (fun h => hx (Or.inl h))]
    exact atp (fun h => hx (Or.inr h))
  · rw [image_image] at hGA
    exact hGA
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem aapZ
    {X A T : Type*} [Qb X] [T2Space X]
    [Qb A] [CompactSpace A]
    [Qb T] [CompactSpace T] [PreconnectedSpace T]
    {K S O : Set X} (C : (A × I) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hSO : S ⊆ O)
    (hzero : ∀ z, (C z : X) ∈ S ↔ (z.2 : ℝ) = 0)
    (j : P2 × T → X) (hj : Qh (fun z : Disk × T => j (z.1,z.2)))
    (kZ : ∀ z ∈ Disk, ∀ t : T, j (z,t) ∈ S ↔ z ∈ Rim) :
    ∃ (a δ : ℝ) (positive : Bool),
      0 < a ∧ a < 1 ∧ 0 < δ ∧ δ ≤ 1/2 ∧
      (∀ z : P2, ‖z‖ ∈ Icc a 1 → ∀ t : T, j (z,t) ∈ O) ∧
      (∀ z : P2, ‖z‖ ∈ Ico a 1 → ∀ t : T, ∀ w : A × I,
        (C w : X) = j (z,t) →
        if positive then 0 < (w.2 : ℝ) else (w.2 : ℝ) < 0) ∧
      ∀ w : A × I,
        (if positive then (w.2 : ℝ) ∈ Ico (-δ) 0 else (w.2 : ℝ) ∈ Ioc 0 δ) →
        (C w : X) ∉ j '' (Disk ×ˢ (univ : Set T)) := by
  classical
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let bad : Set (Disk × T) := (fun z : Disk × T => j (z.1,z.2)) ⁻¹' Oᶜ
  have hbad : Qf bad := (hO.isClosed_compl.preimage hj).isCompact
  have hlt (z : Disk × T) (hz : z ∈ bad) : ‖(z.1 : P2)‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.1.property)
    intro heq
    exact hz (hSO ((kZ z.1 z.1.property z.2).mpr (mem_sphere_zero_iff_norm.mpr heq)))
  have hex : ∃ r : ℝ, r < 1 ∧ ∀ z ∈ bad, ‖(z.1 : P2)‖ ≤ r :=
    hbad.exists_forall_le' (α := OrderDual ℝ)
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousOn hlt
  obtain ⟨r,hr,f5T⟩ := hex
  obtain ⟨a,hra,ha1⟩ := exists_between (max_lt hr zero_lt_one)
  have ha : 0 < a := (le_max_right r 0).trans_lt hra
  have hmaps (z : P2) (hz : ‖z‖ ∈ Icc a 1) (t : T) : j (z,t) ∈ O := by
    by_contra hn
    have hh := f5T (⟨z,mem_closedBall_zero_iff.mpr hz.2⟩,t) hn
    exact (not_lt_of_ge (hz.1.trans hh)) ((le_max_left r 0).trans_lt hra)
  let shell := {z : P2 | ‖z‖ ∈ Ico a 1}
  have cax := mD8 ha ha1
  let : PreconnectedSpace shell := isPreconnected_iff_preconnectedSpace.mp cax.isPreconnected
  let lift : shell × T → K := fun z =>
    ⟨j (z.1,z.2),hOK (hmaps z.1 ⟨z.1.property.1,z.1.property.2.le⟩ z.2)⟩
  have hlift : Qh lift := by
    apply Continuous.subtype_mk
    exact hj.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun z => mem_closedBall_zero_iff.mpr z.1.property.2.le)).prodMk continuous_snd)
  let height : shell × T → ℝ := fun z => (C.symm (lift z)).2
  have ju : Qh height :=
    continuous_subtype_val.comp (continuous_snd.comp (C.symm.continuous.comp hlift))
  have hnonzero (z : shell × T) : height z ≠ 0 := by
    intro hz
    have hm := (hzero (C.symm (lift z))).mpr hz
    rw [C.apply_symm_apply] at hm
    have lW := (kZ z.1 (mem_closedBall_zero_iff.mpr z.1.property.2.le) z.2).mp hm
    exact (ne_of_lt z.1.property.2) (mem_sphere_zero_iff_norm.mp lW)
  have hsign := isPreconnected_univ.mapsTo_Ioi_or_Iio ju.continuousOn
    (fun z _ => hnonzero z)
  obtain ⟨positive,hsign⟩ : ∃ positive : Bool, ∀ z : shell × T,
      if positive then 0 < height z else height z < 0 := by
    rcases hsign with hpos | hneg
    · exact ⟨true,fun z => hpos (mem_univ z)⟩
    · exact ⟨false,fun z => hneg (mem_univ z)⟩
  have iMB (z : P2) (hz : ‖z‖ ∈ Ico a 1) (t : T) (w : A × I)
      (hw : (C w : X) = j (z,t)) :
      if positive then 0 < (w.2 : ℝ) else (w.2 : ℝ) < 0 := by
    have heq : C w = lift (⟨z,hz⟩,t) := Subtype.ext hw
    have hh : C.symm (lift (⟨z,hz⟩,t)) = w := by rw [←heq,C.symm_apply_apply]
    simpa only [height,hh] using hsign (⟨z,hz⟩,t)
  let core := j '' (closedBall (0 : P2) a ×ˢ (univ : Set T))
  have lP : Qf core := by
    let d : Set (Disk × T) := {z | ‖(z.1 : P2)‖ ≤ a}
    have hd : Qf d := (isClosed_le
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
    have heq : core = (fun z : Disk × T => j (z.1,z.2)) '' d := by
      apply Subset.antisymm
      · rintro _ ⟨⟨z,t⟩,⟨hz,_⟩,rfl⟩
        exact ⟨(⟨z,closedBall_subset_closedBall ha1.le hz⟩,t),mem_closedBall_zero_iff.mp hz,rfl⟩
      · rintro _ ⟨⟨z,t⟩,hz,rfl⟩
        exact ⟨(z,t),⟨mem_closedBall_zero_iff.mpr hz,mem_univ t⟩,rfl⟩
    rw [heq]
    exact hd.image hj
  have iMC (x : A) : (C (x,⟨0,by norm_num⟩) : X) ∈ coreᶜ := by
    rintro ⟨⟨z,t⟩,⟨hz,_⟩,heq⟩
    have hzD := closedBall_subset_closedBall ha1.le hz
    have hzS : j (z,t) ∈ S := heq ▸ (hzero (x,⟨0,by norm_num⟩)).mpr rfl
    have hz1 := mem_sphere_zero_iff_norm.mp ((kZ z hzD t).mp hzS)
    have hza := mem_closedBall_zero_iff.mp hz
    linarith
  obtain ⟨δ,hδ,aqE,aG1⟩ :=
    (continuous_subtype_val.comp C.continuous).ciJ
      lP.isClosed.isOpen_compl iMC
  refine ⟨a,δ,positive,ha,ha1,hδ,aqE,hmaps,iMB,?_⟩
  intro w hw mD9
  obtain ⟨⟨z,t⟩,⟨hz,_⟩,heq⟩ := mD9
  have htime : |(w.2 : ℝ)| ≤ δ := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw ⊢ <;>
      exact abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have iMD := aG1 w.1 w.2 htime
  have haz : a < ‖z‖ := by
    by_contra hn
    exact iMD ⟨(z,t),⟨mem_closedBall_zero_iff.mpr (le_of_not_gt hn),mem_univ t⟩,heq⟩
  have bvo : (w.2 : ℝ) ≠ 0 := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw ⊢ <;> linarith [hw.1,hw.2]
  have b93 : ‖z‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz)
    intro hz1
    have hzS := (kZ z hz t).mpr (mem_sphere_zero_iff_norm.mpr hz1)
    exact bvo ((hzero w).mp (heq ▸ hzS))
  have hs := iMB z ⟨haz.le,b93⟩ t w heq.symm
  cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw hs <;> linarith [hw.1,hw.2]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.qLN
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {D R S : Set X}
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (HB : N.space ≃ₜ S) (c : E × ℝ → X)
    (hc : e5 e c (N.space ×ˢ Icc (-1 : ℝ) 1))
    (hi : Topology.IsEmbedding
      (fun z : (N.space ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    (hcenter : ∀ z : N.space, c ((z : E), 0) = HB z)
    {eps : ℝ} (oQ : 0 < eps) (cHe : eps ≤ 1) (side : Bool)
    (ball : adW e D
      (c '' (N.space ×ˢ {if side then eps else -eps})))
    (hD : D ⊆ R \ c '' (N.space ×ˢ Ioo (-eps) eps))
    (aa9 : c '' (N.space ×ˢ Icc (-eps) eps) ⊆ R) :
    Nonempty (adW e
      (D ∪ c '' (N.space ×ˢ (if side then Icc 0 eps else Icc (-eps) 0))) S) ∧
      D ⊆ interior
        (D ∪ c '' (N.space ×ˢ (if side then Icc 0 eps else Icc (-eps) 0))) ∧
      D ∪ c '' (N.space ×ˢ (if side then Icc 0 eps else Icc (-eps) 0)) ⊆ R := by
  let a : ℝ := if side then 1 else -1
  have hane : a ≠ 0 := by cases side <;> norm_num [a]
  let A : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (a • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have a53 (z : E × ℝ) : A z = (z.1, a * z.2) := rfl
  let v : E × ℝ → X := c ∘ A
  have bcg : MapsTo A (N.space ×ˢ Icc (0 : ℝ) 1)
      (N.space ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change -1 ≤ a * z.2 ∧ a * z.2 ≤ 1
    cases side <;> simp only [a, Bool.false_eq_true, ↓reduceIte, neg_mul,
      one_mul] <;> constructor <;> linarith [hz.2.1, hz.2.2]
  obtain ⟨K, hK, hKI⟩ := N.bJ0 hN
    (by norm_num : (0 : ℝ) < 1)
  have hv : e5 e v (N.space ×ˢ Icc (0 : ℝ) 1) := by
    have h := hc.afH K hK
      ((K.wY A).afb hK)
      (fun z hz => bcg (hKI.subset hz))
    exact hKI ▸ h
  have cLA : InjOn v (N.space ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz w hw heq
    have hAw : A z = A w := congrArg Subtype.val
      (hi.injective (a₁ := ⟨A z, bcg hz⟩) (a₂ := ⟨A w, bcg hw⟩) heq)
    have ht := congrArg Prod.snd hAw
    have hfst := congrArg Prod.fst hAw
    change z.1 = w.1 at hfst
    change a * z.2 = a * w.2 at ht
    exact Prod.ext hfst (mul_left_cancel₀ hane ht)
  let T : Set (E × ℝ) := N.space ×ˢ Icc (0 : ℝ) 1
  let : CompactSpace T := isCompact_iff_compactSpace.mp
    ((N.adC hN).prod isCompact_Icc)
  let H : T ≃ₜ v '' T := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn v T cLA) (hv.continuousOn.domRestrict.subtype_mk _)
  have iMj : Topology.IsEmbedding (fun z : T => v z) :=
    Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have etO (t : ℝ) : v '' (N.space ×ˢ {t}) = c '' (N.space ×ˢ {a * t}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨A z, ⟨hz.1, by change a * z.2 = a * t; rw [hz.2]⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z.1, t), ⟨hz.1, rfl⟩, ?_⟩
      change c (z.1, a * t) = c z
      rw [← hz.2]
  have b0S : v '' (N.space ×ˢ {eps}) =
      c '' (N.space ×ˢ {if side then eps else -eps}) := by
    rw [etO]
    cases side <;> simp [a]
  have aom : v '' (N.space ×ˢ {(0 : ℝ)}) = S := by
    rw [etO, mul_zero]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have ht : z.2 = 0 := hz.2
      rw [show z = (z.1, 0) from Prod.ext rfl ht, hcenter ⟨z.1, hz.1⟩]
      exact (HB ⟨z.1, hz.1⟩).property
    · intro hx
      refine ⟨(((HB.symm ⟨x, hx⟩ : N.space) : E), 0),
        ⟨(HB.symm ⟨x, hx⟩).property, rfl⟩, ?_⟩
      rw [hcenter]
      exact congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩)
  have kF : v '' (N.space ×ˢ Icc 0 eps) =
      c '' (N.space ×ˢ (if side then Icc 0 eps else Icc (-eps) 0)) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨A z, ⟨hz.1, ?_⟩, rfl⟩
      change a * z.2 ∈ (if side then Icc 0 eps else Icc (-eps) 0)
      cases side <;> simp only [a, Bool.false_eq_true, ↓reduceIte, neg_mul,
        one_mul, mem_Icc] <;> constructor <;> linarith [hz.2.1, hz.2.2]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(z.1, a * z.2), ⟨hz.1, ?_⟩, ?_⟩
      · cases side <;> simp_all only [a, Bool.false_eq_true, ↓reduceIte,
          neg_mul, one_mul, mem_Icc] <;> constructor <;> linarith [hz.2.1, hz.2.2]
      · change c (z.1, a * (a * z.2)) = c z
        cases side <;> simp [a]
  have adq : D ∩ v '' (N.space ×ˢ Icc 0 eps) =
      v '' (N.space ×ˢ {eps}) := by
    apply Subset.antisymm
    · rintro x ⟨hxD, z, hz, rfl⟩
      have ht : z.2 = eps := le_antisymm hz.2.2 (le_of_not_gt (by
        intro hlt
        apply (hD hxD).2
        refine ⟨A z, ⟨hz.1, ?_⟩, rfl⟩
        change -eps < a * z.2 ∧ a * z.2 < eps
        cases side <;> simp only [a, Bool.false_eq_true, ↓reduceIte,
          neg_mul, one_mul] <;> constructor <;> linarith [hz.2.1]))
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · intro x hx
      refine ⟨ball.aoY (b0S.subset hx), ?_⟩
      apply image_mono (prod_mono Subset.rfl ?_) hx
      exact singleton_subset_iff.mpr ⟨oQ.le, le_rfl⟩
  have bv : adW e D (v '' (N.space ×ˢ {eps})) := b0S.symm ▸ ball
  obtain ⟨hball, hinterior⟩ := bv.mDC hcover lV N hN v hv iMj
    oQ cHe adq
  rw [kF, aom] at hball
  rw [kF] at hinterior
  refine ⟨hball, hinterior, union_subset (fun x hx => (hD hx).1) ?_⟩
  apply Subset.trans (image_mono (prod_mono Subset.rfl ?_)) aa9
  intro t ht
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at ht ⊢ <;>
    constructor <;> linarith [ht.1, ht.2]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "W3" => ((ℝ × ℝ) × ℝ)
private theorem aakG {y v : V3} {U : Set V3}
    (hU : IsOpen U) (hy : y ∈ U) :
    ∃ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap y v t ∈ U := by
  have hopen : IsOpen ((AffineMap.lineMap y v : ℝ → V3) ⁻¹' U) :=
    hU.preimage (lipschitzWith_lineMap y v).continuous
  have hzero : (0 : ℝ) ∈ (AffineMap.lineMap y v : ℝ → V3) ⁻¹' U := by
    simpa only [mem_preimage, AffineMap.lineMap_apply_zero] using hy
  obtain ⟨delta, hdelta, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := min (delta / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hdelta) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨t, ⟨ht, ht1⟩, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  exact (min_le_left _ _).trans_lt (half_lt_self hdelta)
theorem iLU
    (F : W3 ≃ᴬ[ℝ] V3) {p q y : V3} {V : Set V3}
    (hF : F 0 = y) (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ openSegment ℝ p q) (hpq : p ≠ q)
    (mJ : ∀ x ∈ V, x ∈ segment ℝ p q → (F.symm x).1 = 0) :
    (F.symm p).2 ≠ 0 ∧ (F.symm q).2 ≠ 0 := by
  have hy0 : F.symm y = 0 := by rw [← hF, F.symm_apply_apply]
  have hyp : y ≠ p := by
    intro h
    exact hpq (left_mem_openSegment_iff.mp (h ▸ hy))
  have hyq : y ≠ q := by
    intro h
    exact hpq (right_mem_openSegment_iff.mp (h ▸ hy))
  have each (v : V3) (hv : v ∈ segment ℝ p q) (hyv : y ≠ v) :
      (F.symm v).2 ≠ 0 := by
    intro aom
    obtain ⟨t, ht, htV⟩ := aakG (v := v) hV hyV
    let z := AffineMap.lineMap y v t
    have cSD : z ∈ segment ℝ p q :=
      (convex_segment p q).segment_subset (openSegment_subset_segment ℝ p q hy) hv
        (lineMap_mem_segment ℝ y v ⟨ht.1.le, ht.2.le⟩)
    have mCK : (F.symm z).1 = 0 := mJ z htV cSD
    have k06 : (F.symm z).2 = 0 := by
      change (F.symm.toAffineEquiv.toAffineMap (AffineMap.lineMap y v t)).2 = 0
      rw [AffineMap.apply_lineMap]
      change (AffineMap.lineMap (F.symm y) (F.symm v) t).2 = 0
      rw [hy0]
      simp [AffineMap.lineMap_apply_module, aom]
    have hzy : z = y := by
      apply F.symm.injective
      rw [hy0]
      exact Prod.ext mCK k06
    have aBR := AffineMap.lineMap_injective ℝ hyv
      (hzy.trans (AffineMap.lineMap_apply_zero y v).symm)
    exact ht.1.ne' aBR
  exact ⟨each p (left_mem_segment ℝ p q) hyp, each q (right_mem_segment ℝ p q) hyq⟩
theorem aakH
    (F : W3 ≃ᴬ[ℝ] V3) {p q w y : V3} {V : Set V3}
    (hF : F 0 = y) (hV : IsOpen V) (hyV : y ∈ V)
    (hy : y ∈ openSegment ℝ p q) (hpq : p ≠ q)
    (mJ : ∀ x ∈ V, x ∈ segment ℝ p q → (F.symm x).1 = 0)
    (hw : w ∉ affineSpan ℝ ({p, q} : Set V3)) :
    ∃ (z : V3) (r : ℝ), z ≠ y ∧ 0 < r ∧ r < dist y z ∧ Metric.ball y r ⊆ V ∧
      (convexHull ℝ (insert w ({p, q} : Set V3)) ∩ {x | (F.symm x).2 = 0}) ∩
          Metric.ball y r = AffineMap.lineMap y z '' Ico (0 : ℝ) (r / dist y z) ∧
      Topology.IsEmbedding (AffineMap.lineMap y z : ℝ → V3) ∧
      ∀ t ∈ Ico (0 : ℝ) (r / dist y z),
        AffineMap.lineMap y z t ∈ segment ℝ p q ↔ t = 0 := by
  let A : V3 →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap.comp
    F.symm.toAffineEquiv.toAffineMap
  have hyzero : A y = 0 := by
    change (F.symm y).2 = 0
    rw [← hF, F.symm_apply_apply]
    rfl
  have rP := iLU F hF hV hyV hy hpq mJ
  change A p ≠ 0 ∧ A q ≠ 0 at rP
  have hA (x : V3) : A x = (F.symm x).2 := rfl
  obtain ⟨t, ht, hty⟩ := (openSegment_eq_image_lineMap ℝ p q).symm ▸ hy
  have djW : (1 - t) * A p + t * A q = 0 := by
    rw [← hty, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hyzero
    exact hyzero
  have atY : (A p < 0 ∧ 0 < A q) ∨ (A q < 0 ∧ 0 < A p) := by
    rcases lt_or_gt_of_ne rP.1 with hp | hp
    · left
      refine ⟨hp, ?_⟩
      by_contra! hq
      have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hp
      have atw := mul_nonpos_of_nonneg_of_nonpos ht.1.le hq
      linarith
    · right
      refine ⟨?_, hp⟩
      by_contra! hq
      have hpos := mul_pos (sub_pos.mpr ht.2) hp
      have hnonneg := mul_nonneg ht.1.le hq
      linarith
  have hyl : y ∈ affineSpan ℝ ({p, q} : Set V3) := by
    apply convexHull_subset_affineSpan
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ p q hy
  rcases atY with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · have a0u := A.eBm (hp.trans hq).ne hyl hyzero
    simpa only [← a0u, hA] using A.qLb hp hq hw hV (a0u ▸ hyV)
  · have hyl' : y ∈ affineSpan ℝ ({q, p} : Set V3) := by rwa [pair_comm]
    have a0u := A.eBm (hq.trans hp).ne hyl' hyzero
    have hw' : w ∉ affineSpan ℝ ({q, p} : Set V3) := by rwa [pair_comm]
    simpa only [← a0u, hA, pair_comm q p, segment_symm ℝ q p] using
      A.qLb hq hp hw' hV (a0u ▸ hyV)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qLc
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (K : SimplicialComplex ℝ E) (g : E → X) (a : Finset E)
    (abp : ∀ i, apP e (S i) K g a) :
    apP e (⋃ i, S i) K g a := by
  intro y hy
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy.1
  obtain ⟨O, hO, iLV, hOi, _⟩ := eZ1 S sS hdis i
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, k9⟩ :=
    abp i y ⟨hyi, hy.2⟩
  let W := V ∩ (B.target ∩ B.symm ⁻¹' O)
  refine ⟨B, W, F, hB, hyB, hV.inter (B.isOpen_inter_preimage_symm hO),
    ⟨hyV, B.map_source hyB, ?_⟩, (fun z hz => hVB hz.1), hF, ?_, ?_, k9⟩
  · simpa only [mem_preimage, B.left_inv hyB] using iLV hyi
  · intro z hz
    have hmem : B.symm (F z) ∈ ⋃ j, S j ↔ B.symm (F z) ∈ S i := by
      constructor
      · intro h
        exact hOi.subset ⟨hz.2.2, h⟩
      · exact fun h => mem_iUnion.mpr ⟨i, h⟩
    exact hmem.trans (hFS z hz.1)
  · intro z hz
    exact hFL z hz.1
theorem apP.aakJ
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    {K : SimplicialComplex ℝ E} {g : E → X} {a : Finset E}
    (abp : apP e (⋃ i, S i) K g a) (i : κ) :
    apP e (S i) K g a := by
  intro y hy
  obtain ⟨O, hO, iLV, hOi, _⟩ := eZ1 S sS hdis i
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, k9⟩ :=
    abp y ⟨mem_iUnion.mpr ⟨i, hy.1⟩, hy.2⟩
  let W := V ∩ (B.target ∩ B.symm ⁻¹' O)
  refine ⟨B, W, F, hB, hyB, hV.inter (B.isOpen_inter_preimage_symm hO),
    ⟨hyV, B.map_source hyB, ?_⟩, (fun z hz => hVB hz.1), hF, ?_, ?_, k9⟩
  · simpa only [mem_preimage, B.left_inv hyB] using iLV hy.1
  · intro z hz
    have hmem : B.symm (F z) ∈ S i ↔ B.symm (F z) ∈ ⋃ j, S j := by
      constructor
      · exact fun h => mem_iUnion.mpr ⟨i, h⟩
      · intro h
        exact hOi.subset ⟨hz.2.2, h⟩
    exact hmem.trans (hFS z hz.1)
  · intro z hz
    exact hFL z hz.1
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.aakK
    {E X ι : Type*} [Qc E] [Qd ℝ E] [Qb X]
    {e : ι → Qa X V3} {S C : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {a : Finset E}
    (h : apP e S K g a) (G : X ≃ₜ X)
    (hC : IsClosed C)
    (kS : Disjoint C ((G '' S) ∩ (g '' convexHull ℝ (a : Set E))))
    (hG : EqOn G id Cᶜ) :
    apP e (G '' S) K g a := by
  have hmem (x : X) (hx : x ∉ C) : x ∈ G '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact G.injective (hyx.trans (hG hx).symm) ▸ hy
    · intro hxs
      exact ⟨x, hxs, hG hx⟩
  intro y hy
  have hyC : y ∉ C := fun hc => disjoint_left.mp kS hc hy
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, k9⟩ :=
    h y ⟨(hmem y hyC).mp hy.1, hy.2⟩
  let W := V ∩ (B.target ∩ B.symm ⁻¹' Cᶜ)
  refine ⟨B, W, F, hB, hyB,
    hV.inter (B.isOpen_inter_preimage_symm hC.isOpen_compl),
    ⟨hyV, B.mapsTo hyB, ?_⟩, (fun _ hz => hz.2.1), hF, ?_, ?_, k9⟩
  · change B.symm (B y) ∉ C
    simpa only [B.left_inv hyB] using hyC
  · intro z hz
    exact (hmem (B.symm (F z)) hz.2.2).trans (hFS z hz.1)
  · intro z hz
    exact hFL z hz.1
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
private theorem j3.aaG8
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {D W : Set X}
    (hD : Qf D) (heW : j3 e W)
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ B : Qa X V3,
        x ∈ B.source ∧ B x = 0 ∧
        (∀ i,(e i).symm.trans B ∈ jz V3) ∧
        (∀ y ∈ B.source,y ∈ frontier D ↔ B y 0 = 0) ∧
        ∀ y ∈ B.source,y ∈ frontier W ↔ B y 1 = 0) :
    ∃ K : Set X, Qf K ∧ j3 e K ∧ K ⊆ W ∧
      D ∩ K = D ∩ W ∧
      (∀ x ∈ D ∩ W,x ∈ frontier K ↔ x ∈ frontier W) ∧
      ∀ x ∈ frontier D ∩ frontier K,
        ∃ B : Qa X V3,
          x ∈ B.source ∧ B x = 0 ∧
          (∀ i,(e i).symm.trans B ∈ jz V3) ∧
          (∀ y ∈ B.source,y ∈ frontier D ↔ B y 0 = 0) ∧
          ∀ y ∈ B.source,y ∈ frontier K ↔ B y 1 = 0 := by
  obtain ⟨K,V,hK,heK,hNK,hKW,hV,hNV,_,_,cW,_⟩ :=
    heW.mJL (hD.inter_right heW.closed)
      inter_subset_right isOpen_univ (subset_univ _)
  have eXW : K ⊆ W := hKW.trans inter_subset_left
  have heq : D ∩ K = D ∩ W := Subset.antisymm
    (fun x hx => ⟨hx.1,eXW hx.2⟩) (fun x hx => ⟨hx.1,hNK hx⟩)
  have a80 (x : X) (hx : x ∈ V) : x ∈ frontier K ↔ x ∈ frontier W :=
    ⟨fun h => (cW.subset ⟨h,hx⟩).1,fun h => (cW.symm.subset ⟨h,hx⟩).1⟩
  refine ⟨K,hK,heK,eXW,heq,fun x hx => a80 x (hNV hx),?_⟩
  intro x hx
  have hxN : x ∈ D ∩ W :=
    ⟨hD.isClosed.frontier_subset hx.1,eXW (heK.closed.frontier_subset hx.2)⟩
  have hxV := hNV hxN
  obtain ⟨B,hxB,hB0,lV,hBD,hBW⟩ := mD x
    ⟨hx.1,(a80 x hxV).mp hx.2⟩
  refine ⟨B.restrOpen V hV,⟨hxB,hxV⟩,hB0,?_,?_,?_⟩
  · intro i
    exact (e i).blG B (lV i) hV
  · exact fun y hy => hBD y hy.1
  · exact fun y hy => (a80 y hy.2).trans (hBW y hy.1)
private theorem aaG9
    {X V α : Type*} [Qb X] [T2Space X]
    [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    {e : α → Qa X V3} {E N S : Set X}
    (hNE : N ⊆ E)
    (K L : SimplicialComplex ℝ V) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (F : X → V) (g : V → X)
    (hF : ∀ i,k7 (F ∘ (e i).symm) (e i).target)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hFN : MapsTo F N K.space) (hgN : MapsTo g K.space N)
    (hleft : ∀ x ∈ N,g (F x)=x)
    (c : V × ℝ → V) (hc : fF c (L.space ×ˢ I))
    (hci : InjOn c (L.space ×ˢ I)) (hcK : MapsTo c (L.space ×ˢ I) K.space)
    (hopen : IsOpen ((Subtype.val : K.space → V) ⁻¹' (c '' (L.space ×ˢ Ico 0 1))))
    (hbase : ∀ z ∈ K.space,g z ∈ frontier E → z ∈ c '' (L.space ×ˢ {(0 : ℝ)}))
    (hmark : ∀ z ∈ L.space ×ˢ I,g (c z) ∈ S ↔ g (c (z.1,0)) ∈ S)
    {d r : Set P2} (hd : c8 P2 d r)
    (q : P2 → X) (hq : e5 e q d) (hqi : InjOn q d)
    (hqN : q '' d ⊆ N) (hqS : q '' d ∩ S = q '' r) :
    ∃ k : P2 → X, e5 e k d ∧ InjOn k d ∧
      k '' d ⊆ interior E ∧ k '' d ∩ S = k '' r ∧
      ∃ H : C(I × d,E),
        (∀ z : d,(H (0,z) : X)=q z) ∧
        (∀ z : d,(H (1,z) : X)=k z) ∧
        ∀ (t : I) (z : d),(H (t,z) : X) ∈ S ↔ (z : P2) ∈ r := by
  obtain ⟨D,A,hA,hDK,aSe,G,hG0,hG1,_,_,aaHa⟩ :=
    dO.aaHb K L hK hL c hc hci hcK hopen
  have blO : g '' D ⊆ interior E := by
    rintro _ ⟨z,hz,rfl⟩
    have hgE : g z ∈ E := hNE (hgN (hDK hz))
    by_contra hnot
    obtain ⟨⟨w,t⟩,⟨hw,ht⟩,heq⟩ := hbase z (hDK hz) ⟨subset_closure hgE,hnot⟩
    have ht0 : t=0 := ht
    subst t
    have hh := (aSe (w,0) ⟨hw,by norm_num⟩).mp (heq.symm ▸ hz)
    norm_num at hh
  obtain ⟨a,ha,axv⟩ := hA
  have haD (z : V) (hz : z ∈ K.space) : a z ∈ D := axv ⟨z,hz⟩ ▸ (A ⟨z,hz⟩).property
  have hai : InjOn a K.space := by
    intro x hx y hy hh
    exact congrArg Subtype.val (A.injective (Subtype.ext
      ((axv ⟨x,hx⟩).trans (hh.trans (axv ⟨y,hy⟩).symm))))
  have hqF : MapsTo (F ∘ q) d K.space := fun z hz => hFN (hqN ⟨z,hz,rfl⟩)
  have mDK := hd
  obtain ⟨_,_,_,_,_,_,⟨_,⟨JJ,hJ,hJs,_⟩,_⟩,_⟩ := mDK
  have hFq : fF (F ∘ q) JJ.space :=
    (hJs.symm ▸ hq).aQN JJ hJ hF
  have haq := ha.comp hFq (fun z hz => hqF (hJs.subset hz))
  let k : P2 → X := g ∘ a ∘ F ∘ q
  have hk : e5 e k d := by
    rw [←hJs]
    exact hg.afH JJ hJ haq
      (fun z hz => hDK (haD _ (hqF (hJs.subset hz))))
  have hki : InjOn k d := by
    intro x hx y hy hh
    have hxy := hai (hqF hx) (hqF hy)
      (hgi (hDK (haD _ (hqF hx))) (hDK (haD _ (hqF hy))) hh)
    exact hqi hx hy ((hleft _ (hqN ⟨x,hx,rfl⟩)).symm.trans
      ((congrArg g hxy).trans (hleft _ (hqN ⟨y,hy,rfl⟩))))
  have hkE : k '' d ⊆ interior E := by
    rintro _ ⟨z,hz,rfl⟩
    exact blO ⟨a (F (q z)),haD _ (hqF hz),rfl⟩
  let qK : C(d,K.space) := ⟨fun z => ⟨F (q z),hqF z.property⟩,
    (hJs ▸ hFq.continuousOn).domRestrict.subtype_mk _⟩
  let H : C(I × d,E) := ⟨fun z =>
    ⟨g (G (z.1,qK z.2)),hNE (hgN (G (z.1,qK z.2)).property)⟩,
    (hg.continuousOn.comp_continuous
      (continuous_subtype_val.comp (G.continuous.comp
        (continuous_fst.prodMk (qK.continuous.comp continuous_snd))))
      (fun z => (G (z.1,qK z.2)).property)).subtype_mk _⟩
  have hH0 (z : d) : (H (0,z) : X)=q z := by
    change g (G (0,qK z))=q z
    rw [hG0]
    exact hleft _ (hqN ⟨z,z.property,rfl⟩)
  have hH1 (z : d) : (H (1,z) : X)=k z := by
    change g (G (1,qK z))=k z
    rw [hG1,axv]
    rfl
  have hqr (z : d) : q z ∈ S ↔ (z : P2) ∈ r := by
    constructor
    · intro hz
      obtain ⟨w,hw,hh⟩ := hqS.subset ⟨mem_image_of_mem q z.property,hz⟩
      exact hqi (hd.1 hw) z.property hh ▸ hw
    · intro hz
      exact (hqS.symm.subset ⟨z,hz,rfl⟩).2
  have hHm (t : I) (z : d) : (H (t,z) : X) ∈ S ↔ (z : P2) ∈ r := by
    have hh := aaHa (g ⁻¹' S) {w | g (c (w,0)) ∈ S} hmark t (qK z)
    change g (G (t,qK z)) ∈ S ↔ g (F (q z)) ∈ S at hh
    rw [hleft _ (hqN ⟨z,z.property,rfl⟩)] at hh
    exact hh.trans (hqr z)
  refine ⟨k,hk,hki,hkE,?_,H,hH0,hH1,hHm⟩
  apply Subset.antisymm
  · rintro x ⟨⟨z,hz,rfl⟩,hs⟩
    exact ⟨z,(hHm 1 ⟨z,hz⟩).mp ((hH1 ⟨z,hz⟩).symm ▸ hs),rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_image_of_mem k (hd.1 hz),(hH1 ⟨z,hd.1 hz⟩) ▸ (hHm 1 ⟨z,hd.1 hz⟩).mpr hz⟩
theorem aaDg
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {D W : Set X}
    (hD : Qf D) (heD : j3 e D) (heW : j3 e W)
    (heN : j3 e (D ∩ W))
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ B : Qa X V3,
        x ∈ B.source ∧ B x = 0 ∧
        (∀ i,(e i).symm.trans B ∈ jz V3) ∧
        (∀ y ∈ B.source,y ∈ frontier D ↔ B y 0 = 0) ∧
        ∀ y ∈ B.source,y ∈ frontier W ↔ B y 1 = 0)
    {d r : Set P2} (hd : c8 P2 d r)
    (q : P2 → X) (hq : e5 e q d) (hqi : InjOn q d)
    (hqN : q '' d ⊆ D ∩ W) (hqS : q '' d ∩ frontier W = q '' r) :
    ∃ k : P2 → X, e5 e k d ∧ InjOn k d ∧
      k '' d ⊆ interior D ∧ k '' d ∩ frontier W = k '' r ∧
      ∃ H : C(I × d,D),
        (∀ z : d,(H (0,z) : X)=q z) ∧
        (∀ z : d,(H (1,z) : X)=k z) ∧
        ∀ (t : I) (z : d),(H (t,z) : X) ∈ frontier W ↔ (z : P2) ∈ r := by
  classical
  obtain ⟨W',hW',kdf,hWW,iOW,jxB,g6Z⟩ :=
    heW.aaG8 hD mD
  obtain ⟨z,hz,_⟩ := hd.sdiff_nonempty
  have hne : (D ∪ W').Nonempty := ⟨q z,Or.inl (hqN ⟨z,hz,rfl⟩).1⟩
  obtain ⟨s,F,C,T,H,g,f,hC,hDC,hFc,hF,hTs,hM0,hM1,hM2,hM3,
      hHF,hgc,hg,abw,hgi,hleft,hright,hf,hfi,hfA,himage,hf0,hfW,hfD,iOX,mJM⟩ :=
    qTa hD heD hW' kdf hne g6Z
  let V := s → ℝ × V3
  let N := D ∩ W
  let inv : V → X := fun z => g z
  have hNC : N ⊆ C := fun x hx => interior_subset (hDC (Or.inl hx.1))
  have awv : InjOn F C := by
    intro x hx y hy hh
    exact (hleft x hx).symm.trans ((congrArg inv hh).trans (hleft y hy))
  obtain ⟨K,_,_,hK,_,_,hKs,_,_,_⟩ :=
    OpenPartialHomeomorph.egO e heN.cover hFc hF
      (hD.inter_right heW.closed) (awv.mono hNC) heN.halfspace
  have hKA : K.space ⊆ T.ambient.space := by
    rw [hKs,hTs]
    exact image_mono hNC
  have hFN : MapsTo F N K.space := fun x hx => hKs.symm.subset ⟨x,hx,rfl⟩
  have hgN : MapsTo inv K.space N := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hKs.subset hx
    change (g x : X) ∈ N
    rw [←hyx,hleft y (hNC hy)]
    exact hy
  have hgK : e5 e inv K.space := abw.restrict_finite K hK hKA
  have hmem (x : V) (hx : x ∈ T.ambient.space) : x ∈ K.space ↔ inv x ∈ N := by
    refine ⟨fun h => hgN h,fun h => ?_⟩
    exact hKs.symm.subset ⟨inv x,h,hright x hx⟩
  have hK0 : K.space ⊆ (T.marked 0).space := by
    intro x hx
    exact hM0.symm.subset ⟨inv x,(iOW.symm.subset (hgN hx)).2,hright x (hKA hx)⟩
  obtain ⟨O,hO,hSO,hON⟩ := T.qTb
  obtain ⟨A,hA,a53⟩ := hf.akI hfi
  have hsign : ∀ z ∈ (T.marked 2).space ×ˢ J,f z ∈ K.space ↔ 0 ≤ z.2 := by
    intro z hz
    rw [hmem _ (hfA hz)]
    constructor
    · exact fun h => (hfD z hz).mp h.1
    · exact fun h => ⟨(hfD z hz).mpr h,hWW (hfW z hz)⟩
  obtain ⟨δ,hδ,aqC,tO,hopen⟩ := aaHc
    ((T.marked 2).adC (T.aDd 2)) f hf.continuousOn
    A a53 hO (fun z hz => (hf0 z hz).symm ▸ hSO hz)
    (fun x hx => himage.symm.subset (hON ⟨hx.1,hK0 hx.2⟩)) hsign
  let scale : ℝ →ᴬ[ℝ] ℝ := δ • ContinuousAffineMap.id ℝ ℝ
  have hid : fF (id : V → V) (T.marked 2).space :=
    ⟨T.marked 2,T.aDd 2,rfl,
      (T.marked 2).wY (ContinuousAffineMap.id ℝ V)⟩
  obtain ⟨_,_,_,_,_,_,⟨_,⟨I0,hI0,hI0s,_⟩,_⟩,_⟩ :=
    aa2 (show (0 : ℝ)<1 by norm_num)
  have jg : fF scale I :=
    ⟨I0,hI0,hI0s,I0.wY scale⟩
  let c : V × ℝ → V := f ∘ Prod.map id scale
  have u7 (z : V × ℝ) (hz : z ∈ (T.marked 2).space ×ˢ I) :
      (z.1,δ*z.2) ∈ (T.marked 2).space ×ˢ J := by
    refine ⟨hz.1,?_,?_⟩
    · nlinarith [hz.2.1]
    · nlinarith [hz.2.2]
  have hc : fF c ((T.marked 2).space ×ˢ I) :=
    hf.comp (hid.prodMap jg) u7
  have hci : InjOn c ((T.marked 2).space ×ˢ I) := by
    intro z hz w hw hh
    have heq := hfi (u7 z hz) (u7 w hw) hh
    apply Prod.ext
    · simpa only using congrArg (fun x : V × ℝ => x.1) heq
    · exact mul_left_cancel₀ hδ.ne' (congrArg Prod.snd heq)
  have hcK : MapsTo c ((T.marked 2).space ×ˢ I) K.space :=
    fun z hz => (hsign _ (u7 z hz)).mpr (mul_nonneg hδ.le hz.2.1)
  have aa9 : c '' ((T.marked 2).space ×ˢ Ico 0 1) =
      f '' ((T.marked 2).space ×ˢ Ico 0 δ) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      exact ⟨(z,δ*t),⟨hz,mul_nonneg hδ.le ht.1,by nlinarith [ht.2]⟩,rfl⟩
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      refine ⟨(z,t/δ),⟨hz,div_nonneg ht.1 hδ.le,(div_lt_one hδ).mpr ht.2⟩,?_⟩
      change f (z,δ*(t/δ))=f (z,t)
      rw [mul_div_cancel₀ t hδ.ne']
  have hbase : ∀ z ∈ K.space,inv z ∈ frontier D →
      z ∈ c '' ((T.marked 2).space ×ˢ {(0 : ℝ)}) := by
    intro z hz hzD
    have hzL : z ∈ (T.marked 2).space :=
      hM2.symm.subset ⟨inv z,⟨hzD,(iOW.symm.subset (hgN hz)).2⟩,hright z (hKA hz)⟩
    refine ⟨(z,0),⟨hzL,rfl⟩,?_⟩
    change f (z,δ*0)=z
    rw [mul_zero,hf0 z hzL]
  have hmark : ∀ z ∈ (T.marked 2).space ×ˢ I,
      inv (c z) ∈ frontier W ↔ inv (c (z.1,0)) ∈ frontier W := by
    intro z hz
    have hz0 : (z.1,0) ∈ (T.marked 2).space ×ˢ I := ⟨hz.1,by norm_num⟩
    have bK1 : c (z.1,0)=z.1 := by
      change f (z.1,δ*0)=z.1
      rw [mul_zero,hf0 z.1 hz.1]
    rw [←jxB _ (hgN (hcK hz)),←jxB _ (hgN (hcK hz0))]
    rw [bK1]
    exact mJM _ (u7 z hz)
  exact aaG9 inter_subset_left K (T.marked 2) hK
    (T.aDd 2) F inv hF hgK (hgi.mono hKA) hFN hgN
    (fun x hx => hleft x (hNC hx)) c hc hci hcK (aa9.symm ▸ hopen)
    hbase hmark hd q hq hqi hqN hqS
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open dO.Annuli.ccZ
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aaF5
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {A U C Z : Set P2} {a b c d : P2} {f p : P2 → X} {j : V2 → X}
    {S N : Set X} (hN : IsClosed N)
    (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {a,b}) (hC : c8 ℝ C {a,b})
    (hUC : U ∩ C = {a,b}) (hab : a ≠ b)
    (hZ : c8 ℝ Z {c,d})
    (hf : e5 e f A) (hfi : InjOn f A)
    (hp : e5 e p Z) (hpi : InjOn p Z)
    (hj : e5 e j Disk) (hji : InjOn j Disk)
    (h0 : f a = p c) (h1 : f b = p d)
    (lW : j '' Rim = f '' U ∪ p '' Z)
    (hUZ : f '' U ∩ p '' Z = {f a,f b})
    (hAj : f '' A ∩ j '' Disk = f '' U)
    (hAS : f '' A ∩ S = f '' C) (hjS : j '' Disk ∩ S = p '' Z)
    (hAN : f '' A ⊆ N) (hjN : j '' Disk ⊆ frontier N)
    (hAF : f '' A ∩ frontier N = f '' U) :
    ∃ k : P2 → X, e5 e k whole ∧ InjOn k whole ∧
      k '' whole = f '' A ∪ j '' Disk ∧
      k '' frontier whole = f '' C ∪ p '' Z ∧
      k '' whole ⊆ N ∧ k '' whole ∩ S = k '' frontier whole ∧
      k '' whole ∩ frontier N = j '' Disk := by
  classical
  have hstd : c8 P2 Disk Rim :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hUA : U ⊆ A := subset_union_left.trans hA.1
  have hfU : e5 e f U := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hU
    exact hKs ▸ hf.restrict_finite K hK (hKs.subset.trans hUA)
  obtain ⟨JU,JZ,x,y,hJU,hJZ,hcover,hinter,hxy,hjU,hjZ,hx,hy⟩ :=
    aaEC he hstd hU hZ hj hji hfU
      (hfi.mono hUA) hp hpi hab h0 h1 lW hUZ
  let E : Bool → Type := Bool.rec P2 V2
  let nc : ∀ i : Bool, Qc (E i) := Bool.rec
    (motive := fun i => Qc (E i))
    (inferInstance : Qc P2) (inferInstance : Qc V2)
  let ns : ∀ i : Bool, @NormedSpace ℝ (E i) Real.normedField (nc i).toSeminormedAddCommGroup := Bool.rec
    (motive := fun i => @NormedSpace ℝ (E i) Real.normedField (nc i).toSeminormedAddCommGroup)
    (inferInstance : Qd ℝ P2) (inferInstance : Qd ℝ V2)
  let fd : ∀ i : Bool, @FiniteDimensional ℝ (E i) Real.instDivisionRing
      (nc i).toAddCommGroup (ns i).toModule := Bool.rec
    (motive := fun i => @FiniteDimensional ℝ (E i) Real.instDivisionRing
      (nc i).toAddCommGroup (ns i).toModule)
    (inferInstance : FiniteDimensional ℝ P2) (inferInstance : FiniteDimensional ℝ V2)
  let Ds : ∀ i, Set (E i) := Bool.rec (motive := fun i => Set (E i)) A Disk
  let Us : ∀ i, Set (E i) := Bool.rec (motive := fun i => Set (E i)) C JZ
  let Ws : ∀ i, Set (E i) := Bool.rec (motive := fun i => Set (E i)) U JU
  let as : ∀ i, E i := Bool.rec (motive := E) a x
  let bs : ∀ i, E i := Bool.rec (motive := E) b y
  let fs : ∀ i, E i → X := Bool.rec (motive := fun i => E i → X) f j
  have hDs (i : Bool) : @c8 P2 _ _ (E i) (nc i) (ns i)
      (Ds i) (Set.union (Us i) (Ws i)) := by
    cases i
    · change c8 P2 A (C ∪ U)
      rw [union_comm]
      exact hA
    · change c8 P2 Disk (JZ ∪ JU)
      rw [union_comm,hcover]
      exact hstd
  have hUs (i : Bool) : @c8 ℝ _ _ (E i) (nc i) (ns i)
      (Us i) (Set.insert (as i) (Set.singleton (bs i))) := by
    cases i
    · exact hC
    · exact hJZ
  have hWs (i : Bool) : @c8 ℝ _ _ (E i) (nc i) (ns i)
      (Ws i) (Set.insert (as i) (Set.singleton (bs i))) := by
    cases i
    · exact hU
    · exact hJU
  have hUW (i : Bool) : Set.inter (Us i) (Ws i) =
      Set.insert (as i) (Set.singleton (bs i)) := by
    cases i
    · exact (inter_comm _ _).trans hUC
    · exact (inter_comm _ _).trans hinter
  have habs (i : Bool) : as i ≠ bs i := by cases i; exact hab; exact hxy
  have hfs (i : Bool) : @e5 (E i) V3 X ι (nc i) (ns i) _ _ _
      e (fs i) (Ds i) := by
    cases i; exact hf; exact hj
  have hfis (i : Bool) : InjOn (fs i) (Ds i) := by cases i; exact hfi; exact hji
  obtain ⟨k,hk,hki,hke,kF,apy⟩ :=
    @aaG0 X ι E _ _ nc ns fd e he Ds Us Ws as bs fs
      hDs hUs hWs hUW habs hfs hfis hjU.symm hx.symm hy.symm hAj
  have himage : k '' whole = f '' A ∪ j '' Disk := by
    rw [←egN,image_union,kF false,kF true]
  have b3k : k '' frontier whole = f '' C ∪ p '' Z := by
    have aaG1 : frontier whole = (half false ∩ frontier whole) ∪
        (half true ∩ frontier whole) := by
      rw [←union_inter_distrib_right,egN]
      exact (inter_eq_right.mpr gR7.1).symm
    rw [aaG1,image_union,apy false,apy true]
    exact congrArg (fun T => f '' C ∪ T) hjZ
  refine ⟨k,hk,hki,himage,b3k,?_,?_,?_⟩
  · rw [himage]
    exact union_subset hAN (hjN.trans hN.frontier_subset)
  · rw [himage,union_inter_distrib_right,hAS,hjS,b3k]
  · rw [himage,union_inter_distrib_right,hAF,
      inter_eq_left.mpr hjN,union_eq_right.mpr]
    exact hAj.symm.subset.trans inter_subset_right
end PoincareMT.aY
end
section
set_option maxHeartbeats 1800000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem oG.aarC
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
          (M.ai9 N).space),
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
  obtain ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN, FP, FM,
    hFc, hF, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter,
    dtd, e0t, iM0, b3d, bGX, ac6⟩ :=
    s.aarD hR he hSR
  let : Fintype K.faces := hK.fintype
  let : Fintype P.faces := hP.fintype
  let : Fintype M.faces := hM.fintype
  let : Fintype N.faces := hN.fintype
  have hPK : P ≤ K := fun _ ha => hTK (hPT ha)
  have hMK : M ≤ K := fun _ ha => hTK (hMT ha)
  have iM1 := cLI P (by simp)
  have kcJ := cLI M (by simp)
  have hcard (a : Finset (t → ℝ × V3)) (ha : a ∈ N.faces) : a.card ≤ 3 := by
    obtain ⟨b, _, hab, hbc⟩ := dtd a ha
    simpa only [hbc] using Finset.card_le_card hab
  have abz : ∀ a ∈ N.faces, a.card = 2 →
      c8 ℝ (P.aaQ a).space (N.aaQ a).space ∧
      c8 ℝ (M.aaQ a).space (N.aaQ a).space := by
    intro u hu huc
    obtain ⟨p, hpu⟩ := N.nonempty_of_mem_faces hu
    let pN : N.vertices := ⟨p, N.ala hu hpu⟩
    obtain ⟨_, _, _, hf, hinj, _, hint, oq, _, _, dej, dXE, _⟩ := ac6 pN
    have hcover : ∀ b ∈ (K.jZ p).faces, b ∈ P.faces ∨ b ∈ M.faces := by
      intro b hb
      exact q7 b (hTf.symm.subset (mem_iUnion.mpr ⟨pN, hb⟩))
    have hpos := K.qN8 N P M hK hPK hMK
      hNP hNM iM1 iM0 hcard hu huc (e0t u hu huc) hpu
      hf hinj hint dej dXE (fun z hz => (oq z hz).1) hcover
    let a : V3 ≃L[ℝ] V3 := ContinuousLinearEquiv.neg ℝ
    let f : (t → ℝ × V3) → V3 := fun z => a (B pN (g z))
    have hfneg : (K.jZ p).n9 f :=
      hf.postcomp a.toContinuousAffineEquiv.toContinuousAffineMap
    have iM2 : InjOn f (K.jZ p).space := fun _ hx _ hy h =>
      hinj hx hy (a.injective h)
    have e0u : f p ∈ interior (f '' (K.jZ p).space) := by
      change a (B pN (g p)) ∈
        interior ((a ∘ (fun z => B pN (g z))) '' (K.jZ p).space)
      rw [image_comp]
      change a.toHomeomorph (B pN (g p)) ∈
        interior (a.toHomeomorph '' ((fun z => B pN (g z)) '' (K.jZ p).space))
      rw [← a.toHomeomorph.image_interior]
      exact mem_image_of_mem _ hint
    have iM3 : (M.jZ p).space =
        (K.jZ p).space ∩ {z | 0 ≤ f z 0} := by
      change (M.jZ p).space =
        (K.jZ p).space ∩ {z | 0 ≤ -((B pN (g z)) 0)}
      simpa only [neg_nonneg] using dXE
    have aarE : (P.jZ p).space =
        (K.jZ p).space ∩ {z | f z 0 ≤ 0} := by
      change (P.jZ p).space =
        (K.jZ p).space ∩ {z | -((B pN (g z)) 0) ≤ 0}
      simpa only [neg_nonpos] using dej
    have mEC (z : t → ℝ × V3) (hz : z ∈ (K.jZ p).space) :
        z ∈ N.space ↔ f z 0 = 0 := by
      change z ∈ N.space ↔ -((B pN (g z)) 0) = 0
      simpa only [neg_eq_zero] using (oq z hz).1
    have hneg := K.qN8 N M P hK hMK hPK
      hNM hNP kcJ b3d hcard hu huc (e0t u hu huc) hpu
      hfneg iM2 e0u iM3 aarE mEC (fun b hb => (hcover b hb).symm)
    exact ⟨hpos, hneg⟩
  obtain ⟨EP⟩ := FP.mED hNP hcard iM1 e0t
    (fun a ha hac => (abz a ha hac).1)
  obtain ⟨EM⟩ := FM.mED hNM hcard kcJ e0t
    (fun a ha hac => (abz a ha hac).2)
  have en9 : ∀ p : N.vertices,
      Nonempty (SimplicialComplex.cD2 P N p) ∧
      Nonempty (SimplicialComplex.cD2 M N p) := by
    intro p
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbP, hbM⟩ := ac6 p
    exact ⟨hbP, hbM⟩
  obtain ⟨VP⟩ := EP.mEE hNP hcard iM1 (fun p => (en9 p).1)
  obtain ⟨VM⟩ := EM.mEE hNM hcard kcJ (fun p => (en9 p).2)
  obtain ⟨CP, hCP, hCP0, hCPb, hCPv⟩ := VP.mEF iM1
  obtain ⟨CM, hCM, hCM0, hCMb, hCMv⟩ := VM.mEF kcJ
  exact ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN,
    FP, FM, EP, EM, VP, VM, CP, CM, hCP, hCM,
    (fun x hx => ⟨hCP0 x hx, hCM0 x hx⟩), (fun x => ⟨hCPb x, hCMb x⟩),
    (fun p x => ⟨hCPv p x, hCMv p x⟩),
    hFc, hF, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter,
    dtd, e0t, iM0, b3d, bGX, ac6⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.qPF
    {E X ι : Type*} [Qc E] [Qd ℝ E] [Qb X]
    {e : ι → Qa X V3} {S S₀ S₁ C : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {a : Finset E}
    (h : apP e S K g a)
    (hC : IsClosed C) (abZ : IsClosed S₁) (hdis : Disjoint S₀ S₁)
    (fs4 : Disjoint C (g '' convexHull ℝ (a : Set E)))
    (abY : (S₀ ∪ S₁) \ C = S \ C) :
    apP e S₀ K g a := by
  have hmem {x : X} (hxC : x ∉ C) (bcD : x ∉ S₁) :
      x ∈ S₀ ↔ x ∈ S := by
    have hx := Set.ext_iff.mp abY x
    simpa only [mem_sdiff, mem_union, hxC, bcD, or_false, not_false_eq_true,
      and_true] using hx
  intro y hy
  have hyC : y ∉ C := fun hc => disjoint_left.mp fs4 hc hy.2
  have b7s : y ∉ S₁ := disjoint_left.mp hdis hy.1
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, k9⟩ :=
    h y ⟨(hmem hyC b7s).mp hy.1, hy.2⟩
  let U := Cᶜ ∩ S₁ᶜ
  have hU : IsOpen U := hC.isOpen_compl.inter abZ.isOpen_compl
  let W := V ∩ (B.target ∩ B.symm ⁻¹' U)
  refine ⟨B, W, F, hB, hyB,
    hV.inter (B.isOpen_inter_preimage_symm hU),
    ⟨hyV, B.mapsTo hyB, ?_⟩, (fun _ hz => hz.2.1), hF, ?_, ?_, k9⟩
  · change B.symm (B y) ∈ U
    simpa only [B.left_inv hyB] using (show y ∈ U from ⟨hyC, b7s⟩)
  · intro z hz
    exact (hmem hz.2.2.1 hz.2.2.2).trans (hFS z hz.1)
  · intro z hz
    exact hFL z hz.1
theorem apP.qOp
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S S₀ S₁ C : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {a : Finset E}
    (h : apP e S K g a)
    (hC : IsClosed C) (hS₀ : Qf S₀) (hS₁ : Qf S₁)
    (hdis : Disjoint S₀ S₁)
    (fs4 : Disjoint C (g '' convexHull ℝ (a : Set E)))
    (abY : (S₀ ∪ S₁) \ C = S \ C) :
    apP e S₀ K g a ∧
      apP e S₁ K g a := by
  refine ⟨h.qPF hC hS₁.isClosed hdis fs4 abY,
    h.qPF hC hS₀.isClosed hdis.symm fs4 ?_⟩
  simpa only [union_comm S₁ S₀] using abY
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (0 : ℝ) (1/8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7/8) 1
local notation "D" => (norm : V3 → ℝ) ⁻¹' Icc (29/32) (31/32)
local notation "Small" => Icc (-(1/32 : ℝ)) (1/32)
theorem aar5
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} (c : V3 × ℝ → X)
    (hc : e5 e c (Sphere ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (Sphere ×ˢ Icc (-1 : ℝ) 1))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ F : X ≃ₜ X,
      EqOn F id (c '' (Sphere ×ˢ Icc (-δ/2) (δ/2)))ᶜ ∧
      F '' (c '' (Sphere ×ˢ Icc (-δ/2) (δ/2))) = c '' (Sphere ×ˢ Icc (-δ/2) (δ/2)) ∧
      (∀ z ∈ Sphere ×ˢ Icc (-δ/2) (δ/2),
        F (c z) = c (z.1,if z.2 ≤ 0 then (3*z.2+δ/2)/2 else (z.2+δ/2)/2)) ∧
      (∀ x ∈ Sphere, F (c (x,0)) = c (x,δ/4)) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
  obtain ⟨Q,f,hQ,clL,hf,hfi,_,hfv⟩ := aar6 c hc hci hδ hδ1
  obtain ⟨P,H,_,hH,hDT,hfix,hPv,aJy⟩ := aar7 Q hQ clL
  have ctR : Qf T := by
    have hT : T = closedBall (0 : V3) 1 ∩ (ball (0 : V3) (7/8))ᶜ := by
      ext x
      simp only [mem_preimage,mem_Icc,mem_inter_iff,mem_compl_iff,
        mem_closedBall,mem_ball,dist_zero_right,not_lt]
      tauto
    rw [hT]
    exact (isCompact_closedBall (0 : V3) 1).inter_right isOpen_ball.isClosed_compl
  obtain ⟨F,aos,arE,bhU,yI,aEm⟩ :=
    aar8 ctR hf hfi he H hH hDT hfix
  have jU (z : (Sphere ×ˢ Small : Set (V3 × ℝ))) :
      f (P z) = c ((z : V3 × ℝ).1,16*δ*(z : V3 × ℝ).2) := by
    rw [hPv,hfv]
    congr 1
    apply Prod.ext
    · rfl
    · ring
  have himage : f '' D = c '' (Sphere ×ˢ Icc (-δ/2) (δ/2)) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      let z := P.symm ⟨x,hx⟩
      have hz : f x = c ((z : V3 × ℝ).1,16*δ*(z : V3 × ℝ).2) := by
        simpa only [z,P.apply_symm_apply] using jU z
      refine ⟨((z : V3 × ℝ).1,16*δ*(z : V3 × ℝ).2),⟨z.property.1,?_,?_⟩,hz.symm⟩ <;>
        nlinarith [z.property.2.1,z.property.2.2]
    · rintro _ ⟨z,hz,rfl⟩
      let u := z.2/(16*δ)
      have hu : u ∈ Small := by
        constructor
        · apply (le_div_iff₀ (by positivity : 0 < 16*δ)).mpr
          nlinarith [hz.2.1]
        · apply (div_le_iff₀ (by positivity : 0 < 16*δ)).mpr
          nlinarith [hz.2.2]
      refine ⟨P ⟨(z.1,u),hz.1,hu⟩,(P ⟨(z.1,u),hz.1,hu⟩).property,?_⟩
      rw [jU]
      have ht : 16*δ*u = z.2 := by dsimp [u]; field_simp
      simpa only [ht]
  have aar (z : V3 × ℝ) (hz : z ∈ Sphere ×ˢ Icc (-δ/2) (δ/2)) :
      F (c z) = c (z.1,if z.2 ≤ 0 then (3*z.2+δ/2)/2 else (z.2+δ/2)/2) := by
    let u := z.2/(16*δ)
    have hu : u ∈ Small := by
      constructor
      · apply (le_div_iff₀ (by positivity : 0 < 16*δ)).mpr
        nlinarith [hz.2.1]
      · apply (div_le_iff₀ (by positivity : 0 < 16*δ)).mpr
        nlinarith [hz.2.2]
    let y : (Sphere ×ˢ Small : Set (V3 × ℝ)) := ⟨(z.1,u),hz.1,hu⟩
    have ht : 16*δ*u = z.2 := by dsimp [u]; field_simp
    have hfy : f (P y) = c z := by simpa only [y,ht] using jU y
    rw [←hfy,aos]
    let w := P.symm (H (P y))
    have hfw : f (H (P y)) = c ((w : V3 × ℝ).1,16*δ*(w : V3 × ℝ).2) := by
      simpa only [w,P.apply_symm_apply] using jU w
    rw [hfw]
    obtain ⟨eUq,chQ⟩ := aJy y
    change (w : V3 × ℝ).1 = z.1 at eUq
    change (w : V3 × ℝ).2 = if u ≤ 0 then (3*u+1/32)/2 else (u+1/32)/2 at chQ
    rw [eUq,chQ]
    congr 1
    apply Prod.ext
    · rfl
    · by_cases hz0 : z.2 ≤ 0
      · have hu0 : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz0 (by positivity)
        rw [if_pos hu0,if_pos hz0]
        nlinarith [ht]
      · have hu0 : ¬u ≤ 0 := by intro h; apply hz0; nlinarith [ht]
        rw [if_neg hu0,if_neg hz0]
        nlinarith [ht]
  refine ⟨F,himage ▸ arE,?_,aar,?_,yI,aEm⟩
  · simpa only [himage] using bhU
  · intro x hx
    have h := aar (x,0) ⟨hx,by constructor <;> linarith⟩
    have ht : (if (0 : ℝ) ≤ 0 then (3*0+δ/2)/2 else (0+δ/2)/2) = δ/4 := by
      rw [if_pos le_rfl]
      ring
    exact h.trans (congrArg (fun u => c (x,u)) ht)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatn
    {E X ι κ : Type*} [Qc E] [Qd ℝ E] [Qi E]
    [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {Z : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : E → X) (hgc : Qg g K.space) (hgi : InjOn g K.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (p q : E) (hpq : p ≠ q) (cwk : ({p, q} : Finset E) ∈ K.faces)
    (iMo : ({p, q} : Finset E) ∉ M.faces) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ Disjoint C (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 → a ≠ {p, q} →
        Disjoint C (g '' convexHull ℝ (a : Set E))) ∧
      EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (G '' S i)) ∧
      ((G '' (⋃ i, S i)) ∩ (g '' segment ℝ p q)).Finite ∧
      apP e (G '' (⋃ i, S i)) K g {p, q} := by
  classical
  obtain ⟨B, hB, hsource, hne, apA, aar, k9⟩ :=
    K.qPz g hgi e ac6 p q hpq cwk
  obtain ⟨U, hU, mJ, hUZ, hUV, hUE⟩ :=
    K.qME M hK hMK g hgc hgi Z hZ hmark p q hpq cwk iMo
  have hpB := hsource (left_mem_segment ℝ p q)
  have hqB := hsource (right_mem_segment ℝ p q)
  have hpv : g p ∈ g '' K.vertices :=
    mem_image_of_mem g (K.ala cwk (Finset.mem_insert_self _ _))
  have hqv : g q ∈ g '' K.vertices :=
    mem_image_of_mem g (K.ala cwk (by simp))
  have hpS : B.symm (B (g p)) ∉ (⋃ i, S i) := by
    rw [B.left_inv hpB]
    exact fun hs => disjoint_left.mp hSV hs hpv
  have hqS : B.symm (B (g q)) ∉ (⋃ i, S i) := by
    rw [B.left_inv hqB]
    exact fun hs => disjoint_left.mp hSV hs hqv
  have c0h (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      B.symm (AffineMap.lineMap (B (g p)) (B (g q)) t) ∈ U := by
    rw [(apA t ⟨ht.1.le, ht.2.le⟩).2]
    exact mJ (lineMap_mem_openSegment ℝ p q ht)
  obtain ⟨G, C, hC, hCU, hG, anu, apS, a4l, hfinite, abp⟩ :=
    aaui S sS hdis hcover he B hB hU (B (g p)) (B (g q)) hne
      (fun t ht => (apA t ht).1) hpS hqS c0h
  have ego : segment ℝ (B (g p)) (B (g q)) ⊆ B.target := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact (apA t ht).1
  have mGF (x : V3) (hx : x ∈ B.target) :
      B.symm x ∈ g '' segment ℝ p q ↔ x ∈ segment ℝ (B (g p)) (B (g q)) := by
    rw [← aar]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (B.symm.injOn (ego hy) hx heq) ▸ hy
    · intro aPP
      exact mem_image_of_mem B.symm aPP
  refine ⟨G, C, hC, hUZ.mono_left hCU, hUV.mono_left hCU,
    (fun a ha hc hne => (hUE a ha hc hne).mono_left hCU),
    hG, anu, apS, a4l, ?_, ?_⟩
  · simpa only [aar] using hfinite
  · intro y hy
    simp only [Finset.coe_pair, convexHull_pair] at hy
    obtain ⟨x, hxe, hxy⟩ := aar.symm.subset hy.2
    have hxS : B.symm x ∈ G '' (⋃ i, S i) := hxy.symm ▸ hy.1
    obtain ⟨V, F, hV, hxV, hVB, hF, hFS, hFL⟩ := abp x hxe hxS
    have hyB : y ∈ B.source := hxy ▸ B.map_target (ego hxe)
    have hBy : B y = x := by rw [← hxy, B.right_inv (ego hxe)]
    refine ⟨B, V, F, hB, hyB, hV, hBy.symm ▸ hxV, hVB,
      hF.trans hBy.symm, hFS, ?_, k9⟩
    intro z hz
    simpa only [Finset.coe_pair, convexHull_pair] using
      (mGF (F z) (hVB hz)).trans (hFL z hz)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatm
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {Z : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hZ : IsClosed Z) (hSZ : Disjoint (⋃ i, S i) Z) (V : Finset X) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (F '' S i)) ∧ Disjoint (F '' (⋃ i, S i)) (V : Set X) := by
  classical
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he i j
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl X, ∅, isCompact_empty, by simp, ?_,
      hid, hid, ?_, ?_⟩
    · intro x _
      rfl
    · exact ⟨fun i => Classical.choice ((sS i).cDU (Homeomorph.refl X) hcover hid)⟩
    · simp
  | @insert p V hpV ih =>
    obtain ⟨F, C, hC, hCZ, ayo, akw, auc, ⟨sF⟩, hFV⟩ := ih
    by_cases hpS : p ∈ F '' (⋃ i, S i)
    · have hpZ : p ∉ Z := by
        intro hpZ
        obtain ⟨x, hx, hxp⟩ := hpS
        have hpC : p ∉ C := fun h => disjoint_left.mp hCZ h hpZ
        have hFp : F p = p := ayo hpC
        have fFK : x = p := F.injective (hxp.trans hFp.symm)
        exact disjoint_left.mp hSZ (fFK ▸ hx) hpZ
      let U : Set X := Zᶜ ∩ (V : Set X)ᶜ
      have hU : IsOpen U := hZ.isOpen_compl.inter V.finite_toSet.isClosed.isOpen_compl
      have hpU : p ∈ U := ⟨hpZ, hpV⟩
      obtain ⟨G, D, hD, hDU, anQ, anu, apS, hSG, hpG⟩ :=
        aatu (fun i => F '' S i) sF
          (by
            intro i j hij
            apply disjoint_left.mpr
            rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
            exact disjoint_left.mp (hdis hij) ha (F.injective (hbx.trans hax.symm) ▸ hb))
          hcover he hU hpU
      have hDZ : Disjoint D Z := disjoint_left.mpr fun x hx hz => (hDU hx).1 hz
      have nT (x : X) (hx : x ∈ (V : Set X)) : G x = x :=
        anQ (fun h => (hDU h).2 hx)
      have hPL := b3b e hcover F G akw anu
      have hinv := b3b e hcover G.symm F.symm apS auc
      have himage : (F.trans G) '' (⋃ i, S i) = G '' (F '' (⋃ i, S i)) := by
        rw [image_image]
        rfl
      refine ⟨F.trans G, C ∪ D, hC.union hD, disjoint_union_left.mpr ⟨hCZ, hDZ⟩,
        ?_, hPL, hinv, ?_, ?_⟩
      · intro x hx
        change G (F x) = x
        rw [ayo (fun h => hx (Or.inl h))]
        exact anQ (fun h => hx (Or.inr h))
      · exact ⟨fun i => Classical.choice ((sS i).cDU (F.trans G) hcover hPL)⟩
      · apply disjoint_left.mpr
        intro x hx hxV
        rcases Finset.mem_insert.mp hxV with hxp | hxV
        · apply hpG
          rw [← image_iUnion]
          exact hxp ▸ himage.subset hx
        · obtain ⟨y, hy, hxy⟩ := hx
          have hFy : F y = x := G.injective (hxy.trans (nT x hxV).symm)
          exact disjoint_left.mp hFV ⟨y, hy, hFy⟩ hxV
    · refine ⟨F, C, hC, hCZ, ayo, akw, auc, ⟨sF⟩, ?_⟩
      apply disjoint_left.mpr
      intro x hx hxV
      rcases Finset.mem_insert.mp hxV with hxp | hxV
      · exact hpS (hxp ▸ hx)
      · exact disjoint_left.mp hFV hx hxV
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aavA
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qi E] [Qb X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X)
    {Z : Set X} (hSZ : Disjoint (⋃ i, S i) Z)
    (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (S i) K g a) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      Nonempty (∀ i, oG e (F '' S i)) ∧
      IsOpen W ∧ Z ∪ g '' K.vertices ⊆ W ∧ EqOn F id W ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (Pairwise fun i j => Disjoint (F '' S i) (F '' S j)) ∧
      Disjoint (F '' (⋃ i, S i)) Z ∧
      Disjoint (F '' (⋃ i, S i)) (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (F '' S i) K g a) ∧
      (((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).Finite) ∧
      ∀ (G : X ≃ₜ X) (V : Set X),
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
          (G '' (⋃ i, S i))).ncard := by
  classical
  let admissible (F : X ≃ₜ X) : Prop :=
    (∃ W : Set X, IsOpen W ∧ Z ∪ g '' K.vertices ⊆ W ∧ EqOn F id W) ∧
    (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) ∧
    (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) ∧
    (∀ a ∈ K.faces, a.card = 2 →
      ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
    (∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (F '' S i) K g a)
  let count (F : X ≃ₜ X) : ℕ :=
    ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
      (F '' (⋃ i, S i))).ncard
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he i j
  have aro : admissible (Homeomorph.refl X) := by
    refine ⟨⟨univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩, hid, hid, ?_, ?_⟩
    · simpa only [Homeomorph.refl_apply, id_eq, image_id'] using alO
    · simpa only [Homeomorph.refl_apply, id_eq, image_id'] using k9
  have hex : ∃ n : ℕ, ∃ F : X ≃ₜ X, admissible F ∧ count F = n :=
    ⟨count (Homeomorph.refl X), Homeomorph.refl X, aro, rfl⟩
  obtain ⟨F, hF, hcount⟩ := Nat.find_spec hex
  obtain ⟨⟨W, hW, hmarks, hfix⟩, akw, auc, gRw, iNM⟩ := hF
  have hsF : Nonempty (∀ i, oG e (F '' S i)) :=
    ⟨fun i => Classical.choice ((sS i).cDU F hcover akw)⟩
  have f6j : Pairwise fun i j => Disjoint (F '' S i) (F '' S j) := by
    intro i j hij
    exact (hdis hij).image F.injective.injOn (subset_univ _) (subset_univ _)
  have auI : Disjoint (F '' (⋃ i, S i)) (Z ∪ g '' K.vertices) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ cD9
    have hyx' : y = x := F.injective (hyx.trans (hfix (hmarks cD9)).symm)
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨hSZ, hSV⟩) (hyx' ▸ hy) cD9
  have aavB :
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).Finite := by
    let := K.bwK hK 2
    rw [iUnion_inter]
    apply Set.finite_iUnion
    intro a
    simpa only [inter_comm] using gRw a.1 a.2.1 a.2.2
  refine ⟨F, W, hsF, hW, hmarks, hfix, akw, auc, f6j,
    auI.mono_right subset_union_left, auI.mono_right subset_union_right,
    gRw, iNM, aavB, ?_⟩
  intro G V hV iNx c3T anu apS iNy iNz
  have hG : admissible G :=
    ⟨⟨V, hV, iNx, c3T⟩, anu, apS, iNy, iNz⟩
  change count F ≤ count G
  rw [hcount]
  exact Nat.find_min' hex ⟨G, hG, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem aaSu
    {X : Type*} [Qb X]
    {D E S R r O : Set X} (hD : IsClosed D) (hE : IsClosed E)
    (hconn : IsPreconnected D) (oL : D ∪ E = S) (hinter : D ∩ E = r)
    (bx9 : r ⊆ frontier R) (hDO : D ∩ O ⊆ R)
    {p : X} (hp : p ∈ D \ r) (hpO : p ∉ O)
    (H : X ≃ₜ X) (hfix : EqOn H id Oᶜ)
    (hS : ∀ x, H x ∈ S ↔ x ∈ S)
    (hin : ∀ x ∈ R, H x ∈ interior R ∨ H x = x)
    (eCr : H '' r ⊆ interior R) : H '' D ⊆ D \ r := by
  have kO : Disjoint (H '' D) r := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ hzr
    have bi6 : H x ∉ interior R := (bx9 hzr).2
    by_cases xQ : x ∈ O
    · rcases hin x (hDO ⟨hx,xQ⟩) with hi | hf
      · exact bi6 hi
      · exact bi6 (eCr ⟨x,hf ▸ hzr,rfl⟩)
    · have hf : H x = x := hfix xQ
      exact bi6 (eCr ⟨x,hf ▸ hzr,rfl⟩)
  have hHD : IsPreconnected (H '' D) := hconn.image _ H.continuous.continuousOn
  have hcov : H '' D ⊆ D ∪ E := by
    rintro _ ⟨x,hx,rfl⟩
    exact oL.symm.subset ((hS x).mpr (oL.subset (Or.inl hx)))
  have bM6 : H p = p := hfix hpO
  have hpHD : p ∈ H '' D := ⟨p,hp.1,bM6⟩
  have hpE : p ∉ E := fun h => hp.2 (hinter.subset ⟨hp.1,h⟩)
  intro z hz
  refine ⟨?_,fun hr => disjoint_left.mp kO hz hr⟩
  by_contra hzD
  have hcover : H '' D ⊆ Eᶜ ∪ Dᶜ := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact Or.inr (fun hxD => disjoint_left.mp kO hx (hinter.subset ⟨hxD,hxE⟩))
    · exact Or.inl hxE
  obtain ⟨x,hx,hxE,hxD⟩ := hHD Eᶜ Dᶜ hE.isOpen_compl hD.isOpen_compl hcover
    ⟨p,hpHD,hpE⟩ ⟨z,hz,hzD⟩
  exact (hcov hx).elim hxD hxE
theorem aaSw
    {X : Type*} [Qb X] [T2Space X]
    {f : (ℝ × ℝ) → X} (hf : Qg f (closedBall (0 : ℝ × ℝ) 1))
    (hfi : InjOn f (closedBall (0 : ℝ × ℝ) 1))
    {E S R V : Set X} (hE : IsClosed E)
    (oL : (f '' closedBall (0 : ℝ × ℝ) 1) ∪ E = S)
    (hinter : (f '' closedBall (0 : ℝ × ℝ) 1) ∩ E = f '' sphere (0 : ℝ × ℝ) 1)
    (bx9 : f '' sphere (0 : ℝ × ℝ) 1 ⊆ frontier R)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (cax : f '' {x : ℝ × ℝ | ‖x‖ ∈ Icc a 1} ⊆ R)
    (hV : IsOpen V) (hrV : f '' sphere (0 : ℝ × ℝ) 1 ⊆ V) :
    ∃ O : Set X, IsOpen O ∧ f '' sphere (0 : ℝ × ℝ) 1 ⊆ O ∧ O ⊆ V ∧
      Disjoint O (f '' closedBall (0 : ℝ × ℝ) a) ∧
      ∀ H : X ≃ₜ X, EqOn H id Oᶜ → (∀ x, H x ∈ S ↔ x ∈ S) →
        (∀ x ∈ R, H x ∈ interior R ∨ H x = x) →
        H '' (f '' sphere (0 : ℝ × ℝ) 1) ⊆ interior R →
        H '' (f '' closedBall (0 : ℝ × ℝ) 1) ⊆
          (f '' closedBall (0 : ℝ × ℝ) 1) \ (f '' sphere (0 : ℝ × ℝ) 1) := by
  let core := f '' closedBall (0 : ℝ × ℝ) a
  have haD : closedBall (0 : ℝ × ℝ) a ⊆ closedBall (0 : ℝ × ℝ) 1 :=
    closedBall_subset_closedBall ha1.le
  have lP : IsClosed core :=
    ((isCompact_closedBall (0 : ℝ × ℝ) a).image_of_continuousOn (hf.mono haD)).isClosed
  let O := V ∩ coreᶜ
  have hO : IsOpen O := hV.inter lP.isOpen_compl
  have hrO : f '' sphere (0 : ℝ × ℝ) 1 ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hrV ⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,hyx⟩
    have hyx' := hfi (haD hy) (sphere_subset_closedBall hx) hyx
    have hb := mem_closedBall_zero_iff.mp hy
    rw [hyx',mem_sphere_zero_iff_norm.mp hx] at hb
    exact (not_le_of_gt ha1) hb
  refine ⟨O,hO,hrO,inter_subset_left,disjoint_left.mpr (fun _ hO hc => hO.2 hc),?_⟩
  intro H hfix hS hin eCr
  have hD : IsClosed (f '' closedBall (0 : ℝ × ℝ) 1) :=
    ((isCompact_closedBall (0 : ℝ × ℝ) 1).image_of_continuousOn hf).isClosed
  have hconn : IsPreconnected (f '' closedBall (0 : ℝ × ℝ) 1) :=
    (convex_closedBall (0 : ℝ × ℝ) 1).isPreconnected.image _ hf
  have hDO : (f '' closedBall (0 : ℝ × ℝ) 1) ∩ O ⊆ R := by
    rintro _ ⟨⟨x,hx,rfl⟩,xQ⟩
    apply cax
    refine ⟨x,⟨?_,mem_closedBall_zero_iff.mp hx⟩,rfl⟩
    by_contra! hlt
    exact xQ.2 ⟨x,mem_closedBall_zero_iff.mpr hlt.le,rfl⟩
  have hzero : (0 : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) 1 := by simp
  have hp : f 0 ∈ (f '' closedBall (0 : ℝ × ℝ) 1) \ (f '' sphere (0 : ℝ × ℝ) 1) := by
    refine ⟨mem_image_of_mem f hzero,?_⟩
    rintro ⟨x,hx,hx0⟩
    have hx0' := hfi (sphere_subset_closedBall hx) hzero hx0
    simp [hx0'] at hx
  have hpO : f 0 ∉ O := fun h => h.2 ⟨0,mem_closedBall_self ha.le,rfl⟩
  exact aaSu hD hE hconn oL hinter bx9 hDO
    hp hpO H hfix hS hin eCr
theorem aaSx
    {X : Type*} [Qb X]
    {f : (ℝ × ℝ) → X} {a : ℝ} (ha1 : a < 1)
    {O : Set X} (lP : Disjoint O (f '' closedBall (0 : ℝ × ℝ) a))
    (H : X ≃ₜ X) (hfix : EqOn H id Oᶜ) :
    (f '' closedBall (0 : ℝ × ℝ) 1) \
        (H '' (f '' (closedBall (0 : ℝ × ℝ) 1 \
          sphere (0 : ℝ × ℝ) 1))) ⊆
      f '' {x : ℝ × ℝ | ‖x‖ ∈ Icc a 1} := by
  rintro y ⟨⟨x,hx,rfl⟩,hnot⟩
  refine ⟨x,⟨?_,mem_closedBall_zero_iff.mp hx⟩,rfl⟩
  by_contra! hlt
  have aj8 : f x ∈ f '' closedBall (0 : ℝ × ℝ) a :=
    ⟨x,mem_closedBall_zero_iff.mpr hlt.le,rfl⟩
  have xQ : f x ∉ O := fun h => disjoint_left.mp lP h aj8
  apply hnot
  refine ⟨f x,⟨x,⟨hx,?_⟩,rfl⟩,hfix xQ⟩
  intro hr
  exact (hlt.trans ha1).ne (mem_sphere_zero_iff_norm.mp hr)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
private theorem qXv
    {X : Type*} [Qb X] {S R r : Set X}
    (core rE : Fin 2 → Set X)
    (lP : ∀ i, IsClosed (core i))
    (qXw : ∀ i, Disjoint (core i) r)
    (hcover : (core 0 ∪ rE 0) ∪ (core 1 ∪ rE 1) = S)
    (hconn : ∀ i, IsConnected (rE i \ r))
    (kO : ∀ i, Disjoint (rE i \ r) (frontier R))
    (bx9 : r ⊆ frontier R)
    (hacc : (r ∩ closure (S ∩ interior R)).Nonempty) :
    ∃ i, rE i \ r ⊆ interior R := by
  obtain ⟨x,hxr,an3⟩ := hacc
  let U := (core 0 ∪ core 1)ᶜ
  have hU : IsOpen U := ((lP 0).union (lP 1)).isOpen_compl
  have hxU : x ∈ U := by
    rintro (hx | hx)
    · exact disjoint_left.mp (qXw 0) hx hxr
    · exact disjoint_left.mp (qXw 1) hx hxr
  obtain ⟨y,hyU,hyS,hyR⟩ := mem_closure_iff.mp an3 U hU hxU
  have cDs : ∃ i, y ∈ rE i := by
    rcases hcover.symm.subset hyS with (h | h) | (h | h)
    · exact (hyU (Or.inl h)).elim
    · exact ⟨0,h⟩
    · exact (hyU (Or.inr h)).elim
    · exact ⟨1,h⟩
  obtain ⟨i,hi⟩ := cDs
  exact ⟨i,(hconn i).isPreconnected.eBI (kO i)
    ⟨y,⟨hi,fun hr => (bx9 hr).2 hyR⟩,hyR⟩⟩
theorem aaS4
    {X : Type*} [Qb X] {S R A B r U P : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hR : IsClosed R)
    (oL : A ∪ B = S) (hinter : A ∩ B = r)
    (hU : IsOpen U) (hrU : r ⊆ U) (kH : (S ∩ R) ∩ U ⊆ A)
    (hP : IsPreconnected P) (hPS : P ⊆ S) (hPR : P ⊆ R)
    (nZ : (P ∩ r).Nonempty) : P ⊆ A := by
  let T := (B ∩ R) ∩ Uᶜ
  have hT : IsClosed T := (hB.inter hR).inter hU.isClosed_compl
  have hcover : P ⊆ A ∪ T := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl (kH ⟨⟨hPS hx,hPR hx⟩,hxU⟩)
    · exact (oL.symm.subset (hPS hx)).elim Or.inl
        (fun hb => Or.inr ⟨⟨hb,hPR hx⟩,hxU⟩)
  have hdis : A ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxA,⟨hxB,_⟩,hxU⟩
    exact hxU (hrU (hinter.subset ⟨hxA,hxB⟩))
  have hor := isPreconnected_iff_subset_of_disjoint_closed.mp hP A T hA hT hcover
    (by rw [hdis,inter_empty])
  rcases hor with h | h
  · exact h
  · obtain ⟨x,hxP,hxr⟩ := nZ
    exact False.elim ((h hxP).2 (hrU hxr))
theorem oG.aaSM
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S R O : Set X}
    (s : oG e S) (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ i, c8 P2 (d i) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (hR : IsClosed R) (hO : IsOpen O) (hrO : s.map '' r ⊆ O)
    (bx9 : s.map '' r ⊆ frontier R)
    (aZ6 : (S ∩ O) ∩ frontier R ⊆ s.map '' r)
    (as2 : (s.map '' r ∩ closure (S ∩ interior R)).Nonempty)
    (iPP : (s.map '' r ∩ closure (S ∩ Rᶜ)).Nonempty) :
    ∃ (i : Fin 2) (U : Set X), IsOpen U ∧ s.map '' r ⊆ U ∧ U ⊆ O ∧
      (S ∩ R) ∩ U ⊆ s.map '' d i ∧
      (S ∩ Rᶜ) ∩ U ⊆ s.map '' d i.rev ∧
      ((s.map '' d i.rev) ∩ R) ∩ U ⊆ s.map '' r ∧
      ∀ P : Set X, IsPreconnected P → P ⊆ S → P ⊆ R →
        (P ∩ s.map '' r).Nonempty → P ⊆ s.map '' d i := by
  classical
  obtain ⟨a,f,k,q,b,z4,_,_,_,_,hcover⟩ :=
    s.qPL d hd oL hinter hO hrO
  choose ha ha1 hf hfi hfd hfr hk hq hb hkp hkb f6z hkr hrb hbO bhZ coX hsf H hH anh
    using z4
  have hdS (i : Fin 2) : d i ⊆ Sphere := by
    fin_cases i
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hks (i) : k i ⊆ Sphere := (subset_union_left.trans (hkb i).subset).trans (hdS i)
  have hbs (i) : b i ⊆ Sphere := (subset_union_right.trans (hkb i).subset).trans (hdS i)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hrS : r ⊆ Sphere := (hd 0).1.trans (hdS 0)
  have cLN (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  have hbc (i) : IsConnected ((s.map '' b i) \ (s.map '' r)) := by
    have hc : IsConnected (b i \ r) := by
      rw [hb i,←hfr i]
      exact qXu (ha i) (ha1 i)
        (hf i).continuousOn (hfi i)
    rw [←Set.InjOn.image_sdiff_subset (hsi.mono (hbs i)) (hrb i)]
    exact hc.image _ (s.afd.continuousOn.mono (sdiff_subset.trans (hbs i)))
  have hkc (i) : IsClosed (s.map '' k i) :=
    ((hkp i).isCompact.image_of_continuousOn (bhZ i).continuousOn).isClosed
  have hkdis (i) : Disjoint (s.map '' k i) (s.map '' r) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    exact disjoint_left.mp (hkr i) hx
      ((hsi (hrS hy) (hks i hx) hyx) ▸ hy)
  have kge (i) : Disjoint ((s.map '' b i) \ (s.map '' r)) (frontier R) := by
    apply disjoint_left.mpr
    rintro x ⟨⟨y,hy,rfl⟩,hnot⟩ ag8
    exact hnot (aZ6 ⟨⟨cLN y (hbs i hy),hbO i ⟨y,hy,rfl⟩⟩,ag8⟩)
  obtain ⟨i,hi⟩ := qXv
    (fun i => s.map '' k i) (fun i => s.map '' b i) hkc hkdis hcover hbc kge bx9 as2
  obtain ⟨j,hj⟩ := qXv (R := Rᶜ)
    (fun i => s.map '' k i) (fun i => s.map '' b i) hkc hkdis hcover hbc
    (by simpa only [frontier_compl] using kge)
    (by simpa only [frontier_compl] using bx9)
    (by simpa only [hR.isOpen_compl.interior_eq] using iPP)
  have iPS : (s.map '' b j) \ (s.map '' r) ⊆ Rᶜ := hj.trans interior_subset
  have hij : i ≠ j := by
    intro heq
    obtain ⟨x,hx⟩ := (hbc i).nonempty
    exact iPS (heq ▸ hx) (interior_subset (hi hx))
  have hji : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
  subst j
  let U := ((s.map '' k 0) ∪ (s.map '' k 1))ᶜ ∩ O
  have hU : IsOpen U := ((hkc 0).union (hkc 1)).isOpen_compl.inter hO
  have gS0 (x : X) (hxS : x ∈ S) (hxU : x ∈ U) :
      x ∈ s.map '' b i ∨ x ∈ s.map '' b i.rev := by
    have h : x ∈ s.map '' b 0 ∨ x ∈ s.map '' b 1 := by
      rcases hcover.symm.subset hxS with (h | h) | (h | h)
      · exact (hxU.1 (Or.inl h)).elim
      · exact Or.inl h
      · exact (hxU.1 (Or.inr h)).elim
      · exact Or.inr h
    fin_cases i
    · simpa using h
    · simpa [or_comm] using h
  have eg2 (l) : s.map '' b l ⊆ s.map '' d l :=
    image_mono (subset_union_right.trans (hkb l).subset)
  have hdd : (s.map '' d i) ∩ (s.map '' d i.rev) = s.map '' r := by
    rw [←hsi.image_inter (hdS i) (hdS i.rev)]
    congr 1
    fin_cases i
    · exact hinter
    · exact (inter_comm _ _).trans hinter
  have hrU : s.map '' r ⊆ U := by
    intro x hx
    exact ⟨fun h => h.elim (fun hk => disjoint_left.mp (hkdis 0) hk hx)
      (fun hk => disjoint_left.mp (hkdis 1) hk hx),hrO hx⟩
  have hin : (S ∩ R) ∩ U ⊆ s.map '' d i := by
    rintro x ⟨⟨hxS,hxR⟩,hxU⟩
    rcases gS0 x hxS hxU with hb | hb
    · exact eg2 i hb
    · by_cases hr : x ∈ s.map '' r
      · exact image_mono (hd i).1 hr
      · exact (iPS ⟨hb,hr⟩ hxR).elim
  refine ⟨i,U,hU,hrU,inter_subset_right,hin,?_,?_,?_⟩
  · rintro x ⟨⟨hxS,hxR⟩,hxU⟩
    rcases gS0 x hxS hxU with hb | hb
    · by_cases hr : x ∈ s.map '' r
      · exact image_mono (hd i.rev).1 hr
      · exact (hxR (interior_subset (hi ⟨hb,hr⟩))).elim
    · exact eg2 i.rev hb
  · rintro x ⟨⟨bcD,hxR⟩,hxU⟩
    have hxS : x ∈ S := by
      obtain ⟨y,hy,rfl⟩ := bcD
      exact cLN y (hdS i.rev hy)
    rcases gS0 x hxS hxU with hb | hb
    · exact hdd.subset ⟨eg2 i hb,bcD⟩
    · by_cases hr : x ∈ s.map '' r
      · exact hr
      · exact (iPS ⟨hb,hr⟩ hxR).elim
  · intro P hP hPS hPR nZ
    apply aaS4
      ((hd i).isCompact.image_of_continuousOn
        (s.afd.continuousOn.mono (hdS i))).isClosed
      ((hd i.rev).isCompact.image_of_continuousOn
        (s.afd.continuousOn.mono (hdS i.rev))).isClosed
      hR ?_ hdd hU hrU hin hP hPS hPR nZ
    have hdi : d i ∪ d i.rev = Sphere := by
      fin_cases i
      · exact oL
      · exact (union_comm _ _).trans oL
    rw [←image_union,hdi]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact cLN x hx
    · intro x hx
      refine ⟨s.parametrization.symm ⟨x,hx⟩,(s.parametrization.symm ⟨x,hx⟩).property,?_⟩
      rw [s.map_eq]
      exact congrArg Subtype.val (s.parametrization.apply_symm_apply ⟨x,hx⟩)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
noncomputable def rG (phi : C(H0, H0)) : C(X0, C0) :=
  ⟨fun x => (ahg (phi (afz x))).2,
    continuous_snd.comp (ahg.continuous.comp
      (phi.continuous.comp afz.continuous))⟩
theorem acg2 (phi : C(H0, H0)) (x : R0) :
    rG phi (x : X0) =
      (ahg (afz
        (acD (Fin 0) (Fin 3) L0 phi x : X0))).2 := by
  let q := aoO (Fin 0) (Fin 3) L0
  change (ahg (phi (afz x))).2 = _
  rw [gdk, gdk]
  change (ahg (phi (q x))).2 =
    (ahg (q (q.symm (phi (q x))))).2
  rw [q.apply_symm_apply]
theorem acg3 (x : Fin 0 → ℝ) (z : Fin 3 → ℝ) :
    (ahg
      (afz (x, QuotientAddGroup.mk z))).2 = (z 2 : C0) := rfl
theorem d0o (phi : C(H0, H0))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    Function.Surjective (rG phi) := by
  let Q := ahg
  let j : C(C0, H0) :=
    ⟨fun c => Q.symm (((0, 0) : C0 × C0), c),
      Q.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let h : C(C0, C0) :=
    ⟨fun c => (Q (phi (j c))).2,
      continuous_snd.comp (Q.continuous.comp (phi.continuous.comp j.continuous))⟩
  let H : (ContinuousMap.id C0).Homotopy h := {
    toFun := fun z => (Q (F (z.1, j z.2))).2
    continuous_toFun := continuous_snd.comp (Q.continuous.comp
      (F.continuous_toFun.comp (continuous_fst.prodMk
        (j.continuous.comp continuous_snd))))
    map_zero_left := by
      intro c
      change (Q (F.toFun (0, j c))).2 = c
      rw [F.map_zero_left]
      change (Q (Q.symm (((0, 0) : C0 × C0), c))).2 = c
      rw [Q.apply_symm_apply]
    map_one_left := by
      intro c
      change (Q (F.toFun (1, j c))).2 = (Q (phi (j c))).2
      rw [F.map_one_left]
  }
  intro c
  obtain ⟨z, hz⟩ := AddCircle.acgV (4 * (16 : ℝ)) H c
  refine ⟨afz.symm (j z), ?_⟩
  change (Q (phi (afz
    (afz.symm (j z))))).2 = c
  rw [afz.apply_symm_apply]
  exact hz
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem adW.iPh
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {D S : Set X}
    (b : adW e D S) (sph : oG e S)
    (ejG : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ S) (c : E × ℝ → X)
    {r : ℝ} (hr : 0 < r)
    (hc : e5 e c (L.space ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    (hopen : IsOpen (c '' (L.space ×ˢ Ioo (-r) r))) :
    ∃ a : ℝ, (a = r ∨ a = -r) ∧ a ≠ 0 ∧ ∃ D' : Set X,
      Nonempty (adW e D' (c '' (L.space ×ˢ {a}))) ∧
      D ⊆ interior D' ∧ D' ⊆ D ∪ c '' (L.space ×ˢ Icc (-r) r) := by
  obtain ⟨a, ha, hane, hmap, hout⟩ :
      ∃ a : ℝ, (a = r ∨ a = -r) ∧ a ≠ 0 ∧
        (∀ t ∈ I, a * (1 - t) ∈ Icc (-r) r) ∧
        (∀ z ∈ L.space, ∀ t ∈ Ico (0 : ℝ) 1, c (z, a * (1 - t)) ∉ D) := by
    rcases b.ab9w sph L.space HB c hr hc.continuousOn hi hbase hopen
      with ⟨_, hneg⟩ | ⟨_, hpos⟩
    · refine ⟨-r, Or.inr rfl, neg_ne_zero.mpr hr.ne', ?_, ?_⟩
      · intro t ht
        constructor <;> nlinarith [ht.1, ht.2]
      · intro z hz t ht hD
        apply disjoint_left.mp hneg _ hD
        refine ⟨(z, -r * (1 - t)), ⟨hz, ?_, ?_⟩, rfl⟩ <;>
          nlinarith [ht.1, ht.2]
    · refine ⟨r, Or.inl rfl, hr.ne', ?_, ?_⟩
      · intro t ht
        constructor <;> nlinarith [ht.1, ht.2]
      · intro z hz t ht hD
        apply disjoint_left.mp hpos _ hD
        refine ⟨(z, r * (1 - t)), ⟨hz, ?_, ?_⟩, rfl⟩ <;>
          nlinarith [ht.1, ht.2]
  let A : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (a • (ContinuousAffineMap.const ℝ (E × ℝ) 1 -
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap))
  have a53 (z : E × ℝ) : A z = (z.1, a * (1 - z.2)) := rfl
  let v : E × ℝ → X := c ∘ A
  obtain ⟨K, hK, hKI⟩ := L.bJ0 hL (by norm_num : (0 : ℝ) < 1)
  have bcg : MapsTo A (L.space ×ˢ I) (L.space ×ˢ Icc (-r) r) := by
    intro z hz
    exact ⟨hz.1, hmap z.2 hz.2⟩
  have hv : e5 e v (L.space ×ˢ I) := by
    have h := hc.afH K hK
      ((K.wY A).afb hK)
      (fun z hz => bcg (hKI.subset hz))
    exact hKI ▸ h
  have cLA : InjOn v (L.space ×ˢ I) := by
    intro z hz w hw heq
    have hAw : A z = A w := congrArg Subtype.val
      (hi.injective (a₁ := ⟨A z, bcg hz⟩) (a₂ := ⟨A w, bcg hw⟩) heq)
    have hfst := congrArg Prod.fst hAw
    have hsnd := congrArg Prod.snd hAw
    change a * (1 - z.2) = a * (1 - w.2) at hsnd
    have ht := mul_left_cancel₀ hane hsnd
    exact Prod.ext hfst (by linarith)
  let B : Set (E × ℝ) := L.space ×ˢ I
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    ((L.adC hL).prod isCompact_Icc)
  let H : B ≃ₜ v '' B := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn v B cLA) (hv.continuousOn.domRestrict.subtype_mk _)
  have iMj : Topology.IsEmbedding (fun z : B => v z) :=
    Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have dnz : v '' (L.space ×ˢ {(1 : ℝ)}) = S := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt : z.2 = 1 := hz.2
      change c (z.1, a * (1 - z.2)) ∈ S
      rw [hzt, sub_self, mul_zero, hbase ⟨z.1, hz.1⟩]
      exact (HB ⟨z.1, hz.1⟩).property
    · intro hx
      let z := HB.symm ⟨x, hx⟩
      refine ⟨((z : E), 1), ⟨z.property, rfl⟩, ?_⟩
      change c ((z : E), a * (1 - 1)) = x
      rw [sub_self, mul_zero, hbase]
      exact congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩)
  have ab9U : D ∩ v '' (L.space ×ˢ I) = v '' (L.space ×ˢ {(1 : ℝ)}) := by
    apply Subset.antisymm
    · rintro x ⟨hxD, z, hz, rfl⟩
      have ht : z.2 = 1 := le_antisymm hz.2.2 (le_of_not_gt (fun ht =>
        hout z.1 hz.1 z.2 ⟨hz.2.1, ht⟩ hxD))
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · intro x hx
      refine ⟨b.aoY (dnz.subset hx), ?_⟩
      exact image_mono (prod_mono Subset.rfl (singleton_subset_iff.mpr (by norm_num))) hx
  have bv : adW e D (v '' (L.space ×ˢ {(1 : ℝ)})) := dnz.symm ▸ b
  obtain ⟨eUT, cAD⟩ := bv.mDC ejG lV L hL v hv iMj
    (by norm_num : (0 : ℝ) < 1) le_rfl ab9U
  have aom : v '' (L.space ×ˢ {(0 : ℝ)}) = c '' (L.space ×ˢ {a}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzt : z.2 = 0 := hz.2
      refine ⟨(z.1, a), ⟨hz.1, rfl⟩, ?_⟩
      change c (z.1, a) = c (z.1, a * (1 - z.2))
      rw [hzt, sub_zero, mul_one]
    · rintro ⟨z, hz, rfl⟩
      have hzt : z.2 = a := hz.2
      refine ⟨(z.1, 0), ⟨hz.1, rfl⟩, ?_⟩
      change c (z.1, a * (1 - 0)) = c z
      rw [sub_zero, mul_one, ← hzt]
  refine ⟨a, ha, hane, D ∪ v '' B, aom ▸ eUT, cAD, ?_⟩
  apply union_subset_union_right
  rintro x ⟨z, hz, rfl⟩
  exact ⟨A z, bcg hz, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb X] [T2Space X]
  {e : ι → Qa X V3} {K : Set X}
theorem adW.rn6 (he : j3 e K)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier K) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (lU : MapsTo c (L.space ×ˢ I) K)
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    (kZ : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier K ↔ (z : E × ℝ).2 = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (b : adW e (K \ c '' (L.space ×ˢ Ico 0 ε))
      (c '' (L.space ×ˢ {ε}))) :
    Nonempty (adW e K (frontier K)) := by
  let U := c '' (L.space ×ˢ Ico 0 ε)
  let N := c '' (L.space ×ˢ Icc 0 ε)
  let C := K \ U
  let S := c '' (L.space ×ˢ {ε})
  have erA : InjOn c (L.space ×ˢ I) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw)
  obtain ⟨_, hNK, hUN, _, ab9P, hFU⟩ := nbC
    (L.adC hL) HB c hc.continuousOn erA lU hbase hε hε1
  have hcover : C ∪ N = K := by
    ext x
    constructor
    · exact fun hx => hx.elim (fun h => h.1) (fun h => hNK h)
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inr (hUN hxU)
      · exact Or.inl ⟨hx, hxU⟩
  have adq : C ∩ N = S := by
    calc
      C ∩ N = N \ U := by
        ext x
        constructor
        · exact fun hx => ⟨hx.2, hx.1.2⟩
        · exact fun hx => ⟨⟨hNK hx.1, hx.2⟩, hx.1⟩
      _ = S := ab9P
  have bao : Disjoint C (frontier K) :=
    Set.disjoint_left.mpr (fun _ hx cW => hx.2 (hFU cW))
  obtain ⟨qH, hqH, bIj⟩ := b.rtx
    he.compatible L hL c hc hi ⟨hε.le, hε1⟩
  obtain ⟨h, hh, _, hnorm, _⟩ := f6l
  obtain ⟨β, A, _, hA, ab9Q, hAβ, bso⟩ :=
    rtB h hh hnorm
  obtain ⟨f0, h0, hi0, cJJ, _, nbB⟩ := b.rtz β A hA hAβ bso
  obtain ⟨f1, h1, hi1, cJK, i1o⟩ :=
    kc4 L c hc hi qH hqH h hh hε hε1
  obtain ⟨gX3, ehH⟩ :=
    ab9t L c hi kZ qH h hnorm hε hε1 f1 i1o
  have hagree : EqOn f0 f1 Q0 := by
    intro x hx
    let z : Q := β.symm ⟨x, hx⟩
    have hβx : (β z : V3) = x := congrArg Subtype.val (β.apply_symm_apply ⟨x, hx⟩)
    calc
      f0 x = f0 (β z) := congrArg f0 hβx.symm
      _ = b.map z := nbB z
      _ = c ((qH z : E), ε) := (bIj z).symm
      _ = f1 (β z) := by
        rw [ab9Q z, i1o]
        change c ((qH z : E), ε) = c ((qH z : E), 8 * ε * (1 / 8))
        rw [show 8 * ε * (1 / 8 : ℝ) = ε by ring]
      _ = f1 x := congrArg f1 hβx
  obtain ⟨_, ⟨J, hJ, hJT, _⟩, _⟩ := hh.symm
  exact ab0m he.cover he.compatible J hJ hJT
    hcover adq bao f0 f1 h0 h1 hi0 hi1 cJJ cJK gX3 ehH hagree
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem j3.ab9I
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R U : Set X}
    (he : j3 e R) (hR : Qf R) (aec : Qf (interior R)ᶜ)
    (hne : (interior R).Nonempty) (bzw : (interior (interior R)ᶜ).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∀ Q ∈ ({R, (interior R)ᶜ} : Set (Set X)),
      ∃ (s : Finset Q) (L : SimplicialComplex ℝ (s → ℝ × V3))
        (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X),
        L.faces.Finite ∧ e5 e c (L.space ×ˢ Icc (0 : ℝ) 1) ∧
        Topology.IsEmbedding
          (fun z : (L.space ×ˢ Icc (0 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
        MapsTo c (L.space ×ˢ Icc (0 : ℝ) 1) Q ∧
        (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
        (∀ z : (L.space ×ˢ Icc (0 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
          c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
          MapsTo c (L.space ×ˢ Icc 0 delta) U ∧
          ∀ eps : ℝ, 0 < eps → eps ≤ delta →
            IsOpen ((Subtype.val : Q → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 eps))) := by
  intro Q hQ
  have z4 : Qf Q ∧ j3 e Q ∧
      frontier Q = frontier R ∧ (interior Q).Nonempty := by
    rcases hQ with hQ | hQ
    · rw [hQ]
      exact ⟨hR, he, rfl, hne⟩
    · rw [hQ]
      exact ⟨aec, he.dHL, he.cLC, bzw⟩
  obtain ⟨hcompact, heQ, cW, hneQ⟩ := z4
  have hQU : frontier Q ⊆ U := by rwa [cW]
  obtain ⟨s, L, HB, c, hL, apZ, j5U, hcQ, hc0, bJs,
    delta, hdelta, grC, aG1, hopen⟩ :=
    heQ.i1n hcompact hneQ hU hQU
  let HB' := HB.trans (Homeomorph.setCongr cW)
  refine ⟨s, L, HB', c, hL, apZ, j5U, hcQ, hc0, ?_,
    delta, hdelta, grC, aG1, hopen⟩
  intro z
  rw [← cW]
  exact bJs z
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem gbu
    (p : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hps : (p : T.index → ℝ × V3) ∈ s) (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (ht : t ∈ T.ambient.faces) (htcard : t.card = 3)
    (hst : s ⊆ t) (A : C3 →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hzero : ∀ x ∈ t, A (T.chart (T.aS5 p) (T.inverse x)) = 0) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∧
      v.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∧
      A (T.chart (T.aS5 p) (T.inverse (u.centroid ℝ id))) < 0 ∧
      0 < A (T.chart (T.aS5 p) (T.inverse (v.centroid ℝ id))) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let f : (T.index → ℝ × V3) → C3 := fun x => T.chart (T.aS5 p) (T.inverse x)
  have h3 : Module.finrank ℝ C3 = 3 := by simp [Module.finrank_prod]
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huv, _⟩ :=
    T.ambient.iXm T.finite ht
      (htcard.trans h3.symm) (hst hps) f
      (T.bBx p) (T.star_injective p) (T.dJG p)
  have b3F : u.card = 4 := by simpa only [h3] using huc
  have bY2 : v.card = 4 := by simpa only [h3] using hvc
  have ab8 {w : Finset (T.index → ℝ × V3)}
      (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w ∈ (T.ambient.jZ p).faces :=
    ⟨hw, by simpa only [Finset.insert_eq_of_mem (htw (hst hps))] using hw⟩
  have hsign := (T.bBx p).cWc
    (T.star_injective p) (ab8 ht Subset.rfl) (ab8 hu htu) (ab8 hv htv)
    (htcard.trans h3.symm) huc hvc htu htv huv A hA hzero
  have hmark {w : Finset (T.index → ℝ × V3)}
      (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) (hwc : w.card = 4) :
      w.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space := by
    apply T.ambient.gWx (T.arG 2 hs) hw (hst.trans htw)
    intro he
    rw [he, hwc] at hscard
    omega
  rcases hsign with h | h
  · exact ⟨u, hu, v, hv, htu, htv, b3F, bY2, hmark hu htu b3F,
      hmark hv htv bY2, h.1, h.2⟩
  · exact ⟨v, hv, u, hu, htv, htu, bY2, b3F, hmark hv htv bY2,
      hmark hu htu b3F, h.2, h.1⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry wZ Topology
open PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "A2" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
variable {E F : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qc F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
theorem rqC {L : SimplicialComplex ℝ E} {B A : Set F}
    (HB : L.space ≃ₜ B) (hHB : HB.f8)
    (a : A2 ≃ₜ A) (ha : a.f8) (hA : A ⊆ B) :
    ∃ (S : Set E) (b : A2 ≃ₜ S), S ⊆ L.space ∧ b.f8 ∧
      ∀ p : A2, (b p : E) = HB.symm ⟨a p, hA (a p).property⟩ := by
  obtain ⟨g, hg, hgv⟩ := hHB.symm
  obtain ⟨f, hf, hfv⟩ := ha
  have aEP : MapsTo f A2 (B) := by
    intro p hp
    rw [← hfv ⟨p, hp⟩]
    exact hA (a ⟨p, hp⟩).property
  have hk := hg.comp hf aEP
  have hgi : InjOn g (B) := by
    intro x hx y hy heq
    have hh : HB.symm ⟨x, hx⟩ = HB.symm ⟨y, hy⟩ :=
      Subtype.ext ((hgv ⟨x, hx⟩).trans (heq.trans (hgv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (HB.symm.injective hh)
  have hfi : InjOn f A2 := by
    intro x hx y hy heq
    have hh : a ⟨x, hx⟩ = a ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (heq.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (a.injective hh)
  obtain ⟨b, hb, atC⟩ := hk.akI (hgi.comp hfi aEP)
  have hval (p : A2) : (b p : E) = HB.symm ⟨a p, hA (a p).property⟩ := by
    rw [atC]
    change g (f p) = _
    rw [← hfv p]
    exact (hgv ⟨a p, hA (a p).property⟩).symm
  refine ⟨_, b, ?_, hb, hval⟩
  intro z hz
  obtain ⟨p, hp⟩ := b.surjective ⟨z, hz⟩
  have heq : (b p : E) = z := congrArg Subtype.val hp
  rw [← heq, hval]
  exact (HB.symm ⟨a p, hA (a p).property⟩).property
omit [FiniteDimensional ℝ E] [Qc F] [Qd ℝ F]
  [FiniteDimensional ℝ F] in
theorem rqD
    {L : SimplicialComplex ℝ E} {c : E × ℝ → F} {B : Set F}
    (cW : ∀ z ∈ L.space ×ˢ I, c z ∈ B ↔ z.2 = 0)
    (a : A2 → E) (ha : ∀ p, a p ∈ L.space) (p : A2) :
    c (a p, buu true p) ∉ B ∧
      (c (a p, buu false p) ∈ B ↔ depth 8 p = 1) := by
  have hp := arO.mp p.property
  have hu := cW (a p, buu true p)
    ⟨ha p, (dIV true p).1⟩
  have hl := cW (a p, buu false p)
    ⟨ha p, (dIV false p).1⟩
  constructor
  · intro h
    have hh := hu.mp h
    change (3 + depth 8 p) / 8 = 0 at hh
    linarith [hp.1]
  · exact hl.trans ⟨fun h ↦ by change (1 - depth 8 p) / 8 = 0 at h; linarith,
      fun h ↦ by change (1 - depth 8 p) / 8 = 0; linarith⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem aDd (i : Fin 4) : (T.marked i).faces.Finite :=
  T.finite.subset (T.arG i)
theorem ab14 : InjOn (fun x => (T.inverse x : X)) T.ambient.space := by
  intro x hx y hy hxy
  have h : T.model.symm ⟨x, hx⟩ = T.model.symm ⟨y, hy⟩ := by
    apply Subtype.ext
    exact (T.inverse_eq ⟨x, hx⟩).symm.trans (hxy.trans (T.inverse_eq ⟨y, hy⟩))
  exact congrArg Subtype.val (T.model.symm.injective h)
theorem ejJ {x : T.index → ℝ × V3} (hx : x ∈ T.ambient.space) :
    (T.inverse x : X) ∈ R ↔ x ∈ (T.marked 0).space := by
  rw [T.dZX]
  exact bUK T.model T.graph T.inverse T.dFC T.inverse_eq
    (T.cWG.trans interior_subset) ⟨x, hx⟩
theorem gX5 {x : T.index → ℝ × V3} (hx : x ∈ T.ambient.space) :
    (T.inverse x : X) ∈ j '' D ↔ x ∈ (T.marked 2).space := by
  rw [T.beI]
  apply bUK T.model T.graph T.inverse T.dFC T.inverse_eq
    (z := ⟨x, hx⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact interior_subset (T.cWG (T.dKe hz))
theorem i0m {x : T.index → ℝ × V3} (hx : x ∈ (T.marked 2).space) :
    T.parameter x ∈ D ∧ j (T.parameter x) = (T.inverse x : X) :=
  rqo T.model T.graph T.inverse T.dFC T.inverse_eq
    (fun _ hz => interior_subset (T.cWG (T.dKe hz)))
    T.parameter T.gX6 (T.beI.subset hx)
theorem cE2 {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) : s.card ≤ 3 :=
  (rqw (T.marked 2) (T.aDd 2)
    T.graph j T.parameter T.beI T.gX6
    (fun t ht => T.bYV t (T.arG 2 ht))).1 s hs
theorem gW1 {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) :
    ∃ t ∈ (T.marked 2).faces, s ⊆ t ∧ t.card = 3 :=
  (rqw (T.marked 2) (T.aDd 2)
    T.graph j T.parameter T.beI T.gX6
    (fun t ht => T.bYV t (T.arG 2 ht))).2 s hs
def height (p : (T.marked 2).vertices) (x : T.index → ℝ × V3) : ℝ :=
  T.weight (T.aS5 p) * (T.chart (T.aS5 p) (T.inverse x)).2
open Classical in
theorem iXn (p : (T.marked 2).vertices) :
    (T.ambient.jZ p).n9 (T.height p) := by
  let a : C3 →L[ℝ] ℝ :=
    T.weight (T.aS5 p) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  exact (T.bBx p).postcomp a.toContinuousAffineMap
open Classical in
theorem height_eq_zero_iff (p : (T.marked 2).vertices)
    {x : T.index → ℝ × V3} (hx : x ∈ (T.ambient.jZ p).space)
    (hxR : x ∈ (T.marked 0).space) : T.height p x = 0 ↔ x ∈ (T.marked 2).space := by
  have ab8 : T.ambient.jZ p ≤ T.ambient := fun _ ht => ht.1
  have hxK : x ∈ T.ambient.space :=
    SimplicialComplex.zV ab8 hx
  have ax7 := T.bKr p hx
  have ab2a : (T.inverse x : X) ∈ R := (T.ejJ hxK).mpr hxR
  rw [height, mul_eq_zero, or_iff_right (T.fyh (T.aS5 p))]
  apply Iff.trans _ (T.gX5 hxK)
  rcases T.duS (T.aS5 p) with hi | hb
  · exact (hi.2 _ ax7).symm
  · have hnonneg := (hb.1 _ ax7).mp ab2a
    exact ⟨fun h => (hb.2 _ ax7).mpr ⟨hnonneg, h⟩,
      fun h => ((hb.2 _ ax7).mp h).2⟩
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
structure uY
    (e : ι → Qa X V3) (R : Set X) (j : V2 → X) where
  map : V2 × ℝ → X
  polyhedral : e5 e map (D ×ˢ I)
  injective : InjOn map (D ×ˢ I)
  embedding : Topology.IsClosedEmbedding (fun z : (D ×ˢ I : Set (V2 × ℝ)) => map z)
  inside : MapsTo map (D ×ˢ I) R
  central : ∀ z ∈ D, map (z, 0) = j z
  proper : ∀ x ∈ D ×ˢ I, map x ∈ frontier R ↔ x.1 ∈ Q
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem m1y
    {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2) :
    let : Fintype T.ambient.faces := T.finite.fintype
    c8 (ℝ × ℝ) (T.ambient.m6 s).space
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hs hps⟩
  have h3 : Module.finrank ℝ C3 = 3 := by simp [Module.finrank_prod]
  obtain ⟨n, P, hPi, hP, hPs⟩ := T.ambient.m0E
    T.finite h3 (T.arG 2 hs) hscard hps
    (fun x => T.chart (T.aS5 pD) (T.inverse x))
    (T.bBx pD) (T.star_injective pD) (T.dJG pD)
  exact T.ambient.m0F
    (T.arG 2 hs) P hPi hP hPs
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "I" => Icc (-1 : ℝ) 1
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem rpX :
    Qh aFE :=
  continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
    (continuous_pi fun _ : Fin 1 => continuous_snd))
theorem m9t :
    InjOn aFE (Q ×ˢ I) := by
  intro z hz w hw heq
  have hfst : z.1 = w.1 := congrArg (fun x : X => x.1) heq
  have hsnd := congrArg (fun x : X => a4X x.2) heq
  change (z.2 : AddCircle p) = (w.2 : AddCircle p) at hsnd
  have hzs : z.2 ∈ (AddCircle.br6 p 2).source := by
    rw [AddCircle.d0n p (by norm_num)]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hws : w.2 ∈ (AddCircle.br6 p 2).source := by
    rw [AddCircle.d0n p (by norm_num)]
    exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
  exact Prod.ext hfst ((AddCircle.br6 p 2).injOn hzs hws hsnd)
theorem i0g :
    MapsTo aFE (Q ×ˢ I) (frontier R) := by
  intro z hz
  rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
  exact ⟨hz.1, mem_univ _⟩
theorem ab0Y (z : V2) :
    aFE (z, 0) = dKc L z := rfl
theorem rqa :
    IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (aFE '' (Q ×ˢ Ioo (-1 : ℝ) 1))) := by
  let U : Set T := a4X ⁻¹'
    (AddCircle.br6 p 1).target
  have hU : IsOpen U := (AddCircle.br6 p 1).open_target.preimage
    a4X.continuous
  have heq : (Subtype.val : frontier R → X) ⁻¹'
      (aFE '' (Q ×ˢ Ioo (-1 : ℝ) 1)) =
      (fun y : frontier R => (y : X).2) ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      change a4X (y : X).2 ∈
        (AddCircle.br6 p 1).target
      rw [AddCircle.eEt p (by norm_num)]
      refine ⟨z.2, hz.2, ?_⟩
      exact congrArg (fun x : X => a4X x.2) hzy
    · intro hy
      change a4X (y : X).2 ∈
        (AddCircle.br6 p 1).target at hy
      rw [AddCircle.eEt p (by norm_num)] at hy
      obtain ⟨t, ht, hty⟩ := hy
      have hyQ : (y : X).1 ∈ Q := by
        have h : (y : X) ∈ frontier (p7 (Fin 2) (Fin 1) L) := y.property
        change (y : X) ∈ frontier (closedBall (0 : V2) 1 ×ˢ (univ : Set T)) at h
        rw [frontier_prod_univ_eq,
          frontier_closedBall _ one_ne_zero] at h
        exact h.1
      refine ⟨((y : X).1, t), ⟨hyQ, ht⟩, Prod.ext rfl ?_⟩
      exact a4X.injective hty
  rw [heq]
  exact hU.preimage (continuous_snd.comp continuous_subtype_val)
theorem aex.ab0n
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 2) (Fin 1) L d) :
    e5 d aFE (Q ×ˢ I) := by
  obtain ⟨K, hK, hKI⟩ := dvh
    (a := (-1 : ℝ)) (b := 1) (by norm_num)
  let a : (V2 × ℝ) →ᴬ[ℝ] ((Fin 2 ⊕ Fin 1) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 1)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
        ((ContinuousLinearMap.fst ℝ V2 ℝ).prod
          (ContinuousLinearMap.pi fun _ : Fin 1 =>
            ContinuousLinearMap.snd ℝ V2 ℝ)).toContinuousAffineMap
  have ha : fF a (Q ×ˢ I) :=
    ⟨K, hK, hKI, K.wY a⟩
  exact hd.cxg ha
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
noncomputable def bHj (z : E) : R := by
  classical
  refine ⟨(if z.1 ∈ D then z.1 else 0,
    QuotientAddGroup.mk (fun _ : Fin 1 => z.2)), ?_, mem_univ _⟩
  split_ifs with h
  · exact h
  · exact mem_closedBall_self zero_le_one
theorem i0i (z : E) (hz : z.1 ∈ D) :
    (bHj z : X) = aFE z := by
  simp only [bHj, if_pos hz, aFE]
theorem gda (x : D) (t : ℝ) :
    aoO (Fin 2) (Fin 1) L (bHj (x, t)) =
      ejH (x, t) := by
  classical
  rw [ab0Z]
  apply Prod.ext
  · apply Subtype.ext
    change (if (x : V2) ∈ D then (x : V2) else 0) = x
    exact if_pos x.property
  · rfl
theorem m9n :
    Qg bHj (D ×ˢ (univ : Set ℝ)) := by
  have hc : Qh aFE :=
    continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
      (continuous_pi fun _ : Fin 1 => continuous_snd))
  exact Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    (hc.continuousOn.congr (fun z hz => i0i z hz.1))
theorem rp2 (x : V2) (t : ℝ) :
    bHj (x, t + p) = bHj (x, t) := by
  classical
  apply Subtype.ext
  change (if x ∈ D then x else 0,
    QuotientAddGroup.mk (fun _ : Fin 1 => t + p)) =
      (if x ∈ D then x else 0, QuotientAddGroup.mk (fun _ : Fin 1 => t))
  apply Prod.ext
  · rfl
  · change QuotientAddGroup.mk (fun _ : Fin 1 => t + p) =
      QuotientAddGroup.mk (fun _ : Fin 1 => t)
    apply a4X.injective
    rw [m9u, m9u,
      AddCircle.coe_add, AddCircle.coe_period, add_zero]
theorem dhU {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = D ×ˢ Icc a b := by
  obtain ⟨_, _, _, _, _, e, he, _⟩ :=
    (arl (ι := Fin 2)).prod (aa2 hab)
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
  exact ⟨K, hK, hKs⟩
theorem aex.ab0w
    {β : Type*} {d : β → Qa X (Fin 3 → ℝ)}
    (hd : aex (Fin 2) (Fin 1) L d)
    {a b : ℝ} (hab : a < b) :
    e5 d (fun z => (bHj z : X))
      (D ×ˢ Icc a b) := by
  obtain ⟨K, hK, bRk⟩ := dhU hab
  let A : E →ᴬ[ℝ] ((Fin 2 ⊕ Fin 1) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 2) (Fin 1)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
        ((ContinuousLinearMap.fst ℝ V2 ℝ).prod
          (ContinuousLinearMap.pi fun _ : Fin 1 =>
            ContinuousLinearMap.snd ℝ V2 ℝ)).toContinuousAffineMap
  have hA : fF A (D ×ˢ Icc a b) :=
    ⟨K, hK, bRk, K.wY A⟩
  have j8 : e5 d aFE (D ×ˢ Icc a b) :=
    hd.cxg hA
  exact j8.congr (fun z hz => (i0i z hz.1).symm)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "X1" => lY (Fin 1) (Fin 2) L1
local notation "p0" => (4 * (16 : ℝ))
local notation "p1" => (4 * (128 : ℝ))
local notation "C0" => AddCircle p0
local notation "C1" => AddCircle p1
private theorem ab0T
    {E F M : Type*} [Qc E] [Qd ℝ E]
    [Qc F] [Qd ℝ F]
    [Qc M] [Qd ℝ M]
    {S B : Set E} (hS : c8 M S B) (a : E →ᴬ[ℝ] F) :
    fF a S := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ := hS
  exact ⟨K, hK, hKS, K.wY a⟩
def rp8 (z : (ℝ × ℝ) × ℝ) : X0 :=
  (0, QuotientAddGroup.mk ![z.1.1, z.1.2, z.2])
theorem aex.ab0U
    {β : Type*} {d : β → Qa X0 (Fin 3 → ℝ)}
    (hd : aex (Fin 0) (Fin 3) L0 d) :
    e5 d rp8
      ((Icc 0 p0 ×ˢ Icc 0 p0) ×ˢ Icc 0 p0) := by
  let i0j := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let v : ((ℝ × ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp i0j,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp i0j,
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ]
  let a : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((Fin 0 ⊕ Fin 3) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
        ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] V0).prod v).toContinuousAffineMap
  have hI := aa2 (by norm_num : (0 : ℝ) < p0)
  have hp := hd.cxg
    (ab0T ((hI.prod hI).prod hI) a)
  have he : (aU8 (Fin 0) (Fin 3) L0 ∘ a) =
      rp8 := by
    funext z
    apply Prod.ext
    · rfl
    · apply congrArg QuotientAddGroup.mk
      funext i
      fin_cases i <;> rfl
  rwa [he] at hp
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
variable {X α : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
  {e : α → Qa X V3} {N : Set X}
theorem rpf
    (he : j3 e N) (hN : Qf N) :
    ∃ f : X → ℝ, Qh f ∧
      (∀ i, k7 (f ∘ (e i).symm) (e i).target) ∧
      ∀ x, (x ∈ N ↔ 0 ≤ f x) ∧ (x ∈ frontier N ↔ f x = 0) ∧
        (x ∈ interior N ↔ 0 < f x) ∧ (x ∉ N ↔ f x < 0) := by
  obtain ⟨a, U, hU, hNU, hac, ha, _, eaM, hazero, rpg⟩ :=
    OpenPartialHomeomorph.klA
      e he.compatible he.cover hN (Subset.rfl : N ⊆ N) he.halfspace
  obtain ⟨w, K, V, _, hKU, _, hNV, hwc, hwu, cl4, ara, blT⟩ :=
    OpenPartialHomeomorph.gUe
      e he.compatible he.cover hN hU hNU
  let f := fun x => a x + w x - 1
  have hfN (x : X) (hx : x ∈ N) : f x = a x := by simp [f, cl4 (hNV hx)]
  have hfneg (x : X) (hx : x ∉ N) : f x < 0 := by
    by_cases hxU : x ∈ U
    · have han : a x < 0 := lt_of_not_ge (fun h => hx ((rpg x hxU).1.mpr h))
      dsimp [f]
      linarith [(hwu x).2]
    · have hw : w x = 0 := ara x (fun h => hxU (hKU h))
      dsimp [f]
      rw [hw]
      linarith [eaM x hx]
  refine ⟨f, (hac.add hwc).sub continuous_const, ?_, ?_⟩
  · intro i
    exact (((ha i).add (blT i)).add
      (adV (ContinuousAffineMap.const ℝ V3 (-1 : ℝ))
        (e i).open_target)).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  · intro x
    by_cases hx : x ∈ N
    · rw [hfN x hx]
      obtain ⟨hmem, cW, hint⟩ := rpg x (hNU hx)
      exact ⟨hmem, cW, hint,
        iff_of_false (not_not.mpr hx) (not_lt_of_ge (hmem.mp hx))⟩
    · have hn := hfneg x hx
      exact ⟨iff_of_false hx (not_le_of_gt hn),
        iff_of_false (fun h => hx (he.closed.frontier_subset h)) hn.ne,
        iff_of_false (fun h => hx (interior_subset h)) (not_lt_of_ge hn.le),
        iff_of_true hx hn⟩
theorem gXW
    (he : j3 e N) (hN : Qf N) {A U : Set X}
    (heA : j3 e A) (hA : Qf A) (hU : IsOpen U) (hAU : A ⊆ U)
    {f : X → ℝ} (hf : Qg f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (hpos : ∀ x ∈ A, x ∈ interior N ↔ 0 < f x)
    (hzero : ∀ x ∈ A, x ∈ frontier N ↔ f x = 0)
    {r : ℝ} (hr : 0 < r) (hbound : ∀ x ∈ A, |f x| ≤ r) :
    ∃ g : X → ℝ, Qh g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g f A ∧ (∀ x, |g x| ≤ r) ∧
      ∀ x, (x ∈ frontier N ↔ g x = 0) ∧
        (x ∈ interior N ↔ 0 < g x) ∧ (x ∉ N ↔ g x < 0) := by
  obtain ⟨a, _, _, _, hac, ha, haf, aHQ, _⟩ :=
    OpenPartialHomeomorph.m85 e he.compatible he.cover
      hA hU hAU hf asx hr hbound
  obtain ⟨b, hbc, hb, ejw⟩ := rpf he hN
  obtain ⟨g, hgc, hg, hga, dvs⟩ := heA.kpy hA hbc hac hb ha
    (fun x hx => by rw [haf hx]; exact (hpos x hx).symm.trans (ejw x).2.2.1)
    (fun x hx => by rw [haf hx]; exact (hzero x hx).symm.trans (ejw x).2.1)
    hr (fun x _ => aHQ x)
  exact ⟨g, hgc, hg, hga.trans haf, fun x => (dvs x).1, fun x =>
    ⟨(ejw x).2.1.trans (dvs x).2.2.1.symm,
      (ejw x).2.2.1.trans (dvs x).2.1.symm,
      (ejw x).2.2.2.trans (dvs x).2.2.2.symm⟩⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
noncomputable def dvc : C(ℝ × X, X) where
  toFun z := (z.2.1, z.2.2 + QuotientAddGroup.mk ![0, z.1])
  continuous_toFun := by fun_prop
noncomputable def dvb : C(ℝ × H, H) where
  toFun z := (z.2.1, z.2.2 + QuotientAddGroup.mk ![0, z.1])
  continuous_toFun := by fun_prop
theorem koX (x : H) : dvb (0, x) = x := by
  change (x.1, x.2 + QuotientAddGroup.mk ![0, (0 : ℝ)]) = x
  have h0 : (![0, (0 : ℝ)] : V2) = 0 := by ext i; fin_cases i <;> rfl
  simp [h0]
theorem abUJ (t : ℝ) (x : V1) (v : V2) :
    dvc (t, (x, QuotientAddGroup.mk v)) =
      (x, QuotientAddGroup.mk (v + ![0, t])) := by
  change (x, QuotientAddGroup.mk v + QuotientAddGroup.mk ![0, t]) = _
  rw [← QuotientAddGroup.mk_add]
theorem rnq (t : ℝ) (x : H) :
    aKy (dvb (t, x)) =
      ((aKy x).1,
        (aKy x).2 + (t : C)) := by
  rcases x with ⟨x, v⟩
  induction v using QuotientAddGroup.induction_on with | «H» v =>
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    change aKy
      (x, QuotientAddGroup.mk v + QuotientAddGroup.mk ![0, t]) = _
    rw [← QuotientAddGroup.mk_add]
    have hsum : v + ![0, t] = ![v 0, v 1 + t] := by ext i; fin_cases i <;> simp
    rw [hsum, m7P, hv, m7P]
    simp
theorem rnt (t : ℝ) (x : H) :
    ((aoO (Fin 1) (Fin 2) L).symm
      (dvb (t, x)) : X) =
        dvc (t, ((aoO (Fin 1) (Fin 2) L).symm x : X)) := rfl
theorem rnu
    {E β : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {Y : E → X} {w : E → ℝ} {S : Set E}
    (hY : e5 d Y S) (hw : fF w S) :
    e5 d (fun x => dvc (w x, Y x)) S := by
  classical
  let V := (Fin 1 ⊕ Fin 2) → ℝ
  let pi := aU8 (Fin 1) (Fin 2) L
  let n : ℝ →L[ℝ] V := ContinuousLinearMap.pi fun j =>
    if j = Sum.inr (1 : Fin 2) then ContinuousLinearMap.id ℝ ℝ else 0
  have bWy (u : ℝ) (v : V) : dvc (u, pi v) = pi (v + n u) := by
    rw [show pi v = ((fun i => v (Sum.inl i)),
      QuotientAddGroup.mk (fun j => v (Sum.inr j))) from rfl, abUJ]
    apply Prod.ext
    · funext i
      change v (Sum.inl i) = v (Sum.inl i) + n u (Sum.inl i)
      simp [n, V, ContinuousLinearMap.pi_apply]
    · apply congrArg QuotientAddGroup.mk
      funext j
      change v (Sum.inr j) + (![0, u] : V2) j = v (Sum.inr j) + n u (Sum.inr j)
      fin_cases j <;> simp [n, V, ContinuousLinearMap.pi_apply]
  refine ⟨dvc.continuous.comp_continuousOn
    (hw.continuousOn.prodMk hY.continuousOn), ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let split := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin 2)
    (fun _ => ℝ)).toContinuousAffineEquiv
  let a := a0.trans split.symm
  have ha (z : V3) (hz : z ∈ (d i).target) : pi (a z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let v := a ∘ (d i) ∘ Y
  have hv : fF v J.space := by
    simpa only [v, Function.comp_def, ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      aae.postcomp a.toContinuousAffineMap
  have aAx (y : E) (hy : y ∈ J.space) : pi (v y) = Y y := by
    change pi (a (d i (Y y))) = Y y
    rw [ha _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  have hlocal : e5 d (fun y => dvc (w y, Y y)) J.space := by
    apply (hd.rnv hv (hw.restrict J hJ hJS) n).congr
    intro y hy
    change pi (v y + n (w y)) = dvc (w y, Y y)
    rw [← bWy, aAx y hy]
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨j, N, W, hN, hNJ, hW, hxW, hWN, htarget, oA⟩ :=
    hlocal.coordinates ⟨x, hxJ⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨j, N, V ∩ (Subtype.val : S → E) ⁻¹' O,
    hN, hNJ.trans hJS, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hVJ ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzJ⟩ : J.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWN ⟨⟨z, hzJ⟩, hzW, rfl⟩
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
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem koV
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (x : R) (G : Qa X V3)
    (hG : ∀ i, (e i).symm.trans G ∈ jz V3)
    (hxG : (x : X) ∈ G.source) :
    ∃ (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      K.faces.Finite ∧ G x ∈ interior K.space ∧ K.space ⊆ G.target ∧
      K.n9 w ∧
      ∀ (y : R), (y : X) ∈ G.source → G y ∈ K.space →
        aZi phi (aoO (Fin 1) (Fin 2) L y) =
          (w (G y) : C) := by
  obtain ⟨i, K, V, w, hK, hV, hxV, hVi, hVK, hKt, hKR, hw, hlift⟩ :=
    abUv e d hd phi jw x
  obtain ⟨g, T, hT, hKT, hg, hgw⟩ :=
    (hw.afb hK).dYf
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have xQ : (x : X) ∈ O := by
    change x ∈ (Subtype.val : R → X) ⁻¹' O
    rwa [hOV]
  let Q := G.symm.trans (e i)
  have hQ : k7 Q Q.source := by
    have hinv := ((aTW V3 _).mp (hG i)).2
    change k7 ((e i).symm.trans G).symm
      ((e i).symm.trans G).symm.source at hinv
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using hinv
  let U := (Q.source ∩ Q ⁻¹' T) ∩ (G.target ∩ G.symm ⁻¹' O)
  have hU : IsOpen U :=
    (Q.continuousOn.isOpen_inter_preimage Q.open_source hT).inter
      (G.isOpen_inter_preimage_symm hO)
  have hxU : G x ∈ U := by
    have hxi := hVi hxV
    have hxK := hVK ⟨x, hxV, rfl⟩
    refine ⟨⟨⟨G.map_source hxG, ?_⟩, ?_⟩, G.map_source hxG, ?_⟩
    · change G.symm (G x) ∈ (e i).source
      rwa [G.left_inv hxG]
    · change e i (G.symm (G x)) ∈ T
      rw [G.left_inv hxG]
      exact hKT hxK
    · change G.symm (G x) ∈ O
      rwa [G.left_inv hxG]
  have hlocal : k7 (g ∘ Q) U :=
    (hg.comp hQ).mono hU inter_subset_left
  obtain ⟨J, hJ, hxJ, hJU, hfJ⟩ := hlocal (G x) hxU
  refine ⟨J, g ∘ Q, hJ, hxJ, fun z hz => (hJU hz).2.1, hfJ, ?_⟩
  intro y hyG hyJ
  have hyU := hJU hyJ
  have hyO : (y : X) ∈ O := by
    have h := hyU.2.2
    change G.symm (G y) ∈ O at h
    rwa [G.left_inv hyG] at h
  have hyV : y ∈ V := by rw [← hOV]; exact hyO
  have hyi := hVi hyV
  have hyK : e i y ∈ K.space := hVK ⟨y, hyV, rfl⟩
  have hval := hlift (e i y) hyK (by rw [(e i).left_inv hyi]; exact y.property)
  have cE7 : (⟨(e i).symm (e i y), by rw [(e i).left_inv hyi]; exact y.property⟩ : R) = y :=
    Subtype.ext                        ((e i).left_inv hyi)
  rw [cE7] at hval
  change aZi phi (aoO (Fin 1) (Fin 2) L y) =
    (g (e i (G.symm (G y))) : C)
  rw [G.left_inv hyG, hgw hyK]
  exact hval
end PoincareMT.aY.acr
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
theorem iWx {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ t ∈ T.ambient.faces, ∃ u ∈ T.ambient.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 4 ∧ u.card = 4 ∧ t ≠ u ∧
      (∀ v ∈ T.ambient.faces, s ⊆ v → v.card = 4 → v = t ∨ v = u) ∧
      c8 ℝ (T.ambient.m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (T.ambient.m6 s).space \
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hs hps⟩
  have hc : s.card = Module.finrank ℝ C3 := by
    simpa [Module.finrank_prod] using hscard
  have h := T.ambient.iTo
    (T.arG 2 hs) hc hps (fun x => T.chart (T.aS5 pD) (T.inverse x))
    (T.bBx pD) (T.star_injective pD) (T.dJG pD)
  simpa [Module.finrank_prod] using h
end PoincareMT.aY.aoJ
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.cqc
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "Ann" => m9 8 1
open aef bVn
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  {H : bVn s D} (N : cqc H)
theorem ngm {X : Type*} {f g : P2 → X} {τ : C3 → X}
    (hAM : Disjoint SA SM) (hAC : Disjoint SA SC) (hMC : Disjoint SM SC)
    (aas : ∀ i (x : H.aqs i), g (N.copy i x) = bgv f τ i x)
    (hτ : InjOn τ iG)
    (cwX : (SA \ interior D) ∩ f ⁻¹' (τ '' iG) = range pA)
    (c5n : (SM \ interior D) ∩ f ⁻¹' (τ '' iG) = range pL ∪ range pR)
    (cMp : (SC \ interior D) ∩ f ⁻¹' (τ '' iG) = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t)) :
    let j := N.bRs hAM hAC hMC
    {v : P2 × P2 | v.1 ∈ Ann ∧ v.2 ∈ Ann ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : N.aUK × N.aUK => (j v.1, j v.2)) ''
        {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
    {z : P2 | z ∈ Ann ∧ ∃ w ∈ Ann, g z = g w ∧ z ≠ w} =
      j '' {x : N.aUK | ∃ y : N.aUK, f x = f y ∧ (x : P2) ≠ y} := by
  have af9 : ∀ z ∈ range (N.cM8 (.inr false)) ∪
      range (N.cM8 (.inr true)), ∀ w ∈ Ann, g w = g z → w = z := by
    rintro z (⟨y, rfl⟩ | ⟨y, rfl⟩) w hw hv
    · exact (N.rCt aas hτ cwX c5n cMp hA hL hR hC
        false y hw).mp hv
    · exact (N.rCt aas hτ cwX c5n cMp hA hL hR hC
        true y hw).mp hv
  exact ⟨eCR _ (N.i2Q hAM hAC hMC)
      (N.ksT hAM hAC hMC) (N.ksS hAM hAC hMC aas) af9,
    e2r _ (N.i2Q hAM hAC hMC)
      (N.ksT hAM hAC hMC) (N.ksS hAM hAC hMC aas) af9⟩
end PoincareMT.aY.dO.cqc
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.aaU.bbC
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {j : P2 → t.Carrier} {R wS : Set M}
  {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
  (A : bbC step j R wS a b W ε)
theorem acx6 :
    ∃ Small : Set t.Carrier, Qf Small ∧
      Qf (Small ∪ A.ambient 1 '' Small) ∧
      Small ∪ A.ambient 1 '' Small ⊆
        (A.window.right.trans A.chart).symm '' interior A.support.space ∧
      Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W ∧
      (∀ u, EqOn (A.ambient u) id (j '' Ann \ Small)) ∧
      (∀ u, EqOn (A.ambient u) id ((step.projection ∘ step.inclusion) ⁻¹' W)ᶜ) ∧
      step.projection (step.inclusion (j a)) ∈ (step.projection ∘ step.inclusion) '' Small := by
  let T := A.window.right.trans A.chart
  let Small := T.symm '' closedBall (0 : V3) A.radius
  obtain ⟨hS, ksI, acx7, hfix⟩ := iQE T
    (j '' Ann) A.support.space A.source.space A.fixed.space A.radius
    A.eDz A.ksF A.ayU A.bU8
    A.motion A.ambient A.formula A.outside A.eio
  have hSW : Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' W := by
    apply (image_mono (A.eDz.trans interior_subset)).trans
    exact khh A.window A.chart A.aTZ
      (fun _ hz => (A.bc4 hz).2) (fun _ hz => (A.bc4 hz).1)
  refine ⟨Small, hS, ksI, acx7, hSW, hfix, ?_, ?_⟩
  · intro u
    exact gTB A.window A.chart A.aTZ
      (fun _ hz => (A.bc4 hz).2) (fun _ hz => (A.bc4 hz).1) (A.outside u)
  · have eWW : (0 : V3) ∈ closedBall (0 : V3) A.radius :=
      mem_closedBall_self A.radius_pos.le
    have dP4 := A.ksF (interior_subset (A.eDz eWW))
    refine ⟨T.symm 0, ⟨0, eWW, rfl⟩, ?_⟩
    have bPz : (0 : V3) ∈ A.chart.target := A.centered ▸ A.chart.map_source A.point
    change (step.projection ∘ step.inclusion) (A.window.right.symm (A.chart.symm 0)) = _
    rw [← congrFun A.window.arF _, A.window.right.right_inv dP4.2,
      ← A.centered, A.chart.left_inv A.point]
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.aaU.bbC
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {j : P2 → t.Carrier} {R wS : Set M}
  {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
  (A : bbC step j R wS a b W ε)
theorem acx4 :
    ∃ B K : SimplicialComplex ℝ V3,
      B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧ A.dvH ≤ K ∧
      B.faces = (fun face => face.image (A.motion.map 1)) '' A.arP.faces ∧
      K.faces = (fun face => face.image (A.motion.map 1)) '' A.dvG.faces ∧
      K.vertices = A.motion.map 1 '' A.dvG.vertices ∧
      B.space = A.motion.map 1 '' A.source.space ∧
      K.space = A.motion.map 1 '' A.boundary.space ∧
      K.space = B.space ∩ {z | (A.coordinates z).1.1 = 0} ∧
      B.n9 (A.parameter ∘ (A.motion.map 1).symm) ∧
      InjOn (A.parameter ∘ (A.motion.map 1).symm) B.space ∧
      MapsTo (A.parameter ∘ (A.motion.map 1).symm) B.space Ann ∧
      ∀ z ∈ B.space, z ∈ K.space ↔ (A.parameter ∘ (A.motion.map 1).symm) z ∈ Rim := by
  have e5w : A.arP.n9 (A.motion.map 1) :=
    fun face hf => A.bQ6 face (A.bQ7 hf)
  have brP : A.dvG.n9 (A.motion.map 1) :=
    fun face hf => e5w face (A.bwS hf)
  have hiB : InjOn (A.motion.map 1) A.arP.space := (A.motion.map 1).injective.injOn
  have hiK : InjOn (A.motion.map 1) A.dvG.space := (A.motion.map 1).injective.injOn
  let B := e5w.afc hiB
  let K := brP.afc hiK
  have hB : B.faces.Finite := e5w.apx hiB (A.ci7.subset A.bQ7)
  have hK : K.faces.Finite := brP.apx hiK
    (A.ci7.subset (A.bwS.trans A.bQ7))
  have hKB : K ≤ B := by
    intro face hf
    change face ∈ (brP.afc hiK).faces at hf
    change face ∈ (e5w.afc hiB).faces
    rw [brP.aq0 hiK] at hf
    rw [e5w.aq0 hiB]
    obtain ⟨mZk, mZl, rfl⟩ := hf
    exact ⟨mZk, A.bwS mZl, rfl⟩
  have hfix (z : V3) (hz : z ∈ A.dvH.space) : A.motion.map 1 z = z := by
    rcases (A.nf4.subset hz).2 with hzC | avH
    · exact A.motion.a4Q 1 z hzC
    · exact A.motion.outside 1 z avH.2
  have auI : A.dvH ≤ K := brP.f96 hiK A.cw5 hfix
  have hBs : B.space = A.motion.map 1 '' A.source.space := by
    rw [e5w.akX hiB, A.bKl]
  have hKs : K.space = A.motion.map 1 '' A.boundary.space := by
    rw [brP.akX hiK, A.i0n]
  have hinv (z : V3) (hz : z ∈ B.space) : (A.motion.map 1).symm z ∈ A.source.space := by
    obtain ⟨x, hx, rfl⟩ := hBs.subset hz
    simpa only [(A.motion.map 1).symm_apply_apply] using hx
  have oW : K.space = B.space ∩ {z | (A.coordinates z).1.1 = 0} := by
    rw [hKs, hBs, A.ksH]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, (A.height 1 x).trans hx0⟩
    · rintro ⟨⟨x, hx, rfl⟩, hx0⟩
      exact ⟨x, ⟨hx, (A.height 1 x).symm.trans hx0⟩, rfl⟩
  have hleft : LeftInvOn (A.motion.map 1).symm (A.motion.map 1) A.arP.space :=
    fun z _ => (A.motion.map 1).symm_apply_apply z
  have u7 := e5w.fuV A.bYV hiB hleft
  have dYK := e5w.gTO hiB
    (A.c49.mono A.bKl.subset) hleft
  refine ⟨B, K, hB, hK, hKB, auI, e5w.aq0 hiB,
    brP.aq0 hiK, brP.aTS hiK,
    hBs, hKs, oW, u7, dYK,
    fun z hz => A.i2L (hinv z hz), ?_⟩
  intro z hz
  have hmem : z ∈ K.space ↔ (A.motion.map 1).symm z ∈ A.boundary.space := by
    rw [hKs]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [(A.motion.map 1).symm_apply_apply] using hx
    · intro h
      exact ⟨(A.motion.map 1).symm z, h, (A.motion.map 1).apply_symm_apply z⟩
  exact hmem.trans (A.fuO _ (hinv z hz))
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acw0
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {n : ℕ} (face : Fin n → Finset V) (q7 : ∀ i, face i ∈ K.faces)
    (P : ℕ → SimplicialComplex ℝ V) (hmon : Monotone P)
    (hPK : ∀ k ≤ n, P k ≤ K)
    (hsucc : ∀ i : Fin n,
      (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (face i : Set V))
    (boundary : Fin n → Bool) (a3C : Set V)
    (zW : ∀ i : Fin n,
      (boundary i = true → (P (i.val + 1)).space ⊆ a3C) ∧
      (boundary i = false → a3C ⊆ (P i.val).space))
    {R wS W : Set M} (hF : wS = frontier R ∩ W)
    (Q : Fin n → Qa t.Carrier E)
    (B : Fin n → Qa s.Carrier E)
    (J : Fin n → SimplicialComplex ℝ E)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz E)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz E)
    (htarget : ∀ i, (Q i).target = (B i).target)
    (hval : ∀ i y, Q i y = B i (step.projection (step.inclusion y)))
    (hmaps : ∀ i,
      MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (hmark : ∀ i, boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W)
    (hJ : ∀ i, (J i).faces.Finite) (hcv : ∀ i, Convex ℝ (J i).space)
    (hJQ : ∀ i, (J i).space ⊆ (Q i).target)
    (oq : ∀ i, (B i).source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ (B i).source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
        ∀ y ∈ (B i).source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ a, IsOpen (U a))
    (aeG : ∀ i, U ⟨face i, q7 i⟩ ⊆
      (Q i).source ∩ (Q i) ⁻¹' interior (J i).space)
    (initial : c5B t K U R wS a3C) :
    ∃ states : ℕ → c5B t K U R wS a3C,
      states 0 = initial ∧
      (∀ i (hi : i < n),
        ∃ motion : bjO step K (P i) (P (i + 1)) (states i).map
          (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R wS (boundary ⟨i, hi⟩),
          (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
      ∀ i k, i ≤ k → k ≤ n → EqOn (states k).map (states i).map (P i).space := by
  classical
  have c7f : ∀ m (hm : m ≤ n),
      ∃ states : ℕ → c5B t K U R wS a3C,
        states 0 = initial ∧ ∀ i (hi : i < m),
          ∃ motion : bjO step K (P i) (P (i + 1)) (states i).map
            (Q ⟨i, hi.trans_le hm⟩) (B ⟨i, hi.trans_le hm⟩) (J ⟨i, hi.trans_le hm⟩)
            U R wS (boundary ⟨i, hi.trans_le hm⟩),
            (states (i + 1)).map = motion.ambient 1 ∘ (states i).map := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨fun _ => initial, rfl, ?_⟩
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      let a : Fin n := ⟨m, hmn⟩
      obtain ⟨states, hzero, bPs⟩ := ih (by omega)
      have aaD : ∀ x ∈ convexHull ℝ (face a : Set V),
          (states m).map x ∈ (Q a).source ∧
          Q a ((states m).map x) ∈ interior (J a).space :=
        fun x hx => aeG a ((states m).retained ⟨face a, q7 a⟩ hx)
      obtain ⟨motion⟩ := step.acw1 K (P m) (P (m + 1)) hK
        (hmon (Nat.le_succ m)) (hPK _ hm) (q7 a) (hsucc a) (boundary a) a3C (zW a)
        hF (states m).bnz (states m).region (states m).proper
        (Q a) (B a) (hQ a) (hB a) (htarget a) (hval a) (hmaps a) (hmark a)
        (J a) (hJ a) (hcv a) (hJQ a) aaD (oq a) U hU (states m).retained
      let next := (states m).move hK motion
      let f9M : ℕ → c5B t K U R wS a3C :=
        Function.update states (m + 1) next
      have aap (i : ℕ) (hi : i ≤ m) : f9M i = states i :=
        Function.update_of_ne (a := i) (a' := m + 1) (by omega) next states
      have hnext : f9M (m + 1) = next := Function.update_self _ _ _
      refine ⟨f9M, (aap 0 (Nat.zero_le m)).trans hzero, ?_⟩
      intro i hi
      by_cases him : i = m
      · subst i
        rw [aap m le_rfl, hnext]
        exact ⟨motion, rfl⟩
      · have mWb : i < m := by omega
        rw [aap i (by omega), aap (i + 1) (by omega)]
        exact bPs i mWb
  obtain ⟨states, hzero, bPs⟩ := c7f n le_rfl
  refine ⟨states, hzero, bPs, ?_⟩
  intro i k hik
  induction k, hik using Nat.le_induction with
  | base =>
    intro _
    exact fun _ _ => rfl
  | succ k hik ih =>
    intro hkn
    obtain ⟨motion, aNA⟩ := bPs k (by omega)
    intro x hx
    have hxk : x ∈ (P k).space := SimplicialComplex.zV (hmon hik) hx
    have hfix : motion.ambient 1 ((states k).map x) = (states k).map x :=
      motion.gVa 1 (mem_image_of_mem (states k).map hxk)
    calc
      (states (k + 1)).map x = motion.ambient 1 ((states k).map x) :=
        congrFun aNA x
      _ = (states k).map x := hfix
      _ = (states i).map x := ih (by omega) hx
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {aqs a3C : Set E} [T2Space X]
  {e : ι → Qa X V3} {f : E → X} {R : Set X}
  {old : aH5 e f aqs a3C R} {i : old.Index}
omit [T2Space X] in
theorem eka.aTX (D : eka old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) : D.graph (D.inverse z) = z := by
  rw [D.aU4 ⟨z, hz⟩, ← D.bnB, D.homeomorph.apply_symm_apply]
omit [T2Space X] in
theorem eka.bRa (D : eka old i)
    {Z : Set X} {L : Set (D.sample → ℝ × V3)}
    (hL : L = D.graph '' (D.core ∩ Z))
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
    z ∈ L ↔ (D.inverse z : X) ∈ Z := by
  rw [hL]
  constructor
  · rintro ⟨x, hx, hval⟩
    have heq := D.bgq x hx.1 (D.inverse z)
      (hval.trans (D.aTX z hz).symm)
    exact heq ▸ hx.2
  · intro hx
    exact ⟨D.inverse z, ⟨(D.inverse z).property, hx⟩, D.aTX z hz⟩
omit [T2Space X] in
theorem eka.e3s (D : eka old i) :
    (D.clips 2).space = old.pieces i := by
  rw [(D.bbw 2).2.1, D.dJx]
  exact inter_eq_left.mpr (fun x hx ↦ show f x ∈ D.core from
    interior_subset (D.bEi ⟨x, hx, rfl⟩))
omit [T2Space X] in
theorem eka.mZx
    (D : eka old i)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ a3C)) :
    ∃ (a : I01 ≃ₜ old.pieces i) (b : I01 ≃ₜ (D.marks (.inr 2)).space),
      a.f8 ∧ b.f8 ∧
      (∀ u : I01, (b u : D.sample → ℝ × V3) = D.graph (f (a u))) ∧
      (∀ u : I01, (D.inverse (b u) : X) = f (a u)) ∧
      (D.marks (.inr 2)).space ∩ (D.marks (.inl true)).space =
        {(b 0 : D.sample → ℝ × V3), (b 1 : D.sample → ℝ × V3)} := by
  obtain ⟨_, a, _, arc, ha, _, _, _, _, _, _, e3G, _, rP, _⟩ :=
    old.interval i hball
  have hSC : MapsTo f (old.pieces i) D.core :=
    fun x hx ↦ interior_subset (D.bEi ⟨x, hx, rfl⟩)
  have hPL : fF (D.graph ∘ f) (old.pieces i) := by
    simpa only [D.e3s] using (D.bbw 2).2.2.1
  have hA : (D.marks (.inr 2)).space = (D.graph ∘ f) '' old.pieces i :=
    (D.bbw 2).2.2.2.symm.trans
      (congrArg (fun S : Set E ↦ (D.graph ∘ f) '' S) D.e3s)
  have hB (z : D.sample → ℝ × V3) (hz : z ∈ (D.marks (.inr 2)).space) :
      z ∈ (D.marks (.inl true)).space ↔ (D.inverse z : X) ∈ frontier R :=
    D.bRa D.dJy z
      (SimplicialComplex.zV (D.bh6 (.inr 2)).1 hz)
  have fq (u : I01) : f (a u) ∈ frontier R ↔ u = 0 ∨ u = 1 := by
    rw [← (e3G u).1]
    exact rP u
  obtain ⟨b, hb, atC, hgb, kS⟩ := mZA D.core D.complex
    D.homeomorph D.graph D.inverse D.bnB D.aU4 a ha hSC hPL
      (old.ehY i D.gam) (D.marks (.inr 2)) (D.marks (.inl true))
        hA hB fq
  exact ⟨a, b, ha, hb, atC, hgb, kS⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem aaEt
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J O : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hO : O.faces.Finite)
    {D₀ U₀ W₀ : Set E} {D₁ U₁ W₁ : Set F}
    {a b : E} {c d : F} {f : E → X} {g : F → X}
    (hD₀ : c8 P2 D₀ (U₀ ∪ W₀))
    (hD₁ : c8 P2 D₁ (U₁ ∪ W₁))
    (hU₀ : c8 ℝ U₀ {a, b})
    (hW₀ : c8 ℝ W₀ {a, b})
    (hU₁ : c8 ℝ U₁ {c, d})
    (hW₁ : c8 ℝ W₁ {c, d})
    (duE : U₀ ∩ W₀ = {a, b}) (gbw : U₁ ∩ W₁ = {c, d})
    (hab : a ≠ b) (hcd : c ≠ d)
    (hcover : D₀ ∪ O.space = J.space) (ajN : D₀ ∩ O.space = W₀)
    (hf : e5 e f J.space) (hg : e5 e g D₁)
    (hfi : InjOn f J.space) (hgi : InjOn g D₁)
    (himage : f '' W₀ = g '' W₁) (ha : f a = g c) (hb : f b = g d)
    (htrace : D₁ ∩ g ⁻¹' (f '' J.space) = W₁) :
    ∃ k : E → X, e5 e k J.space ∧ InjOn k J.space ∧
      Topology.IsEmbedding (fun x : J.space ↦ k x) ∧
      EqOn k f O.space ∧ k '' D₀ = g '' D₁ ∧ k '' U₀ = g '' U₁ ∧
      k '' J.space = (f '' O.space) ∪ (g '' D₁) := by
  have hDJ : D₀ ⊆ J.space := subset_union_left.trans hcover.subset
  have hOJ : O.space ⊆ J.space := subset_union_right.trans hcover.subset
  have hWD : W₀ ⊆ D₀ := subset_union_right.trans hD₀.1
  have hWO : W₀ ⊆ O.space := ajN.symm.subset.trans inter_subset_right
  have fyM : W₁ ⊆ D₁ := subset_union_right.trans hD₁.1
  have kS : (g '' D₁) ∩ (f '' O.space) = f '' W₀ := by
    rw [inter_comm]
    exact (acu1 f g hOJ hWO fyM hfi htrace himage).1
  have hcopy := hD₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ := hcopy
  have hfD : e5 e f D₀ :=
    hDs ▸ hf.restrict_finite D hD (hDs.subset.trans hDJ)
  obtain ⟨H, hH, acwd, _, hHU, _⟩ := acwe he
    hD₀ hD₁ hU₀ hW₀ hU₁ hW₁ duE gbw hab hcd hfD hg
      (hfi.mono hDJ) hgi himage ha hb
  obtain ⟨v, hv, atL⟩ := hH
  have aBr : MapsTo v D₀ D₁ := by
    intro x hx
    rw [← atL ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hvi : InjOn v D₀ := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((atL ⟨x, hx⟩).trans (hxy.trans (atL ⟨y, hy⟩).symm))))
  have bJC : v '' D₀ = D₁ := by
    apply Subset.antisymm (image_subset_iff.mpr aBr)
    intro y hy
    obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
    exact ⟨x, x.property, (atL x).symm.trans (congrArg Subtype.val hx)⟩
  have hvU : v '' U₀ = U₁ := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hm := (hHU ⟨x, hD₀.1 (Or.inl hx)⟩).mp hx
      exact atL ⟨x, hD₀.1 (Or.inl hx)⟩ ▸ hm
    · intro y hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hD₁.1 (Or.inl hy)⟩
      have hxy : (H x : F) = y := congrArg Subtype.val hx
      exact ⟨x, (hHU x).mpr (hxy.symm ▸ hy), (atL x).symm.trans hxy⟩
  have fq : EqOn (g ∘ v) f W₀ := by
    intro x hx
    exact (congrArg g (atL ⟨x, hWD hx⟩)).symm.trans (acwd ⟨x, hx⟩).symm
  have hgv : e5 e (g ∘ v) D.space :=
    hg.afH D hD (hDs.symm ▸ hv)
      (fun _ hx ↦ aBr (hDs.subset hx))
  obtain ⟨k, hk, hkd, hko⟩ := _root_.dO.bJ8 he D O hD hO
    hgv (hf.restrict_finite O hO hOJ)
    (fun _ hx hy ↦ fq (ajN.subset ⟨hDs.subset hx, hy⟩))
  have by6 : EqOn k (g ∘ v) D₀ := hDs ▸ hkd
  have aPp (x y : E) (hx : x ∈ D₀) (hy : y ∈ O.space)
      (hxy : g (v x) = f y) : x = y := by
    obtain ⟨z, hz, hzy⟩ := kS.subset
      ⟨⟨v x, aBr hx, hxy⟩, ⟨y, hy, rfl⟩⟩
    have eaB : z = y := hfi (hDJ (hWD hz)) (hOJ hy) hzy
    have hyW : y ∈ W₀ := eaB ▸ hz
    exact hvi hx (hWD hyW) (hgi (aBr hx) (aBr (hWD hyW))
      (hxy.trans (fq hyW).symm))
  have hki : InjOn k J.space := by
    intro x hx y hy hxy
    rcases hcover.symm.subset hx with hx | hx <;>
      rcases hcover.symm.subset hy with hy | hy
    · exact hvi hx hy (hgi (aBr hx) (aBr hy)
        ((by6 hx).symm.trans (hxy.trans (by6 hy))))
    · exact aPp x y hx hy ((by6 hx).symm.trans (hxy.trans (hko hy)))
    · exact (aPp y x hy hx ((by6 hy).symm.trans (hxy.symm.trans (hko hx)))).symm
    · exact hfi (hOJ hx) (hOJ hy) ((hko hx).symm.trans (hxy.trans (hko hy)))
  have aMM : k '' D₀ = g '' D₁ := by rw [image_congr by6, image_comp, bJC]
  have hkU : k '' U₀ = g '' U₁ := by
    rw [image_congr (by6.mono (subset_union_left.trans hD₀.1)), image_comp, hvU]
  have hkJ : e5 e k J.space := by simpa only [hDs, hcover] using hk
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp (J.adC hJ)
  have hke : Topology.IsEmbedding (fun x : J.space ↦ k x) :=
    (hkJ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy ↦ Subtype.ext (hki x.property y.property hxy))).isEmbedding
  refine ⟨k, hkJ, hki, hke, hko, aMM, hkU, ?_⟩
  conv_lhs => rw [← hcover, image_union, aMM, image_congr hko]
  exact union_comm _ _
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.ccZ
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acu2
    {X ι E : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (D U W : Bool → Set E) (a b : Bool → E) (f : Bool → E → X) (R : Set X)
    (hD : ∀ i, c8 P2 (D i) (U i ∪ W i))
    (hU : ∀ i, c8 ℝ (U i) {a i, b i})
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hUW : ∀ i, U i ∩ W i = {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (hf : ∀ i, e5 e (f i) (D i)) (hfi : ∀ i, InjOn (f i) (D i))
    (himage : f false '' W false = f true '' W true)
    (ha : f false (a false) = f true (a true))
    (hb : f false (b false) = f true (b true))
    (kS : (f false '' D false) ∩ (f true '' D true) = f false '' W false)
    (hR : ∀ i, MapsTo (f i) (D i) R)
    (kZ : ∀ i x, x ∈ D i → (f i x ∈ frontier R ↔ x ∈ U i)) :
    ∃ k : P2 → X, e5 e k whole ∧ InjOn k whole ∧
      Topology.IsEmbedding (fun x : whole ↦ k x) ∧ MapsTo k whole R ∧
      (∀ x ∈ whole, k x ∈ frontier R ↔ x ∈ frontier whole) ∧
      (∀ i, k '' half i = f i '' D i) ∧
      ∀ i, k '' (half i ∩ frontier whole) = f i '' U i := by
  obtain ⟨C, hC, e1w, hCU, hCW⟩ := acu3 he D U W a b f
    hD hU hW hUW hab hf hfi himage ha hb
  choose v hv atL using hC
  have kF (i : Bool) : ∃ L : SimplicialComplex ℝ P2,
      L.faces.Finite ∧ L.space = half i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := cL0 i
    exact ⟨L, hL, hLs⟩
  choose L hL hLs using kF
  have aBr (i : Bool) : MapsTo (v i) (half i) (D i) := by
    intro x hx
    rw [← atL i ⟨x, hx⟩]
    exact (C i ⟨x, hx⟩).property
  have hvi (i : Bool) : InjOn (v i) (half i) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((C i).injective (Subtype.ext
      ((atL i ⟨x, hx⟩).trans (hxy.trans (atL i ⟨y, hy⟩).symm))))
  have bJC (i : Bool) : v i '' half i = D i := by
    apply Subset.antisymm (image_subset_iff.mpr (aBr i))
    intro y hy
    obtain ⟨x, hx⟩ := (C i).surjective ⟨y, hy⟩
    exact ⟨x, x.property, (atL i x).symm.trans (congrArg Subtype.val hx)⟩
  have hfv (i : Bool) : e5 e (f i ∘ v i) (L i).space :=
    (hf i).afH (L i) (hL i) ((hLs i).symm ▸ hv i)
      (fun _ hx ↦ aBr i ((hLs i).subset hx))
  have hagree (x : P2) (hx : x ∈ aAh) : f false (v false x) = f true (v true x) := by
    have hx₀ := (cL0 false).1 (egR false hx)
    have hx₁ := (cL0 true).1 (egR true hx)
    rw [← atL false ⟨x, hx₀⟩, ← atL true ⟨x, hx₁⟩]
    exact e1w ⟨x, hx⟩
  obtain ⟨k, hk, hk₀, hk₁⟩ := _root_.dO.bJ8 he
    (L false) (L true) (hL false) (hL true) (hfv false) (hfv true)
    (fun x hx hy ↦ hagree x (qUe.subset ⟨(hLs false).subset hx, (hLs true).subset hy⟩))
  have bUQ (i : Bool) : EqOn k (f i ∘ v i) (half i) := by
    cases i
    · exact hLs false ▸ hk₀
    · exact hLs true ▸ hk₁
  have bhZ : e5 e k whole := by
    simpa only [hLs, egN] using hk
  have aPp (x y : P2) (hx : x ∈ half false) (hy : y ∈ half true)
      (hxy : f false (v false x) = f true (v true y)) : x = y := by
    obtain ⟨z, hz, hzx⟩ := kS.subset
      ⟨⟨v false x, aBr false hx, rfl⟩, ⟨v true y, aBr true hy, hxy.symm⟩⟩
    have bcz : z = v false x := hfi false ((hD false).1 (Or.inr hz))
      (aBr false hx) hzx
    have mKv : v false x ∈ W false := bcz ▸ hz
    have hxW : x ∈ aAh := (hCW false ⟨x, hx⟩).mp ((atL false ⟨x, hx⟩).symm ▸ mKv)
    have hx₁ := (cL0 true).1 (egR true hxW)
    exact hvi true hx₁ hy (hfi true (aBr true hx₁) (aBr true hy)
      ((hagree x hxW).symm.trans hxy))
  have hki : InjOn k whole := by
    intro x hx y hy hxy
    rcases egN.symm.subset hx with hx | hx <;>
      rcases egN.symm.subset hy with hy | hy
    · exact hvi false hx hy (hfi false (aBr false hx) (aBr false hy)
        ((bUQ false hx).symm.trans (hxy.trans (bUQ false hy))))
    · exact aPp x y hx hy ((bUQ false hx).symm.trans (hxy.trans (bUQ true hy)))
    · exact (aPp y x hy hx ((bUQ false hy).symm.trans
        (hxy.symm.trans (bUQ true hx)))).symm
    · exact hvi true hx hy (hfi true (aBr true hx) (aBr true hy)
        ((bUQ true hx).symm.trans (hxy.trans (bUQ true hy))))
  let : CompactSpace whole := isCompact_iff_compactSpace.mp gR7.isCompact
  have hke := (bhZ.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hxy ↦ Subtype.ext (hki x.property y.property hxy))).isEmbedding
  have hvU (i : Bool) (x : P2) (hx : x ∈ half i) :
      v i x ∈ U i ↔ x ∈ frontier whole := by
    rw [← atL i ⟨x, hx⟩]
    exact hCU i ⟨x, hx⟩
  refine ⟨k, bhZ, hki, hke, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases egN.symm.subset hx with hx | hx
    · rw [bUQ false hx]
      exact hR false (aBr false hx)
    · rw [bUQ true hx]
      exact hR true (aBr true hx)
  · intro x hx
    rcases egN.symm.subset hx with hx | hx
    · rw [bUQ false hx]
      exact (kZ false _ (aBr false hx)).trans (hvU false x hx)
    · rw [bUQ true hx]
      exact (kZ true _ (aBr true hx)).trans (hvU true x hx)
  · intro i
    rw [image_congr (bUQ i), image_comp, bJC i]
  · intro i
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨v i x, (hvU i x hx.1).mpr hx.2, (bUQ i hx.1).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := (bJC i).symm.subset ((hD i).1 (Or.inl hy))
      exact ⟨x, ⟨hx, (hvU i x hx).mp (hxy.symm ▸ hy)⟩,
        (bUQ i hx).trans (congrArg (f i) hxy)⟩
end PoincareMT.aY.dO.Annuli.ccZ
end
section
open Set Metric
namespace PoincareMT.aY
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
theorem acpQ
    {X A B : Type*} [Qb X] [T2Space X]
    [Qb A] [CompactSpace A]
    [Qb B] [CompactSpace B] [PreconnectedSpace B]
    {K S O : Set X} (C : (A × I) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K)
    (hzero : ∀ z, (C z : X) ∈ S ↔ (z.2 : ℝ) = 0)
    (p : B × J → X) (hp : Qh p)
    (hpO : ∀ b, p (b,⟨0,by norm_num⟩) ∈ O)
    (kZ : ∀ z, p z ∈ S ↔ (z.2 : ℝ) = 0) :
    ∃ (a δ : ℝ) (positive : Bool),
      0 < a ∧ a < 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ z : B × J, (z.2 : ℝ) ≤ a → p z ∈ O) ∧
      (∀ z : B × J, (z.2 : ℝ) ∈ Ioc 0 a → ∀ w : A × I,
        (C w : X) = p z →
        if positive then 0 < (w.2 : ℝ) else (w.2 : ℝ) < 0) ∧
      ∀ w : A × I,
        (if positive then (w.2 : ℝ) ∈ Ico (-δ) 0 else (w.2 : ℝ) ∈ Ioc 0 δ) →
        (C w : X) ∉ range p := by
  classical
  let j0 : J := ⟨0, by norm_num⟩
  have hbase : (univ : Set B) ×ˢ {j0} ⊆ p ⁻¹' O := by
    rintro ⟨b,t⟩ ⟨_,ht⟩
    have ht' : t = j0 := ht
    subst t
    exact hpO b
  obtain ⟨u,v,_,hv,hu,h0v,huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hO.preimage hp) hbase
  obtain ⟨r,hr,hrv⟩ := Metric.isOpen_iff.mp hv j0 (h0v (mem_singleton j0))
  let a := min (r / 2) (1 / 2 : ℝ)
  have ha : 0 < a := lt_min (half_pos hr) (by norm_num)
  have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have har : a < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hmaps (z : B × J) (hz : (z.2 : ℝ) ≤ a) : p z ∈ O := by
    apply huv ⟨hu (mem_univ z.1),hrv ?_⟩
    change dist (z.2 : ℝ) (0 : ℝ) < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg z.2.property.1]
    exact hz.trans_lt har
  let T := Ioc (0 : ℝ) a
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  let inc : B × T → B × J := fun z => (z.1,⟨z.2, z.2.property.1.le,
    z.2.property.2.trans ha1.le⟩)
  have hinc : Qh inc := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  let lift : B × T → K := fun z => ⟨p (inc z),hOK (hmaps _ z.2.property.2)⟩
  have hlift : Qh lift := (hp.comp hinc).subtype_mk _
  let height : B × T → ℝ := fun z => (C.symm (lift z)).2
  have ju : Qh height := continuous_subtype_val.comp
    (continuous_snd.comp (C.symm.continuous.comp hlift))
  have hnonzero (z : B × T) : height z ≠ 0 := by
    intro hz
    have hm := (hzero (C.symm (lift z))).mpr hz
    rw [C.apply_symm_apply] at hm
    exact (ne_of_gt z.2.property.1) ((kZ (inc z)).mp hm)
  obtain ⟨positive,hsign⟩ : ∃ positive : Bool, ∀ z : B × T,
      if positive then 0 < height z else height z < 0 := by
    rcases isPreconnected_univ.mapsTo_Ioi_or_Iio ju.continuousOn
      (fun z _ => hnonzero z) with hpos | hneg
    · exact ⟨true,fun z => hpos (mem_univ z)⟩
    · exact ⟨false,fun z => hneg (mem_univ z)⟩
  have oL (z : B × J) (hz : (z.2 : ℝ) ∈ Ioc 0 a) (w : A × I)
      (hw : (C w : X) = p z) :
      if positive then 0 < (w.2 : ℝ) else (w.2 : ℝ) < 0 := by
    let z' : B × T := (z.1,⟨z.2,hz⟩)
    have hi : inc z' = z := Prod.ext rfl (Subtype.ext rfl)
    have heq : C w = lift z' := Subtype.ext (by simpa only [lift,hi] using hw)
    have hh : C.symm (lift z') = w := by rw [←heq,C.symm_apply_apply]
    simpa only [height,hh] using hsign z'
  let core := p '' {z : B × J | a ≤ (z.2 : ℝ)}
  have lP : Qf core := ((isClosed_le continuous_const
    (continuous_subtype_val.comp continuous_snd)).isCompact).image hp
  have iMC (x : A) : (C (x,⟨0,by norm_num⟩) : X) ∈ coreᶜ := by
    rintro ⟨z,hz,heq⟩
    have hzS : p z ∈ S := heq ▸ (hzero (x,⟨0,by norm_num⟩)).mpr rfl
    have ht := (kZ z).mp hzS
    change a ≤ (z.2 : ℝ) at hz
    rw [ht] at hz
    exact (not_le_of_gt ha) hz
  obtain ⟨δ,hδ,aqE,aG1⟩ :=
    (continuous_subtype_val.comp C.continuous).ciJ
      lP.isClosed.isOpen_compl iMC
  refine ⟨a,δ,positive,ha,ha1,hδ,aqE,hmaps,oL,?_⟩
  intro w hw hpw
  obtain ⟨z,heq⟩ := hpw
  have htime : |(w.2 : ℝ)| ≤ δ := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw ⊢ <;>
      exact abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have iMD := aG1 w.1 w.2 htime
  have hta : (z.2 : ℝ) < a := by
    by_contra hn
    exact iMD ⟨z,le_of_not_gt hn,heq⟩
  have ht0 : (w.2 : ℝ) ≠ 0 := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw ⊢ <;>
      linarith [hw.1,hw.2]
  have htz : 0 < (z.2 : ℝ) := by
    apply lt_of_le_of_ne z.2.property.1
    intro hz
    exact ht0 ((hzero w).mp (heq ▸ (kZ z).mpr hz.symm))
  have hs := oL z ⟨htz,hta.le⟩ w heq.symm
  cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw hs <;>
    linarith [hw.1,hw.2]
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
theorem j3.acuM
    {Z X ι T : Type*} [Qc Z] [Qd ℝ Z]
    [FiniteDimensional ℝ Z] [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) (hR : Qf R) (hconn : IsConnected R)
    (A : SimplicialComplex ℝ Z) (hA : A.faces.Finite)
    (f : T → ℝ × Z → X)
    (hf : ∀ i, e5 e (f i) (Icc (-1 : ℝ) 1 ×ˢ A.space))
    (hfi : ∀ i, InjOn (f i) (Icc (-1 : ℝ) 1 ×ˢ A.space))
    (hfR : ∀ i, MapsTo (f i) (Icc (-1 : ℝ) 1 ×ˢ A.space) R)
    (hfB : ∀ i (b : Bool) z, z ∈ A.space → f i (if b then 1 else -1, z) ∈ frontier R) :
    ∃ (s : Finset R) (K : SimplicialComplex ℝ (s → ℝ × (Fin 3 → ℝ)))
      (HB : K.space ≃ₜ frontier R) (c : (s → ℝ × (Fin 3 → ℝ)) × ℝ → X)
      (a : ℝ) (rim : T → Bool → Z → (s → ℝ × (Fin 3 → ℝ)))
      (g : T → ℝ × Z → X),
      K.faces.Finite ∧ 0 < a ∧ a < 1 ∧
      e5 e c (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) 1) => c z) ∧
      MapsTo c (K.space ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ z : K.space, c (z, 0) = HB z) ∧
      (∀ z ∈ K.space ×ˢ Icc (0 : ℝ) 1, c z ∈ frontier R ↔ z.2 = 0) ∧
      IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) a))) ∧
      ∀ i,
        (∀ b, fF (rim i b) A.space) ∧
        (∀ b, MapsTo (rim i b) A.space K.space) ∧
        (∀ b z, z ∈ A.space → c (rim i b z, 0) = f i (if b then 1 else -1, z)) ∧
        e5 e (g i) (Icc (-2 : ℝ) 2 ×ˢ A.space) ∧
        InjOn (g i) (Icc (-2 : ℝ) 2 ×ˢ A.space) ∧
        MapsTo (g i) (Icc (-2 : ℝ) 2 ×ˢ A.space) R ∧
        (∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ A.space, g i z ∈ frontier R ↔ z.1 = -2 ∨ z.1 = 2) ∧
        (∀ (b : Bool) z, z ∈ A.space → g i (if b then 2 else -2, z) = f i (if b then 1 else -1, z)) ∧
        (g i '' (Icc (-2 : ℝ) 2 ×ˢ A.space)) ∩ (c '' (K.space ×ˢ Ico (0 : ℝ) a)) =
          c '' (((rim i false '' A.space) ∪ (rim i true '' A.space)) ×ˢ Ico (0 : ℝ) a) := by
  obtain ⟨s, K, HB, c, eps, G, hK, oQ, cHe, hc, hi, hm, hb, hp,
    hGi, anu, dWN, axV, _, bOM, ho⟩ :=
    he.acuN hR hconn
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have ha : 0 < eps / 2 := half_pos oQ
  have ha1 : eps / 2 < 1 := (half_lt_self oQ).trans cHe
  have hci : InjOn c (K.space ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq)
  have nfz : ∀ z : K.space,
      (G ⟨c (z, 0), hm _ ⟨z.property, by norm_num⟩⟩ : X) = c (z, eps / 2) := by
    intro z
    simpa only [zero_div, add_zero] using
      axV ⟨(z, 0), ⟨z.property, le_rfl, oQ.le⟩⟩ _ rfl
  have nfA : ∀ x : R, (G x : X) ∉ c '' (K.space ×ˢ Ico (0 : ℝ) (eps / 2)) :=
    fun x => (dWN.subset ⟨x, rfl⟩).2
  have e2V : ∀ x : R, (G x : X) ∈ interior R := fun x => bOM ⟨x, rfl⟩
  have acg := fun i => acuF he ⟨x₀, hx₀⟩ K hK HB
    c ha ha1.le hc hci hm hb (fun z hz => hp ⟨z, hz⟩) G hGi anu nfz nfA e2V
    A hA (f i) (hf i) (hfi i) (hfR i) (hfB i)
  choose rim g hg using acg
  exact ⟨s, K, HB, c, eps / 2, rim, g, hK, ha, ha1, hc, hi, hm, hb,
    fun z hz => hp ⟨z, hz⟩, ho _ ha (half_le_self oQ.le), hg⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.actC
    {E V X ι I J : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qd ℝ V]
    [Qb X] {e : ι → Qa X V}
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qe p × Qe p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    [Finite I] [Finite J] (a b : I → P2) (c d : J → P2)
    (hcd : ∀ j, c j ≠ d j)
    (ej2 : ∀ i k, i ≠ k →
      segment ℝ (a i) (b i) ∩ segment ℝ (a k) (b k) ⊆ {a i, b i})
    (ej3 : ∀ j k, j ≠ k →
      segment ℝ (c j) (d j) ∩ segment ℝ (c k) (d k) ⊆ {c j, d j})
    (C₀ C₁ : Set (Qe p × Qe p))
    (ej4 : ∀ z ∈ Icc (-p) (2 * p) ×ˢ Icc (-p) (2 * p),
      ((z.1 : Qe p), (z.2 : Qe p)) ∈ C₀ ↔
        z ∈ ⋃ i, segment ℝ (a i) (b i))
    (gd5 : ∀ z ∈ Icc (-p) (2 * p) ×ˢ Icc (-p) (2 * p),
      ((z.1 : Qe p), (z.2 : Qe p)) ∈ C₁ ↔
        z ∈ ⋃ j, segment ℝ (c j) (d j)) :
    ∃ v : P2, ‖v‖ < p / 4 ∧
      (((fun q => (h q : X)) '' C₀) ∩
        (fun q => (h q : X)) '' ((fun q => q + ((v.1 : Qe p), (v.2 : Qe p))) '' C₁)).Finite ∧
      ∀ x ∈ ((fun q => (h q : X)) '' C₀) ∩
        (fun q => (h q : X)) '' ((fun q => q + ((v.1 : Qe p), (v.2 : Qe p))) '' C₁),
        ∃ δ : ℝ, 0 < δ ∧ ∃ u : P2 → X,
          e5 e u (Icc (-δ) δ ×ˢ Icc (-δ) δ) ∧
          InjOn u (Icc (-δ) δ ×ˢ Icc (-δ) δ) ∧
          MapsTo u (Icc (-δ) δ ×ˢ Icc (-δ) δ) S ∧ u 0 = x ∧
          (∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ,
            u z ∈ (fun q => (h q : X)) '' C₀ ↔ z.2 = 0) ∧
          ∀ z ∈ Icc (-δ) δ ×ˢ Icc (-δ) δ,
            u z ∈ (fun q => (h q : X)) ''
              ((fun q => q + ((v.1 : Qe p), (v.2 : Qe p))) '' C₁) ↔ z.1 = 0 := by
  let k (q : Qe p × Qe p) : X := h q
  have hki : Function.Injective k := by
    intro q r heq
    exact h.injective (Subtype.ext heq)
  have hmem (q : Qe p × Qe p) (D : Set (Qe p × Qe p)) :
      k q ∈ k '' D ↔ q ∈ D := by
    constructor
    · rintro ⟨r, hr, heq⟩
      exact hki heq ▸ hr
    · intro hq
      exact ⟨q, hq, rfl⟩
  obtain ⟨v, hv, hfinite, abp⟩ :=
    actz a b c d hcd ej2 ej3
      C₀ C₁ ej4 gd5
  let D := (fun q => q + ((v.1 : Qe p), (v.2 : Qe p))) '' C₁
  have hpre (x : X) (hx : x ∈ k '' C₀ ∩ k '' D) :
      ∃ q ∈ C₀ ∩ D, k q = x := by
    obtain ⟨q, hq, rfl⟩ := hx.1
    exact ⟨q, ⟨hq, (hmem q D).mp hx.2⟩, rfl⟩
  refine ⟨v, hv, ?_, ?_⟩
  · exact (hfinite.image k).subset (fun x hx => hpre x hx)
  · intro x hx
    obtain ⟨q, hq, hqx⟩ := hpre x hx
    obtain ⟨A, U, hU, aSt, hA0q, dHQ, b45⟩ := abp q hq
    obtain ⟨δ, hδ, u, hu, hui, huS, hu0, gej, gek⟩ :=
      M.actw H F hF aos h hvalue A hU aSt
        (C₀ := k '' C₀) (C₁ := k '' D)
        (fun z hz => (hmem _ C₀).trans (dHQ z hz))
        (fun z hz => (hmem _ D).trans (b45 z hz))
    refine ⟨δ, hδ, u, hu, hui, huS, ?_, gej, gek⟩
    exact hu0.trans ((congrArg k hA0q).trans hqx)
end PoincareMT.aY.aqa
end
section
open Set Geometry Metric
namespace PoincareMT.aY.aqa
open dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => unitInterval
theorem aGT.acty
    {E V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb X] {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qe p × Qe p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (a : V2 → X) (ha : e5 e a Q)
    (haS : MapsTo a Q S) (hai : InjOn a Q) :
    ∃ r : ℝ → P2, fF r (Icc (0 : ℝ) 1) ∧
      (∀ t : I, (h (((r t).1 : Qe p), ((r t).2 : Qe p)) : X) = a (acZ t)) ∧
      (∀ s t : I,
        (((r s).1 : Qe p), ((r s).2 : Qe p)) =
          (((r t).1 : Qe p), ((r t).2 : Qe p)) ↔
        s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      (fun t => (h (((r t).1 : Qe p), ((r t).2 : Qe p)) : X)) '' Icc (0 : ℝ) 1 =
        a '' Q := by
  let aq : C(Q, S) := ⟨fun z => ⟨a z, haS z.property⟩, ha.continuousOn.domRestrict.subtype_mk _⟩
  let angular : C(I, Qe p × Qe p) :=
    ⟨fun t => h.symm (aq (acZ t)), by fun_prop⟩
  obtain ⟨z₀, hz₀⟩ := e5f p (angular 0)
  let ksh : C(I, AddCircle p) := ⟨fun t => (angular t).1, by fun_prop⟩
  let ksi : C(I, AddCircle p) := ⟨fun t => (angular t).2, by fun_prop⟩
  have rAu : ksh 0 = ((z₀.1 : ℝ) : Qe p) := (congrArg Prod.fst hz₀).symm
  have d6R : ksi 0 = ((z₀.2 : ℝ) : Qe p) := (congrArg Prod.snd hz₀).symm
  let cov := AddCircle.isCoveringMap_coe p
  let l₀ := cov.liftPath ksh (z₀.1 : ℝ) rAu
  let l₁ := cov.liftPath ksi (z₀.2 : ℝ) d6R
  have hl₀ (t : I) : (l₀ t : Qe p) = ksh t :=
    congrFun (cov.liftPath_lifts ksh (z₀.1 : ℝ) rAu) t
  have hl₁ (t : I) : (l₁ t : Qe p) = ksi t :=
    congrFun (cov.liftPath_lifts ksi (z₀.2 : ℝ) d6R) t
  let rr : C(I, P2) := ⟨fun t => (l₀ t, l₁ t), by fun_prop⟩
  let r (t : ℝ) : P2 := if ht : t ∈ Icc (0 : ℝ) 1 then rr ⟨t, ht⟩ else 0
  have aDn (t : I) : r t = rr t := by simp only [r, dif_pos t.property]
  have aAt (t : I) :
      (((r t).1 : Qe p), ((r t).2 : Qe p)) = angular t := by
    rw [aDn]
    exact Prod.ext (hl₀ t) (hl₁ t)
  have hpoint (t : I) :
      (h (((r t).1 : Qe p), ((r t).2 : Qe p)) : X) = a (acZ t) := by
    rw [aAt]
    exact congrArg Subtype.val (h.apply_symm_apply _)
  obtain ⟨J, hJ, hJs, lW⟩ := khG
  have dhm : e5 e (a ∘ dYL) J.space :=
    ha.afH J hJ ⟨J, hJ, rfl, lW⟩
      (fun t _ => (acZ.extend t).property)
  have hrc : Qg r J.space := by
    rw [hJs, continuousOn_iff_continuous_domRestrict]
    exact rr.continuous.congr (fun t => (aDn t).symm)
  have hfr : e5 e
      (fun t => (h (((r t).1 : Qe p), ((r t).2 : Qe p)) : X)) J.space :=
    dhm.congr (fun t ht => by
      change a (dYL t) = _
      rw [khF ⟨t, hJs.subset ht⟩]
      exact (hpoint ⟨t, hJs.subset ht⟩).symm)
  have aYp := M.rAs lV H F hF aos h hvalue J hJ hrc hfr
  refine ⟨r, hJs ▸ aYp, hpoint, ?_, ?_⟩
  · intro s t
    constructor
    · intro heq
      have heqa : a (acZ s) = a (acZ t) :=
        (hpoint s).symm.trans ((congrArg (fun z => (h z : X)) heq).trans (hpoint t))
      exact nbS s t (Subtype.ext
        (hai (acZ s).property (acZ t).property heqa))
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · rw [aAt, aAt]
        change h.symm (aq (acZ 0)) = h.symm (aq (acZ 1))
        rw [Path.source, Path.target]
      · rw [aAt, aAt]
        change h.symm (aq (acZ 1)) = h.symm (aq (acZ 0))
        rw [Path.source, Path.target]
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨acZ ⟨t, ht⟩, (acZ ⟨t, ht⟩).property, (hpoint ⟨t, ht⟩).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht⟩ := f9b ⟨z, hz⟩
      exact ⟨t, t.property, (hpoint t).trans (congrArg a (congrArg Subtype.val ht))⟩
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.actx
    {E Z V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc Z] [Qd ℝ Z] [FiniteDimensional ℝ Z]
    [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb X] {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qe p × Qe p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (J : SimplicialComplex ℝ Z) (hJ : J.faces.Finite)
    (k : Z → Qe p × Qe p) (hk : Qg k J.space)
    (hf : e5 e (fun z => (h (k z) : X)) J.space)
    (v : Z → P2) (hv : fF v J.space) :
    e5 e
      (fun z => (h (k z + (((v z).1 : Qe p), ((v z).2 : Qe p))) : X)) J.space := by
  have hp : 0 < p := Fact.out
  let g (z : Z) : X := h (k z + (((v z).1 : Qe p), ((v z).2 : Qe p)))
  have hgc : Qg g J.space :=
    continuous_subtype_val.comp_continuousOn (h.continuous.comp_continuousOn
      (hk.add ((AddCircle.continuous_mk' p).comp_continuousOn hv.continuousOn.fst |>.prodMk
        ((AddCircle.continuous_mk' p).comp_continuousOn hv.continuousOn.snd))))
  refine ⟨hgc, ?_⟩
  intro x
  obtain ⟨a, ha⟩ := e5f p (k x)
  let Q := (AddCircle.openPartialHomeomorphCoe p ((a.1 : ℝ) - p / 2)).prod
    (AddCircle.openPartialHomeomorphCoe p ((a.2 : ℝ) - p / 2))
  have haQ : ((a.1 : ℝ), (a.2 : ℝ)) ∈ Q.source := by
    change ((a.1 : ℝ) ∈ Ioo ((a.1 : ℝ) - p / 2) ((a.1 : ℝ) - p / 2 + p)) ∧
      ((a.2 : ℝ) ∈ Ioo ((a.2 : ℝ) - p / 2) ((a.2 : ℝ) - p / 2 + p))
    constructor <;> constructor <;> linarith
  have hxQ : k x ∈ Q.target := ha ▸ Q.map_source haQ
  obtain ⟨N, W, hN, hNJ, hW, hxW, hWN, hNQ⟩ :=
    J.a7f hJ x
      (Q.open_target.preimage hk.domRestrict) hxQ
  have hnQ (z : Z) (hz : z ∈ N.space) : k z ∈ Q.target :=
    hNQ (show (⟨z, hNJ hz⟩ : J.space) ∈ Subtype.val ⁻¹' N.space from hz)
  let r : Z → P2 := Q.symm ∘ k
  have hrc : Qg r N.space :=
    Q.symm.continuousOn.comp (hk.mono hNJ) (fun z hz => hnQ z hz)
  have aDn (z : Z) (hz : z ∈ N.space) :
      (((r z).1 : Qe p), ((r z).2 : Qe p)) = k z := Q.right_inv (hnQ z hz)
  have hfr : e5 e
      (fun z => (h (((r z).1 : Qe p), ((r z).2 : Qe p)) : X)) N.space :=
    (hf.restrict_finite N hN hNJ).congr (fun z hz => by rw [aDn z hz])
  have hr := M.rAs lV H F hF aos h hvalue N hN hrc hfr
  have b5g := M.nfq H F hF aos h hvalue N hN
    (hr.add (hv.restrict N hN hNJ))
  have hgN : e5 e g N.space := b5g.congr (by
    intro z hz
    change (h (((r z + v z).1 : AddCircle p), ((r z + v z).2 : AddCircle p)) : X) = _
    simp only [Prod.fst_add, Prod.snd_add, AddCircle.coe_add]
    change (h ((((r z).1 : AddCircle p), ((r z).2 : AddCircle p)) +
      (((v z).1 : Qe p), ((v z).2 : Qe p))) : X) = _
    rw [aDn z hz])
  have hxN : (x : Z) ∈ N.space := hWN ⟨x, hxW, rfl⟩
  obtain ⟨i, L, U, hL, hLN, hU, hxU, hUL, htarget, oA⟩ := hgN.coordinates ⟨x, hxN⟩
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  have xQ : (x : Z) ∈ O := by
    change (⟨x, hxN⟩ : N.space) ∈ Subtype.val ⁻¹' O
    rw [hOU]
    exact hxU
  refine ⟨i, L, W ∩ (Subtype.val : J.space → Z) ⁻¹' O, hL, hLN.trans hNJ,
    hW.inter (hO.preimage continuous_subtype_val), ⟨hxW, xQ⟩, ?_, htarget, oA⟩
  rintro z ⟨y, hy, rfl⟩
  have hyN : (y : Z) ∈ N.space := hWN ⟨y, hy.1, rfl⟩
  have hyU : (⟨y, hyN⟩ : N.space) ∈ U := by rw [← hOU]; exact hy.2
  exact hUL ⟨⟨y, hyN⟩, hyU, rfl⟩
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.acs1
    {D X ι : Type*} [Qc D] [Qd ℝ D]
    [Qb X] {e : ι → Qa X V3}
    {S T U : Set X} {K : SimplicialComplex ℝ D} {g : D → X} {a : Finset D}
    (h : apP e S K g a)
    (hU : IsOpen U) (u6 : g '' convexHull ℝ (a : Set D) ⊆ U)
    (hST : ∀ x ∈ U, x ∈ S ↔ x ∈ T) :
    apP e T K g a := by
  intro y hy
  have hyU := u6 hy.2
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, k9⟩ :=
    h y ⟨(hST y hyU).mpr hy.1, hy.2⟩
  let W := V ∩ (B.target ∩ B.symm ⁻¹' U)
  refine ⟨B, W, F, hB, hyB,
    hV.inter (B.isOpen_inter_preimage_symm hU),
    ⟨hyV, B.map_source hyB, ?_⟩, (fun _ hz => hz.2.1), hF, ?_, ?_, k9⟩
  · change B.symm (B y) ∈ U
    simpa only [B.left_inv hyB] using hyU
  · intro z hz
    exact (hST _ hz.2.2).symm.trans (hFS z hz.1)
  · intro z hz
    exact hFL z hz.1
theorem acs0
    {D X ι : Type*} [Qc D] [Qd ℝ D]
    [Qb X] {e : ι → Qa X V3}
    {S T U : Set X} {K : SimplicialComplex ℝ D} {g : D → X} {a : Finset D}
    (hfinite : (S ∩ (g '' convexHull ℝ (a : Set D))).Finite)
    (abp : apP e S K g a)
    (hU : IsOpen U) (u6 : g '' convexHull ℝ (a : Set D) ⊆ U)
    (hST : ∀ x ∈ U, x ∈ S ↔ x ∈ T) :
    (T ∩ (g '' convexHull ℝ (a : Set D))).Finite ∧
      apP e T K g a := by
  refine ⟨hfinite.subset ?_, abp.acs1 hU u6 hST⟩
  intro y hy
  exact ⟨(hST y (u6 hy.2)).mpr hy.1, hy.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem rAj
    {E X ι : Type*} [Qc E] [Qd ℝ E] [Qi E]
    [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (K : SimplicialComplex ℝ E) {g : E → X}
    {p q : E} (hpq : ({p, q} : Finset E) ∈ K.faces)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (A : V3 →ᴬ[ℝ] ℝ)
    (hS : ∀ z ∈ B.target, B.symm z ∈ S ↔ A z = 0)
    (hp : A (B (g p)) < 0) (hq : 0 < A (B (g q)))
    (k9 : ∀ t ∈ K.faces, ({p, q} : Finset E) ⊆ t →
      MapsTo g (convexHull ℝ (t : Set E)) B.source ∧
      ∃ D : E →ᴬ[ℝ] V3, EqOn (B ∘ g) D (convexHull ℝ (t : Set E))) :
    (S ∩ (g '' convexHull ℝ ({p, q} : Set E))).Finite ∧
      apP e S K g {p, q} := by
  obtain ⟨hmap, D, hD⟩ := k9 {p, q} hpq (Subset.refl _)
  have nff : MapsTo g (segment ℝ p q) B.source := by
    simpa only [Finset.coe_pair, convexHull_pair] using hmap
  have nfg : EqOn (B ∘ g) D (segment ℝ p q) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hD
  have hDp : D p = B (g p) := (nfg (left_mem_segment ℝ p q)).symm
  have hDq : D q = B (g q) := (nfg (right_mem_segment ℝ p q)).symm
  have himage : (B ∘ g) '' segment ℝ p q = segment ℝ (B (g p)) (B (g q)) := by
    rw [image_congr nfg]
    have hh : D '' segment ℝ p q = segment ℝ (D p) (D q) :=
      image_segment ℝ D.toAffineMap p q
    simpa only [hDp, hDq] using hh
  have aar (z : V3) (hz : z ∈ B.target) :
      B.symm z ∈ g '' segment ℝ p q ↔ z ∈ segment ℝ (B (g p)) (B (g q)) := by
    rw [← himage]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, (congrArg B hxy).trans (B.right_inv hz)⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, (B.left_inv (nff hx)).symm.trans (congrArg B.symm hxy)⟩
  have abp (y : X) (hy : y ∈ S ∩ (g '' segment ℝ p q)) :
      ∃ (F : C3 ≃ᴬ[ℝ] V3) (V : Set V3),
        y ∈ B.source ∧ IsOpen V ∧ B y ∈ V ∧ V ⊆ B.target ∧ F 0 = B y ∧
        (∀ z, A (F z) = z.2) ∧
        ∀ z, F z ∈ V → (F z ∈ segment ℝ (B (g p)) (B (g q)) ↔ z.1 = 0) := by
    obtain ⟨x, hx, hxy⟩ := hy.2
    have hyB : y ∈ B.source := hxy ▸ nff hx
    have cUZ : B y ∈ segment ℝ (B (g p)) (B (g q)) := by
      apply (aar _ (B.map_source hyB)).mp
      simpa only [B.left_inv hyB] using hy.2
    have hyzero : A (B y) = 0 := (hS _ (B.map_source hyB)).mp
      (by simpa only [B.left_inv hyB] using hy.1)
    obtain ⟨F, V, hV, hyV, hVB, hF, ju, u6⟩ :=
      acsE (by simp) A hp hq cUZ hyzero
        B.open_target (B.map_source hyB)
    exact ⟨F, V, hyB, hV, hyV, hVB, hF, ju, u6⟩
  have hfinite : (S ∩ (g '' segment ℝ p q)).Finite := by
    apply Set.Subsingleton.finite
    intro y hy z hz
    obtain ⟨F, V, hyB, _, _, hVB, hF, ju, _⟩ := abp y hy
    obtain ⟨x, hx, hxz⟩ := hz.2
    have hzB : z ∈ B.source := hxz ▸ nff hx
    have cSD : B z ∈ segment ℝ (B (g p)) (B (g q)) := by
      apply (aar _ (B.map_source hzB)).mp
      simpa only [B.left_inv hzB] using hz.2
    have c3b : A (B z) = 0 := (hS _ (B.map_source hzB)).mp
      (by simpa only [B.left_inv hzB] using hz.1)
    have bL5 : A (B y) = 0 := by rw [← hF, ju]; rfl
    obtain ⟨ty, _, hty⟩ := (segment_eq_image_lineMap ℝ _ _).subset
      ((aar _ (B.map_source hyB)).mp (by simpa only [B.left_inv hyB] using hy.2))
    obtain ⟨tz, _, htz⟩ := (segment_eq_image_lineMap ℝ _ _).subset cSD
    have bx2 := congrArg A.toAffineMap hty
    have aB0 := congrArg A.toAffineMap htz
    rw [A.toAffineMap.apply_lineMap] at bx2 aB0
    change AffineMap.lineMap (A (B (g p))) (A (B (g q))) ty = A (B y) at bx2
    change AffineMap.lineMap (A (B (g p))) (A (B (g q))) tz = A (B z) at aB0
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at bx2 aB0
    have htyz : ty = tz := by
      have o8 : A (B (g q)) - A (B (g p)) ≠ 0 := (sub_pos.mpr (hp.trans hq)).ne'
      have heq : (ty - tz) * (A (B (g q)) - A (B (g p))) = 0 := by
        rw [bL5] at bx2
        rw [c3b] at aB0
        nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right o8)
    exact B.injOn hyB hzB (hty.symm.trans (htyz ▸ htz))
  refine ⟨by simpa only [convexHull_pair] using hfinite, ?_⟩
  intro y hy
  simp only [Finset.coe_pair, convexHull_pair] at hy
  obtain ⟨F, V, hyB, hV, hyV, hVB, hF, ju, u6⟩ := abp y hy
  refine ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, ?_, ?_, k9⟩
  · intro z hz
    rw [hS _ (hVB hz), ju]
  · intro z hz
    simpa only [Finset.coe_pair, convexHull_pair] using
      (aar _ (hVB hz)).trans (u6 z hz)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aes.acto
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T R W : Set X} {y : X}
    (C : aes e S T y true)
    (hR : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (hW : IsOpen W) (hyW : y ∈ W) :
    ∃ p ∈ S ∩ T, p ∈ interior R ∩ W := by
  let Q := C.chart.trans C.coordinates
  have hyQ : y ∈ Q.source := ⟨C.a3y, C.bnt⟩
  have bPz : (0 : E3) ∈ Q.target := C.center_zero ▸ Q.map_source hyQ
  have hQzero : Q.symm 0 = y := by rw [← C.center_zero]; exact Q.left_inv hyQ
  let O := Q.target ∩ Q.symm ⁻¹' W
  have hO : IsOpen O := Q.symm.isOpen_inter_preimage hW
  have dgP : (0 : E3) ∈ O := ⟨bPz, by change Q.symm 0 ∈ W; rwa [hQzero]⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO 0 dgP
  let v : E3 := ((0, r / 2), 0)
  have aB7 : ‖v‖ = r / 2 := by
    simp only [v, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hr),
      max_eq_right (half_pos hr).le, max_eq_left (half_pos hr).le]
  have hvO : v ∈ O := hrO (by
    rw [mem_ball_zero_iff, aB7]
    exact half_lt_self hr)
  have rAq : v ∈ C.coordinates.target := hvO.1.1
  have hz : C.coordinates.symm v ∈ C.coordinates.source := C.coordinates.map_target rAq
  have jU := C.coordinates.right_inv rAq
  have hS : Q.symm v ∈ S := (C.bnu _ hz).mpr (by
    rw [jU]
    exact ⟨rfl, fun _ => (half_pos hr).le⟩)
  have hT : Q.symm v ∈ T := (C.bpz _ hz).mpr (by
    rw [jU]
    exact ⟨rfl, fun _ => (half_pos hr).le⟩)
  have hpR : Q.symm v ∈ R := (hR _ hz).mpr (by rw [jU]; exact (half_pos hr).le)
  have ah0 : Q.symm v ∉ frontier R := by
    intro hp
    have hh := (C.f60 hR _ hz).mp hp
    rw [jU] at hh
    exact (half_pos hr).ne' hh
  refine ⟨Q.symm v, ⟨hS, hT⟩, ?_, hvO.2⟩
  by_contra hn
  exact ah0 ⟨subset_closure hpR, hn⟩
theorem acrW
    {E X ι : Type*} [Qb E] [Qb X]
    {e : ι → Qa X V3}
    {Source rim : Set E} {T R W : Set X} {f : E → X} {y : X}
    (hf : Qg f Source) (hmap : MapsTo f Source R)
    (kZ : ∀ x ∈ Source, f x ∈ frontier R ↔ x ∈ rim)
    (hconnected : IsPreconnected (Source \ rim))
    (C : aes e (f '' Source) T y true)
    (hR : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (F : X ≃ₜ X) (afW : EqOn F id (frontier R))
    (hW : IsOpen W) (hyW : y ∈ W) (hfix : EqOn F id W) :
    MapsTo (F ∘ f) Source R ∧
      (∀ x ∈ Source, (F ∘ f) x ∈ frontier R ↔ x ∈ rim) ∧
      EqOn (F ∘ f) f (Source ∩ rim) ∧
      MapsTo (F ∘ f) (Source \ rim) (interior R) := by
  obtain ⟨p, ⟨hpS, _⟩, hpR, hpW⟩ := C.acto hR hW hyW
  obtain ⟨a, ha, rfl⟩ := hpS
  have dhm : a ∉ rim := by
    intro h
    exact disjoint_left.mp disjoint_interior_frontier hpR ((kZ a ha).mpr h)
  exact acrl hf hmap kZ hconnected F
    afW ⟨ha, dhm⟩ (hfix hpW)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem actf
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S T R U P : Set X}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (V : Finset X) (hU : IsOpen U) (hP : IsClosed P)
    (hVU : (V : Set X) ⊆ U ∪ P) (auI : Disjoint S ((V : Set X) ∩ P))
    (abp : ∀ p ∈ V, p ∉ P → p ∈ S →
      (p ∈ interior R ∧ Nonempty (aes e S T p false)) ∨
      ∃ C : aes e S T p true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) :
    ∃ (F : X ≃ₜ X) (A : Set X),
      Qf A ∧ A ⊆ U ∧ Disjoint A P ∧ EqOn F id Aᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F ⁻¹' T = T ∧ F ⁻¹' R = R ∧ Disjoint (F '' S) (V : Set X) := by
  classical
  let W := V.filter (fun p => p ∉ P)
  have hWU : (W : Set X) ⊆ U ∩ Pᶜ := by
    intro p hp
    obtain ⟨hpV, hpP⟩ := Finset.mem_filter.mp hp
    exact ⟨(hVU hpV).resolve_right hpP, hpP⟩
  have ayf : ∀ p ∈ W, p ∈ S →
      ∃ (b : Bool) (C : aes e S T p b) (B : Set (ℝ × ℝ)),
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ B := by
    intro p hp hpS
    obtain ⟨hpV, hpP⟩ := Finset.mem_filter.mp hp
    rcases abp p hpV hpP hpS with ⟨hpR, ⟨C⟩⟩ | ⟨C, hC⟩
    · obtain ⟨D, B, hD⟩ := C.acta hpR
      exact ⟨false, D, B, hD⟩
    · exact ⟨true, C, {v | 0 ≤ v.2}, hC⟩
  obtain ⟨F, A, hA, hAU, bQx, akw, auc, hFT, hFR, hFW⟩ :=
    acth hcover he W
      (hU.inter hP.isOpen_compl) hWU ayf
  have hAP : Disjoint A P := disjoint_left.mpr (fun _ hx hp => (hAU hx).2 hp)
  refine ⟨F, A, hA, hAU.trans inter_subset_left, hAP, bQx, akw, auc,
    hFT, hFR, disjoint_left.mpr ?_⟩
  intro p hpS hpV
  by_cases hpP : p ∈ P
  · have hpA : p ∉ A := fun hp => disjoint_left.mp hAP hp hpP
    have dBK : p ∈ S := by
      obtain ⟨q, hq, hqp⟩ := hpS
      exact F.injective (hqp.trans (bQx hpA).symm) ▸ hq
    exact disjoint_left.mp auI dBK ⟨hpV, hpP⟩
  · exact disjoint_left.mp hFW hpS (Finset.mem_filter.mpr ⟨hpV, hpP⟩)
theorem actg
    {D X ι : Type*} [Qc D] [Qd ℝ D]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S P A : Set X}
    {K : SimplicialComplex ℝ D} {g : D → X} {a : Finset D}
    (F : X ≃ₜ X) (hA : Qf A) (hAP : Disjoint A P)
    (bQx : EqOn F id Aᶜ) (u6 : g '' convexHull ℝ (a : Set D) ⊆ P)
    (hfinite : (S ∩ (g '' convexHull ℝ (a : Set D))).Finite)
    (abp : apP e S K g a) :
    (F '' S ∩ (g '' convexHull ℝ (a : Set D))).Finite ∧
      apP e (F '' S) K g a := by
  have hAE : Disjoint A (g '' convexHull ℝ (a : Set D)) := hAP.mono_right u6
  refine ⟨hfinite.subset ?_, abp.eBn F hA.isClosed hAE bQx⟩
  intro p hp
  have hpA : p ∉ A := fun h => disjoint_left.mp hAE h hp.2
  obtain ⟨q, hq, hqp⟩ := hp.1
  exact ⟨F.injective (hqp.trans (bQx hpA).symm) ▸ hq, hp.2⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr1
    {E X ι : Type*} [Qc E] [Qd ℝ E] [Qi E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Z : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K M : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : E → X) (hgc : Qg g K.space) (hgi : InjOn g K.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (hSV : Disjoint (f '' Source.space) (g '' K.vertices))
    (p q : E) (hpq : p ≠ q) (cwk : ({p, q} : Finset E) ∈ K.faces)
    (iMo : ({p, q} : Finset E) ∉ M.faces) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ Disjoint C (g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 → a ≠ {p, q} →
        Disjoint C (g '' convexHull ℝ (a : Set E))) ∧
      EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (G ∘ f) Source.space ∧
      ((G '' (f '' Source.space)) ∩ (g '' segment ℝ p q)).Finite ∧
      apP e (G '' (f '' Source.space)) K g {p, q} := by
  classical
  obtain ⟨B, hB, hsource, hne, apA, aar, k9⟩ :=
    K.qPz g hgi e ac6 p q hpq cwk
  obtain ⟨U, hU, mJ, hUZ, hUV, hUE⟩ :=
    K.qME M hK hMK g hgc hgi Z hZ hmark p q hpq cwk iMo
  have hpB := hsource (left_mem_segment ℝ p q)
  have hqB := hsource (right_mem_segment ℝ p q)
  have hpv : g p ∈ g '' K.vertices :=
    mem_image_of_mem g (K.ala cwk (Finset.mem_insert_self _ _))
  have hqv : g q ∈ g '' K.vertices :=
    mem_image_of_mem g (K.ala cwk (by simp))
  have hpS : B.symm (B (g p)) ∉ (f '' Source.space) := by
    rw [B.left_inv hpB]
    exact fun hs => disjoint_left.mp hSV hs hpv
  have hqS : B.symm (B (g q)) ∉ (f '' Source.space) := by
    rw [B.left_inv hqB]
    exact fun hs => disjoint_left.mp hSV hs hqv
  have c0h (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      B.symm (AffineMap.lineMap (B (g p)) (B (g q)) t) ∈ U := by
    rw [(apA t ⟨ht.1.le, ht.2.le⟩).2]
    exact mJ (lineMap_mem_openSegment ℝ p q ht)
  obtain ⟨G, C, hC, hCU, hG, anu, apS, a4l, hfinite, abp⟩ :=
    acr2 Source axH hf hcover he B hB hU (B (g p)) (B (g q)) hne
      (fun t ht => (apA t ht).1) hpS hqS c0h
  have ego : segment ℝ (B (g p)) (B (g q)) ⊆ B.target := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact (apA t ht).1
  have mGF (x : V3) (hx : x ∈ B.target) :
      B.symm x ∈ g '' segment ℝ p q ↔ x ∈ segment ℝ (B (g p)) (B (g q)) := by
    rw [← aar]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (B.symm.injOn (ego hy) hx heq) ▸ hy
    · intro aPP
      exact mem_image_of_mem B.symm aPP
  refine ⟨G, C, hC, hUZ.mono_left hCU, hUV.mono_left hCU,
    (fun a ha hc hne => (hUE a ha hc hne).mono_left hCU),
    hG, anu, apS, a4l, ?_, ?_⟩
  · simpa only [aar] using hfinite
  · intro y hy
    simp only [Finset.coe_pair, convexHull_pair] at hy
    obtain ⟨x, hxe, hxy⟩ := aar.symm.subset hy.2
    have hxS : B.symm x ∈ G '' (f '' Source.space) := hxy.symm ▸ hy.1
    obtain ⟨V, F, hV, hxV, hVB, hF, hFS, hFL⟩ := abp x hxe hxS
    have hyB : y ∈ B.source := hxy ▸ B.map_target (ego hxe)
    have hBy : B y = x := by rw [← hxy, B.right_inv (ego hxe)]
    refine ⟨B, V, F, hB, hyB, hV, hBy.symm ▸ hxV, hVB,
      hF.trans hBy.symm, hFS, ?_, k9⟩
    intro z hz
    simpa only [Finset.coe_pair, convexHull_pair] using
      (mGF (F z) (hVB hz)).trans (hFL z hz)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr4
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Z : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hZ : IsClosed Z) (V : Finset X)
    (auI : Disjoint (f '' Source.space ∩ Z) (V : Set X)) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qf C ∧ Disjoint C Z ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧
      Disjoint (F '' (f '' Source.space)) (V : Set X) := by
  classical
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he i j
  revert auI
  induction V using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Homeomorph.refl X, ∅, isCompact_empty, by simp, fun _ _ => rfl,
      hid, hid, hf.cwp Source axH _ hcover hid, by simp⟩
  | @insert p V hpV ih =>
    intro auI
    obtain ⟨F, C, hC, hCZ, ayo, akw, auc, hfF, hFV⟩ :=
      ih (auI.mono_right (by intro x hx; exact Finset.mem_insert_of_mem hx))
    by_cases hpS : p ∈ F '' (f '' Source.space)
    · have hpZ : p ∉ Z := by
        intro hpZ
        obtain ⟨x, hx, hxp⟩ := hpS
        have hpC : p ∉ C := fun hc => disjoint_left.mp hCZ hc hpZ
        have hFp : F p = p := ayo hpC
        have fFK : x = p := F.injective (hxp.trans hFp.symm)
        exact disjoint_left.mp auI ⟨fFK ▸ hx, hpZ⟩ (Finset.mem_insert_self _ _)
      let U : Set X := Zᶜ ∩ (V : Set X)ᶜ
      have hU : IsOpen U := hZ.isOpen_compl.inter V.finite_toSet.isClosed.isOpen_compl
      obtain ⟨G, D, hD, hDU, anQ, anu, apS, _, hpG⟩ :=
        acr0 Source axH hfF
          hcover he hU (show p ∈ U from ⟨hpZ, hpV⟩)
      have hDZ : Disjoint D Z := disjoint_left.mpr fun x hx hz => (hDU hx).1 hz
      have nT (x : X) (hx : x ∈ (V : Set X)) : G x = x :=
        anQ (fun h => (hDU h).2 hx)
      have hPL := b3b e hcover F G akw anu
      have hinv := b3b e hcover G.symm F.symm apS auc
      have himage : (F.trans G) '' (f '' Source.space) = G '' ((F ∘ f) '' Source.space) := by
        rw [image_image, image_image]
        rfl
      refine ⟨F.trans G, C ∪ D, hC.union hD, disjoint_union_left.mpr ⟨hCZ, hDZ⟩,
        ?_, hPL, hinv, hf.cwp Source axH _ hcover hPL, ?_⟩
      · intro x hx
        change G (F x) = x
        rw [ayo (fun h => hx (Or.inl h))]
        exact anQ (fun h => hx (Or.inr h))
      · apply disjoint_left.mpr
        intro x hx hxV
        rcases Finset.mem_insert.mp hxV with hxp | hxV
        · exact hpG (hxp ▸ himage.subset hx)
        · obtain ⟨y, hy, hxy⟩ := hx
          have hFy : F y = x := G.injective (hxy.trans (nT x hxV).symm)
          exact disjoint_left.mp hFV ⟨y, hy, hFy⟩ hxV
    · refine ⟨F, C, hC, hCZ, ayo, akw, auc, hfF, ?_⟩
      apply disjoint_left.mpr
      intro x hx hxV
      rcases Finset.mem_insert.mp hxV with hxp | hxV
      · exact hpS (hxp ▸ hx)
      · exact disjoint_left.mp hFV hx hxV
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aco9
    {X ι F : Type*} [Qb X] [T2Space X]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    {g : P2 → X} {f : F → X} {c q : Set F}
    (hg : e5 e g (m9 L d))
    (hgi : InjOn g (m9 L d))
    (hc : c8 P2 c q)
    (hf : e5 e f c) (hfi : InjOn f c)
    (lW : g '' frontier (_root_.dO.aeD L d) = f '' q)
    (kS : (g '' m9 L d) ∩ (f '' c) =
      g '' frontier (_root_.dO.aeD L d)) :
    ∃ k : P2 → X,
      e5 e k (_root_.dO.aeD L (-d)) ∧
      InjOn k (_root_.dO.aeD L (-d)) ∧
      EqOn k g (m9 L d) ∧
      k '' _root_.dO.aeD L (-d) = (f '' c) ∪ (g '' m9 L d) ∧
      k '' frontier (_root_.dO.aeD L (-d)) =
        g '' frontier (_root_.dO.aeD L (-d)) := by
  have hinner := _root_.dO.brN (show 2 * d < L by linarith)
  obtain ⟨hunion,hinter,o9⟩ := _root_.dO.kcn (L := L) hd
  have neC : frontier (_root_.dO.aeD L d) ⊆ m9 L d :=
    fun _ hx => (hinter.symm.subset hx).2
  obtain ⟨n,P,_,hP,hPr⟩ := hinner.bIv
  let J := P.aSn hP
  have hJ := P.bew hP
  have hJs : J.space = frontier (_root_.dO.aeD L d) :=
    (P.a69 hP).trans hPr
  have hgr : e5 e g (frontier (_root_.dO.aeD L d)) :=
    hJs ▸ hg.restrict_finite J hJ (hJs.subset.trans neC)
  obtain ⟨a,ha,hai,hag,aM5,_⟩ := aco1 he
    hinner hc hgr hf (hgi.mono neC) hfi lW
  have acpc := hinner
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := acpc
  obtain ⟨A,hA,hAs⟩ := _root_.dO.c4T hd oT
  obtain ⟨k,hk,hka,hkg⟩ := _root_.dO.bJ8 he K A hK hA
    (hKs.symm ▸ ha) (hAs.symm ▸ hg)
    (fun x hx hy => hag (hinter.subset ⟨hKs.subset hx,hAs.subset hy⟩))
  have fJx : EqOn k a (_root_.dO.aeD L d) := fun _ hx => hka (hKs.symm ▸ hx)
  have gZb : EqOn k g (m9 L d) := fun _ hx => hkg (hAs.symm ▸ hx)
  have mD (x y : P2) (hx : x ∈ _root_.dO.aeD L d)
      (hy : y ∈ m9 L d) (hxy : k x = k y) : x = y := by
    have haxy : a x = g y := (fJx hx).symm.trans (hxy.trans (gZb hy))
    have hboth : g y ∈ (g '' m9 L d) ∩ (f '' c) :=
      ⟨⟨y,hy,rfl⟩,aM5.subset ⟨x,hx,haxy⟩⟩
    obtain ⟨z,hzr,hzy⟩ := kS.subset hboth
    have eaB : z = y := hgi (neC hzr) hy hzy
    have hxz : x = z := hai hx (hinner.1 hzr)
      (haxy.trans (hzy.symm.trans (hag hzr).symm))
    exact hxz.trans eaB
  have hki : InjOn k (_root_.dO.aeD L (-d)) := by
    intro x hx y hy hxy
    rcases hunion.symm.subset hx with hx | hx <;>
      rcases hunion.symm.subset hy with hy | hy
    · exact hai hx hy ((fJx hx).symm.trans (hxy.trans (fJx hy)))
    · exact mD x y hx hy hxy
    · exact (mD y x hy hx hxy.symm).symm
    · exact hgi hx hy ((gZb hx).symm.trans (hxy.trans (gZb hy)))
  have oL : K.space ∪ A.space = _root_.dO.aeD L (-d) := by
    rw [hKs,hAs,hunion]
  refine ⟨k,oL ▸ hk,hki,gZb,?_,?_⟩
  · rw [← hunion,image_union,fJx.image_eq,gZb.image_eq,aM5]
  · exact (gZb.mono o9).image_eq
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aa8.iZB
    {X G ι κ : Type*} [Qb X]
    [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G]
    {e : ι → Qa X V3}
    {d : κ → Qa X V3} {R : Set X}
    {f : C(R, R)} (hf : aa8 e d f)
    (hfix : ∀ x : R, (x : X) ∈ frontier R → f x = x)
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (q : G → R) (hq : Qg q K.space)
    (hqB : MapsTo q K.space ((Subtype.val : R → X) ⁻¹' frontier R))
    (akv : e5 d (fun z => (q z : X)) K.space) :
    e5 e (fun z => (q z : X)) K.space := by
  have hfi : InjOn f ((Subtype.val : R → X) ⁻¹' frontier R) := by
    intro x hx y hy heq
    exact (hfix x hx).symm.trans (heq.trans (hfix y hy))
  have hfq : e5 d (fun z => (f (q z) : X)) K.space :=
    akv.congr (fun z hz => (congrArg Subtype.val (hfix (q z) (hqB hz))).symm)
  exact hf.achj hfi K hK q hq hqB hfq
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem rwS :
    ∃ K : SimplicialComplex ℝ (V2 × ℝ),
      K.faces.Finite ∧ K.space = Q ×ˢ Icc (0 : ℝ) p := by
  obtain ⟨J, hJ, hJQ⟩ := kpD
  obtain ⟨_, _, _, _, _, b, hb, _⟩ :=
    (aa2 (a := (0 : ℝ)) (b := p) (by norm_num))
  obtain ⟨_, ⟨C, hC, hCp, _⟩, _⟩ := hb
  obtain ⟨K, hK, btX, _⟩ := J.bwJ C hJ hC
  refine ⟨K, hK, ?_⟩
  rw [btX, hJQ, hCp]
theorem aex.acic
    {β : Type*} {d : β → Qa X V3}
    (hd : aex (Fin 2) (Fin 1) L d) :
    e5 d aFE (Q ×ˢ Icc (0 : ℝ) p) := by
  obtain ⟨K, hK, hKA⟩ := rwS
  have b64 : K.space ⊆ D ×ˢ Icc (0 : ℝ) p :=
    hKA.subset.trans (prod_mono sphere_subset_closedBall subset_rfl)
  have h := hd.ab9l.restrict_finite K hK b64
  rwa [hKA] at h
theorem achX
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    e5 e aFE (Q ×ˢ Icc (0 : ℝ) p) := by
  classical
  let R := p7 (Fin 2) (Fin 1) L
  let f := acD (Fin 2) (Fin 1) L phi
  let F' := iZA (Fin 2) (Fin 1) L phi F
  let q : (V2 × ℝ) → R := fun z => if hz : z.1 ∈ D then
    ⟨aFE z, hz, mem_univ _⟩ else
      ⟨(0, 0), mem_closedBall_self zero_le_one, mem_univ _⟩
  have abR (z : V2 × ℝ) (hz : z ∈ Q ×ˢ Icc (0 : ℝ) p) :
      (q z : X) = aFE z := by
    simp only [q, dif_pos (sphere_subset_closedBall hz.1)]
  have hc : Qh aFE :=
    continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp
      (continuous_pi fun _ : Fin 1 => continuous_snd))
  have hq : Qg q (Q ×ˢ Icc (0 : ℝ) p) :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (hc.continuousOn.congr abR)
  have hqB : MapsTo q (Q ×ˢ Icc (0 : ℝ) p)
      ((Subtype.val : R → X) ⁻¹' frontier R) := by
    intro z hz
    change (q z : X) ∈ frontier R
    rw [abR z hz]
    change (z.1, QuotientAddGroup.mk (fun _ : Fin 1 => z.2)) ∈
      frontier (p7 (Fin 2) (Fin 1) L)
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact ⟨hz.1, mem_univ _⟩
  have hfix (x : R) (hx : (x : X) ∈ frontier R) : f x = x :=
    (F'.fst_eq_snd hx).symm
  have akv : e5 d (fun z => (q z : X)) (Q ×ˢ Icc (0 : ℝ) p) :=
    hd.acic.congr (fun z hz => (abR z hz).symm)
  obtain ⟨K, hK, hKA⟩ := rwS
  have hqK : Qg q K.space := hKA.symm ▸ hq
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
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
private theorem acGi
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (sph : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ S) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x)
    {t : ℝ} (ht : t ∈ I) :
    Nonempty (oG e (c '' (L.space ×ˢ {t}))) := by
  classical
  let q : V3 → E := fun x =>
    if hx : x ∈ Q3 then HB.symm (sph.parametrization ⟨x, hx⟩) else 0
  have abR (x : Q3) : q x = (HB.symm (sph.parametrization x) : E) := by
    simp only [q, dif_pos x.property]
  have aVd : Qg q Q3 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp sph.parametrization.continuous)
    convert h using 1
    funext x
    exact abR x
  have aMB : MapsTo q Q3 L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (HB.symm (sph.parametrization ⟨x, hx⟩)).property
  have e2E := e5.ehO L hL hc (by norm_num : (0 : ℝ) ∈ I)
  have f9a : InjOn (fun z => c (z, 0)) L.space := by
    intro x hx y hy hxy
    have aqI := congrArg Subtype.val (hi.injective
      (a₁ := ⟨(x, 0), ⟨hx, by norm_num⟩⟩)
      (a₂ := ⟨(y, 0), ⟨hy, by norm_num⟩⟩) hxy)
    exact congrArg Prod.fst aqI
  have cpG : e5 e ((fun z => c (z, 0)) ∘ q) Q3 :=
    sph.afd.congr (by
      intro x hx
      change sph.map x = c (q x, 0)
      rw [abR ⟨x, hx⟩, hbase, HB.apply_symm_apply]
      exact sph.map_eq ⟨x, hx⟩)
  obtain ⟨K, hK, hKQ⟩ := a2d (ι := Fin 3)
  have hq := e2E.a4T lV f9a K hK
    (aVd.mono hKQ.subset) (fun _ hx => aMB (hKQ.subset hx))
    (hKQ.symm ▸ cpG)
  obtain ⟨H, anh⟩ := nbx L hL c hc hi ht
  have nbD : e5 e ((fun z => c (z, t)) ∘ q) Q3 := by
    have sO := e5.ehO L hL hc ht
    exact hKQ ▸ sO.afH K hK hq
      (fun _ hx => aMB (hKQ.subset hx))
  refine ⟨{
    parametrization := (sph.parametrization.trans HB.symm).trans H
    map := (fun z => c (z, t)) ∘ q
    map_eq := ?_
    afd := nbD }⟩
  intro x
  change c (q x, t) = (H (HB.symm (sph.parametrization x)) : X)
  rw [abR x, anh]
theorem alo.rsy
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {P S : Set X}
    (hI : alo e P) (hP : Qf P) (hconn : IsConnected P)
    (hSP : S ⊆ frontier P)
    (hclopen : IsClopen ((Subtype.val : frontier P → X) ⁻¹' S))
    (sph : oG e S) :
    frontier P = S ∧ Nonempty (adW e P S) := by
  classical
  have rEU := hI.1.cDZ hconn
  obtain ⟨s, L, HB, c, hL, hc, hi, lU, hbase, kZ, _⟩ :=
    hI.1.i1n hP rEU.nonempty
      isOpen_univ (subset_univ _)
  let E := s → ℝ × V3
  obtain ⟨J, H, hJ, hJL, _, hH, _⟩ :=
    L.rpJ hL HB hSP hclopen
      (fun z => c (z, 0)) hbase
  have hsub : J.space ⊆ L.space := SimplicialComplex.zV hJL
  have hprod : J.space ×ˢ I ⊆ L.space ×ˢ I := prod_mono hsub Subset.rfl
  obtain ⟨K, hK, hKs⟩ := J.bJ0 hJ (by norm_num : (0 : ℝ) < 1)
  have hcJ : e5 e c (J.space ×ˢ I) :=
    hKs ▸ hc.restrict_finite K hK (hKs.subset.trans hprod)
  have hiJ : Topology.IsEmbedding (fun z : (J.space ×ˢ I : Set (E × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.inclusion hprod)
  have hzero : c '' (J.space ×ˢ {(0 : ℝ)}) = S := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have ht' : t = 0 := ht
      subst t
      rw [← hH ⟨z, hz⟩]
      exact (H ⟨z, hz⟩).property
    · intro hx
      refine ⟨(H.symm ⟨x, hx⟩, 0), ⟨(H.symm ⟨x, hx⟩).property, rfl⟩, ?_⟩
      rw [← hH, H.apply_symm_apply]
  obtain ⟨acGj⟩ := acGi sph hI.1.compatible J hJ H c hcJ hiJ
    (fun x => (hH x).symm) (by norm_num : (1 / 2 : ℝ) ∈ I)
  have cxk : c '' (J.space ×ˢ {(1 / 2 : ℝ)}) ⊆ interior P := by
    rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    have ht' : t = 1 / 2 := ht
    subst t
    have hzI : (z, (1 / 2 : ℝ)) ∈ L.space ×ˢ I := ⟨hsub hz, by norm_num⟩
    apply (mem_interior_iff_notMem_frontier (lU hzI)).mpr
    intro hf
    have := (kZ ⟨(z, 1 / 2), hzI⟩).mp hf
    norm_num at this
  obtain ⟨D, hDP, ⟨ball⟩⟩ := hI.2 _ cxk ⟨acGj⟩
  have blO : D ⊆ interior P := ball.subset_interior hDP cxk
  have iXx : IsConnected J.space := isConnected_iff_connectedSpace.mpr
    (H.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp sph.isConnected))
  have acGk : IsConnected (c '' (J.space ×ˢ Ico (0 : ℝ) (1 / 2))) := by
    apply (iXx.prod (isConnected_Ico (by norm_num : (0 : ℝ) < 1 / 2))).image c
    apply hcJ.continuousOn.mono
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.le.trans (by norm_num)⟩
  have kO : Disjoint (c '' (J.space ×ˢ Ico (0 : ℝ) (1 / 2))) (frontier D) := by
    rw [ball.frontier_eq]
    apply disjoint_left.mpr
    rintro x ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
    have hzI : z ∈ J.space ×ˢ I := ⟨hz.1, hz.2.1, hz.2.2.le.trans (by norm_num)⟩
    have chQ : w.2 = 1 / 2 := hw.2
    have hwI : w ∈ J.space ×ˢ I := ⟨hw.1, by rw [chQ]; norm_num⟩
    have heq := hiJ.injective (a₁ := ⟨z, hzI⟩) (a₂ := ⟨w, hwI⟩) (hzx.trans hwx.symm)
    have ht := congrArg (fun v : (J.space ×ˢ I : Set (E × ℝ)) => v.1.2) heq
    exact (ne_of_lt hz.2.2) (ht.trans chQ)
  have abY : Disjoint D (c '' (J.space ×ˢ Ico (0 : ℝ) (1 / 2))) := by
    obtain ⟨x, hx⟩ := sph.isConnected.nonempty
    have biw : x ∈ c '' (J.space ×ˢ Ico (0 : ℝ) (1 / 2)) := by
      apply image_mono (prod_mono Subset.rfl (by norm_num : {(0 : ℝ)} ⊆ Ico 0 (1 / 2)))
      exact hzero.symm.subset hx
    have hxnot : x ∉ D := fun h => (hSP hx).2 (blO h)
    exact disjoint_left.mpr (fun y hy fev => hxnot
      ((acGk.isPreconnected.e1s kO biw fev).mpr hy))
  have adq : D ∩ c '' (J.space ×ˢ Icc (0 : ℝ) (1 / 2)) =
      c '' (J.space ×ˢ {(1 / 2 : ℝ)}) := by
    apply Subset.antisymm
    · rintro x ⟨hxD, z, hz, rfl⟩
      have ht : z.2 = 1 / 2 := by
        by_contra hne
        exact disjoint_left.mp abY hxD ⟨z, ⟨hz.1, hz.2.1, lt_of_le_of_ne hz.2.2 hne⟩, rfl⟩
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · intro x hx
      exact ⟨ball.aoY hx,
        image_mono (prod_mono Subset.rfl (by norm_num : {(1 / 2 : ℝ)} ⊆ Icc 0 (1 / 2))) hx⟩
  obtain ⟨⟨ktU⟩, _⟩ := ball.mDC hI.1.cover hI.1.compatible
    J hJ c hcJ hiJ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) adq
  have hBsub : D ∪ c '' (J.space ×ˢ Icc (0 : ℝ) (1 / 2)) ⊆ P := by
    refine union_subset hDP ?_
    rintro x ⟨z, hz, rfl⟩
    exact lU ⟨hsub hz.1, hz.2.1, hz.2.2.trans (by norm_num)⟩
  have aCk : frontier (D ∪ c '' (J.space ×ˢ Icc (0 : ℝ) (1 / 2))) = S :=
    ktU.frontier_eq.trans hzero
  have acGl : Disjoint (interior P)
      (frontier (D ∪ c '' (J.space ×ˢ Icc (0 : ℝ) (1 / 2)))) := by
    rw [aCk]
    exact disjoint_left.mpr (fun _ hx hs => (hSP hs).2 hx)
  obtain ⟨y, hy⟩ := ktU.cDZ.nonempty
  have acGm : interior P ⊆ D ∪ c '' (J.space ×ˢ Icc (0 : ℝ) (1 / 2)) := by
    intro z hz
    exact (rEU.isPreconnected.e1s acGl
      hz (interior_mono hBsub hy)).mpr (interior_subset hy)
  have heq : D ∪ c '' (J.space ×ˢ Icc (0 : ℝ) (1 / 2)) = P := by
    apply Subset.antisymm hBsub
    exact hI.1.aJn.symm.subset.trans
      (closure_minimal acGm ktU.isCompact.isClosed)
  exact ⟨heq ▸ aCk, ⟨heq ▸ hzero ▸ ktU⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qi E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
noncomputable def aGU (P : Qj K.vertices)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet) :
    Edge K.lJ.toPreAbstractSimplicialComplex :=
  (br2 K.lJ.toPreAbstractSimplicialComplex P
    (dKu K k9) s).val
theorem rD5
    (P : Qj K.vertices)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (t : Triangle K)
    (het : (aGU K P k9 s).val.map (Function.Embedding.subtype _) ⊆ t.val) :
    (K.aFD 3).symm t ∈ s.val := by
  classical
  have hsub : (aGU K P k9 s).val ⊆
      ((K.aFD 3).symm t).val := by
    apply Finset.map_subset_map.mp
    rw [K.bQX]
    exact het
  have hmem : (K.aFD 3).symm t ∈ azV
      K.lJ.toPreAbstractSimplicialComplex (aGU K P k9 s) := by
    simp only [azV, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsub
  rw [aGU, mW8] at hmem
  letI : Qi K.vertices := fun a b => Classical.propDecidable (a = b)
  exact Sym2.mem_toFinset.mp hmem
theorem nhZ
    (P : Qj K.vertices)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (t : Triangle K) :
    (dKx K P k9 (Sum.inl ((K.aFD 3).symm t))).val =
      t.val.centroid ℝ id := by
  change (((K.aFD 3).symm t).val.map (Function.Embedding.subtype _)).centroid ℝ id = _
  rw [K.bQX]
theorem rDo [Fintype K.aaB.faces]
    (P : Qj K.vertices)
    (D : Qj (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet) (t : Triangle K)
    (het : (aGU K P k9 s).val.map (Function.Embedding.subtype _) ⊆ t.val) :
    bVo K (aGU K P k9 s) t.val ⊆
      K.aaB.bez (b3T K P D hD k9) := by
  let r := dKx K P k9
  let q := (K.aFD 3).symm t
  have hq : r (Sum.inl q) ∈ b3T K P D hD k9 := ⟨Sum.inl q, rfl⟩
  have hout : r (Sum.inr s) ∉ b3T K P D hD k9 :=
    rCS P D hD r rfl s hs
  have h := PoincareMT.aY.rCO
    (K := K.aaB) (p := r (Sum.inl q)) (q := r (Sum.inr s)) hq hout
  have a2E : (r (Sum.inl q)).val = t.val.centroid ℝ id := nhZ K P k9 t
  have heval : r (Sum.inr s) = aRC K (aGU K P k9 s) := rfl
  rw [a2E, heval] at h
  unfold bVo
  convert h using 1
  congr 2
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto
theorem rD6 [Fintype K.aaB.faces]
    (P : Qj K.vertices)
    (D : Qj (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (s : (ayq K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet) (t u : Triangle K) (htu : t ≠ u)
    (het : (aGU K P k9 s).val.map (Function.Embedding.subtype _) ⊆ t.val)
    (heu : (aGU K P k9 s).val.map (Function.Embedding.subtype _) ⊆ u.val) :
    cNa K (aGU K P k9 s) ∩
      K.aaB.aH1 (b3T K P D hD k9) =
      bVo K (aGU K P k9 s) t.val ∪
        bVo K (aGU K P k9 s) u.val := by
  let r := dKx K P k9
  let e := aGU K P k9 s
  have hinv := acB3 K (k9 _ e.property.1 (by
    rw [Finset.card_map]; exact e.property.2)) htu het heu
  have hmain := acDj K P D hD k9 s hs
  change cNa K e ∩ _ = _ at hmain
  rw [hmain]
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    let qK : Triangle K := K.aFD 3 q
    have heq : e.val.map (Function.Embedding.subtype _) ⊆ qK.val :=
      Finset.map_subset_map.mpr (q8a
        K.lJ.toPreAbstractSimplicialComplex P
        (dKu K k9) s q hq)
    have hval : (r (Sum.inl q)).val = qK.val.centroid ℝ id := rfl
    change x ∈ (K.aaB.m6
      {(aRC K e).val, (r (Sum.inl q)).val}).space at hxq
    rw [hval] at hxq
    rcases (hinv qK).mp heq with hqt | hqu
    · left
      change x ∈ (K.aaB.m6 {(aRC K e).val, _}).space
      simpa only [hqt] using hxq
    · right
      change x ∈ (K.aaB.m6 {(aRC K e).val, _}).space
      simpa only [hqu] using hxq
  · rintro (hx | hx)
    · refine mem_iUnion₂.mpr ⟨(K.aFD 3).symm t,
        rD5 K P k9 s t het, ?_⟩
      change x ∈ (K.aaB.m6
        {(aRC K e).val,
          (dKx K P k9 (Sum.inl ((K.aFD 3).symm t))).val}).space
      rw [nhZ]
      exact hx
    · refine mem_iUnion₂.mpr ⟨(K.aFD 3).symm u,
        rD5 K P k9 s u heu, ?_⟩
      change x ∈ (K.aaB.m6
        {(aRC K e).val,
          (dKx K P k9 (Sum.inl ((K.aFD 3).symm u))).val}).space
      rw [nhZ]
      exact hx
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY.ash
open dO.Annuli
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
structure cjz (d q : Set E) (marks : Fin 4 → E) where
  order : Fin 4 ≃ Fin 4
  center : E
  rim : Fin 4 → Set E
  aHE : Fin 4 → Set E
  ab0 : Fin 4 → Set E
  aCc : center ∈ d \ q
  d0P : ∀ i, c8 ℝ (rim i) {marks (order i), marks (order (i + 1))}
  rDG : (rim 0 ∪ rim 1) ∪ (rim 2 ∪ rim 3) = q
  nhL : ∀ i, rim i ∩ rim (i + 1) = {marks (order (i + 1))}
  ng9 : ∀ i, Disjoint (rim i) (rim (i + 2))
  geL : ∀ i, c8 ℝ (aHE i) {center, marks (order i)}
  rDE : ∀ i, aHE i ⊆ d
  ktr : ∀ i, aHE i ∩ q = {marks (order i)}
  rDH : ∀ i j, i ≠ j → aHE i ∩ aHE j = {center}
  ab0_ball : ∀ i, c8 (ℝ × ℝ) (ab0 i)
    (rim i ∪ (aHE i ∪ aHE (i + 1)))
  ab0_cover : (ab0 0 ∪ ab0 1) ∪ (ab0 2 ∪ ab0 3) = d
  ab0_rim : ∀ i, ab0 i ∩ q = rim i
  ab0_inter_next : ∀ i, ab0 i ∩ ab0 (i + 1) = aHE (i + 1)
  ab0_inter_opposite : ∀ i, ab0 i ∩ ab0 (i + 2) = {center}
omit [FiniteDimensional ℝ E] in
private theorem rDI {A q : Set E} (hAq : A ⊆ q) :
    aU5 true A ∩ (q ×ˢ {(0 : ℝ)}) = A ×ˢ {(0 : ℝ)} := by
  apply Subset.antisymm
  · intro z hz
    exact (eh7 true A).subset ⟨hz.1, trivial, hz.2.2⟩
  · intro z hz
    exact ⟨((eh7 true A).symm.subset hz).1, hAq hz.1, hz.2⟩
theorem acCP
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (marks : Fin 4 → E) (hm : Function.Injective marks) (hq : ∀ i, marks i ∈ q) :
    Nonempty (cjz d q marks) := by
  obtain ⟨σ, A, B, C, D, hA, hB, hC, hD, hcover, hAB, hBC, hCD, hDA, hAC, hBD⟩ :=
    acC3 hd marks hm hq
  let rim : Fin 4 → Set E := ![A, B, C, D]
  have nhM (i : Fin 4) : c8 ℝ (rim i)
      {marks (σ i), marks (σ (i + 1))} := by
    fin_cases i
    · simpa [rim] using hA
    · simpa [rim] using hB
    · simpa [rim] using hC
    · simpa [rim] using hD
  have bG3 : (rim 0 ∪ rim 1) ∪ (rim 2 ∪ rim 3) = q := hcover
  have rDJ (i : Fin 4) : rim i ∩ rim (i + 1) = {marks (σ (i + 1))} := by
    fin_cases i
    · simpa [rim] using hAB
    · simpa [rim] using hBC
    · simpa [rim] using hCD
    · simpa [rim] using hDA
  have rDK (i : Fin 4) : Disjoint (rim i) (rim (i + 2)) := by
    fin_cases i
    · simpa [rim] using hAC
    · simpa [rim] using hBD
    · simpa [rim] using hAC.symm
    · simpa [rim] using hBD.symm
  have kts (i : Fin 4) : rim i ⊆ q := by
    intro x hx
    apply bG3.subset
    fin_cases i
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have rDL (i : Fin 4) : (rim i).Nonempty :=
    ⟨marks (σ i), (nhM i).1 (by simp)⟩
  obtain ⟨H, hH, bWF, aRy⟩ := acDJ hd
  obtain ⟨g, hg, clF⟩ := hH.symm
  have gmem {z : E × ℝ} (hz : z ∈ aU5 true q) : g z ∈ d := by
    rw [← clF ⟨z, hz⟩]
    exact (H.symm ⟨z, hz⟩).property
  have ginj : InjOn g (aU5 true q) := by
    intro x hx y hy hxy
    have he : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [clF] using hxy
    exact congrArg Subtype.val (H.symm.injective he)
  have ktt (x : E) (hx : x ∈ q) : g (x, 0) = x := by
    have hz : (x, (0 : ℝ)) ∈ aU5 true q :=
      ((eh7 true q).symm.subset
        (show (x, (0 : ℝ)) ∈ q ×ˢ {(0 : ℝ)} from ⟨hx, rfl⟩)).1
    rw [← clF ⟨(x, 0), hz⟩]
    have he : (⟨(x, (0 : ℝ)), hz⟩ : aU5 true q) =
        H ⟨x, hd.1 hx⟩ := Subtype.ext (bWF ⟨x, hx⟩).symm
    rw [he, H.symm_apply_apply]
  have acDK : g '' aU5 true q = d := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact gmem hz
    · intro x hx
      refine ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, ?_⟩
      rw [← clF, H.symm_apply_apply]
  have i3r (s : Set E) (hs : s ⊆ q) : g '' (s ×ˢ {(0 : ℝ)}) = s := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      simpa [ht0, ktt x (hs hx)] using hx
    · intro x hx
      exact ⟨(x, 0), ⟨hx, rfl⟩, ktt x (hs hx)⟩
  have i3s (s t : Set (E × ℝ)) (hs : s ⊆ aU5 true q)
      (ht : t ⊆ aU5 true q) : g '' s ∩ g '' t = g '' (s ∩ t) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
      have hyx : y = x := ginj (ht hy) (hs hx) he
      exact ⟨x, ⟨hx, hyx ▸ hy⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  have rDM {s t : Set E} (h : s ⊆ t) :
      aU5 true s ⊆ aU5 true t := by
    intro z hz
    obtain ⟨x, hx, u, hu, hzu⟩ := (dvJ s z).mp hz
    exact (dvJ t z).mpr ⟨x, h hx, u, hu, hzu⟩
  let d0R (i : Fin 4) := aU5 true ({marks (σ i)} : Set E)
  let dip (i : Fin 4) := aU5 true (rim i)
  let center := g (0, 1)
  let aHE (i : Fin 4) := g '' d0R i
  let ab0 (i : Fin 4) := g '' dip i
  have i3t (i : Fin 4) : d0R i ⊆ aU5 true q :=
    rDM (singleton_subset_iff.mpr (hq (σ i)))
  have gZN (i : Fin 4) : dip i ⊆ aU5 true q := rDM (kts i)
  have nhN : q ×ˢ {(0 : ℝ)} ⊆ aU5 true q :=
    fun z hz ↦ ((eh7 true q).symm.subset hz).1
  have cMO : ((0 : E), (1 : ℝ)) ∈ aU5 true q := by
    exact (dvJ q _).mpr ⟨marks 0, hq 0, 0, by simp, by simp⟩
  have hc : center ∈ d \ q := by
    refine ⟨gmem cMO, ?_⟩
    intro hcq
    have he : ((0 : E), (1 : ℝ)) = (center, 0) :=
      ginj cMO (nhN ⟨hcq, rfl⟩) (ktt center hcq).symm
    have := congrArg Prod.snd he
    norm_num at this
  have acDL (i : Fin 4) : c8 ℝ (aHE i) {center, marks (σ i)} := by
    have hinj : InjOn (d0N (marks (σ i))) (Icc (0 : ℝ) 1) := by
      intro u hu v hv he
      exact ((rCX _ _ _ _).mp he).1
    have fYW := (aa2 zero_lt_one).image
      (acB2 (marks (σ i))) hinj
    have acDM : c8 ℝ (d0R i) {(0, 1), (marks (σ i), 0)} := by
      simpa only [d0R, gZM, image_pair, i3a,
        zero_smul, sub_zero, one_smul, sub_self] using fYW
    have ht := acDM.aqT hg (i3t i) ginj
    simpa only [aHE, image_pair, center, ktt _ (hq (σ i))] using ht
  have acDN (i : Fin 4) : aHE i ∩ q = {marks (σ i)} := by
    change g '' d0R i ∩ q = _
    rw [← i3r q Subset.rfl, i3s _ _ (i3t i) nhN]
    rw [show d0R i ∩ (q ×ˢ {(0 : ℝ)}) = {marks (σ i)} ×ˢ {(0 : ℝ)} from
      rDI (singleton_subset_iff.mpr (hq (σ i)))]
    exact i3r _ (singleton_subset_iff.mpr (hq (σ i)))
  have acDO (i j : Fin 4) (hij : i ≠ j) : aHE i ∩ aHE j = {center} := by
    change g '' d0R i ∩ g '' d0R j = _
    rw [i3s _ _ (i3t i) (i3t j)]
    have hdis : Disjoint ({marks (σ i)} : Set E) {marks (σ j)} := by
      simp only [disjoint_singleton]
      exact fun he ↦ hij (σ.injective (hm he))
    rw [show d0R i ∩ d0R j = {(0, 1)} from
      rDz (singleton_nonempty _) (singleton_nonempty _) hdis,
      image_singleton]
  have acDP (i : Fin 4) : c8 (ℝ × ℝ) (ab0 i)
      (rim i ∪ (aHE i ∪ aHE (i + 1))) := by
    have ht := (acDz (nhM i)).aqT
      hg (gZN i) ginj
    simpa only [ab0, dip, image_union, i3r (rim i) (kts i),
      ← gZM, aHE, d0R] using ht
  refine ⟨{
    order := σ, center := center, rim := rim, aHE := aHE, ab0 := ab0,
    aCc := hc, d0P := nhM, rDG := bG3,
    nhL := rDJ, ng9 := rDK,
    geL := acDL, rDE := ?_, ktr := acDN,
    rDH := acDO, ab0_ball := acDP, ab0_cover := ?_,
    ab0_rim := ?_, ab0_inter_next := ?_, ab0_inter_opposite := ?_ }⟩
  · rintro i z ⟨x, hx, rfl⟩
    exact gmem (i3t i hx)
  · change (g '' dip 0 ∪ g '' dip 1) ∪
      (g '' dip 2 ∪ g '' dip 3) = d
    rw [← image_union, ← image_union, ← image_union]
    change g '' ((aU5 true (rim 0) ∪ aU5 true (rim 1)) ∪
      (aU5 true (rim 2) ∪ aU5 true (rim 3))) = d
    rw [← ktp, ← ktp, ← ktp, bG3, acDK]
  · intro i
    change g '' dip i ∩ q = _
    rw [← i3r q Subset.rfl, i3s _ _ (gZN i) nhN]
    rw [show dip i ∩ (q ×ˢ {(0 : ℝ)}) = rim i ×ˢ {(0 : ℝ)} from
      rDI (kts i), i3r _ (kts i)]
  · intro i
    change g '' dip i ∩ g '' dip (i + 1) = g '' d0R (i + 1)
    rw [i3s _ _ (gZN i) (gZN (i + 1))]
    congr 1
    exact (acDy (rDJ i)).trans (gZM _).symm
  · intro i
    change g '' dip i ∩ g '' dip (i + 2) = {center}
    rw [i3s _ _ (gZN i) (gZN (i + 2))]
    rw [show dip i ∩ dip (i + 2) = {(0, 1)} from
      rDz (rDL i) (rDL (i + 2)) (rDK i), image_singleton]
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "Ann" => m9 8 1
theorem acd5
    {E X : Type*} [Qb E] [Qb X]
    {D C : Set E} {S B : Set X}
    (H : D ≃ₜ S) (A : Ann ≃ₜ B) (q : Ann ≃ₜ C)
    (hCD : C ⊆ D) (hBS : B ⊆ S) (hC : IsClosed C) (hB : IsClosed B)
    (hvalue : ∀ z : Ann, (H ⟨q z, hCD (q z).property⟩ : X) = (A z : X))
    (hopen : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : Ann ≃ₜ Ann)
    (hfix : ∀ x : Ann, depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G x = x) (x : D) :
    H (dvt q hCD hC
      (ncy H A q hCD hvalue hopen) G hfix x) =
      dvt A hBS hB hopen G hfix (H x) := by
  let eEp := ncy H A q hCD hvalue hopen
  by_cases hx : (x : E) ∈ C
  · let z := q.symm ⟨x, hx⟩
    have hxz : (⟨q z, hCD (q z).property⟩ : D) = x := by
      apply Subtype.ext
      exact congrArg (fun y : C => (y : E)) (q.apply_symm_apply ⟨x, hx⟩)
    have hHz (z : Ann) : H ⟨q z, hCD (q z).property⟩ =
        ⟨A z, hBS (A z).property⟩ := Subtype.ext (hvalue z)
    rw [← hxz, gYH, hHz (G z), hHz z,
      gYH]
  · have hn : (x : E) ∉ a6b q :=
      fun hm => hx (cM3 q hm)
    rw [i1F q hCD hC eEp G hfix x hn,
      i1F A hBS hB hopen G hfix (H x)
        (fun hm => hn ((rv8 H A q hCD hvalue x).mpr hm))]
end PoincareMT.aY.dO
end
