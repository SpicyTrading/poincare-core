/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part325
import PoincareCore.Part328
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => AddCircle
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => FundamentalGroup
local notation:max "Qh" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
def _root_.Poincare.Manifold.kG.ahp.alJ.mq7
    (d : alJ M P p e) (seed : Fin 3 → S2)
    (aqD : ∀ i, inner Real (M.v : E3) (d.aa7 (seed i)) ∉ d.I) :
    alJ M P p e :=
  { d with aZa := seed, dGP := aqD }
theorem zBj
    (d : alJ M P p e) (hg : g ∈ M.tree.leaves)
    (seed : Fin 3 → S2)
    (aqD : ∀ i, inner Real (M.v : E3) (d.aa7 (seed i)) ∉ d.I)
    (m : Fin 3 → Qa E2 S2)
    (hs : ∀ i, closedBall 0 1 ⊆ (m i).source)
    (hms : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (m i) (m i).source)
    (hmi : ∀ i, ContMDiffOn (𝓡 2) (𝓡 2) ∞ (m i).symm (m i).target)
    (hopen : ∀ i, m i '' ball 0 1 = connectedComponentIn
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} (seed i))
    (hdis : Pairwise (fun i j =>
      Disjoint (m i '' closedBall 0 1) (m j '' closedBall 0 1)))
    (hcover : (⋃ i, m i '' ball 0 1) =
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I}) :
    ∃ data : ayn M P p e,
      data.toalJ = d.mq7 seed aqD ∧ data.am9 = m := by
  let d' := d.mq7 seed aqD
  have hclosed (i : Fin 3) : m i '' closedBall 0 1 = d'.a8e i := by
    rw [← bBe.cnm zero_lt_one (m i) (hs i), hopen i]
    rfl
  have fq (i : Fin 3) : d'.awq i ∩ d'.aqh =
      (fun x => d'.flatten (d'.aa7 (m i x))) '' sphere (0 : E2) 1 :=
    zBA d' i (m i) (hs i) (hms i) (hmi i) (hopen i)
  have hdecomp : d'.flatten '' (d'.aa7 '' sphere (0 : E3) 1) =
      d'.aqh ∪ ⋃ i, d'.awq i := by
    rw [qqY]
    apply Subset.antisymm
    · rintro y ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      let z : S2 := ⟨q, hq⟩
      by_cases hz : inner Real (M.v : E3) (d.aa7 z) ∈ d.I
      · exact Or.inl ⟨z, hz, rfl⟩
      · have hm : z ∈ ⋃ i, m i '' ball 0 1 := hcover.symm ▸ hz
        obtain ⟨i, hi⟩ := mem_iUnion.mp hm
        refine Or.inr (mem_iUnion_of_mem i ?_)
        exact ⟨z, hclosed i ▸ image_mono ball_subset_closedBall hi, rfl⟩
    · rintro y (⟨q, _, rfl⟩ | hy)
      · exact mem_image_of_mem _ (mem_image_of_mem _ q.property)
      · obtain ⟨i, q, _, rfl⟩ := by
          simpa only [mem_iUnion, alJ.awq, mem_image] using hy
        exact mem_image_of_mem _ (mem_image_of_mem _ q.property)
  have hdisjoint : Pairwise (fun i j => Disjoint (d'.awq i) (d'.awq j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨q, hq, rfl⟩ ⟨z, hz, heq⟩
    have hzq : z = q := Subtype.ext (d'.aa7.injective (d'.flatten.injective heq))
    subst z
    exact disjoint_left.mp (hdis hij) (hclosed i ▸ hq) (hclosed j ▸ hz)
  obtain ⟨a, ha⟩ := zAo d' hg
  refine ⟨{
    toalJ := d'
    aUY := a
    dGS := fun i => (ha i).1
    dWk := fun i => (ha i).2.1
    ezU := fun i => (ha i).2.2.1
    ezV := fun i => (ha i).2.2.2.1
    am9 := m
    cvS := hs
    dWl := hms
    eeU := hmi
    cir := hclosed
    dGT := zAn d'
    dGU := hdecomp
    ezW := fun i => (ha i).2.2.2.2
    cUq := fq
    dWm := qp9 d'
    de4 := hdisjoint }, rfl, rfl⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qd U] [Qf ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {D : a9E step K j R Rim}
namespace f9O
variable (F : f9O D)
theorem mWf (u : I) :
    EqOn (F.composite u) id (frontier (t.projection ⁻¹' R)) := by
  have h (l : List (Fin F.size)) :
      EqOn (a7j F.motion l u) id (frontier (t.projection ⁻¹' R)) := by
    induction l with
    | nil => exact fun _ _ ↦ rfl
    | cons a l ih =>
      intro x hx
      change F.motion a u (a7j F.motion l u x) = x
      rw [ih hx]
      exact F.eid a u hx
  exact h _
theorem iTY (u : I) :
    (F.composite u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R := by
  have h (l : List (Fin F.size)) :
      (a7j F.motion l u) ⁻¹' (t.projection ⁻¹' R) =
        t.projection ⁻¹' R := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (a7j F.motion l u) ⁻¹'
        ((F.motion a u) ⁻¹' (t.projection ⁻¹' R)) = _
      rw [F.region, ih]
  exact h _
theorem mV7 (hK : K.faces.Finite) :
    e5 t.charts (F.composite 1 ∘ D.endpoint) K.space ∧
      IsEmbedding (fun x : K.space ↦ F.composite 1 (D.endpoint x)) ∧
      MapsTo (F.composite 1 ∘ D.endpoint) K.space (t.projection ⁻¹' R) ∧
      (∀ x ∈ K.space, F.composite 1 (D.endpoint x) ∈ frontier (t.projection ⁻¹' R) ↔
        x ∈ Rim) ∧ EqOn (F.composite 1 ∘ D.endpoint) j Rim := by
  have hPL (l : List (Fin F.size)) : e5 t.charts
      (a7j F.motion l 1 ∘ D.endpoint) K.space := by
    induction l with
    | nil => exact D.iTS
    | cons a l ih =>
      exact ih.cwp K hK (F.motion a 1) t.cover (F.afd a 1)
  have kZ (x : A) (hx : x ∈ K.space) :
      D.endpoint x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Rim :=
    (D.states D.length).proper x (D.subdivision.aaN.symm.subset hx)
  have hiff (z : t.Carrier) : F.composite 1 z ∈ frontier (t.projection ⁻¹' R) ↔
      z ∈ frontier (t.projection ⁻¹' R) := by
    constructor
    · intro hz
      have heq : F.composite 1 z = z :=
        (F.composite 1).injective (F.mWf 1 hz)
      exact heq ▸ hz
    · intro hz
      exact (F.mWf 1 hz).symm ▸ hz
  refine ⟨hPL _, (F.composite 1).isEmbedding.comp D.eDx, ?_,
    fun x hx ↦ (hiff _).trans (kZ x hx), ?_⟩
  · intro x hx
    change D.endpoint x ∈ (F.composite 1) ⁻¹' (t.projection ⁻¹' R)
    rw [F.iTY]
    exact (D.states D.length).region (D.subdivision.aaN.symm.subset hx)
  · intro x hx
    have hxK : x ∈ K.space := D.subdivision.aaN.subset
      (SimplicialComplex.zV D.iTU (D.gVb hx))
    exact (F.mWf 1 ((kZ x hxK).mpr hx)).trans (D.iTN hx)
end f9O
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem abfX
    {E Y X ι : Type*}
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qd Y] [Qf ℝ Y] [FiniteDimensional ℝ Y]
    [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    {S : Set E} {T : Set Y} {R : Set X} {f : E → X}
    (H : T ≃ₜ S) (hH : H.f8)
    (hf : e5 e f S) (hfR : MapsTo f S R)
    (M : asJ f S)
    (hinterior : MapsTo f (aac f S) (interior R))
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (hunique : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    ∃ g : Y → X,
      (∀ x : T, g x = f (H x)) ∧
      e5 e g T ∧ MapsTo g T R ∧
      IsLocallyInjective (fun x : T ↦ g x) ∧
      Qc (aac g T) ∧
      MapsTo g (aac g T) (interior R) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → g x = g y →
        Nonempty (arZ e g T R x y)) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        x ≠ y → x ≠ z → g x = g y → g x = g z → y = z) ∧
      Nonempty (asJ g T) ∧
      Nat.card (ConnectedComponents (aac g T)) =
        Nat.card (ConnectedComponents (aac f S)) := by
  classical
  obtain ⟨F, hF, cpA⟩ := hH
  let g := f ∘ F
  have hvalue (x : T) : g x = f (H x) := congrArg f (cpA x).symm
  have hmap : MapsTo F T S := by
    intro x hx
    rw [← cpA ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hF' := hF
  obtain ⟨K, hK, hKT, _⟩ := hF'
  have hg : e5 e g T := by
    have hh := hf.afH K hK
      (by simpa only [hKT] using hF) (fun x hx ↦ hmap (hKT.subset hx))
    simpa only [hKT] using hh
  have hgR : MapsTo g T R := fun x hx ↦ hfR (hmap hx)
  have hT : Qc T := hKT ▸ K.adC hK
  have hS : Qc S := by
    have him : (fun x : T ↦ (H x : E)) '' univ = S := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (H y).property
      · intro hx
        exact ⟨H.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (H.apply_symm_apply _)⟩
    let := isCompact_iff_compactSpace.mp hT
    exact him ▸ isCompact_univ.image (continuous_subtype_val.comp H.continuous)
  have hgd : Qc (aac g T) := by
    have hd : Qc (aac f S) :=
      M.space ▸ M.graph.adC M.finite
    let := isCompact_iff_compactSpace.mp hd
    let D := kjv H hvalue
    let : CompactSpace (aac g T) := D.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hgi : MapsTo g (aac g T) (interior R) := by
    intro x hx
    rw [hvalue ⟨x, hx.1⟩]
    exact hinterior ((kju H hvalue ⟨x, hx.1⟩).mp hx)
  have hgu : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      x ≠ y → x ≠ z → g x = g y → g x = g z → y = z := by
    intro x hx y hy z hz hxy hxz hxyv mWV
    have hne (a b : T) (hab : (a : Y) ≠ b) : (H a : E) ≠ H b := by
      intro hh
      exact hab (congrArg Subtype.val (H.injective (Subtype.ext hh)))
    have hh := hunique (H ⟨x, hx⟩) (H ⟨x, hx⟩).property
      (H ⟨y, hy⟩) (H ⟨y, hy⟩).property (H ⟨z, hz⟩) (H ⟨z, hz⟩).property
      (hne _ _ hxy) (hne _ _ hxz)
      ((hvalue ⟨x, hx⟩).symm.trans (hxyv.trans (hvalue ⟨y, hy⟩)))
      ((hvalue ⟨x, hx⟩).symm.trans (mWV.trans (hvalue ⟨z, hz⟩)))
    exact congrArg Subtype.val (H.injective (Subtype.ext hh))
  let p : aac f S → aac f S := fun x ↦
    ⟨M.ae4 ⟨x, M.space.symm.subset x.property⟩,
      M.space.subset (M.ae4 ⟨x, M.space.symm.subset x.property⟩).property⟩
  have hpu (x : aac f S) (y : E) (hy : y ∈ S)
      (hxy : f x = f y) (hne : (x : E) ≠ y) : y = (p x : E) :=
    M.unique ⟨x, M.space.symm.subset x.property⟩ y hy hne hxy
  have z8 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → g x = g y →
      Nonempty (arZ e g T R x y) := by
    have hh := iSJ hS hT
      (Subset.refl S) (Subset.refl T)
      (by simp) (by simp)
      hf.continuousOn hg.continuousOn H.symm
      (fun x ↦ (hvalue (H.symm x)).trans (congrArg (fun z : S ↦ f z) (H.apply_symm_apply x)))
      p hpu (fun _ hx ↦ hx.1) (fun x hx y hy hxy hne ↦ mD x hx y hy hne hxy)
    exact fun x hx y hy hne hxy ↦ hh x hx y hy hxy hne
  have hnext : Nonempty (asJ g T) := by
    rw [← hKT]
    exact e2T he K hK
      (by simpa only [hKT] using hg) (by simpa only [hKT] using hgR)
      (by simpa only [hKT] using hgd.isClosed) (by simpa only [hKT] using hgi)
      (by simpa only [hKT] using z8) (by simpa only [hKT] using hgu)
  exact ⟨g, hvalue, hg, hgR, iSM hgd.isClosed z8,
    hgd, hgi, z8, hgu, hnext, mUi H hvalue⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.aaU
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem cEK.abfN
    (L : Submodule ℤ V2) {α : Type*}
    {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
    {h : Qa (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h)
    (d : cEK L retained)
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source) :
    ∃ k : (V1 × V2) → d.stage.Carrier,
      e5 d.stage.charts k d.cMt.space ∧
      IsEmbedding (fun x : d.cMt.space ↦ k x) ∧
      MapsTo k d.cMt.space (d.stage.projection ⁻¹' aNW L retained) ∧
      (∀ x ∈ d.cMt.space,
        k x ∈ frontier (d.stage.projection ⁻¹' aNW L retained) ↔ x ∈ Rim) ∧
      ∀ (b : Bool) (u : sphere (0 : V2) 1),
        k (endpoint b, u) = d.stage.aRB d.ayU b u := by
  obtain ⟨P⟩ := abaO L retained d hsource
  obtain ⟨k, hk, hki, hkR, oL, kZ⟩ := P.aba6
  refine ⟨k, d.ayU.symm ▸ hk, ?_, d.ayU.symm ▸ hkR, ?_, oL⟩
  · exact hki.comp (Homeomorph.setCongr d.ayU).isEmbedding
  · intro x hx
    have hxS : x ∈ source := d.ayU.subset hx
    have hp := kZ ⟨x, hxS⟩
    change k x ∈ frontier (d.stage.projection ⁻¹' aNW L retained) ↔
      x.1 ∈ sphere (0 : V1) 1 at hp
    exact hp.trans ⟨fun hh ↦ ⟨hh, hxS.2⟩, fun hh ↦ hh.1⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem q5u
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    {A : Fin 2 → Set P2} {L d b : ℝ} (B : ∀ k, azb L d (A k))
    (ate : ∀ k, closure (B k).outer.inside ⊆ interior J.space)
    (hdis : Disjoint (A 0) (A 1))
    (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (f : P2 → X) (hf : e5 e f J.space)
    (R : Set X) (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    (biL : Disjoint (aac f J.space) (frontier J.space))
    (mD : ∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → f x = f y →
      Nonempty (arZ e f J.space R x y))
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (hτR : τ '' aeU L d ⊆ interior R)
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L)))
    (hvalue : ∀ (k : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
      f ((B k).chart ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
        ax1 hd oT _ u⟩) = τ (a05 k u, s))
    (aHl : J.space ∩ f ⁻¹' (τ '' aeU L d) = A 0 ∪ A 1)
    (M : asJ f J.space) (i k : M.Index)
    (cEL : (fun p : m9 L d ↦ ((B 0).chart p : P2)) ''
      {p | depth L p = 0} = M.pieces i)
    (cEM : (fun p : m9 L d ↦ ((B 1).chart p : P2)) ''
      {p | depth L p = 0} = M.pieces k)
    (ba4 : ∀ x ∈ A 0, x ∈ aac f J.space → x ∈ M.pieces i)
    (a5v : ∀ x ∈ A 1, x ∈ aac f J.space → x ∈ M.pieces k) :
    ∃ g : P2 → X, e5 e g J.space ∧ MapsTo g J.space R ∧
      EqOn g f (frontier J.space) ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      Disjoint (aac g J.space) (frontier J.space) ∧
      Qc (aac g J.space) ∧
      (∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y → g x = g y →
        Nonempty (arZ e g J.space R x y)) ∧
      IsLocallyInjective (fun x : J.space ↦ g x) ∧
      Nonempty (asJ g J.space) ∧
      Nat.card (ConnectedComponents (aac g J.space)) <
        Nat.card (ConnectedComponents (aac f J.space)) := by
  rcases mTP (B 0) (B 1) hdis with hn | hn | hp
  · exact q5v e lV J hJ B (ate 0) hn
      hd oT hb hbd f hf R hin cW biL mD τ hτ hτR abD hvalue aHl
      M i k cEL cEM ba4 a5v
  · obtain ⟨hτ', himage, bPQ⟩ := abbh e (by linarith) hd τ hτ abD
    let B' : ∀ l : Fin 2, azb L d (A l.rev) := fun l ↦ B l.rev
    have eXF (l : Fin 2) (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
        f ((B' l).chart ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          ax1 hd oT _ u⟩) =
            (τ ∘ cMu) (a05 l u, s) := by
      rw [Function.comp_apply, abbf]
      exact hvalue l.rev s hs u
    have cyK : J.space ∩ f ⁻¹' ((τ ∘ cMu) '' aeU L d) =
        A (0 : Fin 2).rev ∪ A (1 : Fin 2).rev := by
      rw [himage, aHl]
      exact union_comm _ _
    exact q5v e lV J hJ B' (ate 1) hn
      hd oT hb hbd f hf R hin cW biL mD (τ ∘ cMu)
      hτ' (himage.subset.trans hτR) bPQ eXF cyK
      M k i cEM cEL a5v ba4
  · exact abbM e lV J hJ B ate hp
      hd oT hb hbd f hf R hin cW biL mD τ hτ hτR abD hvalue aHl
      M i k cEL cEM ba4 a5v
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.cwZ
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Ann" => m9 8 1
theorem q5L
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F} {l r : ℝ} {A : Fin 2 → Set P2}
    {B : ∀ k, azb l r (A k)} {j : Fin 2}
    {f : P2 → X} {τ : (P2 × ℝ) → X}
    (D : cwZ (L := 8) (d := 1) e B j f τ)
    (H : Ann ≃ₜ Cyl) (hH : H.f8) {G : P2 → X}
    (hG : ∀ x : Ann, G x = D.map (H x))
    (hr : 0 < r) (aF5 : closure (B j.rev).outer.inside ⊆ (B j).inner.inside)
    (htrace : ∀ k (p : m9 l r),
      ((B k).chart p : P2) ∈ aac f Ann → depth l p = 0) :
    let O := aeD 8 (-1) \ (B j).outer.inside
    let I := closure (B j.rev).inner.inside \ interior (aeD 8 1)
    let K := O ∪ I
    ∃ (c₀ : K → Cyl) (c : K → P2) (U W : Set P2) (H₁ : U ≃ₜ W),
      (∀ x, c x = (H.symm (c₀ x) : P2)) ∧
      (∀ x : O, (c₀ ⟨x, Or.inl x.property⟩ : V2 × ℝ) = D.a0e x) ∧
      (∀ x : I, (c₀ ⟨x, Or.inr x.property⟩ : V2 × ℝ) = D.a59 x) ∧
      Function.Injective c ∧ Continuous c ∧
      (∃ J : P2 → P2, fF J K ∧ ∀ x : K, J x = c x) ∧
      (∀ x, c x ∈ Ann) ∧ (∀ x, G (c x) = f x) ∧
      {v : P2 × P2 | v.1 ∈ Ann ∧ v.2 ∈ Ann ∧ G v.1 = G v.2 ∧ v.1 ≠ v.2} =
        (fun v : K × K ↦ (c v.1, c v.2)) '' {v | f v.1 = f v.2 ∧ (v.1 : P2) ≠ v.2} ∧
      aac G Ann = c '' {x : K | ∃ y : K, f x = f y ∧ (x : P2) ≠ y} ∧
      U ⊆ K ∧ W ⊆ Ann ∧
      IsOpen ((Subtype.val : Ann → P2) ⁻¹' U) ∧
      IsOpen ((Subtype.val : Ann → P2) ⁻¹' W) ∧
      (∀ x : U, ∃ hx : (x : P2) ∈ K, (H₁ x : P2) = c ⟨x, hx⟩) ∧
      (∀ x : U, G (H₁ x) = f x) ∧
      (∀ x : K, (x : P2) ∈ aac f Ann → (x : P2) ∈ U) ∧
      aac G Ann ⊆ W := by
  obtain ⟨c₀, U, V, H₀, hc₀i, lwj, abcV, abcW, hc₀O, hc₀I, _, q5P,
    abcY, _, hUK, hVT, hU, hV, hH₀, _, an4, hnew⟩ :=
      D.q5g hr aF5 htrace
  obtain ⟨c, W, H₁, hcv, hci, hcc, apZ, gUM, duh, iS1, iS2,
    hWS, hW, hU', hH₁, bNs, dUJ⟩ := abcZ
      H hH hG c₀ hc₀i lwj abcV q5P abcW abcY H₀ hVT hU hV hH₀ hnew
  exact ⟨fun x ↦ ⟨c₀ x, q5P x⟩, c, U, W, H₁, hcv, hc₀O, hc₀I,
    hci, hcc, apZ, gUM, duh, iS1, iS2, hUK, hWS, hU', hW,
    hH₁, bNs, an4, dUJ⟩
end PoincareMT.aY.dO.Annuli.cwZ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q2 (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abcL
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x))
    (q : Circle ≃ₜ Q2) {l d : ℝ} {A : Fin 2 → Set P2}
    {B : ∀ k, azb l d (A k)} {j : Fin 2}
    {f₀ : P2 → s.Carrier} {τ : (P2 × ℝ) → s.Carrier}
    (D : Annuli.cwZ (L := 8) (d := 1) s.charts B j f₀ τ)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j.rev).outer.inside)
    (oL : ∀ b z, f₀ (ab3 b z) = s.aRB hS b (q z)) :
    ∃ (H : Ann ≃ₜ Cyl) (G : P2 → s.Carrier),
      H.f8 ∧ e5 s.charts G Ann ∧
      (∀ x : Ann, G x = D.map (H x)) ∧
      (∀ b z, G (ab3 b z) = s.aRB hS b (q z)) ∧
      (∀ (b : Bool) (x : Ann), depth 8 (x : P2) = (if b then 1 else -1) ↔
        (H x : V2 × ℝ).2 = if b then 1 else -1) ∧
      G '' Ann = D.map '' Cyl ∧
      Nat.card (ConnectedComponents (aac G Ann)) =
        Nat.card (ConnectedComponents (aac D.map Cyl)) ∧
      ∀ Z : Set s.Carrier,
        (∀ x ∈ Ann, f₀ x ∈ Z ↔ depth 8 x = -1 ∨ depth 8 x = 1) →
        Disjoint (τ '' aeU l d) Z →
        ∀ x : Ann, G x ∈ Z ↔ depth 8 x = -1 ∨ depth 8 x = 1 := by
  obtain ⟨gamma, kN, d8U, _⟩ := D.q5N hA aZe
  obtain ⟨H, G, hH, hG, hGv, f9g, ao2, himage, kZ⟩ :=
    abcS L retained s hS ae5 q D.map D.dX5
      gamma kN (fun b z ↦ (d8U b z).trans (oL b z))
  exact ⟨H, G, hH, hG, hGv, f9g, ao2, himage,
    Annuli.mUi H hGv,
    fun Z hf₀ hτZ ↦ kZ Z (D.gTH Z hf₀ hτZ)⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
structure cWa
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    (old : asJ f S) (i : old.Index) (L d : ℝ) where
  depth_pos : 0 < d
  a7g : 4 * d < L
  label : Equiv.Perm (Fin 2)
  iG : P2 × ℝ → X
  source : Fin 2 → Set P2
  chart : ∀ j, m9 L d ≃ₜ source j
  iG_PL : e5 e iG (aeU L d)
  iG_fibers : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
    iG z = iG w ↔ z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))
  iG_interior : iG '' aeU L d ⊆ interior R
  dhe : ∀ j, source j ⊆ interior S
  disjoint : Disjoint (source 0) (source 1)
  bwT : ∀ j, (chart j).f8
  gUV : ∀ j, (chart j).symm.f8
  cWb : ∀ j s, s ∈ Icc 0 (4 * L) → ∀ u : Icc (-d) d,
    f (chart j ⟨aen L (by linarith [depth_pos, a7g])
      ((s : Qe (4 * L)), u), _root_.dO.ax1 depth_pos a7g _ u⟩) =
      iG (a05 j u, s)
  b3s : S ∩ f ⁻¹' (iG '' aeU L d) = ⋃ j, source j
  eDq : (⋃ j, source j) ∩ aac f S =
    old.pieces i ∪ old.pieces (old.mate i)
  middle : ∀ j (p : m9 L d),
    (chart j p : P2) ∈ (if label j = 0 then old.pieces i else old.pieces (old.mate i)) ↔
      depth L p = 0
  fvJ : ∀ j, (fun p : m9 L d ↦ (chart j p : P2)) '' {p | depth L p = 0} =
    if label j = 0 then old.pieces i else old.pieces (old.mate i)
theorem cWa.abc3
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {old : asJ f S} {i : old.Index} {L d : ℝ}
    (D : cWa (e := e) (R := R) old i L d) (j : Fin 2) :
    D.source j ∩ aac f S =
      if D.label j = 0 then old.pieces i else old.pieces (old.mate i) := by
  have hsub (k : Fin 2) :
      (if D.label k = 0 then old.pieces i else old.pieces (old.mate i)) ⊆ D.source k := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := (D.fvJ k).symm.subset hx
    exact (D.chart k p).property
  have hdis (k : Fin 2) (hjk : j ≠ k) : Disjoint (D.source j) (D.source k) := by
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact D.disjoint
    · exact D.disjoint.symm
    · exact (hjk rfl).elim
  ext x
  constructor
  · rintro ⟨hx, hxd⟩
    have aap (k : Fin 2) (hk : x ∈ D.source k) : j = k := by
      by_contra h
      exact disjoint_left.mp (hdis k h) hx hk
    rcases D.eDq.subset ⟨mem_iUnion.mpr ⟨j, hx⟩, hxd⟩ with hi | hm
    · have hk : D.label (D.label.symm 0) = 0 := D.label.apply_symm_apply 0
      have hj := aap (D.label.symm 0) (hsub _ (by simpa only [hk, if_true] using hi))
      simpa only [hj, hk, if_true] using hi
    · have hk : D.label (D.label.symm 1) = 1 := D.label.apply_symm_apply 1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hj := aap (D.label.symm 1) (hsub _ (by simpa only [hk, if_neg h10] using hm))
      simpa only [hj, hk, if_neg h10] using hm
  · intro hx
    refine ⟨hsub j hx, ?_⟩
    split_ifs at hx with hj
    · exact old.aDw i hx
    · exact old.aDw (old.mate i) hx
theorem anD.abc4
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {R : Set X}
    {S : Set P2} {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (avi : old.mate i ≠ i) (lP : D.core ⊆ interior R)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (K : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hK : ∀ k, (K k).faces.Finite) (hKK : ∀ k, (K k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → P2) (C : ∀ k, arZ e f S R (x k) (y k))
    (hLC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (K k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (K k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j))
    (closing : anl)
    (abD : ∀ z w : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (mJ : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (cWa (e := e) (R := R) old i L d) := by
  obtain ⟨bzc, labels, phi, hPL, hvalue, oL, aeG, hcover, f9w, htrace⟩ :=
    D.kjE avi lP t ht K hK hKK x y C hLC sigma oO himage
      label aae closing abD mJ cpJ
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have hL : 0 < L := by linarith
  let physical : P2 × ℝ → X := fun z ↦ (D.inverse (sigma z) : X)
  let tau := physical ∘ b3z L d (t 0) (t (Fin.last (n + 2)))
  obtain ⟨c, hc, hdis, p8, agG, f9x⟩ :=
    q6d f (fun z ↦ (D.inverse z : X)) sigma hab hd oT
      phi hPL (fun j z hz ↦ (hvalue j z hz).2.1) f9w
      (fun j ↦ if labels j = 0 then old.pieces i else old.pieces (old.mate i)) aeG hcover
  have hmaps : MapsTo sigma (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))
      D.complex.space := by
    intro z hz
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    exact hKK k (himage k ⟨hz.1, hk⟩)
  have hsource : (⋃ k : Fin (n + 2), oN ×ˢ Icc (t k.castSucc) (t k.succ)) =
      oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have f9y : fF sigma
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) :=
    hsource ▸ fF.iUnion oO
  have aar : e5 e physical
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
    obtain ⟨J, hJ, hJs, n8⟩ := f9y
    have h := D.bbs.afH J hJ ⟨J, hJ, rfl, n8⟩
      (fun z hz => hmaps (hJs.subset hz))
    rwa [hJs] at h
  have f9z : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      ∀ w ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      physical z = physical w ↔ z.1 = w.1 ∧
        (z.2 = w.2 ∨ (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2))) ∨
          (z.2 = t (Fin.last (n + 2)) ∧ w.2 = t 0)) := by
    intro z hz w hw
    have heq : physical z = physical w ↔ sigma z = sigma w := by
      constructor
      · intro h
        exact (D.aTX _ (hmaps hz)).symm.trans
          ((congrArg D.graph h).trans (D.aTX _ (hmaps hw)))
      · exact congrArg (fun q ↦ (D.inverse q : X))
    rw [heq]
    have h := abD ⟨z, hz⟩ ⟨w, hw⟩
    simp only [Subtype.mk.injEq, bzc, anl.ddV,
      anl.refl, if_true, one_mul, Prod.mk.eta] at h
    rw [h]
    constructor
    · rintro (h | ⟨hz0, hwb, hzw⟩ | ⟨hw0, hzb, hwz⟩)
      · exact ⟨congrArg Prod.fst h, Or.inl (congrArg Prod.snd h)⟩
      · exact ⟨hzw, Or.inr (Or.inl ⟨hz0, hwb⟩)⟩
      · exact ⟨hwz.symm, Or.inr (Or.inr ⟨hzb, hw0⟩)⟩
    · rintro ⟨hzw, ht | ht | ht⟩
      · exact Or.inl (Prod.ext hzw ht)
      · exact Or.inr (Or.inl ⟨ht.1, ht.2, hzw⟩)
      · exact Or.inr (Or.inr ⟨ht.2, ht.1, hzw.symm⟩)
  refine ⟨{
    depth_pos := hd, a7g := oT, label := labels, iG := tau,
    source := fun j ↦ phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
    chart := c, iG_PL := ?_,
    iG_fibers := mUW hL hd hab physical f9z,
    iG_interior := ?_, dhe := ?_, disjoint := hdis,
    bwT := fun j ↦ (hc j).1, gUV := fun j ↦ (hc j).2,
    cWb := p8, b3s := ?_, eDq := htrace,
    middle := agG, fvJ := f9x }⟩
  · obtain ⟨J, hJ, hJs, n8⟩ :=
      mUX hL hd (t 0) (t (Fin.last (n + 2)))
    have h := aar.afH J hJ ⟨J, hJ, rfl, n8⟩
      (fun z hz ↦ e25 hL hd hab (hJs.subset hz))
    rwa [hJs] at h
  · rintro q ⟨z, _hz, rfl⟩
    exact lP (D.inverse _).property
  · intro j w hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hv := hvalue j z hz
    have hint : f (phi j z) ∈ interior R := hv.2.1.symm ▸ lP (D.inverse _).property
    rw [← self_sdiff_frontier]
    exact ⟨hv.1, fun h ↦
      disjoint_interior_frontier.notMem_of_mem_left hint ((cW _ hv.1).mpr h)⟩
  · change S ∩ f ⁻¹' ((physical ∘ b3z L d (t 0)
      (t (Fin.last (n + 2)))) '' aeU L d) = _
    rw [image_comp, kjF hL hd hab]
    exact oL
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
structure gUW
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    (old : asJ f S) (i : old.Index) (L d : ℝ) where
  depth_pos : 0 < d
  a7g : 4 * d < L
  iG : P2 × ℝ → X
  source : Set P2
  chart : m9 L d ≃ₜ source
  iG_PL : e5 e iG (aSs L d)
  iG_fibers : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
    iG z = iG w ↔ z = w ∨
      (z.1 = (w.1.1, -w.1.2) ∧ ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))
  iG_interior : iG '' aSs L d ⊆ interior R
  dhe : source ⊆ interior S
  bwT : chart.f8
  gUV : chart.symm.f8
  cWb : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
    f (chart ⟨aen L (by linarith [depth_pos, a7g]) ((s : Qe (4 * L)), u),
      _root_.dO.ax1 depth_pos a7g _ u⟩) =
      if s ≤ 2 * L then iG ((u, u), s) else iG ((u, -u), s - 2 * L)
  b3s : S ∩ f ⁻¹' (iG '' aSs L d) = source
  eDq : source ∩ aac f S = old.pieces i
  middle : ∀ p : m9 L d, (chart p : P2) ∈ old.pieces i ↔ depth L p = 0
theorem anD.mUZ
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : P2 → X} {S : Set P2} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (hself : old.mate i = i) (lP : D.core ⊆ interior R)
    (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (K : Fin (n + 2) → SimplicialComplex ℝ (D.sample → ℝ × V3))
    (hK : ∀ k, (K k).faces.Finite) (hKK : ∀ k, (K k).space ⊆ D.complex.space)
    (x y : Fin (n + 2) → P2) (C : ∀ k, arZ e f S R (x k) (y k))
    (hKC : ∀ k, MapsTo (fun z ↦ (D.inverse z : X)) (K k).space (C k).chart.source)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : ∀ k : Fin (n + 2), fF sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)))
    (himage : ∀ k, MapsTo sigma
      (oN ×ˢ Icc (t k.castSucc) (t k.succ)) (K k).space)
    (label : Fin (n + 2) → Equiv.Perm (Fin 2))
    (aae : ∀ k j z, z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) →
      ((C k).chart (D.inverse (sigma z)) (label k j).castSucc = 0 ↔
        z.1 ∈ alP j))
    (closing : anl)
    (abD : ∀ z w : ↥(oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))),
      sigma z = sigma w ↔ z = w ∨
        ((z : P2 × ℝ).2 = t 0 ∧ (w : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (z : P2 × ℝ).1 = (w : P2 × ℝ).1) ∨
        ((w : P2 × ℝ).2 = t 0 ∧ (z : P2 × ℝ).2 = t (Fin.last (n + 2)) ∧
          closing.linear (w : P2 × ℝ).1 = (z : P2 × ℝ).1))
    (mJ : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0))
    (cpJ : (fun s => sigma ((0, 0), s)) '' Icc (t 0) (t (Fin.last (n + 2))) = D.axis.space)
    {m : ℕ} (P : Polygon P2 (m + 3)) (hP : P.vH)
    (amM : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L) :
    Nonempty (gUW (e := e) (R := R) old i L d) := by
  obtain ⟨hswap, hsign, phi, hPL, hvalue, oL, aeG, lZ, f9w, htrace⟩ :=
    D.mU0 hself lP t ht K hK hKK x y C hKC sigma oO himage
      label aae closing abD mJ cpJ P hP amM hPs
  have hab : t 0 < t (Fin.last (n + 2)) := ht (by change 0 < n + 2; omega)
  have hL : 0 < L := by linarith
  let physical : P2 × ℝ → X := fun z => (D.inverse (sigma z) : X)
  let tau := dJg closing (t 0) (t (Fin.last (n + 2))) L d hab hL hd physical
  obtain ⟨c, hc, hci, p8, agG⟩ := mUV f
    (fun z => (D.inverse z : X)) sigma closing hswap hsign hab hd oT phi hPL
      (fun j z hz => (hvalue j z hz).2.1) lZ f9w (old.pieces i) aeG
  have hmaps : MapsTo sigma (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))))
      D.complex.space := by
    intro z hz
    obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
    exact hKK k (himage k ⟨hz.1, hk⟩)
  have hsource : (⋃ k : Fin (n + 2), oN ×ˢ Icc (t k.castSucc) (t k.succ)) =
      oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have f9y : fF sigma
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) :=
    hsource ▸ fF.iUnion oO
  have aar : e5 e physical
      (oN ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) := by
    obtain ⟨J, hJ, hJs, n8⟩ := f9y
    have h := D.bbs.afH J hJ ⟨J, hJ, rfl, n8⟩
      (fun z hz => hmaps (hJs.subset hz))
    rwa [hJs] at h
  have f9z : ∀ z ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      ∀ w ∈ oN ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
      physical z = physical w ↔ z = w ∨
        (z.2 = t 0 ∧ w.2 = t (Fin.last (n + 2)) ∧ closing.linear z.1 = w.1) ∨
        (w.2 = t 0 ∧ z.2 = t (Fin.last (n + 2)) ∧ closing.linear w.1 = z.1) := by
    intro z hz w hw
    have heq : physical z = physical w ↔ sigma z = sigma w := by
      constructor
      · intro h
        exact (D.aTX _ (hmaps hz)).symm.trans
          ((congrArg D.graph h).trans (D.aTX _ (hmaps hw)))
      · exact congrArg (fun q => (D.inverse q : X))
    rw [heq]
    simpa only [Subtype.mk.injEq] using abD ⟨z, hz⟩ ⟨w, hw⟩
  refine ⟨{
    depth_pos := hd, a7g := oT, iG := tau,
    source := ⋃ j, phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))), chart := c,
    iG_PL := q6e e closing (t 0) (t (Fin.last (n + 2)))
      L d hab hL hd physical aar,
    iG_fibers := q6f closing hswap hsign (t 0)
      (t (Fin.last (n + 2))) L d hab hL hd physical f9z,
    iG_interior := ?_, dhe := ?_, bwT := hc, gUV := hci,
    cWb := p8, b3s := ?_, eDq := htrace, middle := agG }⟩
  · rintro q ⟨z, _hz, rfl⟩
    exact lP (D.inverse _).property
  · intro w hw
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.mp hw
    have hv := hvalue j z hz
    have hint : f (phi j z) ∈ interior R := hv.2.1.symm ▸ lP (D.inverse _).property
    have hnot : phi j z ∉ frontier S := fun h =>
      disjoint_interior_frontier.notMem_of_mem_left hint ((cW _ hv.1).mpr h)
    rw [← self_sdiff_frontier]
    exact ⟨hv.1, hnot⟩
  · change S ∩ f ⁻¹' (dJg closing (t 0) (t (Fin.last (n + 2)))
      L d hab hL hd physical '' aSs L d) = _
    rw [q6g]
    exact oL
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem q52
    {E : Type*} [Qb E] {T : Set E}
    (G : oN ≃ₜ T) (ell : Fin 2 → E → ℝ)
    (kH : ∀ j b (x : oN),
      ax3.side b (anl.coordinate j x) ↔
        ax3.side b (ell j (G x))) :
    ∀ b c (x : oN),
      (x : P2) ∈ ahI b c ↔
        (G x : E) ∈ a8p T ell (fun _ ↦ true) b c := by
  intro b c x
  rw [iU4]
  change _ ↔ (G x : E) ∈ T ∧
    ax3.side b (ell 0 (G x)) ∧ ax3.side c (ell 1 (G x))
  rw [and_iff_right (G x).property]
  exact (kH 0 b x).and (kH 1 c x)
theorem ax3.q6j
    {E : Type*} [Qd E] [Qf ℝ E]
    (J : ax3 E) (G : oN ≃ₜ J.disk)
    (hG : ∀ j b (x : oN),
      ax3.side b (anl.coordinate j x) ↔
        ax3.side b (J.coordinate j (G x)))
    (a : anl) (ell : Fin 2 → E → ℝ)
    (adx : ∀ j b, ∀ z ∈ J.disk,
      ax3.side b (J.coordinate j z) ↔
        ax3.side (if a.sign j then b else !b) (ell (a.index j) z)) :
    ∀ j b (x : oN),
      ax3.side b (anl.coordinate j x) ↔
        ax3.side b (ell j (G (a.symm.diamond x))) := by
  intro j b x
  have hii : a.index (a.index j) = j := by
    cases hs : a.swap <;> fin_cases j <;> simp [anl.index, aGw, hs]
  let c := aCH (a.sign (a.index j)) b
  have hc : aCH (a.sign (a.index j)) c = b := by
    dsimp [c]
    cases a.sign (a.index j) <;> cases b <;> rfl
  have aj7 := a.abjr (a.index j) c (a.symm.linear x)
  rw [a.q9w, hii, hc] at aj7
  have htarget := adx (a.index j) c (G (a.symm.diamond x))
    (G (a.symm.diamond x)).property
  change ax3.side c (J.coordinate (a.index j) (G (a.symm.diamond x))) ↔
    ax3.side (aCH (a.sign (a.index j)) c)
      (ell (a.index (a.index j)) (G (a.symm.diamond x))) at htarget
  rw [hii, hc] at htarget
  exact aj7.symm.trans ((hG (a.index j) c (a.symm.diamond x)).trans htarget)
open Classical in
theorem anD.mUr
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : D.axis.vertices → V2) (C : ∀ v, aU6 e f R (x v) (y v)),
      (∀ v : D.axis.vertices, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space
        (C v).chart.source) ∧
      (∀ v : D.axis.vertices,
        (D.complex.jZ v).n9 (fun z ↦ (C v).chart (D.inverse z))) ∧
      (∀ (v : D.axis.vertices) z, z ∈ (D.complex.jZ v).space →
        (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          (C v).chart (D.inverse z) 0 = 0 ∧ (C v).chart (D.inverse z) 1 = 0)) ∧
      (∀ (v : D.axis.vertices) (j : Fin 2),
        ((D.complex.jZ v).ayT
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ v).space ∩
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ s ∈ D.axis.faces, s.card = 2 →
        ∃ G : oN ≃ₜ (D.complex.m6 s).space,
          G.f8 ∧
          (G ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, dJa⟩⟩⟩ :
            D.sample → ℝ × V3) = s.centroid ℝ id ∧
          (∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
            t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧
              (G ⟨aoj j b,
                axu j b (right_mem_segment ℝ _ _)⟩ :
                  D.sample → ℝ × V3) = t.centroid ℝ id) ∧
          ∀ v : D.axis.vertices, (v : D.sample → ℝ × V3) ∈ s →
            ∃ a : anl,
              (a.symm.diamond.trans G).f8 ∧
              ∀ j b (z : oN),
                ax3.side b (anl.coordinate j z) ↔
                  ax3.side b
                    ((C v).chart (D.inverse (G (a.symm.diamond z))) j.castSucc) := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨x, y, C, hC, n8, mJ, aer, hJ⟩ := D.mU4 lP
  refine ⟨x, y, C, hC, n8, mJ, aer, ?_⟩
  intro s hs hcard
  obtain ⟨J, hJs, _, hcenter, aEF, hinc⟩ := hJ s hs hcard
  obtain ⟨G, hG, kH, _, hGc, hGe⟩ := J.q6i
  let G' := G.trans (Homeomorph.setCongr hJs)
  have hG' : G'.f8 := by
    obtain ⟨g, hg, hgv⟩ := hG
    exact ⟨g, hg, hgv⟩
  refine ⟨G', hG', hGc.trans hcenter, ?_, ?_⟩
  · intro j b
    obtain ⟨t, ht, hst, htc, he⟩ := aEF j b
    exact ⟨t, ht, hst, htc, (hGe j b).trans he⟩
  · intro v hv
    obtain ⟨swap, eta, _, adx⟩ := hinc v hv
    let a : anl := ⟨swap, eta⟩
    refine ⟨a, (a.symm.iTa hG').trans hG', ?_⟩
    exact J.q6j G kH a
      (fun j z ↦ (C v).chart (D.inverse z) j.castSucc) adx
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem anD.f9o
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s) :
    (D.complex.m6 s).space ⊆
      ((D.complex.m6 {v}).link v).space := by
  classical
  have hstrict : ({v} : Finset (D.sample → ℝ × V3)) ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.singleton_subset_iff.mpr hvs, ?_⟩
    intro he
    have hc := congrArg Finset.card he
    simp [hcard] at hc
  simpa only [Finset.centroid_singleton, id_eq] using
    zV (D.complex.eg9
      (D.aKw (D.axis.ala hs hvs)) hstrict)
open Classical in
theorem anD.iTi
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s)
    {x y : V2} (C : aU6 e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ v).space C.chart.source)
    (n8 : (D.complex.jZ v).n9 (fun z ↦ C.chart (D.inverse z)))
    (mJ : ∀ z ∈ (D.complex.jZ v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (aer : ∀ j : Fin 2,
      ((D.complex.jZ v).ayT
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.jZ v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (signs : Fin 2 → Bool) :
    let K := D.complex.m6 s
    let Q := {z | z ∈ K.space ∧ ∀ j : Fin 2,
      ax3.side (signs j) (C.chart (D.inverse z) j.castSucc)}
    let U := (Q ∩ {z | C.chart (D.inverse z) 0 = 0}) ∪
      (Q ∩ {z | C.chart (D.inverse z) 1 = 0})
    let O := Q ∩ (K.link (s.centroid ℝ id)).space
    ∃ a b, a ≠ b ∧ c8 P2 Q (O ∪ U) ∧
      c8 ℝ U {a, b} ∧ c8 ℝ O {a, b} ∧ U ∩ O = {a, b} ∧
      Q ⊆ (D.complex.m6 {v}).space ∧
      Q ⊆ ((D.complex.m6 {v}).link v).space := by
  classical
  obtain ⟨x0, y0, C0, J, hC0, _, _, hJ, lW, jU, _, aEF⟩ :=
    D.iTk lP s hs hcard v hvs
  have hfin : D.aJU.fintype = (inferInstance : Fintype D.complex.faces) :=
    Subsingleton.elim _ _
  rw [hfin] at hJ lW
  have e24 (j : Fin 2) (b : Bool) : ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
    obtain ⟨t, ht, hst, htc, he⟩ := aEF j b
    exact ⟨t, ht.1.1, hst, htc, he⟩
  obtain ⟨swap, eta, hzero, _, kH⟩ := D.iTl lP s hs hcard
    v v hvs hvs C0 C hC0 hC n8 mJ aer J hJ jU e24
  have ad5 := J.q57
    (fun j z => C.chart (D.inverse z) j.castSucc) swap eta signs hzero kH
  dsimp only at ad5 ⊢
  rw [hJ, lW] at ad5
  obtain ⟨a, b, hab, hQ, hU, hO, hUO⟩ := ad5
  refine ⟨a, b, hab, hQ, hU, hO, hUO, ?_, ?_⟩
  · exact fun _ hz => zV (D.complex.a04
      (Finset.singleton_subset_iff.mpr hvs)) hz.1
  · exact fun _ hz => D.f9o s hs hcard v hvs hz.1
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Annulus" => m9 8 1
theorem oG.aaYy
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (f : P2 → X) (hf : e5 e f Annulus)
    (hfi : InjOn f Annulus) (hfS : MapsTo f Annulus S) :
    ∃ (g : P2 → V3) (c : Annulus ≃ₜ (g '' Annulus)),
      fF g Annulus ∧ c.f8 ∧
      (∀ z : Annulus, (c z : V3) = g z) ∧
      MapsTo g Annulus Sphere ∧
      (∀ z ∈ Annulus, s.map (g z) = f z) ∧
      s.map '' (g '' Annulus) = f '' Annulus := by
  classical
  let g : P2 → V3 := fun x =>
    if hx : x ∈ Annulus then s.parametrization.symm ⟨f x,hfS hx⟩ else 0
  have ag6 (x : Annulus) : g x =
      (s.parametrization.symm ⟨f x,hfS x.property⟩ : V3) := by
    simp only [g,dif_pos x.property]
  have bK4 : Qh g Annulus := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (s.parametrization.symm.continuous.comp
      (hf.continuousOn.domRestrict.subtype_mk (fun x => hfS x.property)))
    convert h using 1
    funext x
    exact ag6 x
  have hgS : MapsTo g Annulus Sphere := by
    intro x hx
    rw [ag6 ⟨x,hx⟩]
    exact (s.parametrization.symm ⟨f x,hfS hx⟩).property
  have hvalue (x : P2) (hx : x ∈ Annulus) : s.map (g x) = f x := by
    rw [ag6 ⟨x,hx⟩,s.map_eq,s.parametrization.apply_symm_apply]
  have mtu : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  obtain ⟨_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := kgM
  have hcomp : e5 e (s.map ∘ g) Annulus :=
    hf.congr (fun x hx => (hvalue x hx).symm)
  have hg : fF g Annulus := by
    rw [← hKs]
    exact s.afd.a4T lV mtu K hK
      (bK4.mono hKs.subset) (fun _ hx => hgS (hKs.subset hx)) (hKs.symm ▸ hcomp)
  have hginj : InjOn g Annulus := by
    intro x hx y hy hxy
    apply hfi hx hy
    rw [← hvalue x hx,← hvalue y hy,hxy]
  obtain ⟨c,hc,azf⟩ := hg.akI hginj
  refine ⟨g,c,hg,hc,azf,hgS,hvalue,?_⟩
  rw [image_image]
  exact image_congr (fun x hx => hvalue x hx)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Half" => Icc (-(1 / 2) : ℝ) (1 / 2)
local notation "Square" => _root_.dO.aeD 8 0
local notation "Annulus" => m9 8 1
private theorem aaZQ :
    ∃ c : Annulus ≃ₜ (Rim ×ˢ Half : Set (V2 × ℝ)),
      c.f8 ∧ ∀ p : Annulus, (c p : V2 × ℝ).2 = depth 8 p / 2 := by
  classical
  have hS := _root_.dO.brN
    (L := 8) (u := 0) (by norm_num)
  obtain ⟨e, he, heb⟩ := hS.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have heb' (x : Square) : (x : P2) ∈ frontier Square ↔ (e x : V2) ∈ Rim := by
    simpa only [frontier_closedBall _ one_ne_zero] using heb x
  let q := e.aqz hS.1 sphere_subset_closedBall heb'
  obtain ⟨_, K, _, _, hK, hKs⟩ := hS.aN8
  have hq : q.f8 := he.aqz hS.1 sphere_subset_closedBall heb' K hK hKs
  obtain ⟨a, ha, hqa⟩ := hq
  obtain ⟨L, _, hL, hLs, _, _⟩ :=
    (aa2 (by norm_num : (-1 : ℝ) < 1)).aN8
  let scale : ℝ →ᴬ[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
  have hs : fF scale I :=
    ⟨L, hL, hLs, L.wY scale⟩
  let m := Prod.map a scale
  have hm : fF m (frontier Square ×ˢ I) := ha.prodMap hs
  have hmv (z : P2 × ℝ) : m z = (a z.1, z.2 / 2) := by
    change (a z.1, (1 / 2 : ℝ) * z.2) = (a z.1, z.2 / 2)
    congr 1
    ring
  have hmi : InjOn m (frontier Square ×ˢ I) := by
    intro x hx y hy hxy
    rw [hmv, hmv] at hxy
    apply Prod.ext
    · have hval : q ⟨x.1, hx.1⟩ = q ⟨y.1, hy.1⟩ := by
        apply Subtype.ext
        simpa only [hqa] using congrArg Prod.fst hxy
      exact congrArg Subtype.val (q.injective hval)
    · have h := congrArg Prod.snd hxy
      dsimp at h
      linarith
  have himage : m '' (frontier Square ×ˢ I) = Rim ×ˢ Half := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [hmv, ← hqa ⟨z.1, hz.1⟩]
      exact ⟨(q ⟨z.1, hz.1⟩).property,
        by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    · intro z hz
      refine ⟨((q.symm ⟨z.1, hz.1⟩ : P2), 2 * z.2),
        ⟨(q.symm ⟨z.1, hz.1⟩).property, ?_⟩, ?_⟩
      · constructor <;> linarith [hz.2.1, hz.2.2]
      · rw [hmv, ← hqa, q.apply_symm_apply]
        simp
  obtain ⟨d, hd, aSG⟩ := hm.akI hmi
  obtain ⟨c, hc, dYD⟩ := kgM
  let H := c.trans (d.trans (Homeomorph.setCongr himage))
  have hH : H.f8 := hc.trans (hd.setCongr rfl himage)
  refine ⟨H, hH, ?_⟩
  intro p
  have ju : (c p : P2 × ℝ).2 = depth 8 p := by
    obtain ⟨s, hs, hsp⟩ := a4R
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) p
    let u : I := ⟨depth 8 p, arO.mp p.property⟩
    have heq : (⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : Annulus) = p :=
      Subtype.ext                        hsp.symm
    have h := congrArg (fun z : P2 × ℝ => z.2) (dYD s hs u)
    rwa [heq] at h
  change (d (c p) : V2 × ℝ).2 = _
  rw [aSG, hmv, ju]
theorem aaYV
    (f : V2 × ℝ → V3) (hf : fF f (Disk ×ˢ I))
    (hfi : InjOn f (Disk ×ˢ I))
    (kZ : ∀ z ∈ Disk ×ˢ I, f z ∈ Sphere ↔ z.1 ∈ Rim) :
    ∃ k : Bool → Set V3,
      (∀ b, c8 P2 (k b)
          (f '' (Rim ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)})) ∧
        k b ⊆ Sphere ∧ k b ∩ f '' (Rim ×ˢ Half) =
          f '' (Rim ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)})) ∧
      Disjoint (k true) (k false) ∧
      (k true ∪ k false) ∪ f '' (Rim ×ˢ Half) = Sphere := by
  classical
  have hsub : Rim ×ˢ Half ⊆ Disk ×ˢ I := by
    intro z hz
    exact ⟨sphere_subset_closedBall hz.1,
      by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 2)
  obtain ⟨L, _, hL, hLs, _, _⟩ :=
    (aa2 (by norm_num : (-(1 / 2) : ℝ) < 1 / 2)).aN8
  obtain ⟨J, hJ, hJs, _⟩ := K.bwJ L hK hL
  rw [hKs, hLs] at hJs
  have sW : fF f (Rim ×ˢ Half) :=
    hJs ▸ hf.restrict J hJ (hJs.subset.trans hsub)
  obtain ⟨d, hd, aSG⟩ := sW.akI (hfi.mono hsub)
  obtain ⟨c, hc, ju⟩ := aaZQ
  let H := c.trans d
  have hH : H.f8 := hc.trans hd
  have hHv (p : Annulus) : (H p : V3) = f (c p) := aSG (c p)
  have lW (b : Bool) :
      (fun p : Annulus => (H p : V3)) '' {p | depth 8 p = if b then 1 else -1} =
        f '' (Rim ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)}) := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨c p, ⟨(c p).property.1, ?_⟩, (hHv p).symm⟩
      rw [mem_singleton_iff, ju, hp]
      cases b <;> norm_num
    · rintro _ ⟨z, hz, rfl⟩
      have c4X : z ∈ Rim ×ˢ Half := by
        refine ⟨hz.1, ?_⟩
        have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
        rw [ht]
        cases b <;> norm_num
      let p := c.symm ⟨z, c4X⟩
      have hcp : (c p : V2 × ℝ) = z := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨p, ?_, ?_⟩
      · have hh := ju p
        rw [hcp] at hh
        have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
        change depth 8 p = _
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;> linarith
      · change (H p : V3) = f z
        rw [hHv, hcp]
  have hBS : f '' (Rim ×ˢ Half) ⊆ Sphere := by
    rintro _ ⟨z, hz, rfl⟩
    exact (kZ z (hsub hz)).mpr hz.1
  have hone : (1 : V2) ∈ Rim := by simp
  have hout : ((1 : V2), (3 / 4 : ℝ)) ∈ Disk ×ˢ I :=
    ⟨sphere_subset_closedBall hone, by norm_num⟩
  let p : Sphere := ⟨f ((1 : V2), 3 / 4), (kZ _ hout).mpr hone⟩
  have hp : (p : V3) ∉ f '' (Rim ×ˢ Half) := by
    rintro ⟨z, hz, heq⟩
    have hh := congrArg Prod.snd (hfi (hsub hz) hout heq)
    dsimp at hh
    linarith [hz.2.2]
  obtain ⟨k, hk, hdis, oL⟩ :=
    mFj H hH hBS p hp
  refine ⟨k, ?_, hdis, oL⟩
  intro b
  simpa only [lW b] using hk b
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Annulus" => m9 8 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem qVG :
    ∃ a : P2 → V2 × ℝ, fF a Annulus ∧
      InjOn a Annulus ∧ a '' Annulus = Q ×ˢ J ∧
      ∀ z ∈ Annulus, (a z).2 = depth 8 z / 2 := by
  let D := _root_.dO.aeD 8 0
  have hD : c8 P2 D (frontier D) :=
    _root_.dO.brN (by norm_num)
  obtain ⟨F,hF,hFbd⟩ := hD.aXz
    (ContinuousLinearEquiv.ofFinrankEq (by simp) : P2 ≃L[ℝ] V2)
  have hFq (x : D) : (x : P2) ∈ frontier D ↔ (F x : V2) ∈ Q := by
    simpa only [frontier_closedBall _ one_ne_zero] using hFbd x
  let e := F.aqz hD.1 sphere_subset_closedBall hFq
  obtain ⟨K,hK,hKq⟩ := a2d (ι := Fin 2)
  have he : e.f8 :=
    hF.eBy hD.1 sphere_subset_closedBall hFq K hK hKq
  obtain ⟨d,hd,eK8⟩ := kgM
  have ewO (z : Annulus) : (d z : P2 × ℝ).2 = depth 8 z := by
    obtain ⟨s,hs,hsp⟩ := a4R
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 < 8) z
    let u : Icc (-1 : ℝ) 1 := ⟨depth 8 z,arO.mp z.property⟩
    have heq : (⟨aen 8 (by norm_num) ((s : AddCircle (4 * 8 : ℝ)),u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : Annulus) = z :=
      Subtype.ext                        hsp.symm
    have h := congrArg (fun w : P2 × ℝ => w.2) (eK8 s hs u)
    rwa [heq] at h
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLI,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  have hid : (Homeomorph.refl (Icc (-1 : ℝ) 1)).f8 :=
    ⟨id,⟨L,hL,hLI,L.wY (ContinuousAffineMap.id ℝ ℝ)⟩,fun _ => rfl⟩
  let H := d.trans ((Homeomorph.Set.prod (frontier D) (Icc (-1 : ℝ) 1)).trans
    ((e.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod Q (Icc (-1 : ℝ) 1)).symm))
  have hH : H.f8 := hd.trans (he.prod hid)
  obtain ⟨t,ht,a2E⟩ := hH
  let A : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  let a := A ∘ t
  have a53 (z : V2 × ℝ) : A z = (z.1,z.2 / 2) := by
    simp [A,div_eq_mul_inv,mul_comm]
  have ha : fF a Annulus := ht.postcomp A
  have hti : InjOn t Annulus := by
    intro x hx y hy hxy
    have hsub : H ⟨x,hx⟩ = H ⟨y,hy⟩ :=
      Subtype.ext ((a2E ⟨x,hx⟩).trans (hxy.trans (a2E ⟨y,hy⟩).symm))
    exact congrArg Subtype.val (H.injective hsub)
  have hai : InjOn a Annulus := by
    intro x hx y hy hxy
    apply hti hx hy
    change A (t x) = A (t y) at hxy
    rw [a53,a53] at hxy
    apply Prod.ext
    · simpa only using congrArg (fun z : V2 × ℝ => z.1) hxy
    · have hh := congrArg Prod.snd hxy
      dsimp at hh
      linarith
  have himage : a '' Annulus = Q ×ˢ J := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change A (t x) ∈ _
      rw [a53,← a2E ⟨x,hx⟩]
      exact ⟨(H ⟨x,hx⟩).property.1,by linarith [(H ⟨x,hx⟩).property.2.1],
        by linarith [(H ⟨x,hx⟩).property.2.2]⟩
    · rintro ⟨x,u⟩ ⟨hx,hu⟩
      let z : Q ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨(x,2*u),hx,by linarith [hu.1],by linarith [hu.2]⟩
      refine ⟨H.symm z,(H.symm z).property,?_⟩
      change A (t (H.symm z)) = (x,u)
      rw [← a2E (H.symm z),H.apply_symm_apply,a53]
      dsimp [z]
      congr 1
      ring
  refine ⟨a,ha,hai,himage,?_⟩
  intro z hz
  change (A (t z)).2 = _
  rw [a53,← a2E ⟨z,hz⟩]
  change (d ⟨z,hz⟩ : P2 × ℝ).2 / 2 = _
  rw [ewO]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem qLW
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ)}
    {d bd : Set P2} {region rE S : Set X} (caps : Bool → Set X)
    (hd : c8 P2 d bd)
    (C : (d × unitInterval) ≃ₜ region) (p : P3 → X)
    (hp : e5 e p (d ×ˢ I))
    (anH : ∀ z : (d ×ˢ I : Set P3), p z = (C ((Homeomorph.Set.prod _ _) z) : X))
    (adJ : ∀ b z, (C z : X) ∈ caps b ↔ z.2 = if b then 1 else 0)
    (cW : frontier region = rE ∪ (caps true ∪ caps false))
    (kS : region ∩ S = rE) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let j : P2 → X := fun z => p (z,t)
    e5 e j d ∧ InjOn j d ∧ MapsTo j d region ∧
      (∀ z ∈ d, j z ∈ S ↔ z ∈ bd) ∧ j '' bd ⊆ rE ∧
      j '' (d \ bd) ⊆ interior region ∧
      ∀ b, Disjoint (j '' d) (caps b) := by
  let j : P2 → X := fun z => p (z,t)
  have ht : t ∈ I := ⟨ht0.le,ht1.le⟩
  have hpi : InjOn p (d ×ˢ I) := by
    intro z hz w hw hzw
    have hh : C ((Homeomorph.Set.prod _ _) ⟨z,hz⟩) =
        C ((Homeomorph.Set.prod _ _) ⟨w,hw⟩) := Subtype.ext
      ((anH ⟨z,hz⟩).symm.trans (hzw.trans (anH ⟨w,hw⟩)))
    exact congrArg Subtype.val ((Homeomorph.Set.prod _ _).injective (C.injective hh))
  have aSN : p '' (d ×ˢ I) = region := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [anH ⟨z,hz⟩]
      exact (C _).property
    · intro x hx
      let z : (d ×ˢ I : Set P3) := (Homeomorph.Set.prod _ _).symm (C.symm ⟨x,hx⟩)
      refine ⟨z,z.property,?_⟩
      rw [anH]
      change (C ((Homeomorph.Set.prod d I)
        ((Homeomorph.Set.prod d I).symm (C.symm ⟨x,hx⟩))) : X) = x
      rw [Homeomorph.apply_symm_apply,C.apply_symm_apply]
  have hprod : c8 P3 (d ×ˢ I) ((bd ×ˢ I) ∪ (d ×ˢ {0,1})) :=
    hd.prod (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨ball⟩ := bUI hprod
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] (Fin 3 → ℝ))
    hp subset_rfl hpi
  have ah0 : frontier region = p '' ((bd ×ˢ I) ∪ (d ×ˢ {0,1})) := by
    simpa only [aSN] using ball.frontier_eq
  have cLj (z : P2) (hz : z ∈ d) : j z ∈ frontier region ↔ z ∈ bd := by
    rw [ah0]
    constructor
    · rintro ⟨w,hw,heq⟩
      have hwz : w = (z,t) := hpi (hprod.1 hw) ⟨hz,ht⟩ heq
      rw [hwz] at hw
      rcases hw with hw | hw
      · exact hw.1
      · have hte : t = 0 ∨ t = 1 := hw.2
        rcases hte with hte | hte <;> linarith
    · intro hzb
      exact ⟨(z,t),Or.inl ⟨hzb,ht⟩,rfl⟩
  have hjR : MapsTo j d region := fun z hz => aSN.subset ⟨(z,t),⟨hz,ht⟩,rfl⟩
  have aso (b : Bool) : Disjoint (j '' d) (caps b) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hcap
    have hh : (C (⟨z,hz⟩,⟨t,ht⟩) : X) ∈ caps b := by
      have hval : p (z,t) = (C (⟨z,hz⟩,⟨t,ht⟩) : X) := anH ⟨(z,t),hz,ht⟩
      change p (z,t) ∈ caps b at hcap
      rwa [hval] at hcap
    have hh' := congrArg Subtype.val ((adJ b (⟨z,hz⟩,⟨t,ht⟩)).mp hh)
    cases b <;> norm_num at hh' <;> linarith
  have brJ (z : P2) (hz : z ∈ d) : j z ∈ S ↔ z ∈ bd := by
    constructor
    · intro hs
      have hb := kS.subset ⟨hjR hz,hs⟩
      exact (cLj z hz).mp (cW.symm.subset (Or.inl hb))
    · intro hzb
      have hb : j z ∈ rE := by
        rcases cW.subset ((cLj z hz).mpr hzb) with hb | hc
        · exact hb
        · rcases hc with hc | hc
          · exact False.elim (disjoint_left.mp (aso true) ⟨z,hz,rfl⟩ hc)
          · exact False.elim (disjoint_left.mp (aso false) ⟨z,hz,rfl⟩ hc)
      exact (kS.symm.subset hb).2
  have mDK := hd
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := mDK
  have bJ1 : e5 e j d := by
    rw [←hKs]
    exact hp.afH K hK
      ⟨K,hK,rfl,K.wY
        ((ContinuousAffineMap.id ℝ P2).prod (ContinuousAffineMap.const ℝ P2 t))⟩
      (fun z hz => ⟨hKs.subset hz,ht⟩)
  refine ⟨bJ1,?_,hjR,brJ,?_,?_,aso⟩
  · intro z hz w hw hzw
    exact congrArg Prod.fst (hpi ⟨hz,ht⟩ ⟨hw,ht⟩ hzw)
  · rintro _ ⟨z,hz,rfl⟩
    exact kS.subset ⟨hjR (hd.1 hz),(brJ z (hd.1 hz)).mpr hz⟩
  · rintro _ ⟨z,⟨hz,hzb⟩,rfl⟩
    have hnot : j z ∉ frontier region := fun h => hzb ((cLj z hz).mp h)
    by_contra hi
    exact hnot ⟨subset_closure (hjR hz),hi⟩
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaQj (c : Fin 3) : asg c '' vertices = vertices := by
  have hmem (x : ℝ × ℝ) (hx : x ∈ vertices) : asg c x ∈ vertices := by
    rcases hx with rfl | rfl | rfl <;> fin_cases c <;> norm_num [asg, vertices]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  · intro x hx
    exact ⟨asg c x, hmem x hx, cwH c x⟩
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaQm
    {ι : Type*} [Finite ι] (D : ι → Set (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hD : ∀ k, c8 ℝ (D k) {p k, q k})
    (lW : ∀ k, ({p k, q k} : Set (ℝ × ℝ)) = D k ∩ frontier base)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hpv : ∀ k, p k ∉ vertices) (hqv : ∀ k, q k ∉ vertices)
    (hleft : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (hdiagonal : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {x ∈ base | x.1 + x.2 = 1}) :
    ∃ (c : ι → Fin 3) (a b : ι → ℝ),
      (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, b i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, asg (c i) '' ({p i, q i} : Set (ℝ × ℝ)) = {(0, b i), (a i, 0)}) ∧
      (∀ i j, c i = c j → a i = a j → i = j) ∧
      Nat.card {i : ι // ∃ j, c j = c i ∧ a i < a j} + Nat.card (range c) = Nat.card ι ∧
      Nat.card (range c) ≤ 3 := by
  classical
  have hex (i : ι) : ∃ c : Fin 3, ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1,
      asg c '' ({p i, q i} : Set (ℝ × ℝ)) = {(0, b), (a, 0)} :=
    (aaQa
      ((lW i).subset (show p i ∈ ({p i, q i} : Set (ℝ × ℝ)) by simp)).2
      ((lW i).subset (show q i ∈ ({p i, q i} : Set (ℝ × ℝ)) by simp)).2
      (hpv i) (hqv i) (hleft i) (acR i) (hdiagonal i)).exists
  choose c a ha b hb htype using hex
  have hpoint (i : ι) : asg (c i) (a i, 0) ∈ D i := by
    apply (hD i).1
    apply (dYq (c i) {p i, q i} (a i, 0)).mp
    exact (htype i).symm.subset (by simp)
  have hinj (i j : ι) (hc : c i = c j) (he : a i = a j) : i = j := by
    by_contra hn
    exact disjoint_left.mp (hdis hn) (hpoint i) (by simpa only [hc, he] using hpoint j)
  have hcard := aaQh c a hinj
  exact ⟨c, a, b, ha, hb, htype, hinj, hcard.1, hcard.2⟩
end PoincareMT.aY.bc0
end
section
open Set Geometry aoI
namespace PoincareMT.aY.bc0
theorem aaP5
    {ι : Type*} [Finite ι] (D : ι → Set (ℝ × ℝ)) (p q : ι → ℝ × ℝ)
    (hD : ∀ k, c8 ℝ (D k) {p k, q k})
    (hsub : ∀ k, D k ⊆ base)
    (lW : ∀ k, ({p k, q k} : Set (ℝ × ℝ)) = D k ∩ frontier base)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hleft : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {0} ×ˢ Icc (0 : ℝ) 1)
    (acR : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ Icc (0 : ℝ) 1 ×ˢ {0})
    (hdiagonal : ∀ k, ¬ ({p k, q k} : Set (ℝ × ℝ)) ⊆ {x ∈ base | x.1 + x.2 = 1})
    (c : Fin 3) (i : ι) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hi : asg c '' ({p i, q i} : Set (ℝ × ℝ)) = {(0, b), (a, 0)})
    (hnext : ∃ k, ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      asg c '' ({p k, q k} : Set (ℝ × ℝ)) = {(0, v), (u, 0)} ∧ a < u) :
    ∃ j, ∃ u ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      i ≠ j ∧ asg c '' ({p j, q j} : Set (ℝ × ℝ)) = {(0, v), (u, 0)} ∧ a < u ∧
      ∃ M : Set (ℝ × ℝ),
        c8 (ℝ × ℝ) M (D i ∪ (D j ∪ asg c '' bKf a b u v)) ∧
        M ∩ frontier base = asg c '' bKf a b u v ∧
        (∀ k, k ≠ i → k ≠ j → Disjoint (D k) M) ∧
        (∀ x ∈ M \ (D i ∪ D j),
          connectedComponentIn (base \ ⋃ k, D k) x = M \ (D i ∪ D j) ∧
          closure (connectedComponentIn (base \ ⋃ k, D k) x) = M) ∧
        ∃ G : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≃ₜ M,
          G.f8 ∧
          (∀ x, (G x : ℝ × ℝ) ∈ D i ↔ (x : ℝ × ℝ).2 = 0) ∧
          (∀ x, (G x : ℝ × ℝ) ∈ D j ↔ (x : ℝ × ℝ).2 = 1) ∧
          (∀ x, (G x : ℝ × ℝ) ∈ asg c '' ({0} ×ˢ Icc b v) ↔ (x : ℝ × ℝ).1 = 0) ∧
          (∀ x, (G x : ℝ × ℝ) ∈ asg c '' (Icc a u ×ˢ {0}) ↔ (x : ℝ × ℝ).1 = 1) := by
  obtain ⟨hD', hsub', b3k, aKY, bxs, mLO⟩ :=
    aaP6 c D p q hD hsub lW hdis hleft acR hdiagonal
  obtain ⟨j, u, hu, v, hv, hne, hj, hau, M, hM, hMB, abZ, xO,
      C, hC, hCW, hCZ, hCL, hCR⟩ := aaPX
        (fun k => asg c '' D k) (fun k => asg c (p k)) (fun k => asg c (q k))
        hD' hsub' b3k aKY bxs mLO i ha hb
        (by simpa only [image_insert_eq, image_singleton] using hi)
        (by simpa only [image_insert_eq, image_singleton] using hnext)
  obtain ⟨G, hG, axV⟩ := aaP7 c C hC
  have hM' := hM.affine_image (asg c) (cwH c).injective.injOn
  simp only [image_union, kfS] at hM'
  refine ⟨j, u, hu, v, hv, hne, by simpa only [image_insert_eq, image_singleton] using hj,
    hau, asg c '' M, hM', ?_, ?_, ?_, G, hG, ?_, ?_, ?_, ?_⟩
  · rw [← hMB]
    ext x
    simp only [mem_inter_iff, dYq, mLP]
  · intro k hki hkj
    apply disjoint_left.mpr
    intro x hxD hxM
    exact disjoint_left.mp (abZ k hki hkj) (mem_image_of_mem (asg c) hxD)
      ((dYq c M x).mp hxM)
  · intro x hx
    have hxM : asg c x ∈ M := (dYq c M x).mp hx.1
    have beQ : asg c x ∈ M \ ((asg c '' D i) ∪ (asg c '' D j)) := by
      refine ⟨hxM, ?_⟩
      simp only [mem_union, dYq, cwH c x]
      exact hx.2
    have he := (xO (asg c x) beQ).1
    have ax7 : asg c x ∈ base \ ⋃ k, asg c '' D k :=
      connectedComponentIn_subset _ _ (he.symm.subset beQ)
    have himage := qWl c D ax7
    rw [he, cwH, qWm, image_union,
      kfS, kfS] at himage
    refine ⟨himage.symm, ?_⟩
    have hcl := (mLQ c).image_closure
      (connectedComponentIn (base \ ⋃ k, asg c '' D k) (asg c x))
    change asg c '' closure (connectedComponentIn (base \ ⋃ k, asg c '' D k)
      (asg c x)) = closure (asg c '' connectedComponentIn
        (base \ ⋃ k, asg c '' D k) (asg c x)) at hcl
    rw [(xO (asg c x) beQ).2,
      qWl c D ax7, cwH] at hcl
    exact hcl.symm
  · intro x
    rw [axV]
    exact (dYq c (D i) (C x)).symm.trans (hCW x)
  · intro x
    rw [axV]
    exact (dYq c (D j) (C x)).symm.trans (hCZ x)
  · intro x
    rw [axV, dYq, cwH]
    exact hCL x
  · intro x
    rw [axV, dYq, cwH]
    exact hCR x
end PoincareMT.aY.bc0
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaMO
    {E X α : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    {e : α → Qa X V3} {R S : Set X}
    (he : j3 e R) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F R)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite) (hGQ : G.space ⊆ Q.target)
    (aar : Q.symm '' G.space = S) (hSR : S ⊆ interior R)
    {A : Set E} (H : Ann ≃ₜ A) (hH : H.f8)
    (hSA : F '' S ⊆ A)
    (lW : ∀ z : Ann, depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1 →
      (H z : E) ∈ F '' frontier R)
    (mK5 : asa G.space) :
    ∃ (f : V3 → P2) (C : Set P2) (q : G.space ≃ₜ C),
      fF f G.space ∧ InjOn f G.space ∧ C = f '' G.space ∧
      q.f8 ∧ (∀ x : G.space, (q x : P2) = f x) ∧
      C ⊆ {z | -1 < depth 8 z ∧ depth 8 z < 1} ∧
      asa C ∧
      (∀ x ∈ G.space, ∃ z : Ann, (z : P2) = f x ∧ (H z : E) = F (Q.symm x)) ∧
      Subtype.val '' (H '' (Subtype.val ⁻¹' C : Set Ann)) = F '' S := by
  classical
  have hgR (x : V3) (hx : x ∈ G.space) : Q.symm x ∈ interior R :=
    hSR (aar.subset (mem_image_of_mem Q.symm hx))
  have akn : e5 e Q.symm G.space := by
    simpa only [Function.comp_id] using f6s e Q
      (fun y _ => he.cover y) hQ G hG (f:=id)
      ⟨G,hG,rfl,G.wY (ContinuousAffineMap.id ℝ V3)⟩ hGQ
  have hfF : fF (F ∘ Q.symm) G.space :=
    akn.aQN G hG hF
  have b2A : MapsTo (F ∘ Q.symm) G.space A := by
    intro x hx
    exact hSA ⟨Q.symm x,aar.subset ⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨j,hj,aOM⟩ := hH.symm
  let f := j ∘ (F ∘ Q.symm)
  have hf : fF f G.space := hj.comp hfF b2A
  have aeh (x : G.space) : f x = (H.symm ⟨F (Q.symm x),b2A x.property⟩ : P2) :=
    (aOM ⟨F (Q.symm x),b2A x.property⟩).symm
  have hfi : InjOn f G.space := by
    intro x hx y hy hxy
    have heq : H.symm ⟨F (Q.symm x),b2A hx⟩ =
        H.symm ⟨F (Q.symm y),b2A hy⟩ :=
      Subtype.ext ((aeh ⟨x,hx⟩).symm.trans (hxy.trans (aeh ⟨y,hy⟩)))
    have dYl := congrArg Subtype.val (H.symm.injective heq)
    exact Q.symm.injOn (hGQ hx) (hGQ hy)
      (hFi (interior_subset (hgR x hx)) (interior_subset (hgR y hy)) dYl)
  let C := f '' G.space
  let fc : G.space → C := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have hfc : Continuous fc := hf.continuousOn.domRestrict.subtype_mk _
  have hbij : Function.Bijective fc := by
    constructor
    · intro x y hh
      exact Subtype.ext (hfi x.property y.property (congrArg Subtype.val hh))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  let : CompactSpace G.space := isCompact_iff_compactSpace.mp (G.adC hG)
  let q : G.space ≃ₜ C := Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective fc hbij) hfc
  have hq : q.f8 := ⟨f,hf,fun _ => rfl⟩
  have aaMP : C ⊆ {z | -1 < depth 8 z ∧ depth 8 z < 1} := by
    rintro _ ⟨x,hx,rfl⟩
    let z : Ann := H.symm ⟨F (Q.symm x),b2A hx⟩
    have hzF : (H z : E) = F (Q.symm x) :=
      congrArg Subtype.val (H.apply_symm_apply _)
    have gSG := arO.mp z.property
    have hzne : depth 8 (z : P2) ≠ -1 ∧ depth 8 (z : P2) ≠ 1 := by
      constructor <;> intro hn
      all_goals
        have brL := lW z (by tauto)
        rw [hzF] at brL
        obtain ⟨y,hy,a0u⟩ := brL
        have hyR : y ∈ R := he.closed.closure_subset (frontier_subset_closure hy)
        have hxy := hFi hyR (interior_subset (hgR x hx)) a0u
        have aB5 : y ∈ interior R := hxy.symm ▸ hgR x hx
        exact hy.2 aB5
    rw [aeh ⟨x,hx⟩]
    exact ⟨lt_of_le_of_ne gSG.1 (Ne.symm hzne.1),lt_of_le_of_ne gSG.2 hzne.2⟩
  refine ⟨f,C,q,hf,hfi,rfl,hq,fun _ => rfl,aaMP,mK5.mK6 q hq,?_,?_⟩
  · intro x hx
    exact ⟨H.symm ⟨F (Q.symm x),b2A hx⟩,(aeh ⟨x,hx⟩).symm,
      congrArg Subtype.val (H.apply_symm_apply _)⟩
  · ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      obtain ⟨x,hx,hxz⟩ := hz
      have hz' : z = H.symm ⟨F (Q.symm x),b2A hx⟩ :=
        Subtype.ext (hxz.symm.trans (aeh ⟨x,hx⟩))
      rw [hz']
      exact ⟨Q.symm x,aar.subset ⟨x,hx,rfl⟩,
        (congrArg Subtype.val (H.apply_symm_apply ⟨F (Q.symm x),b2A hx⟩)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,rfl⟩ := aar.symm.subset hx
      let a : Ann := H.symm ⟨F (Q.symm z),b2A hz⟩
      refine ⟨H a,⟨a,?_,rfl⟩,congrArg Subtype.val (H.apply_symm_apply _)⟩
      exact ⟨z,hz,aeh ⟨z,hz⟩⟩
theorem aiV.aaMQ
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D S : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (Q : Qa (lY ι κ L) V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite) (hGQ : G.space ⊆ Q.target)
    (aar : Q.symm '' G.space = S)
    (hS : S ⊆ frontier D ∩ interior (p7 ι κ L))
    (mK5 : asa G.space) :
    ∃ (s : Finset (p7 ι κ L))
      (F : lY ι κ L → (s → ℝ × V3))
      (K J B : SimplicialComplex ℝ (s → ℝ × V3))
      (H : p7 ι κ L ≃ₜ K.space)
      (g : (s → ℝ × V3) → p7 ι κ L)
      (ann : Ann ≃ₜ (F '' frontier D \ (J.space \ B.space) : Set (s → ℝ × V3)))
      (f : V3 → P2) (C : Set P2) (q : G.space ≃ₜ C),
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F (p7 ι κ L) ∧ K.faces.Finite ∧
      K.space = F '' p7 ι κ L ∧
      (∀ x, (H x : s → ℝ × V3) = F x) ∧ Qh g K.space ∧
      (∀ z : K.space, (g z : lY ι κ L) = (H.symm z : lY ι κ L)) ∧
      e5 e (fun z => (g z : lY ι κ L)) K.space ∧
      J.space = F '' aCn ι κ L (3 / 2) ∧
      B.space = F '' (awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) ∧
      ann.f8 ∧
      (∀ z : Ann, (ann z : s → ℝ × V3) ∈ J.space ↔
        depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) ∧
      fF f G.space ∧ InjOn f G.space ∧ C = f '' G.space ∧
      q.f8 ∧ (∀ x : G.space, (q x : P2) = f x) ∧
      C ⊆ {z | -1 < depth 8 z ∧ depth 8 z < 1} ∧
      asa C ∧
      (∀ x ∈ G.space, ∃ z : Ann, (z : P2) = f x ∧ (ann z : s → ℝ × V3) = F (Q.symm x)) ∧
      Subtype.val '' (ann '' (Subtype.val ⁻¹' C : Set Ann)) = F '' S := by
  classical
  obtain ⟨hι⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hi
  let : Unique ι := hι
  obtain ⟨s,F,K,J,B,H,g,d,r,ann,col,hFc,hF,hFi,hK,hKs,hH,hgc,hg,abw,
    hball,hJK,hBJ,hJ,hB,a5X,bBg,hd,hdis,hcover,cpn,aT9,hlo,hhi,_⟩ :=
    b.mK7 he (by omega)
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have hSA : F '' S ⊆ F '' frontier D \ (J.space \ B.space) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨mem_image_of_mem F (hS hx).1,?_⟩
    rintro ⟨hxJ,_⟩
    rw [a5X,←hmark] at hxJ
    obtain ⟨y,hy,hxy⟩ := hxJ
    have a0u := hFi (b.a0c hy.1) (interior_subset (hS hx).2) hxy
    exact hy.2.2 (a0u.symm ▸ (hS hx).2)
  have egV (z : Ann) : (ann z : s → ℝ × V3) ∈ J.space ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1 := by
    constructor
    · intro hzJ
      have hzB : (ann z : s → ℝ × V3) ∈ B.space := by
        by_contra hn
        exact (ann z).property.2 ⟨hzJ,hn⟩
      exact (cpn.symm.subset hzB).elim
        (fun h => Or.inl ((hlo z).mpr h)) (fun h => Or.inr ((hhi z).mpr h))
    · intro hz
      exact SimplicialComplex.zV hBJ (cpn.subset
        (hz.elim (fun h => Or.inl ((hlo z).mp h)) (fun h => Or.inr ((hhi z).mp h))))
  have lW (z : Ann) (hz : depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :
      (ann z : s → ℝ × V3) ∈ F '' frontier (p7 ι κ L) := by
    have hzB : (ann z : s → ℝ × V3) ∈ B.space :=
      cpn.subset (hz.elim (fun h => Or.inl ((hlo z).mp h))
        (fun h => Or.inr ((hhi z).mp h)))
    have hzJ := SimplicialComplex.zV hBJ hzB
    have hzJ' : (ann z : s → ℝ × V3) ∈ F '' (D ∩ frontier (p7 ι κ L)) :=
      (a5X.trans (congrArg (fun U => F '' U) hmark.symm)).subset hzJ
    exact (image_mono inter_subset_right) hzJ'
  obtain ⟨f,C,q,hf,hfi,hC,hq,abR,ahb,am5,hval,himage⟩ :=
    aaMO he F hF hFi Q hQ G hG hGQ aar
      (hS.trans inter_subset_right) ann aT9 hSA lW mK5
  exact ⟨s,F,K,J,B,H,g,ann,f,C,q,hFc,hF,hFi,hK,hKs,hH,hgc,hg,abw,a5X,bBg,
    aT9,egV,hf,hfi,hC,hq,abR,ahb,am5,hval,himage⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaNp
    {E X : Type*} [Qd E] [Qf ℝ E]
    [Qb X]
    {R D U : Set X} (F : X → E) (hFi : InjOn F R)
    (bBl : frontier D ⊆ R) (hDR : D ⊆ R) (hU : U ⊆ interior R)
    {J B : Set E} (hJ : J = F '' (D ∩ frontier R))
    (ann : Ann ≃ₜ (F '' frontier D \ (J \ B) : Set E))
    (egV : ∀ z : Ann, (ann z : E) ∈ J ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :
    ∃ p : X, p ∈ frontier D ∩ frontier R ∧ p ∉ U := by
  let z := dO.ab3 false 0
  have gSG : depth 8 (z : P2) = -1 := by
    simpa only [Bool.false_eq_true,if_false] using dO.bcZ false 0
  have hzJ : (ann z : E) ∈ F '' (D ∩ frontier R) :=
    hJ.subset ((egV z).mpr (Or.inl gSG))
  obtain ⟨x,hx,hxeq⟩ := hzJ
  obtain ⟨y,hy,a0u⟩ := (ann z).property.1
  have hxy := hFi (hDR hx.1) (bBl hy) (hxeq.trans a0u.symm)
  refine ⟨x,⟨hxy.symm ▸ hy,hx.2⟩,?_⟩
  exact fun hu => hx.2.2 (hU hu)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem qVa
    {E X α : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    {e : α → Qa X V3} {R D S : Set X}
    (F : X → E) (hFi : InjOn F R)
    (K : SimplicialComplex ℝ E) (hKs : K.space = F '' R)
    (H : R ≃ₜ K.space) (hH : ∀ x : R, (H x : E) = F x)
    (g : E → R) (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (bBl : frontier D ⊆ R) (bhB : frontier D ⊆ D) (hSR : S ⊆ R)
    {J B : Set E} (hJ : J = F '' (D ∩ frontier R))
    (ann : Ann ≃ₜ (F '' frontier D \ (J \ B) : Set E)) (aT9 : ann.f8)
    (egV : ∀ z : Ann, (ann z : E) ∈ J ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {C : Set P2} (hC : C ⊆ Ann)
    (aar : Subtype.val '' (ann '' (Subtype.val ⁻¹' C : Set Ann)) = F '' S) :
    ∃ p : P2 → X, e5 e p Ann ∧ InjOn p Ann ∧
      p '' Ann ⊆ frontier D ∧
      p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆ interior R ∧
      p '' C = S ∧ ∀ z : Ann, F (p z) = (ann z : E) := by
  classical
  obtain ⟨a,ha,axv⟩ := aT9
  have haK : MapsTo a Ann K.space := by
    intro z hz
    rw [←axv ⟨z,hz⟩,hKs]
    exact image_mono bBl (ann ⟨z,hz⟩).property.1
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z,hz⟩,←hH (H.symm ⟨z,hz⟩),H.apply_symm_apply]
  let p : P2 → X := fun z => g (a z)
  have hpF (z : Ann) : F (p z) = (ann z : E) :=
    (hFg (a z) (haK z.property)).trans (axv z).symm
  have hpR (z : P2) : p z ∈ R := (g (a z)).property
  have bG1 : e5 e p Ann := by
    obtain ⟨T,hT,hTs,aaOk⟩ := ha
    rw [←hTs]
    exact abw.afH T hT ⟨T,hT,rfl,aaOk⟩
      (fun z hz => haK (hTs.subset hz))
  have hpi : InjOn p Ann := by
    intro x hx y hy hxy
    have heq : ann ⟨x,hx⟩ = ann ⟨y,hy⟩ :=
      Subtype.ext ((hpF ⟨x,hx⟩).symm.trans ((congrArg F hxy).trans (hpF ⟨y,hy⟩)))
    exact congrArg Subtype.val (ann.injective heq)
  have ah0 (z : P2) (hz : z ∈ Ann) : p z ∈ frontier D := by
    have bDQ : F (p z) ∈ F '' frontier D := by
      rw [hpF ⟨z,hz⟩]
      exact (ann ⟨z,hz⟩).property.1
    obtain ⟨x,hx,hxeq⟩ := bDQ
    exact hFi (bBl hx) (hpR z) hxeq ▸ hx
  have aMk (z : P2) (hz : -1 < depth 8 z ∧ depth 8 z < 1) : p z ∈ interior R := by
    have egC : z ∈ Ann := arO.mpr ⟨hz.1.le,hz.2.le⟩
    rw [←self_sdiff_frontier]
    refine ⟨hpR z,?_⟩
    intro hn
    have hzJ : (ann ⟨z,egC⟩ : E) ∈ J := by
      rw [←hpF ⟨z,egC⟩,hJ]
      exact ⟨p z,⟨bhB (ah0 z egC),hn⟩,rfl⟩
    rcases (egV ⟨z,egC⟩).mp hzJ with hh | hh <;> linarith
  have himage : p '' C = S := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hi : (ann ⟨z,hC hz⟩ : E) ∈ F '' S :=
        aar.subset ⟨ann ⟨z,hC hz⟩,⟨⟨z,hC hz⟩,hz,rfl⟩,rfl⟩
      obtain ⟨x,hx,hxeq⟩ := hi
      have hxp := hFi (hSR hx) (hpR z) (hxeq.trans (hpF ⟨z,hC hz⟩).symm)
      exact hxp ▸ hx
    · intro x hx
      obtain ⟨_,⟨z,hz,rfl⟩,hzeq⟩ := aar.symm.subset (mem_image_of_mem F hx)
      exact ⟨z,hz,hFi (hpR z) (hSR hx) ((hpF z).trans hzeq)⟩
  refine ⟨p,bG1,hpi,?_,?_,himage,hpF⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ah0 z hz
  · rintro _ ⟨z,hz,rfl⟩
    exact aMk z hz
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem oG.aaBo
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S) (hcover : ∀x,∃i,x∈(e i).source)
    (Q : OpenPartialHomeomorph X V3)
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
      ∃B : OpenPartialHomeomorph V3 P3,
        w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀x∈B.source,Q.symm x∈S ↔ (B x).2=0) ∧ ∀x∈B.source,(H x).2=t ↔ (B x).1.1=0) :
    ∃(k : ℕ) (sigma : P3 → V3) (caps : Bool → Set V3) (region : Set V3),
      region⊆U0 ∧
        let rE := (fun z : P2 => sigma ((z.1,0),z.2)) ''
          (Icc (-1/4 : ℝ) (1/4) ×ˢ Icc (0 : ℝ) (k+3))
        fF sigma (oN ×ˢ Icc (0 : ℝ) (k+3)) ∧
        MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (k+3)) (interior J.space) ∧
        (∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
          (H (sigma x)).2=t ↔ x.1∈alP 0) ∧
        (∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
          Q.symm (sigma x)∈S ↔ x.1∈alP 1) ∧
        (∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
          ∀y∈oN ×ˢ Icc (0 : ℝ) (k+3),sigma x=sigma y ↔ x.1=y.1 ∧
            (x.2=y.2 ∨ (x.2=0 ∧ y.2=k+3) ∨ (x.2=k+3 ∧ y.2=0))) ∧
        (fun u : ℝ => sigma ((0,0),u)) '' Icc (0 : ℝ) (k+3)=L.boundary ℝ ∧
        (∀c,c8 P2 (caps c)
          ((fun u : ℝ => sigma ((if c then 1/4 else -1/4,0),u)) '' Icc (0 : ℝ) (k+3)) ∧
          caps c∩Q.symm ⁻¹' S=
            (fun u : ℝ => sigma ((if c then 1/4 else -1/4,0),u)) '' Icc (0 : ℝ) (k+3)) ∧
        Disjoint (caps true) (caps false) ∧
        (∀c,Disjoint (caps c) {x | (H x).2=t}) ∧
        c8 P3 region (rE∪(caps true∪caps false)) ∧
        region⊆interior J.space ∧ frontier region=rE∪(caps true∪caps false) ∧
        Nonempty (adW e (Q.symm '' region) (Q.symm '' (rE∪(caps true∪caps false)))) ∧
        (Q.symm '' region)∩S=Q.symm '' rE ∧
        Disjoint (interior (Q.symm '' region)) S ∧
        ∃C : ((_root_.dO.aeD 8 0 : Set P2) × unitInterval) ≃ₜ region,
          ((Homeomorph.Set.prod _ (Icc (0 : ℝ) 1)).trans C).f8 ∧
          ∀c z,(C z : V3)∈caps c ↔ z.2=if c then 1 else 0 := by
  have hLS : L.boundary ℝ⊆(Q '' (S∩Q.source)∩interior J.space)∩{x | (H x).2=t} :=
    fun x hx => ⟨⟨(kS.symm.subset hx).2,(aBz (hD.1 hx)).1⟩,(aBz (hD.1 hx)).2⟩
  obtain ⟨d,r,hd,dXO,eBS,aNN,qRi⟩ :=
    s.aaBn Q hQ J hJ hJQ H t L hLi hL hLS ftx aZ6 mD
  have qRj : U0⊆Q.target := ftx.trans (interior_subset.trans hJQ)
  have hDQ : D⊆Q.target := f6U.trans qRj
  have aaBp : (Q.symm '' D)∩S=s.map '' r := by
    rw [aNN]
    apply Subset.antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,hxS⟩
      exact ⟨x,kS.subset ⟨hx,Q.symm x,⟨hxS,Q.map_target (hDQ hx)⟩,
        Q.right_inv (hDQ hx)⟩,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨⟨x,hD.1 hx,rfl⟩,?_⟩
      obtain ⟨y,hy,a0u⟩ := (kS.symm.subset hx).2
      rw [←a0u,Q.left_inv hy.2]
      exact hy.1
  obtain ⟨p,Up,hUp,hDUp,hUpO,_,hp⟩ :=
    s.qOB d hd dXO eBS subset_rfl
      aaBp (Q.symm.isOpen_image_of_subset_source hU0 qRj) (image_mono f6U)
  let V := U0∩(Q.target∩Q.symm ⁻¹' Up)
  have hV : IsOpen V := hU0.inter (Q.symm.isOpen_inter_preimage hUp)
  have hDV : D⊆V := fun x hx => ⟨f6U hx,hDQ hx,hDUp ⟨x,hx,rfl⟩⟩
  have hVU : V⊆U0 := inter_subset_left
  obtain ⟨k0,aie,iwl,aaBr,ozh,aaBs,afyi,f6V,aaBt,aaBu⟩ :=
    qRi V hV (hD.1.trans hDV) hVU
  let F : P2 →ᴬ[ℝ] V3 := H.symm.toContinuousAffineMap.comp
    ((ContinuousAffineMap.id ℝ P2).prod (ContinuousAffineMap.const ℝ P2 t))
  let G : V3 →ᴬ[ℝ] P2 :=
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.comp H.toContinuousAffineMap
  have hF (z : P2) : F z=H.symm (z,t) := rfl
  have hG (x : V3) : G x=(H x).1 := rfl
  have hleft : Function.LeftInverse G F := by intro z; rw [hG,hF,H.apply_symm_apply]
  have hright : EqOn (F∘G) id {x | (H x).2=t} := by
    intro x hx
    change F (G x)=x
    rw [hF,hG,←hx]
    exact H.symm_apply_apply x
  obtain ⟨B,bd,hB,hDB,hBV⟩ := qOs
    L hL hLi hD (fun x hx => (aBz hx).2) F G hleft hright
    (by positivity : (0 : ℝ)<k0+3) aie iwl aaBs f6V aaBt aaBu hV hDV
    (by rintro _ ⟨z,hz,rfl⟩; exact aaBr hz)
  let W := interior B∩V
  have hW : IsOpen W := isOpen_interior.inter hV
  have hDW : D⊆W := fun x hx => ⟨hDB hx,hDV hx⟩
  have hWU : W⊆U0 := inter_subset_right.trans hVU
  have hWJ : W⊆interior J.space := hWU.trans ftx
  obtain ⟨k,sigma,aUT,bpw,hInt,dAu,a4l,aIK,a5l,bYF⟩ :=
    qRi W hW (hD.1.trans hDW) hWU
  obtain ⟨M,hM,hMs,_,bYH⟩ := s.dHM Q hQ J hJ hJQ
  let A : V3 →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap.comp H.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ V3 t
  have hAx (x : V3) : A x=(H x).2-t := rfl
  have hA : A.linear≠0 := by
    intro hzero
    obtain ⟨c,hc⟩ := A.toAffineMap.linear_eq_zero_iff_exists_const.mp hzero
    have h0 := DFunLike.congr_fun hc (H.symm ((0,0),0))
    have h1 := DFunLike.congr_fun hc (H.symm ((0,0),1))
    change A (H.symm ((0,0),0))=c at h0
    change A (H.symm ((0,0),1))=c at h1
    rw [hAx,H.apply_symm_apply] at h0 h1
    norm_num at h0 h1
    linarith
  have hzero : ∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),A (sigma x)=0 ↔ x.1.1=0 := by
    intro x hx
    rw [hAx,sub_eq_zero,dAu x hx,bBn _ hx.1]
    simp
  have ao6 := qNl (by positivity : (0 : ℝ)≤k+3)
    sigma aUT.continuousOn A hA hzero
    (hInt (a5l.subset ⟨0,⟨le_rfl,by positivity⟩,rfl⟩))
  have hDM : D∩M.space=L.boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => kS.subset ⟨hx.1,(hMs.subset hx.2).1⟩
    · intro x hx
      exact ⟨hD.1 hx,hMs.symm.subset ⟨(kS.symm.subset hx).2,interior_subset (aBz (hD.1 hx)).1⟩⟩
  have aaBv : ∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
      sigma x∈M.space ↔ x.1∈alP 1 :=
    fun x hx => (bYH _ (interior_subset (hWJ (bpw hx)))).symm.trans (a4l x hx)
  obtain ⟨caps,adJ,hdis⟩ := qMU L hL hLi hD
    (fun x hx => (aBz hx).2) F G hleft hright M hM hDM hW hDW
    (by positivity : (0 : ℝ)<k+3) sigma aUT bpw dAu aaBv aIK bYF
    A.toAffineMap hA (fun x hx => sub_eq_zero.mpr hx) hzero ao6
  have bqY (c : Bool) : caps c∩Q.symm ⁻¹' S=
      (fun u : ℝ => sigma ((if c then 1/4 else -1/4,0),u)) '' Icc (0 : ℝ) (k+3) := by
    rw [←(adJ c).2.2.1]
    ext x
    constructor
    · exact fun hx => ⟨hx.1,(bYH x (interior_subset (hWJ ((adJ c).2.1 hx.1)))).mp hx.2⟩
    · exact fun hx => ⟨hx.1,(bYH x (interior_subset (hWJ ((adJ c).2.1 hx.1)))).mpr hx.2⟩
  have abD : ∀x∈oN ×ˢ Icc (0 : ℝ) (k+3),
      ∀y∈oN ×ˢ Icc (0 : ℝ) (k+3),sigma x=sigma y ↔ x.1=y.1 ∧
      (x.2=y.2 ∨ (x.2=0 ∧ y.2=k+3) ∨ (x.2=k+3 ∧ y.2=0)) := by
    intro x hx y hy
    simpa only [and_comm] using bYF x hx y hy
  obtain ⟨_,_,region,ccV,e0P,mIq,aaBw⟩ := qPy
    (by simp : Module.finrank ℝ V3=3) (by positivity : (0 : ℝ)<k+3) sigma aUT abD
    (fun x hx => (a4l x hx).trans (bBn x.1 hx.1 1))
    caps (fun c => (adJ c).1) bqY hdis hB
    (by rintro _ ⟨z,hz,rfl⟩; exact (bpw hz).1) (fun c x hx => ((adJ c).2.1 hx).1)
  let rE := (fun z : P2 => sigma ((z.1,0),z.2)) ''
    (Icc (-1/4 : ℝ) (1/4) ×ˢ Icc (0 : ℝ) (k+3))
  have keb : region⊆V := e0P.trans (interior_subset.trans hBV)
  have cwu : region⊆Q.target := fun x hx => (keb hx).2.1
  have e0Q : IsCompact (Q.symm '' region) :=
    ccV.isCompact.image_of_continuousOn (Q.continuousOn_symm.mono cwu)
  have f6v : Q.symm '' region⊆Q.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact Q.map_target (cwu hx)
  have f6w : frontier (Q.symm '' region)=Q.symm '' frontier region := by
    have hh := Q.symm.gRr
      (D := region) (by rwa [ccV.isCompact.isClosed.closure_eq])
    change Q.symm '' frontier region=Q.source∩frontier (Q.symm '' region) at hh
    rw [inter_eq_right.mpr (e0Q.isClosed.frontier_subset.trans f6v)] at hh
    exact hh.symm
  have mIr : frontier (Q.symm '' region)∩S=Q.symm '' rE := by
    rw [f6w,←image_inter_preimage,aaBw]
  have aaBx : Q.symm '' region⊆Up := by
    rintro _ ⟨x,hx,rfl⟩
    exact (keb hx).2.2
  have aaBy : s.map '' r=(fun u : ℝ => Q.symm (sigma ((0,0),u))) '' Icc (0 : ℝ) (k+3) := by
    rw [aNN,←a5l,image_image]
  obtain ⟨phi,ret,jw,eNq,afyj,afyk,hret,afyl,oL,hinc,hint⟩ :=
    s.qPv Q hQ d hd dXO eBS p
      (fun c => (hp c).1) (fun c => (hp c).2.2.2) (by positivity : (0 : ℝ)<k+3)
      sigma aUT (fun x hx => (bpw hx).2.2)
      (fun x hx hz => (a4l x hx).mpr ((bBn x.1 hx.1 1).mpr hz))
      abD aaBy e0Q.isClosed aaBx
      (by simpa only [rE,image_image] using mIr)
  obtain ⟨C,hC,mIs⟩ := qPm
    (by positivity : (0 : ℝ)<k+3) sigma aUT abD
    (fun x hx => (a4l x hx).trans (bBn x.1 hx.1 1))
    caps (fun c => (adJ c).1) bqY hdis ccV
  exact ⟨k,sigma,caps,region,keb.trans hVU,aUT,
    (fun x hx => hWJ (bpw hx)),dAu,a4l,abD,a5l,
    (fun c => ⟨(adJ c).1,bqY c⟩),hdis,(fun c => (adJ c).2.2.2),ccV,
    keb.trans (hVU.trans ftx),mIq,
    iNI e Q (fun x _ => hcover x) hQ
      (ContinuousLinearEquiv.ofFinrankEq (by simp) : P3 ≃L[ℝ] V3) ccV cwu,
    by simpa only [rE,image_image] using hinc,hint,C,hC,mIs⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem aasx
    {E X ι κ : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (ccT : Q.symm '' G.space = (⋃ i, S i) ∩
      (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : Qa V3 C3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source,
            x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (C : G.lJ.pZ.ConnectedComponent)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLC : L.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (cLL : L.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (i : κ) {m : ℕ} (R : Polygon V3 (m + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ))
    (hdS : d ⊆ sphere (0 : V3) 1)
    (aNN : (sS i).map '' R.boundary ℝ = Q.symm '' L.boundary ℝ)
    {O : Set X} (hO : IsOpen O) (hrO : Q.symm '' L.boundary ℝ ⊆ O)
    {D : Set V3} (hD : c8 P2 D (L.boundary ℝ))
    (hDT : D ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))))
    (eBM : (Q.symm '' D) ∩ (⋃ j, S j) = Q.symm '' L.boundary ℝ)
    (hDO : Q.symm '' D ⊆ O) :
    ∃ (H : V3 →ᴬ[ℝ] ℝ) (l : ℕ) (sigma : C3 → V3),
      H.linear ≠ 0 ∧
      (∀ x, H x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (l + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (l + 3))
        (Q.target ∩ Q.symm ⁻¹' O) ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3))) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (x : C3).1 ∈ alP 0) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ ⋃ j, S j ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        Q.symm (sigma x) ∈ S i ↔ (x : C3).1 ∈ alP 1) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ => sigma ((0, 0), t)) '' Icc (0 : ℝ) (l + 3) = L.boundary ℝ ∧
      (∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (l + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = l + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = l + 3))) ∧
      (∀ j, j ≠ i → Disjoint
        (Q.symm '' (sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)))) (S j)) ∧
      (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
        H (sigma x) = 0 ↔ x.1.1 = 0) ∧
      (((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → 0 < H (sigma x)) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → H (sigma x) < 0)) ∨
       ((∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          0 < x.1.1 → H (sigma x) < 0) ∧
        (∀ x ∈ oN ×ˢ Icc (0 : ℝ) (l + 3),
          x.1.1 < 0 → 0 < H (sigma x)))) ∧
      ∃ caps : Bool → Set V3,
        (∀ b, c8 P2 (caps b)
          ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) '' Icc 0 (l + 3)) ∧
          caps b ⊆ Q.target ∧ Q.symm '' caps b ⊆ O ∧
          (Q.symm '' caps b) ∩ (⋃ j, S j) =
            Q.symm '' ((fun t => sigma ((if b then 1 / 4 else -1 / 4, 0), t)) ''
              Icc 0 (l + 3)) ∧
          Disjoint (caps b) (convexHull ℝ (A '' (s : Set E)))) ∧
        Disjoint (caps true) (caps false) ∧
        Disjoint (Q.symm '' caps true) (Q.symm '' caps false) ∧
        ∃ B bd : Set V3, c8 C3 B bd ∧ D ⊆ interior B ∧
          B ⊆ Q.target ∩ Q.symm ⁻¹' O ∧
          sigma '' (oN ×ˢ Icc (0 : ℝ) (l + 3)) ⊆ interior B ∧
          ∀ b, caps b ⊆ interior B := by
  classical
  have hTQ : convexHull ℝ (A '' (s : Set E)) ⊆ Q.target := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := (A.toAffineMap.image_convexHull (s : Set E)).symm.subset hx
    change A u ∈ Q.target
    rw [← hA hu]
    exact Q.map_source (hmap hu)
  have hDQ : D ⊆ Q.target := hDT.trans (intrinsicInterior_subset.trans hTQ)
  obtain ⟨_, l₀, aasy, _, _, aasz, aasA, _, aasB, _, _,
      aasC, aasD, aasE, _, _, _⟩ :=
    qOr S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi hd hdS aNN hO hrO
  obtain ⟨F, R₀, hRF, hFR⟩ := mE0 K g hgi hs hs3 Q A hmap hA
  let V := Q.target ∩ Q.symm ⁻¹' O
  have hV : IsOpen V := Q.symm.isOpen_inter_preimage hO
  have hDV : D ⊆ V := fun x hx => ⟨hDQ hx, hDO ⟨x, hx, rfl⟩⟩
  obtain ⟨B, bd, hB, hDB, hBV⟩ := qOs
    L hL hLi hD (hDT.trans intrinsicInterior_subset) F R₀ hRF
    (hFR.mono (convexHull_subset_affineSpan _)) (by positivity : (0 : ℝ) < l₀ + 3)
    aasy aasz (fun x hx => aasB ⟨x, hx⟩)
    (fun x hx => aasC ⟨x, hx⟩) aasD
    (fun x hx y hy => aasE ⟨x, hx⟩ ⟨y, hy⟩) hV hDV
    (by rintro _ ⟨x, hx, rfl⟩; exact aasA hx)
  let O' := O ∩ (Q.source ∩ Q ⁻¹' interior B)
  have hO' : IsOpen O' := hO.inter (Q.isOpen_inter_preimage isOpen_interior)
  have iM9 : Q.symm '' D ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hDO ⟨x, hx, rfl⟩, Q.map_target (hDQ hx), ?_⟩
    change Q (Q.symm x) ∈ interior B
    rw [Q.right_inv (hDQ hx)]
    exact hDB hx
  obtain ⟨H, l, sigma, hH, adH, aUT, bpw, hInt, dgf, a4l,
      dte, aIK, a5l, bYF, cDT, hzero, ao6, caps, adJ,
      efj, f6e⟩ :=
    aasF S sS hdis K g hgi hs hs3 Q hQ A
      hmap hA G hG hGT ccT hdim hinterior ayC bbo C L hL hLi
      hLC cLL i R hR hRi hd hdS aNN hO' ((image_mono hD.1).trans iM9)
      hD hDT eBM iM9
  refine ⟨H, l, sigma, hH, adH, aUT, ?_, hInt, dgf, a4l, dte,
    aIK, a5l, bYF, cDT, hzero, ao6, caps, ?_, efj, f6e,
    B, bd, hB, hDB, hBV, ?_, ?_⟩
  · exact fun x hx => ⟨(bpw hx).1, (bpw hx).2.1⟩
  · intro b
    exact ⟨(adJ b).1, (adJ b).2.1,
      fun x hx => ((adJ b).2.2.1 hx).1, (adJ b).2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hh := (bpw hx).2.2.2
    change Q (Q.symm (sigma x)) ∈ interior B at hh
    rwa [Q.right_inv (bpw hx).1] at hh
  · intro b x hx
    have hh := ((adJ b).2.2.1 ⟨x, hx, rfl⟩).2.2
    change Q (Q.symm x) ∈ interior B at hh
    rwa [Q.right_inv ((adJ b).2.1 hx)] at hh
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
open scoped Classical in
theorem uY.aasg
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3} {R Z O : Set X} {j : V2 → X}
    (P : uY e R j)
    (S : κ → Set X) (sS : ∀ i, oG e (S i)) (i : κ)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (K : SimplicialComplex ℝ E) (g : E → X) {s : Finset E} (hs3 : s.card = 3)
    (Q : OpenPartialHomeomorph X V3) (A : E →ᴬ[ℝ] V3)
    (G : SimplicialComplex ℝ V3) (C : G.lJ.pZ.ConnectedComponent)
    (hG : G.faces.Finite)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target)
    (aar : Q.symm '' G.space = (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)))
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (hSZ : Disjoint (⋃ i, S i) Z) (hOZ : Disjoint O Z)
    (gRb : ∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
      Disjoint O (g '' convexHull ℝ (a : Set E)))
    (gRc : ∀ a, a ≠ i → Disjoint O (S a))
    (hpO : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) O)
    (kZ : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S i ↔ z.1 ∈ Rim)
    (ret : Bool → Set X) (dXt : Disjoint (ret true) (ret false))
    (f6c : ∀ b, ret b ∩ P.wR = P.aw0 b)
    (hcover : (ret true ∪ ret false) ∪ P.map '' (Rim ×ˢ J) = S i)
    (t : ∀ b, oG e (ret b ∪ P.adB b))
    (cLz : ∀ b, Disjoint (P.adB b) (g '' convexHull ℝ (s : Set E)))
    (b4n : (P.map '' (Rim ×ˢ J)) ∩ (g '' convexHull ℝ (s : Set E)) =
      Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)))
    (k9 : ∀ i a, a ∈ K.faces → a.card = 2 → apP e (S i) K g a)
    (bbo : ∀ w ∈ G.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : OpenPartialHomeomorph V3 P3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ i, S i ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0)
    (b : Bool) :
    let new := fun a => ret a ∪ P.adB a
    let S' := bui S i new b
    ∃ (H : SimplicialComplex ℝ V3) (_hHG : H ≤ G.buj C),
      Nonempty (∀ a, oG e (S' a)) ∧
      (Pairwise fun a c => Disjoint (S' a) (S' c)) ∧ Disjoint (⋃ a, S' a) Z ∧
      (∀ a v, v ∈ K.faces → v.card = 2 → apP e (S' a) K g v) ∧
      (⋃ a, S' a) \ O ⊆ (⋃ a, S a) \ O ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        (⋃ v, S' v) ∩ (g '' convexHull ℝ (a : Set E)) ⊆
          (⋃ v, S v) ∩ (g '' convexHull ℝ (a : Set E))) ∧
      (⋃ a, S' a) ∩ (g '' convexHull ℝ (s : Set E)) ⊆
        ((⋃ a, S a) ∩ (g '' convexHull ℝ (s : Set E))) \
          (Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3))) ∧
      H.faces.Finite ∧ H.space ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target ∧
      (∀ a ∈ H.faces, a.card ≤ 2) ∧
      Q.symm '' H.space = (⋃ a, S' a) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ v : H.vertices, (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (H.lJ.pZ.neighborSet v).ncard = 2) ∧
      (∀ v : H.vertices, (v : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (H.lJ.pZ.neighborSet v).ncard = 1) ∧
      (H.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      H.faces.ncard < G.faces.ncard ∧
      (∀ w ∈ H.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ V : Set V3, IsOpen V → w ∈ V →
          ∃ B : OpenPartialHomeomorph V3 P3,
            w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, Q.symm x ∈ ⋃ a, S' a ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      ∀ a ∈ K.faces, a.card = 3 → a ≠ s →
        ∀ (Q' : OpenPartialHomeomorph X V3) (A' : E →ᴬ[ℝ] V3),
          (b7G Q' (⋃ j, S j) g a A' →
            b7G Q' (⋃ j, S' j) g a A') ∧
          (a4S Q' (⋃ j, S j) g a A' →
            a4S Q' (⋃ j, S' j) g a A') := by
  classical
  let new := fun a => ret a ∪ P.adB a
  obtain ⟨f6d,b9W,bzd,qOm,kcQ⟩ :=
    P.mES ret dXt f6c hcover kZ cLz b4n
  have gRd : P.wR ⊆ O := by
    rintro x ⟨z,hz,rfl⟩
    exact hpO ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have bDT (a : Bool) : ret a ⊆ S i := by
    intro x hx
    apply hcover.subset
    cases a
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl hx)
  have ebt (a : Bool) : P.adB a ⊆ O := by
    rintro x ⟨z,hz,rfl⟩
    exact hpO (uY.b7z a hz)
  have mET (a : Bool) (v : κ) (hv : v ≠ i) : Disjoint (new a) (S v) :=
    disjoint_union_left.mpr ⟨(hdis hv.symm).mono_left (bDT a),
      (gRc v hv).mono_left (ebt a)⟩
  have aash (a : Bool) : Disjoint (new a) Z :=
    disjoint_union_left.mpr ⟨hSZ.mono_left ((bDT a).trans (subset_iUnion S i)),
      hOZ.mono_left (ebt a)⟩
  obtain ⟨b7H⟩ := aasi S i new sS t
  have kL := aasj S i new hdis f6d mET
  have aask := aasl S i new hSZ aash
  have hCO : Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ O :=
    qOm.symm.subset.trans (inter_subset_left.trans gRd)
  obtain ⟨hG',kcR,bsr,dHY,iM7,mEU,cyb,_,_⟩ :=
    aasm S i new Q G C hG hGT aar hdim hinterior ayC
      hfinite hCO gRc bzd
  have kcS := mEV S i new b9W
  have qOn := qOo S i new hCO gRc bzd
  have aasn : P.wR ∩ ((⋃ a, S a) ∩ (g '' convexHull ℝ (s : Set E))) =
      Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) := by
    rw [← qOm]
    ext x
    constructor
    · rintro ⟨hx,hfam,hF⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp hfam
      have hai : a = i := by
        by_contra hai
        exact disjoint_left.mp (gRc a hai) (gRd hx) ha
      exact ⟨hx,hai ▸ ha,hF⟩
    · exact fun hx => ⟨hx.1,(subset_iUnion S i) hx.2.1,hx.2.2⟩
  have cDT (a : Finset E) (ha : a ∈ K.faces) (hac : a.card ≤ 3) (hane : a ≠ s) :
      (new true ∪ new false) ∩ (g '' convexHull ℝ (a : Set E)) =
        S i ∩ (g '' convexHull ℝ (a : Set E)) := by
    ext x
    have hout (hx : x ∈ g '' convexHull ℝ (a : Set E)) : x ∉ P.wR :=
      fun hc => disjoint_left.mp (gRb a ha hac hane) (gRd hc) hx
    exact ⟨fun hx => ⟨(b9W.subset ⟨hx.1,hout hx.2⟩).1,hx.2⟩,
      fun hx => ⟨(b9W.symm.subset ⟨hx.1,hout hx.2⟩).1,hx.2⟩⟩
  have aasp : ∀ a v, v ∈ K.faces → v.card = 2 →
      apP e (aS0 S i new a) K g v := by
    intro a v hv hv2
    cases a with
    | inl a => exact k9 a.val v hv hv2
    | inr a =>
      have aZy : v ≠ s := by intro hh; have := congrArg Finset.card hh; omega
      have hpair := (k9 i v hv hv2).qOp kcQ.isClosed
        (t true).isCompact (t false).isCompact f6d
        ((gRb v hv (by omega) aZy).mono_left gRd) b9W
      cases a
      · exact hpair.2
      · exact hpair.1
  have aasq : ∀ w ∈ (G.buj C).space ∩
      intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
      ∀ V : Set V3, IsOpen V → w ∈ V →
        ∃ B : OpenPartialHomeomorph V3 P3,
          w ∈ B.source ∧ B.source ⊆ V ∧ B w = 0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ ⋃ a, aS0 S i new a ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0 := by
    intro w hw
    have hwQ := (kcR hw.1).2
    have mEW := qOn.subset (dHY.subset ⟨w,hw.1,rfl⟩)
    have hwC : Q.symm w ∉ P.wR := fun hc =>
      mEW.2 (aasn.subset ⟨hc,mEW.1⟩)
    have hwG : w ∈ G.space := by
      obtain ⟨z,hz,hzw⟩ := aar.symm.subset mEW.1
      exact (Q.symm.injOn (hGT hz).2 hwQ hzw) ▸ hz
    exact mEX Q kcQ.isClosed
      kcS hwQ hwC (bbo w ⟨hwG,hw.2⟩)
  obtain ⟨aasr,aass,aast,cs8,_⟩ :=
    qOq S i new b b7H kL aask
  obtain ⟨H,hHG,hH,oD,himage,_,hdegree⟩ :=
    mEY S i new b b7H kL Q
      (G.buj C) hG' (kcR.trans inter_subset_right) dHY
  have hsub : H.space ⊆ (G.buj C).space := oD ▸ inter_subset_left
  refine ⟨H,hHG,aasr,aass,aast,?_,?_,?_,?_,hH,hsub.trans kcR,
    (fun a ha => bsr a (hHG ha)),himage,?_,?_,
    cyb.subset (inter_subset_inter_left _ hsub),
    (G.aasu hG C H hHG).2,?_,?_⟩
  · intro a v hv hv2
    rw [dXH]
    exact aasp _ v hv hv2
  · intro x hx
    have hout : x ∉ P.wR := fun hc => hx.2 (gRd hc)
    exact ⟨(kcS.subset ⟨cs8 hx.1,hout⟩).1,hx.2⟩
  · intro a ha hac hane
    exact aasv S i new b
      (aasw S i new (cDT a ha hac hane)).subset
  · exact (inter_subset_inter_left _ cs8).trans qOn.subset
  · intro v hv
    exact (hdegree v).trans (iM7 ⟨v.val,hHG v.property⟩ hv)
  · intro v hv
    exact (hdegree v).trans (mEU ⟨v.val,hHG v.property⟩ hv)
  · intro w hw
    have hh := hw.1
    rw [oD] at hh
    exact mEZ S i new b b7H kL Q
      (kcR hh.1).2 hh.2 (aasq w ⟨hh.1,hw.2⟩)
  · intro a ha ha3 hane Q' A'
    have aso := (gRb a ha ha3.le hane).mono_left gRd
    constructor
    · intro hpos
      exact (hpos.iM8 kcQ.isClosed aso kcS).kcT
        S i new b b7H kL
    · intro hpos
      exact (hpos.iM8 kcQ.isClosed aso kcS).kcT
        S i new b b7H kL
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem aaTg
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    {D r : Set P2} (hD : c8 P2 D r)
    {f : P2 → X} (hf : e5 e f D) (hfi : InjOn f D)
    (H : X ≃ₜ X)
    (hH : ∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (ake : H '' (f '' D) ⊆ (f '' D) \ (f '' r)) :
    ∃ q : P2 → P2,
      fF q D ∧ InjOn q D ∧
      (∀ x ∈ D, f (q x) = H (f x)) ∧
      q '' D ⊆ interior D ∧
      c8 P2 (q '' D) (q '' r) ∧
      f '' (q '' D) = H '' (f '' D) ∧ f '' (q '' r) = H '' (f '' r) := by
  classical
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  let b : D ≃ₜ f '' D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f D hfi) (hf.continuousOn.domRestrict.subtype_mk _)
  have hb (x : D) : (b x : X) = f x := rfl
  let q : P2 → P2 := fun x => if hx : x ∈ D then
    b.symm ⟨H (f x),(ake (mem_image_of_mem H (mem_image_of_mem f hx))).1⟩ else 0
  have abR (x : D) : q x =
      (b.symm ⟨H (f x),(ake (mem_image_of_mem H (mem_image_of_mem f x.property))).1⟩ : P2) := by
    simp only [q,dif_pos x.property]
  have hqD : MapsTo q D D := by
    intro x hx
    rw [abR ⟨x,hx⟩]
    exact (b.symm _).property
  have hqeq (x : P2) (hx : x ∈ D) : f (q x) = H (f x) := by
    rw [abR ⟨x,hx⟩,←hb]
    exact congrArg Subtype.val (b.apply_symm_apply _)
  have aVd : Qh q D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh := continuous_subtype_val.comp (b.symm.continuous.comp
      ((H.continuous.comp hf.continuousOn.domRestrict).subtype_mk
        (fun x => (ake (mem_image_of_mem H (mem_image_of_mem f x.property))).1)))
    convert hh using 1
    funext x
    exact abR x
  obtain ⟨J,_,hJ,hJs,_,_⟩ := hD.aN8
  have hHf : e5 e (H ∘ f) D :=
    hJs ▸ (hJs.symm ▸ hf).cwp J hJ H hcover hH
  have akv : fF q D := by
    exact hJs ▸ hf.a4T he hfi J hJ
      (aVd.mono hJs.subset) (fun _ hx => hqD (hJs.subset hx))
      (hJs.symm ▸ hHf.congr (fun x hx => (hqeq x hx).symm))
  have hqi : InjOn q D := by
    intro x hx y hy hxy
    exact hfi hx hy (H.injective ((hqeq x hx).symm.trans
      ((congrArg f hxy).trans (hqeq y hy))))
  have hinner : q '' D ⊆ interior D := by
    rintro _ ⟨x,hx,rfl⟩
    apply (mem_interior_iff_notMem_frontier (hqD hx)).mpr
    rw [hD.aGR rfl]
    intro hqr
    exact (ake (mem_image_of_mem H (mem_image_of_mem f hx))).2
      ⟨q x,hqr,hqeq x hx⟩
  refine ⟨q,akv,hqi,hqeq,hinner,hD.image akv hqi,?_,?_⟩
  · rw [image_image,image_image]
    exact image_congr (fun x hx => hqeq x hx)
  · rw [image_image,image_image]
    exact image_congr (fun x hx => hqeq x (hD.1 hx))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem fyf
    (hR : Qc R) (he : j3 e R)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) ∧
      j3 e P.vY ∧ Qc P.vY ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      (interior P.vY).Nonempty := by
  obtain ⟨P, cQ, hopen, apj⟩ :=
    ab1E hR he hj hemb hDR kZ hU hDU
  exact ⟨P, cQ, hopen, P.efY hR he hopen, apj⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3Z
    {ι : Type*} (e : ι → Qa X0 V3)
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R S : Set X0} (hI : alo e R) (hS : Qc S) (hSR : S ⊆ R)
    {c alpha beta d a b : ℝ}
    (aal : c < alpha) (aam : beta < c + p)
    (ha : d < a) (hb : b < d + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : C0) (apq : S ⊆ aau phi ⁻¹' {theta})
    (hconn : IsPathConnected S)
    (hinj : ∀ x : S, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x))
    (hlocal : ∀ x ∈ S, ∃ T : Qa X0 V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source (frontier R)) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0)) :
    (∃ (H : D ≃ₜ S) (j : V2 → X0), e5 e j D ∧
      Topology.IsEmbedding (fun z : D => j z) ∧ MapsTo j D R ∧
      (∀ z : D, j z = (H z : X0)) ∧ j '' D = S ∧
      ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) ∨
    (Disjoint S (frontier R) ∧ Nonempty (oG e S) ∧
      ∃ A : Set X0, Qc A ∧ A ⊆ interior R ∧
        Nonempty (adW e A S)) := by
  classical
  by_cases fq : (S ∩ frontier R).Nonempty
  · exact Or.inl (ab3u e phi F hI.1 hS hSR
      aal aam ha hb fO kJ theta apq hconn hinj fq hlocal)
  · let : T2Space X0 :=
      (afz.trans ahg).isEmbedding.t2Space
    let : SimplyConnectedSpace S := rre
      phi F aal aam ha hb (hSR.trans fO) (hSR.trans kJ)
      theta apq hconn hinj
    have lW : Disjoint S (frontier R) := disjoint_left.mpr
      (fun x hx hxF => fq ⟨x, hx, hxF⟩)
    have aVG : S ⊆ interior R := by
      intro x hx
      by_contra hn
      apply disjoint_left.mp lW hx
      rw [hI.1.closed.frontier_eq]
      exact ⟨hSR hx, hn⟩
    have aaW := ab3H
      e a09 hI.1 hS hlocal lW
    exact Or.inr ⟨lW, aaW, hI.kpq aVG aaW⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace AddCircle
theorem m8R
    {X : Type*} [Qb X] (period : ℝ) [Fact (0 < period)]
    {S : Set X} (hS : Qc S) (hconn : IsConnected S)
    (q : X → Qe period) (hq : Qh q S)
    (htarget : MapsTo q S (openPartialHomeomorphCoe period (0 : ℝ)).target)
    (a b : ℝ) (kO : ∀ x ∈ S, q x ≠ (a : Qe period) ∧
      q x ≠ (b : Qe period)) :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧ upper < period ∧
      a ∉ Icc lower upper ∧ b ∉ Icc lower upper ∧
      q '' S = ((↑) : ℝ → Qe period) '' Icc lower upper := by
  let chart := openPartialHomeomorphCoe period (0 : ℝ)
  let f : X → ℝ := chart.symm ∘ q
  have hf : Qh f S := chart.symm.continuousOn.comp hq htarget
  have bFy (x : X) (hx : x ∈ S) : 0 < f x ∧ f x < period := by
    have hh := chart.map_target (htarget hx)
    change 0 < f x ∧ f x < 0 + period at hh
    simpa only [zero_add] using hh
  have hcoe (x : X) (hx : x ∈ S) : (f x : Qe period) = q x :=
    chart.right_inv (htarget hx)
  obtain ⟨xmin, hxmin, hmin⟩ := hS.exists_isMinOn hconn.nonempty hf
  obtain ⟨xmax, hxmax, hmax⟩ := hS.exists_isMaxOn hconn.nonempty hf
  have himage : f '' S = Icc (f xmin) (f xmax) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hmin hx, hmax hx⟩
    · exact (hconn.isPreconnected.image f hf).ordConnected.out
        (mem_image_of_mem f hxmin) (mem_image_of_mem f hxmax)
  have dmP (t : ℝ) (ht : t = a ∨ t = b) : t ∉ Icc (f xmin) (f xmax) := by
    intro hmem
    obtain ⟨x, hx, hxt⟩ := himage.symm.subset hmem
    have heq : q x = (t : Qe period) := (hcoe x hx).symm.trans (congrArg _ hxt)
    rcases ht with rfl | rfl
    · exact (kO x hx).1 heq
    · exact (kO x hx).2 heq
  refine ⟨f xmin, f xmax, (bFy xmin hxmin).1, hmin hxmax,
    (bFy xmax hxmax).2, dmP a (Or.inl rfl), dmP b (Or.inr rfl), ?_⟩
  rw [← himage, image_image]
  apply image_congr
  intro x hx
  exact (hcoe x hx).symm
end AddCircle
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abXD
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3) (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (hI : alo e R)
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {u v a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    {theta theta' : C}
    (hpair : (theta = (a : C) ∧ theta' = (b : C)) ∨
      (theta = (b : C) ∧ theta' = (a : C)))
    (heN : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) = (wQ phi u v ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x))
    {S U : Set X} (hSne : S.Nonempty) (hS : S ⊆ v7 phi theta)
    (xO : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (lW : Disjoint S (frontier R)) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ D D' S' : Set X, Nonempty (adW e D S) ∧
      Nonempty (adW e D' S') ∧ Qc D ∧ Qc D' ∧
      D' ⊆ interior R ∧ D ⊆ interior D' ∧ S ⊆ interior D' ∧ D' ⊆ D ∪ U ∧ S' ⊆ U ∧
      ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧ upper < p ∧
        a ∉ Icc lower upper ∧ b ∉ Icc lower upper ∧
        aT3 phi '' S' = ((↑) : ℝ → C) '' Icc lower upper := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have aVG : S ⊆ interior R := by
    intro x hx
    by_contra hn
    apply disjoint_left.mp lW hx
    rw [hI.1.closed.frontier_eq]
    exact ⟨bw0 phi theta (hS hx), hn⟩
  obtain ⟨sph⟩ := m8S e d phi jw F0 heN cW
    hAB aij hinj hSne hS xO lW
  obtain ⟨D, bhY, blO, ⟨ball⟩⟩ :=
    hI.kpq aVG ⟨sph⟩
  let chart := AddCircle.openPartialHomeomorphCoe p (0 : ℝ)
  let W : Set X := U ∩ (interior R ∩ aT3 phi ⁻¹' chart.target)
  have hW : IsOpen W := hU.inter
    (((gcL phi).mono interior_subset).isOpen_inter_preimage
      isOpen_interior chart.open_target)
  have haT : (a : C) ∈ chart.target := chart.map_source (by
    change 0 < a ∧ a < 0 + p
    exact ⟨ha, by linarith⟩)
  have hbT : (b : C) ∈ chart.target := chart.map_source (by
    change 0 < b ∧ b < 0 + p
    exact ⟨ha.trans hab, by linarith⟩)
  have ct4 : theta ∈ chart.target := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact haT
    · exact hbT
  have hSW : S ⊆ W := by
    intro x hx
    refine ⟨hSU hx, aVG hx, ?_⟩
    have zW := hS hx
    rw [bpG] at zW
    change aT3 phi x ∈ chart.target
    rw [show aT3 phi x = theta from zW.2]
    exact ct4
  obtain ⟨t, K, HB, c, r, hK, hr, a9N, hc, hi, hbase, hmaps, hf, hopen, _⟩ :=
    abXQ e d phi jw F0 heN cW hAB aij
      hinj hSne hS xO lW hW hSW
  have hsub : K.space ×ˢ Icc (-r) r ⊆ K.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK (by linarith : -r < r)
  have bAO : e5 e c (K.space ×ˢ Icc (-r) r) :=
    hJs ▸ hc.restrict_finite J hJ (hJs.subset.trans hsub)
  have e1C : Topology.IsEmbedding
      (fun z : (K.space ×ˢ Icc (-r) r : Set ((t → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ (fun z => hsub z.property))
  obtain ⟨level, oW, iZP, D', ⟨cjs⟩, eCn, eCo⟩ :=
    ball.iPh sph hI.1.cover hI.1.compatible K hK HB c hr
      bAO e1C hbase (hopen r hr le_rfl)
  let S' : Set X := c '' (K.space ×ˢ {level})
  have cV4 : level ∈ Icc (-r) r := by
    rcases oW with rfl | rfl <;> constructor <;> linarith
  have e4Q : S' ⊆ c '' (K.space ×ˢ Icc (-r) r) :=
    image_mono (prod_mono Subset.rfl (singleton_subset_iff.mpr cV4))
  have cRK : c '' (K.space ×ˢ Icc (-r) r) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hmaps hz).1
  have e4R : c '' (K.space ×ˢ Icc (-r) r) ⊆ interior R := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hmaps hz).2
  have eny : S' ⊆ W := e4Q.trans cRK
  have fyc : Disjoint S' (frontier (wQ phi u v)) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ag8
    have hzt : z.2 = level := hz.2
    exact iZP (hzt.symm.trans ((hf z ⟨hz.1, hzt.symm ▸ cV4⟩).mp ag8))
  have aQt : v7 phi (a : C) ∪ v7 phi (b : C) =
      v7 phi theta ∪ v7 phi theta' := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact union_comm _ _
  have hmarked : v7 phi (a : C) ∪ v7 phi (b : C) ⊆
      frontier (wQ phi u v) := by
    rw [aQt, cW]
    exact subset_union_right
  have kO (x : X) (hx : x ∈ S') :
      aT3 phi x ≠ (a : C) ∧ aT3 phi x ≠ (b : C) := by
    have hxR : x ∈ R := interior_subset (e4R (e4Q hx))
    constructor
    · intro heq
      apply disjoint_left.mp fyc hx
      apply hmarked
      apply Or.inl
      rw [bpG]
      exact ⟨hxR, heq⟩
    · intro heq
      apply disjoint_left.mp fyc hx
      apply hmarked
      apply Or.inr
      rw [bpG]
      exact ⟨hxR, heq⟩
  obtain ⟨iZQ⟩ := cjs.dYb
  have iZR : Qc S' := cjs.isCompact.of_isClosed_subset
    (by change IsClosed (c '' (K.space ×ˢ {level}))
        rw [← cjs.frontier_eq]
        exact isClosed_frontier) cjs.aoY
  have afn := AddCircle.m8R p iZR
    iZQ.isConnected (aT3 phi)
    ((gcL phi).mono
      (e4Q.trans e4R |>.trans interior_subset))
    (fun x hx => (eny hx).2.2) a b kO
  exact ⟨D, D', S', ⟨ball⟩, ⟨cjs⟩, bhY, cjs.isCompact,
    eCo.trans (union_subset blO e4R), eCn, ball.aoY.trans eCn,
    eCo.trans (union_subset_union_right D (cRK.trans inter_subset_left)),
    eny.trans inter_subset_left, afn⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
local notation "C32" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem abZP
    (phi : C(H, H)) (theta : C) (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {S T : Set X} (hT : T ⊆ v7 phi theta)
    (hScomp : ∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S)
    (eAB : ∀ x ∈ T, connectedComponentIn (v7 phi theta) x = T)
    (hne : T ≠ S) (A : Ann ≃ₜ S) (scale : C32 ≃ₜ C)
    (hmark : ∀ side z, (A (dO.ab3 side z) : X) =
      (aU9 phi theta F0 (aQb side)
        (beK side) (scale z) : X)) :
    Disjoint T (frontier R) := by
  apply disjoint_left.mpr
  intro x hx hxR
  obtain ⟨side, c, hc⟩ := m8K phi theta F0 ⟨hT hx, hxR⟩
  have hxS : x ∈ S := by
    have h := (A (dO.ab3 side (scale.symm c))).property
    rw [hmark, scale.apply_symm_apply, hc] at h
    exact h
  exact hne ((eAB x hx).symm.trans (hScomp x hxS))
theorem m8W
    {E Y : Type*} [Qd E] [Qf ℝ E]
    [Qb Y] [T2Space Y]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {S : Set Y}
    (aHC : K.space ≃ₜ S) (F : Y → E) (hF : Continuous F)
    (hHF : ∀ x : S, (aHC.symm x : E) = F x) :
    ∃ (n : ℕ) (M : Fin n → Set Y),
      (⋃ i, M i) = S ∧ Pairwise (fun i j => Disjoint (M i) (M j)) ∧
      ∀ i, Qc (M i) ∧ IsConnected (M i) ∧ M i ⊆ S ∧
        ∀ x ∈ M i, connectedComponentIn S x = M i := by
  classical
  let D := K.lJ.pZ.ConnectedComponent
  let : Finite K.vertices := (K.asy hK).to_subtype
  let : Fintype D := Fintype.ofFinite D
  choose T G hTS xO hG hGF using
    (fun d : D => m9e K hK aHC F hF hHF d)
  have hFT (d : D) {y : Y} (hy : y ∈ T d) : F y ∈ (K.abX d).space := by
    rw [← hGF d ⟨y, hy⟩]
    exact ((G d).symm ⟨y, hy⟩).property
  have hdis : Pairwise (fun d d' : D => Disjoint (T d) (T d')) := by
    intro d d' hne
    apply disjoint_left.mpr
    intro y hy hy'
    exact disjoint_left.mp (K.c4W hne) (hFT d hy) (hFT d' hy')
  have hcover : (⋃ d, T d) = S := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨d, hd⟩ := mem_iUnion.mp hy
      exact hTS d hd
    · intro y hy
      have hFy : F y ∈ K.space := by
        rw [← hHF ⟨y, hy⟩]
        exact (aHC.symm ⟨y, hy⟩).property
      rw [← K.eCq] at hFy
      obtain ⟨d, hd⟩ := mem_iUnion.mp hFy
      have hh : (G d ⟨F y, hd⟩ : Y) = y := by
        rw [hG]
        have hp : Set.inclusion (SimplicialComplex.zV (K.aqj d))
            (⟨F y, hd⟩ : (K.abX d).space) = aHC.symm ⟨y, hy⟩ :=
          Subtype.ext (hHF ⟨y, hy⟩).symm
        rw [hp, aHC.apply_symm_apply]
      exact mem_iUnion.mpr ⟨d, hh ▸ (G d ⟨F y, hd⟩).property⟩
  have htop (d : D) : Qc (T d) ∧ IsConnected (T d) := by
    let J := K.abX d
    let : CompactSpace J.space := isCompact_iff_compactSpace.mp
      (J.adC (hK.subset (K.aqj d)))
    have hr : range (fun z : J.space => (G d z : Y)) = T d := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact (G d z).property
      · intro hy
        exact ⟨(G d).symm ⟨y, hy⟩, congrArg Subtype.val ((G d).apply_symm_apply ⟨y, hy⟩)⟩
    have hc : Continuous (fun z : J.space => (G d z : Y)) :=
      continuous_subtype_val.comp (G d).continuous
    let : ConnectedSpace J.space :=
      isConnected_iff_connectedSpace.mp (K.bD4 d).isConnected
    rw [← hr]
    exact ⟨isCompact_range hc, isConnected_range hc⟩
  let equiv : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  refine ⟨Fintype.card D, fun i => T (equiv i), ?_, ?_, ?_⟩
  · rw [equiv.surjective.iUnion_comp, hcover]
  · intro i j hij
    exact hdis (fun h => hij (equiv.injective h))
  · intro i
    exact ⟨(htop (equiv i)).1, (htop (equiv i)).2, hTS (equiv i), xO (equiv i)⟩
theorem abX9
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d) (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {u v : ℝ} {theta theta' : C}
    (heN : j3 e (wQ phi u v))
    (cW : frontier (wQ phi u v) = (wQ phi u v ∩ frontier R) ∪
      (v7 phi theta ∪ v7 phi theta'))
    (hAB : Disjoint (v7 phi theta) (v7 phi theta'))
    (aij : ∀ x ∈ v7 phi theta ∩ frontier R,
      ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3) (G : Qa X V3),
        psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
        x ∈ G.source ∧ psi (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ psi (G y)) ∧
        (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
          psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
        ∀ y ∈ G.source, y ∈ v7 phi theta ↔
          psi (G y) = 0 ∧ lambda (G y) ≤ 0)
    (hinj : ∀ x : v7 phi theta, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x)) :
    ∃ (S : Set X) (A : Ann ≃ₜ S) (q : ℝ × ℝ → X) (n : ℕ) (T : Fin n → Set X),
      S ⊆ v7 phi theta ∧
      (∀ x ∈ S, connectedComponentIn (v7 phi theta) x = S) ∧
      e5 e q Ann ∧ (∀ x : Ann, (A x : X) = q x) ∧
      (∀ side z, (A (dO.ab3 side z) : X) =
        (aU9 phi theta F0 (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
            (by norm_num) (by norm_num) z) : X)) ∧
      S ∪ (⋃ i, T i) = v7 phi theta ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      (∀ i, Disjoint S (T i)) ∧
      ∀ i, Qc (T i) ∧ IsConnected (T i) ∧ T i ⊆ v7 phi theta ∧
        (∀ x ∈ T i, connectedComponentIn (v7 phi theta) x = T i) ∧
        Disjoint (T i) (frontier R) ∧ Nonempty (oG e (T i)) := by
  classical
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : T2Space X := h.isEmbedding.t2Space
  obtain ⟨S, A, q, hS, hScomp, hq, hA, hmark⟩ :=
    abZr
      e d hd phi jw F0 heN cW hAB aij hinj
  obtain ⟨s, F, K, J, aHC, g, hFc, _, _, hK, _, _, _, _, hHF, _⟩ :=
    gXT e d phi jw F0 heN cW hAB aij
  obtain ⟨m, M, hcover, hdis, hM⟩ :=
    m8W K hK aHC F hFc hHF
  let remaining := {i : Fin m // M i ≠ S}
  let equiv : Fin (Fintype.card remaining) ≃ remaining := (Fintype.equivFin remaining).symm
  let index (i : Fin (Fintype.card remaining)) : Fin m := (equiv i).val
  let T (i : Fin (Fintype.card remaining)) := M (index i)
  have hne (i : Fin (Fintype.card remaining)) : T i ≠ S := (equiv i).property
  have hidx : Function.Injective index := by
    intro i j hij
    exact equiv.injective (Subtype.ext hij)
  have hTS (i : Fin (Fintype.card remaining)) : Disjoint S (T i) := by
    apply disjoint_left.mpr
    intro x hxS hxT
    exact hne i (((hM (index i)).2.2.2 x hxT).symm.trans (hScomp x hxS))
  refine ⟨S, A, q, Fintype.card remaining, T, hS, hScomp, hq, hA, hmark, ?_, ?_, hTS, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · exact hS hx
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact (hM (index i)).2.2.1 hi
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
      by_cases hiS : M i = S
      · exact Or.inl (hiS ▸ hi)
      · refine Or.inr (mem_iUnion.mpr ⟨equiv.symm ⟨i, hiS⟩, ?_⟩)
        change x ∈ M ((equiv (equiv.symm ⟨i, hiS⟩)).val)
        rw [equiv.apply_symm_apply]
        exact hi
  · intro i j hij
    exact hdis (fun h => hij (hidx h))
  · intro i
    obtain ⟨hc, hconn, hTF, eAB⟩ := hM (index i)
    let scale := AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) (4 * (128 : ℝ))
      (by norm_num) (by norm_num)
    have lW := abZP phi theta F0
      hTF hScomp eAB (hne i) A scale hmark
    exact ⟨hc, hconn, hTF, eAB, lW,
      m8S e d phi jw F0 heN cW hAB aij hinj
        hconn.nonempty hTF eAB lW⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open PoincareMT.aY PoincareMT.aY.dO
open Poincare.Topology.Orientation.ProjectivePlane
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type} [Qb X] {e : ι → Qa X V3}
  {S : SimplicialComplex ℝ (V1 × V2)} {g : (V1 × V2) → X}
  {r : X → ℝ} {C R : Set X} {st : Stage e S g r C} {F : Bool → Set X}
open Classical in
set_option maxHeartbeats 1200000 in
theorem bw9.acBn
    (P : bw9 st R F) (O : aqA st.Carrier) :
    letI : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
    ∃ C₀ : P.model.boundary.lJ.pZ.ConnectedComponent,
      let A := P.model.boundary.abX C₀
      letI : Fintype A.faces :=
        (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
          P.model.boundary_le)).fintype
      let N := A.ai9 P.mark
      let C := A.aaB.auK N
      A.aiu = 0 ∧ (∀ b, P.aia b ≤ A) ∧
      C.faces.Finite ∧
      (∀ s ∈ C.faces, ∃ t ∈ C.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ v ∈ C.vertices, IsConnected (C.link v).space) ∧
      (∀ s ∈ C.faces, s.card = 2 →
        {t | t ∈ C.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = if s ∈ N.faces then 1 else 2) ∧
      IsPreconnected (C.space ∪ ⋃ b,
        (P.model.boundary.ai9 (P.aia b)).space) ∧
      ∃ c : ∀ b : Bool, m9 1 (1 / 8) ≃ₜ
          (P.model.boundary.ai9 (P.aia b)).space,
        (∀ b, (c b).f8) ∧
        (∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ (P.aia b).space ↔ depth 1 x = 0) ∧
        ∀ b x, (c b x : P.model.sample → ℝ × V3) ∈ C.space ↔
          depth 1 x = -(1 / 8 : ℝ) ∨ depth 1 x = 1 / 8 := by
  classical
  let : Fintype P.model.boundary.faces := (P.model.finite.subset P.model.boundary_le).fintype
  obtain ⟨C₀, lW, hzero⟩ := P.acBo O
  let A := P.model.boundary.abX C₀
  let : Fintype A.faces :=
    (P.model.finite.subset ((P.model.boundary.aqj C₀).trans
      P.model.boundary_le)).fintype
  let N := A.ai9 P.mark
  let C := A.aaB.auK N
  have hmark : P.mark ≤ A := by
    intro s hs
    change s ∈ P.mark.faces at hs
    rw [P.cV3] at hs
    exact hs.elim (fun hs ↦ lW false hs) (fun hs ↦ lW true hs)
  have hN : N = P.model.boundary.ai9 P.mark :=
    P.model.boundary.fvA C₀ P.mark hmark
  have hNb (b : Bool) : A.ai9 (P.aia b) =
      P.model.boundary.ai9 (P.aia b) :=
    P.model.boundary.fvA C₀ (P.aia b) (lW b)
  obtain ⟨hpure, k9, abz⟩ := P.i24
  have mTG : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs.1
    exact ⟨t, P.model.boundary.cc8 C₀ hs ht hst, hc, hst⟩
  have mTH : ∀ s ∈ A.faces, s.card = 2 →
      {t | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    rw [P.model.boundary.cEA C₀ hs 3]
    simpa only [SimplicialComplex.a7d, hsc] using
      k9 s hs.1 hsc
  have mTI : ∀ v ∈ A.vertices, IsConnected (A.link v).space := by
    intro v hv
    rw [← A.aYo,
      P.model.boundary.cVQ C₀ hv]
    exact abz v hv.1
  obtain ⟨hfinite, mTJ, mTK, mTL⟩ :=
    A.q46 P.mark hmark mTG mTH mTI
  have hcover : C.space ∪ (⋃ b,
      (P.model.boundary.ai9 (P.aia b)).space) = A.space := by
    have hc := A.aaB.mLb N
      (A.bJ4 P.mark)
    rw [A.azA.aaN] at hc
    rw [hN, (P.model.boundary.ai9 P.mark).ki8
      _ _ P.i23] at hc
    have hu : (⋃ b, (P.model.boundary.ai9 (P.aia b)).space) =
        (P.model.boundary.ai9 (P.aia false)).space ∪
          (P.model.boundary.ai9 (P.aia true)).space := by
      ext x
      simp only [mem_iUnion, Bool.exists_bool, mem_union]
    rw [hu, union_comm]
    simpa only [C, hN] using hc
  obtain ⟨c, hc, _, lP, j8⟩ := P.acBj O
  refine ⟨C₀, hzero, lW, hfinite, mTJ, mTK, mTL, ?_, c, hc, lP, ?_⟩
  · rw [hcover]
    exact (P.model.boundary.bD4 C₀).isConnected.isPreconnected
  · intro b x
    have hxA : (c b x : P.model.sample → ℝ × V3) ∈ A.space := by
      have hxN : (c b x : P.model.sample → ℝ × V3) ∈
          (A.ai9 (P.aia b)).space := by
        rw [hNb b]
        exact (c b x).property
      have hx := SimplicialComplex.zV (A.bJ4 (P.aia b)) hxN
      exact A.azA.aaN ▸ hx
    change (c b x : P.model.sample → ℝ × V3) ∈ C.space ↔ _
    rw [P.model.boundary.q47 C₀ N, hN, mem_inter_iff]
    exact (and_iff_left hxA).trans (j8 b x)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem acyY
    {E Y X : Type*} [Qb E] [Qb Y]
    {S Q : Set E} {T P : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X}
    (hvalue : ∀ x : S, f x = g (H x))
    (hmark : ∀ x : S, (H x : Y) ∈ P ↔ (x : E) ∈ Q) :
    aQS f S Q = aQS g T P ∧
      aTY f S Q = aTY g T P := by
  let D := kjv H hvalue
  let C := D.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    have aiS : D ⁻¹' {y} = {D.symm y} := by
      ext x
      exact D.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton
  have hC (x : aac f S) :
      C (ConnectedComponents.mk x) = ConnectedComponents.mk (D x) := rfl
  have dWJ : D '' ((Subtype.val : aac f S → E) ⁻¹' Q) =
      (Subtype.val : aac g T → Y) ⁻¹' P := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmark ⟨x, x.property.1⟩).mpr hx
    · intro hy
      refine ⟨D.symm y, ?_, D.apply_symm_apply y⟩
      apply (hmark ⟨D.symm y, (D.symm y).property.1⟩).mp
      change (D (D.symm y) : Y) ∈ P
      rwa [D.apply_symm_apply]
  let A := ConnectedComponents.mk '' ((Subtype.val : aac f S → E) ⁻¹' Q)
  let B := ConnectedComponents.mk '' ((Subtype.val : aac g T → Y) ⁻¹' P)
  have hAB : C '' A = B := by
    change C '' (ConnectedComponents.mk '' _) = ConnectedComponents.mk '' _
    rw [image_image]
    simp only [hC]
    rw [← image_image, dWJ]
  have dtA : C '' Aᶜ = Bᶜ := by
    rw [← hAB]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
      exact hx (C.injective heq ▸ hx')
    · intro hy
      refine ⟨C.symm y, ?_, C.apply_symm_apply y⟩
      intro hx
      exact hy ⟨C.symm y, hx, C.apply_symm_apply y⟩
  change A.ncard = B.ncard ∧ Aᶜ.ncard = Bᶜ.ncard
  exact ⟨by rw [← hAB, C.injective.injOn.ncard_image],
    by rw [← dtA, C.injective.injOn.ncard_image]⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.cwZ
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyx
    {E X ι : Type*} [Qd E] [Qf ℝ E]
    [Qb X]
    {e : ι → Qa X E} {l d : ℝ} {A : Fin 2 → Set P2}
    {B : ∀ k, azb l d (A k)} {j : Fin 2}
    {f₀ : P2 → X} {τ : (P2 × ℝ) → X}
    (D : cwZ (L := 8) (d := 1) e B j f₀ τ)
    (hA : ∀ k, A k ⊆ {p : P2 | -1 < depth 8 p ∧ depth 8 p < 1})
    (aZe : aeD 8 1 ⊆ (B j.rev).outer.inside) :
    ∃ (H : Ann ≃ₜ Cyl) (G : P2 → X) (q : Bool → Circle ≃ₜ Circle),
      H.f8 ∧ e5 e G Ann ∧
      (∀ x : Ann, G x = D.map (H x)) ∧
      (∀ b z, G (ab3 b z) = f₀ (ab3 b (q b z))) ∧
      G '' Ann = D.map '' Cyl ∧
      Nat.card (ConnectedComponents (aac G Ann)) =
        Nat.card (ConnectedComponents (aac D.map Cyl)) ∧
      ∀ Z : Set X,
        (∀ x ∈ Ann, f₀ x ∈ Z ↔ depth 8 x = -1 ∨ depth 8 x = 1) →
        Disjoint (τ '' aeU l d) Z →
        ∀ x : Ann, G x ∈ Z ↔ depth 8 x = -1 ∨ depth 8 x = 1 := by
  obtain ⟨gamma, _, kN, _⟩ := D.q5N hA aZe
  obtain ⟨H, hH, hHv⟩ := egG
  obtain ⟨p, hp⟩ := kiT H dY6
    (fun _ _ hx ↦ hx.1) gamma (fun _ _ ↦
      ⟨fun hx ↦ ⟨(H _).property, (hHv _).trans hx⟩,
        fun hx ↦ (hHv _).symm.trans hx.2⟩)
  obtain ⟨a, ha, hav⟩ := hH
  have hH' : H.f8 := ⟨a, ha, hav⟩
  have acyy := ha
  obtain ⟨K, hK, hKS, _⟩ := acyy
  have aFg : MapsTo a Ann Cyl := by
    intro x hx
    rw [← hav ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hG : e5 e (D.map ∘ a) Ann := by
    simpa only [hKS] using D.dX5.afH K hK
      (by simpa only [hKS] using ha) (fun _ hx ↦ aFg (hKS.subset hx))
  have hGv (x : Ann) : (D.map ∘ a) x = D.map (H x) :=
    congrArg D.map (hav x).symm
  refine ⟨H, D.map ∘ a, fun b ↦ (p b).symm, hH', hG, hGv, ?_, ?_,
    mUi H hGv, ?_⟩
  · intro b z
    rw [hGv]
    have hv := hp b ((p b).symm z)
    rw [(p b).apply_symm_apply] at hv
    rw [hv]
    exact kN b _
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, (hGv ⟨x, hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H.symm ⟨x, hx⟩, (H.symm ⟨x, hx⟩).property, ?_⟩
      rw [hGv, H.apply_symm_apply]
  · intro Z hf₀ hτZ x
    rw [hGv, D.gTH Z hf₀ hτZ, hHv]
end PoincareMT.aY.dO.Annuli.cwZ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => wZ.m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => wZ.depth 8 z = -1 ∨
  wZ.depth 8 z = 1)
variable {U M ι : Type*} [Qd U] [Qf ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ P2} {j : P2 → t.Carrier} {R wS : Set M}
theorem aLz.acxt
    (D : aLz step K₀ A₀ j R wS)
    (aq5 : D.K.space = Ann) (bgg : A₀.space = Rim)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS)) :
    Nonempty (dvF D) := by
  have fq : A₀.space = frontier K₀.space := by
    rw [← D.ayU, aq5, bgg]
    ext x
    exact (PoincareMT.aY.dO.Annuli.bzm x).symm
  apply D.acxq
  intro a b hab hpair W amu haW hW
  by_cases ha : D.projected a ∈ frontier (s.projection ⁻¹' R)
  · have bG7 : (a : P2) ∈ A₀.space := (D.e3c a a.property).mp ha
    exact D.acxu aq5 bgg he hF hopen
      a b hab bG7 hpair amu haW hW
  · have aRV : D.projected a ∈ interior (s.projection ⁻¹' R) := by
      by_contra hn
      exact ha ⟨subset_closure (D.iTT a.property), hn⟩
    exact D.acxv fq hF a b hab hpair aRV
      amu haW hW
end Geometry.aaU
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem qSD
    {X ι E : Type*} [Qb X] [T2Space X]
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d q : Set E} (hd : c8 P2 d q)
    {f : E → X} (hf : e5 e f d) (hfi : InjOn f d)
    {j : V2 → X} (hj : e5 e j Disk) (hji : InjOn j Disk)
    (hsubset : f '' d ⊆ j '' Disk) :
    ∃ u : E → V2, fF u d ∧ InjOn u d ∧
      MapsTo u d Disk ∧ ∀ x ∈ d, j (u x) = f x := by
  classical
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G := hj.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hji x.property y.property h)) |>.isEmbedding.toHomeomorph
  let gr : Disk ≃ₜ (j '' Disk) := G.trans (Homeomorph.setCongr (image_eq_range j Disk).symm)
  have hfr : MapsTo f d (j '' Disk) := fun x hx ↦ hsubset ⟨x, hx, rfl⟩
  let u : E → V2 := fun x ↦ if hx : x ∈ d then gr.symm ⟨f x, hfr hx⟩ else 0
  have aw6 (x : d) : u x = (gr.symm ⟨f x, hfr x.property⟩ : V2) := by
    simp only [u, dif_pos x.property]
  have azI : MapsTo u d Disk := by
    intro x hx
    rw [aw6 ⟨x, hx⟩]
    exact (gr.symm ⟨f x, hfr hx⟩).property
  have hvalue (x : E) (hx : x ∈ d) : j (u x) = f x := by
    rw [aw6 ⟨x, hx⟩]
    exact congrArg Subtype.val (gr.apply_symm_apply ⟨f x, hfr hx⟩)
  have c9V : Qh u d := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (gr.symm.continuous.comp
      (hf.continuousOn.domRestrict.subtype_mk (fun x ↦ hfr x.property)))
    convert h using 1
    funext x
    exact aw6 x
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJd, _⟩, _⟩, _⟩ := hd
  have hu : fF u d := by
    rw [← hJd]
    exact hj.a4T he hji J hJ (c9V.mono hJd.subset)
      (fun _ hx ↦ azI (hJd.subset hx))
      ((hf.restrict_finite J hJ hJd.subset).congr
        (fun x hx ↦ (hvalue x (hJd.subset hx)).symm))
  refine ⟨u, hu, ?_, azI, hvalue⟩
  intro x hx y hy hxy
  apply hfi hx hy
  rw [← hvalue x hx, ← hvalue y hy, hxy]
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
theorem acp2
    {X : Type*} [Qb X] [T2Space X] {A₁ S₁ : Set P2} {L d δ : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (hδ : 0 < δ) (hδd : δ < d)
    (B₁ : azb L d A₁) (f₁ : P2 → X)
    (hS : Qc S₁) (hf : Qh f₁ S₁) (hfi : InjOn f₁ S₁)
    (acqd : closure B₁.outer.inside ⊆ S₁)
    (τ : C3 → X) {Cup S : Set X}
    (hcap : Cup ∩ (f₁ '' S₁) = f₁ '' closure B₁.inner.inside) (hCS : Cup ⊆ S)
    (p8 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
      (v : m9 L d), (v : P2) = aen L (by linarith) ((s : Qe (4 * L)), u) →
        f₁ (B₁.chart v) = τ ((u, u), s))
    (p : Qe (4 * L) × I01 → X)
    (hp : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (t : I01),
      p ((s : Qe (4 * L)), t) = τ ((d - δ * t, d - δ * t), s)) :
    ∃ Z : Set X, IsClosed Z ∧ Disjoint Cup Z ∧ f₁ '' S₁ ⊆ (S ∪ range p) ∪ Z := by
  classical
  obtain ⟨K, hK, hKs⟩ := _root_.dO.c4T hd oT
  have aq5 : Qc (m9 L d) := hKs ▸ K.adC hK
  let : CompactSpace (m9 L d) := isCompact_iff_compactSpace.mp aq5
  let bad : Set P2 := (fun v : m9 L d ↦ (B₁.chart v : P2)) ''
    {v : m9 L d | depth L v ≤ d - δ}
  have hbad : IsClosed bad := by
    have hclosed : IsClosed {v : m9 L d | depth L v ≤ d - δ} :=
      isClosed_le ((f87 L).comp continuous_subtype_val) continuous_const
    exact (hclosed.isCompact.image (continuous_subtype_val.comp B₁.chart.continuous)).isClosed
  let V := B₁.outer.inside \ bad
  have hV : IsOpen V := (B₁.outer.aP6 B₁.aN9 B₁.aOa).sdiff hbad
  have acqe : closure B₁.inner.inside ⊆ V := by
    intro x hx
    refine ⟨B₁.nested hx, ?_⟩
    rintro ⟨v, hv, hcv⟩
    have lgJ : (B₁.chart v : P2) ∈ closure B₁.inner.inside := by
      change (B₁.chart v : P2) = x at hcv
      rwa [hcv]
    have lW : (B₁.chart v : P2) ∈ B₁.inner.boundary ℝ := by
      rw [← B₁.inner.aDc B₁.aGu B₁.aGv, frontier,
        (B₁.inner.aP6 B₁.aGu B₁.aGv).interior_eq]
      exact ⟨lgJ, (B₁.carrier.subset (B₁.chart v).property).2⟩
    have crD := (B₁.beE v).mp lW
    change depth L (v : P2) ≤ d - δ at hv
    linarith
  have bV6 (x : P2) (hx : x ∈ V) :
      x ∈ closure B₁.inner.inside ∨ f₁ x ∈ range p := by
    by_cases hin : x ∈ closure B₁.inner.inside
    · exact Or.inl hin
    have hxA : x ∈ A₁ := B₁.carrier.symm.subset
      ⟨subset_closure hx.1, fun hh ↦ hin (subset_closure hh)⟩
    let v := B₁.chart.symm ⟨x, hxA⟩
    have hcv : (B₁.chart v : P2) = x := congrArg Subtype.val (B₁.chart.apply_symm_apply _)
    have nW : d - δ < depth L (v : P2) := by
      by_contra hh
      exact hx.2 ⟨v, le_of_not_gt hh, hcv⟩
    have j4 : depth L (v : P2) ≤ d := (arO.mp v.property).2
    let t : I01 := ⟨(d - depth L (v : P2)) / δ,
      div_nonneg (sub_nonneg.mpr j4) hδ.le,
      (div_le_one hδ).mpr (by linarith)⟩
    have hdt : d - δ * (t : ℝ) = depth L (v : P2) := by
      dsimp [t]
      field_simp
      ring
    obtain ⟨s, hs, hv⟩ := a4R hd oT v
    have hfv := p8 s hs ⟨depth L v, arO.mp v.property⟩ v hv
    have hpv := hp s hs t
    rw [hdt] at hpv
    refine Or.inr ⟨((s : Qe (4 * L)), t), ?_⟩
    exact hpv.trans (hfv.symm.trans (congrArg f₁ hcv))
  let Z := f₁ '' (S₁ \ V)
  have hZ : IsClosed Z := ((hS.diff hV).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  refine ⟨Z, hZ, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ neN ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hcap.subset ⟨neN, ⟨x, hx.1, rfl⟩⟩
    have hyS := acqd (subset_closure (B₁.nested hy))
    exact hx.2 ((hfi hyS hx.1 hyx) ▸ acqe hy)
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxV : x ∈ V
    · rcases bV6 x hxV with hin | hp'
      · exact Or.inl (Or.inl (hCS (hcap.symm.subset ⟨x, hin, rfl⟩).1))
      · exact Or.inl (Or.inr hp')
    · exact Or.inr ⟨x, ⟨hx, hxV⟩, rfl⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem acjl
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qc R) (he : j3 e R)
    (j : Bool → V2 → X)
    (hj : ∀ b, e5 e (j b) Disk)
    (hi : ∀ b, IsEmbedding (fun z : Disk => j b z))
    (hjR : ∀ b, MapsTo (j b) Disk R)
    (hp : ∀ b, ∀ z : Disk, j b z ∈ frontier R ↔ (z : V2) ∈ Rim)
    (hdis : Disjoint (j false '' Disk) (j true '' Disk))
    (F : Bool → V2 × ℝ → X)
    (hF : ∀ b, e5 e (F b) (Rim ×ˢ I))
    (hFi : ∀ b, InjOn (F b) (Rim ×ˢ I))
    (cW : ∀ b, MapsTo (F b) (Rim ×ˢ I) (frontier R))
    (hcenter : ∀ b, ∀ z ∈ Rim, F b (z,0) = j b z)
    (duP : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (F b '' (Rim ×ˢ Ioo (-1 : ℝ) 1))))
    (radius : Bool → ℝ) (aao : ∀ b, 0 < radius b) :
    ∃ w : ℝ, 0 < w ∧ ∃ P : (b : Bool) → uY e R (j b),
      (∀ b, w / radius b ≤ 1/2) ∧
      Disjoint ((P false).map '' (Disk ×ˢ I)) ((P true).map '' (Disk ×ˢ I)) ∧
      (∀ b, ∀ z ∈ Rim, ∀ t ∈ I, (P b).map (z,t) = F b (z,(w / radius b)*t)) ∧
      ∀ b, ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' ((P b).map '' (Disk ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' ((P b).map '' (Rim ×ˢ Ioo (-v) v))) := by
  have acjm : Qc (j true '' Disk) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hj true).continuousOn
  obtain ⟨a₀,ha₀,rxl,P₀,hP₀,afBb,aEU⟩ :=
    ko9 hR he (hj false) (hi false)
      (hjR false) (hp false) (F false) (hF false) (hFi false) (cW false)
      (hcenter false) (duP false) acjm.isClosed.isOpen_compl
      (fun _ hx hy => disjoint_left.mp hdis hx hy)
  have acjn : Qc (P₀.map '' (Disk ×ˢ I)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn P₀.polyhedral.continuousOn
  have acjo : j true '' Disk ⊆ (P₀.map '' (Disk ×ˢ I))ᶜ := by
    rintro _ hx ⟨z,hz,rfl⟩
    exact hP₀ hz hx
  obtain ⟨a₁,ha₁,afBc,P₁,hP₁,afBd,bkR⟩ :=
    ko9 hR he (hj true) (hi true)
      (hjR true) (hp true) (F true) (hF true) (hFi true) (cW true)
      (hcenter true) (duP true) acjn.isClosed.isOpen_compl acjo
  let a : Bool → ℝ := fun b => if b then a₁ else a₀
  let P : (b : Bool) → uY e R (j b) := Bool.rec P₀ P₁
  have ha : ∀ b, 0 < a b := by intro b; cases b <;> assumption
  have a8q : ∀ b, a b ≤ 1/2 := by intro b; cases b <;> assumption
  have hmark : ∀ b, ∀ z ∈ Rim, ∀ t ∈ I, (P b).map (z,t) = F b (z,a b*t) := by
    intro b; cases b <;> assumption
  have hopen : ∀ b, ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : R → X) ⁻¹' ((P b).map '' (Disk ×ˢ Ioo (-v) v))) ∧
      IsOpen ((Subtype.val : frontier R → X) ⁻¹' ((P b).map '' (Rim ×ˢ Ioo (-v) v))) := by
    intro b; cases b <;> assumption
  have acjp : Disjoint ((P false).map '' (Disk ×ˢ I)) ((P true).map '' (Disk ×ˢ I)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨z,hz,rfl⟩
    exact hP₁ hz hx
  let w := min (radius false*a₀) (radius true*a₁) / 2
  have hmin : 0 < min (radius false*a₀) (radius true*a₁) :=
    lt_min (mul_pos (aao false) ha₀) (mul_pos (aao true) ha₁)
  have hw : 0 < w := div_pos hmin (by norm_num)
  have hwa (b : Bool) : w ≤ radius b*a b := by
    have dRv : w ≤ min (radius false*a₀) (radius true*a₁) := by dsimp [w]; linarith
    cases b
    · exact dRv.trans (min_le_left _ _)
    · exact dRv.trans (min_le_right _ _)
  have hquot (b : Bool) : w / radius b ≤ a b :=
    (div_le_iff₀ (aao b)).mpr (by simpa only [mul_comm] using hwa b)
  have hex (b : Bool) := acjj
    (P b) (F b) (ha b) (div_pos hw (aao b)) (hquot b)
    (U := univ) (fun _ _ => mem_univ _) (hmark b) (hopen b)
  choose Q hQ hQU a1B dWo dWd using hex
  refine ⟨w,hw,Q,fun b => (hquot b).trans (a8q b),
    acjp.mono (a1B false) (a1B true),dWo,dWd⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "I" => Icc (-1 : ℝ) 1
private instance : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
theorem ach6
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (he : j3 e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L z)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = aFE (z, a * t)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v))) := by
  let : CompactSpace T := a4X.symm.compactSpace
  let : T2Space T := a4X.isEmbedding.t2Space
  have hR : Qc R := (isCompact_closedBall (0 : V2) 1).prod isCompact_univ
  have hcenter (z : V2) (hz : z ∈ Q) : aFE (z, 0) = j z :=
    (ab0Y z).trans (lW z hz).symm
  exact ko9 hR he hj hemb hDR kZ
    aFE (rpW hd phi jw F)
    m9t i0g hcenter
    rqa hU hDU
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
private theorem acF1 {S T : Set X0} (h : S = T)
    (x : S) (y : T) (hxy : (x : X0) = y)
    (hnt : Nontrivial (Qg S x))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    Nontrivial (Qg T y) ∧ Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X0)) y) := by
  subst T
  have heq : x = y := Subtype.ext hxy
  subst y
  exact ⟨hnt, hinj⟩
private theorem acF2
    {B F S : Set X0} (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (hS : IsConnected S) (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S) (x : S) :
    connectedComponentIn (B ∪ F) x = S := by
  have hx : (x : X0) ∈ B ∪ F := Or.inr (hSF x.property)
  have hC := isConnected_connectedComponentIn_iff.mpr hx
  have hCF : connectedComponentIn (B ∪ F) x ⊆ F := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC.isPreconnected
      B F hB hF (connectedComponentIn_subset _ _) (by
        rw [disjoint_iff_inter_eq_empty.mp hBF, inter_empty]) with hb | hf
    · exact False.elim (disjoint_left.mp hBF (hb (mem_connectedComponentIn hx))
        (hSF x.property))
    · exact hf
  apply Subset.antisymm
  · exact (hC.isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hx) hCF).trans (xO x x.property).subset
  · exact hS.isPreconnected.subset_connectedComponentIn x.property
      (hSF.trans subset_union_right)
open Classical in
theorem arQ.acF3
    {ι : Type*} (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {D N B F : Set X0} (he : j3 e D) (hD : Qc D)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier D = B ∪ F)
    (M : arQ e N F) (i : Fin M.count)
    (x : M.components i) (hnt : Nontrivial (Qg (M.components i) x))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(M.components i, X0)) x)) :
    (M.complex.abX (M.pick i)).aiu = 0 := by
  have hx : (x : X0) ∈ frontier D := cW.symm ▸ Or.inr ((M.component i).2.2.1 x.property)
  have xO : connectedComponentIn (frontier D) x = M.components i := by
    rw [cW]
    exact acF2 hB hF hBF (M.component i).2.1
      (M.component i).2.2.1 (M.component i).2.2.2 x
  obtain ⟨ejO, hinj'⟩ := acF1 xO.symm x
    ⟨x, mem_connectedComponentIn hx⟩ rfl hnt hinj
  obtain ⟨s, phi, J, g, H, _, aDI, hJ, f7Q, _, hH, yQ, hzero⟩ :=
    he.acF4 e hcover lV hD x hx ejO hinj'
  have himage : g '' J.space = connectedComponentIn (frontier D) x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hH ⟨z, hz⟩) ▸ (H ⟨z, hz⟩).property
    · intro hy
      obtain ⟨z, hz⟩ := H.surjective ⟨y, hy⟩
      exact ⟨z, z.property, (hH z).symm.trans (congrArg Subtype.val hz)⟩
  have bfy : InjOn phi (connectedComponentIn (frontier D) x) := by
    intro y hy z hz heq
    obtain ⟨a, ha, rfl⟩ := himage.symm.subset hy
    obtain ⟨b, hb, rfl⟩ := himage.symm.subset hz
    rw [yQ a ha, yQ b hb] at heq
    exact congrArg g heq
  let A := M.complex.abX (M.pick i)
  have hA : A.faces.Finite := M.finite.subset (M.complex.aqj _)
  have hsub : A.space ⊆ M.complex.space :=
    SimplicialComplex.zV (M.complex.aqj _)
  have aCz := km2 A J hA hJ
    (fun t ht => M.dimension t (M.complex.aqj _ ht)) f7Q
    M.map g phi (M.pl.restrict_finite A hA hsub) (M.injective.mono hsub)
    ((M.images i).symm.trans xO.symm) himage aDI bfy yQ
  exact aCz.trans hzero
theorem arQ.ab27
    {ι : Type*} (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {D N B F : Set X0} (he : j3 e D) (hD : Qc D)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier D = B ∪ F)
    (M : arQ e N F) (i : Fin M.count)
    (x : M.components i) (hnt : Nontrivial (Qg (M.components i) x))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(M.components i, X0)) x)) :
    M.residual i = 2 :=
  M.acF5 i
    (M.acF3 e hcover lV he hD hB hF hBF cW i x hnt hinj)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "X0" => lY (Fin 0) (Fin 3) afV
open Classical in
theorem j3.acGd
    {ι : Type*} (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {N : Set X0} (he : j3 e N) (hN : Qc N)
    (x : X0) (hx : x ∈ frontier N)
    (hnt : Nontrivial (Qg (_root_.connectedComponentIn (frontier N) x)
      ⟨x, mem_connectedComponentIn hx⟩))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(_root_.connectedComponentIn (frontier N) x, X0)) ⟨x, mem_connectedComponentIn hx⟩)) :
    ∃ (s : Finset N) (phi : X0 → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X0)
      (H : J.space ≃ₜ _root_.connectedComponentIn (frontier N) x),
      Continuous phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ IsConnected J.space ∧ J.aiu = 0 ∧
      (∀ t ∈ J.faces, ∃ u ∈ J.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ J.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ J.vertices, IsConnected (J.aaQ {p}).space) ∧
      e5 e g J.space ∧
      (∀ z : J.space, (H z : X0) = g z) ∧
      (∀ z ∈ J.space, phi (g z) = z) ∧
      ∃ (number : J.vertices ↪ ℕ)
        (sigma : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
        ∀ t u : Triangle J.lJ.toPreAbstractSimplicialComplex,
          t ≠ u → ∀ a : Edge J.lJ.toPreAbstractSimplicialComplex,
          a.val ⊆ t.val → a.val ⊆ u.val →
          (sigma t + aqM number t.val a.val) +
            (sigma u + aqM number u.val a.val) = 1 := by
  obtain ⟨s, phi, J, g, H, jw, aDI, hJ, hconn, hpure, k9, abz,
    abw, hH, yQ, number, sigma, hcancel⟩ :=
    he.rER e hcover lV hN x hx
  let b : _root_.connectedComponentIn (frontier N) x := ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨_, _, ejO, hinj'⟩ :=
    rEQ g H hH b hnt hinj
  let : Nontrivial (Qg J.space (H.symm b)) := ejO
  let f := (nij
    (fy3 g H hH (H.symm b))).comp
      (FundamentalGroup.map (fy3 g H hH) (H.symm b))
  have hf : Function.Injective f :=
    (rES _).comp hinj'
  have hzero := nee
    J hJ hpure hconn (by intro v hv; convert! abz v hv) k9 number sigma
      (by intro t u htu a hat hau; convert! hcancel t u htu a hat hau) (H.symm b) f hf
  exact ⟨s, phi, J, g, H, jw, aDI, hJ, hconn, hzero, hpure, k9, abz,
    abw, hH, yQ, number, sigma, hcancel⟩
open Classical in
theorem j3.rAC
    {ι : Type*} (e : ι → Qa X0 V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {N : Set X0} (he : j3 e N) (hN : Qc N)
    (x : X0) (hx : x ∈ frontier N)
    (hnt : Nontrivial (Qg (_root_.connectedComponentIn (frontier N) x)
      ⟨x, mem_connectedComponentIn hx⟩))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(_root_.connectedComponentIn (frontier N) x, X0)) ⟨x, mem_connectedComponentIn hx⟩)) :
    ∃ (s : Finset N) (phi : X0 → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X0)
      (H : J.space ≃ₜ _root_.connectedComponentIn (frontier N) x),
      Continuous phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ e5 e g J.space ∧
      (∀ z : J.space, (H z : X0) = g z) ∧
      (∀ z ∈ J.space, phi (g z) = z) ∧
      Nonempty (aqa.aGT 64 J) := by
  obtain ⟨s, phi, J, g, H, jw, aDI, hJ, hconn, hzero, hpure, k9, abz,
    abw, hH, yQ, number, sigma, hcancel⟩ :=
    he.acGd e hcover lV hN x hx hnt hinj
  exact ⟨s, phi, J, g, H, jw, aDI, hJ, abw, hH, yQ,
    ash.acC0
      J hJ hconn hpure k9 abz hzero number sigma hcancel⟩
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "T0" => C0 × C0
end PoincareMT.aY
end
