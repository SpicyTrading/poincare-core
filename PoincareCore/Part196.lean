/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part185
local notation:max "Qa" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : ConnectedSpace S1 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
theorem qAi
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a < b)
    (l7 : ∀ p : S2, h p ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (p : S2) (hp : h p ∈ Icc a b) :
    ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (a - δ) (b + δ) ∧
      ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (a - δ) (b + δ) → h (F (q, t)) = t) ∧
      F '' (univ ×ˢ Icc a b) = connectedComponentIn (h ⁻¹' Icc a b) p ∧
      p ∈ F '' (univ ×ˢ Icc a b) := by
  have acR : ∃ y : S2, h y = a ∧
      p ∈ connectedComponentIn (h ⁻¹' Icc a b) y := by
    by_cases hpa : h p = a
    · exact ⟨p, hpa, mem_connectedComponentIn hp⟩
    have hap : a < h p := lt_of_le_of_ne hp.1 (Ne.symm hpa)
    have muV : ∀ q : S2, -h q ∈ Icc (-h p) (-a) →
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => -h y) q ≠ 0 := by
      intro q hq hn
      apply l7 q (show h q ∈ Icc a b from
        ⟨by linarith [hq.2], by linarith [hq.1, hp.2]⟩)
      change mfderiv (𝓡 2) 𝓘(Real, Real) (-h) q = 0 at hn
      simpa only [mfderiv_neg, neg_eq_zero] using hn
    obtain ⟨ε, hε, G, hGs, hG, _, ju, hstart, _⟩ :=
      iIH hh.neg
        (neg_lt_neg hap) muV p rfl
    obtain ⟨q₀⟩ := (inferInstance : Nonempty S1)
    let K := G '' (univ ×ˢ Icc (-h p) (-a))
    have hsub : univ ×ˢ Icc (-h p) (-a) ⊆ G.source := by
      rintro ⟨q, t⟩ ⟨_, ht⟩
      rw [hGs]
      exact ⟨mem_univ _, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hK : IsPreconnected K :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (G.continuousOn.mono hsub)
    have dON : K ⊆ h ⁻¹' Icc a b := by
      rintro z ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have hqt := ju q t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      change -h (G (q, t)) = t at hqt
      constructor <;> linarith [ht.1, ht.2, hp.2]
    have hpK : p ∈ K := by
      have zWM : p ∈ range (fun q : S1 => G (q, -h p)) := by
        rw [hstart]
        exact mem_connectedComponentIn rfl
      obtain ⟨q, hqp⟩ := zWM
      exact ⟨(q, -h p), ⟨mem_univ _, le_rfl, (neg_le_neg hp.1)⟩, hqp⟩
    let y := G (q₀, -a)
    have hyK : y ∈ K := ⟨(q₀, -a), ⟨mem_univ _, neg_le_neg hp.1, le_rfl⟩, rfl⟩
    refine ⟨y, ?_, hK.subset_connectedComponentIn hyK dON hpK⟩
    have hy := ju q₀ (-a) ⟨by linarith, by linarith⟩
    change -h y = -a at hy
    linarith
  obtain ⟨y, hy, hpy⟩ := acR
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, _, sW⟩ :=
    iIH hh hab l7 y hy
  have qAo : F '' (univ ×ˢ Icc a b) =
      connectedComponentIn (h ⁻¹' Icc a b) p :=
    sW.trans (connectedComponentIn_eq hpy)
  exact ⟨δ, hδ, F, hFs, hF, hFi, ju, qAo,
    qAo ▸ mem_connectedComponentIn hp⟩
end Poincare.Manifold.kG
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] {R D : Set E} {b : Cube ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
  {C : cdk T c}
structure abG6
    (F : fxA C) (s : Finset E) where
  endpoint : Bool → E
  distinct : endpoint false ≠ endpoint true
  base : c8 ℝ (T.apH s) {endpoint false, endpoint true}
  fwT : T.ak6 s ∩ D = {endpoint false, endpoint true}
  fiber : Bool → ℝ → E
  afd : ∀ i, fF (fiber i) I
  injective : ∀ i, InjOn (fiber i) I
  central : ∀ i, fiber i 0 = endpoint i
  image_subset : ∀ i, fiber i '' I ⊆ T.ak6 s
  disjoint : Disjoint (fiber false '' I) (fiber true '' I)
  positive : ∀ i, ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
    0 ≤ C.labels.height p (fiber i t) ↔ 0 ≤ t
  negative : ∀ i, ∀ p : T.disk.vertices, (p : E) ∈ s → ∀ t ∈ I,
    C.labels.height p (fiber i t) ≤ 0 ↔ t ≤ 0
  coface : ∀ t ∈ T.disk.faces, t.card = 3 → s ⊆ t →
    ∃ i, endpoint i = t.centroid ℝ id ∧ EqOn (fiber i) (F.map t) I
  boundary : s ∈ T.boundary.faces → ∃ i, endpoint i = s.centroid ℝ id ∧
    fiber i '' I = T.ad3 s ∩ frontier R
variable [FiniteDimensional ℝ E]
private theorem iWN
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2)
    {x y : E} (hxy : x ≠ y) (hx : x ∈ T.ak6 s ∩ D)
    (hy : y ∈ T.ak6 s ∩ D) :
    c8 ℝ (T.apH s) {x, y} ∧
      T.ak6 s ∩ D = {x, y} := by
  obtain ⟨a, z, _, hB, hQ⟩ := T.gbp kZ hs hcard
  have hx' := hQ.subset hx
  have hy' := hQ.subset hy
  have he : ({x, y} : Set E) = {a, z} := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact False.elim (hxy rfl)
    · rfl
    · exact pair_comm _ _
    · exact False.elim (hxy rfl)
  exact ⟨he.symm ▸ hB, hQ.trans he.symm⟩
theorem fxA.iWJ
    (F : fxA C) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2) :
    Nonempty (abG6 F s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  have htri {t : Finset E} (ht : t ∈ T.disk.faces) (htc : t.card = 3) (hst : s ⊆ t) :
      T.ad3 t ⊆ T.ak6 s := by
    apply T.eiS hs ht
    refine hst.ssubset_of_ne ?_
    intro he
    have hc := congrArg Finset.card he
    omega
  have hcenter {t : Finset E} (ht : t ∈ T.disk.faces) (htc : t.card = 3)
      (hst : s ⊆ t) : t.centroid ℝ id ∈ T.ak6 s ∩ D := by
    have hx := (T.duR ht htc).symm.subset
      (show t.centroid ℝ id ∈ ({t.centroid ℝ id} : Set E) from rfl)
    exact ⟨htri ht htc hst hx.1, hx.2⟩
  have lU {t : Finset E} (ht : t ∈ T.disk.faces) (htc : t.card = 3) :
      T.ad3 t ⊆ interior R :=
    inter_subset_left.trans
      (T.e4m ht (T.ei5 kZ ht htc))
  by_cases hsF : s ∈ T.boundary.faces
  · have fq : convexHull ℝ (s : Set E) ⊆ frontier R :=
      (T.boundary.convexHull_subset_space hsF).trans T.bh4.subset
    obtain ⟨t, ht, hst, htc, hunique⟩ :=
      T.riz kZ hs hcard fq
    obtain ⟨B, hB, hiB, cUu, h0B, cAe, gbq⟩ :=
      C.iWH h3 kZ hs hcard hsF
    have hcs : s.centroid ℝ id ∈ T.apH s ∩ frontier R :=
      (T.duT kZ hs hcard hsF).symm.subset rfl
    have iWP : s.centroid ℝ id ∈ T.ak6 s ∩ D :=
      ⟨Or.inr ⟨hcs.1.1.1, hcs.2⟩, hcs.1.2⟩
    have hne : s.centroid ℝ id ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : T.disk.faces) = ⟨t, ht⟩ := T.disk.aGt he
      have hc := congrArg (fun a : T.disk.faces => a.val.card) heq
      change s.card = t.card at hc
      omega
    obtain ⟨hbase, lW⟩ := iWN kZ hs hcard hne
      iWP (hcenter ht htc hst)
    let a : Bool → E := fun i => if i then t.centroid ℝ id else s.centroid ℝ id
    let g : Bool → ℝ → E := fun i => if i then F.map t else B
    refine ⟨⟨a, hne, hbase, lW, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact hB
      · exact F.afd t ht htc
    · intro i
      cases i
      · exact hiB
      · exact F.injective t ht htc
    · intro i
      cases i
      · exact h0B
      · exact F.central t ht htc
    · intro i
      cases i
      · intro x hx
        have hxF := cUu.subset hx
        exact Or.inr ⟨hxF.1.1, hxF.2⟩
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
    · change Disjoint (B '' I) (F.map t '' I)
      rw [cUu, F.image_eq t ht htc]
      exact disjoint_left.mpr (fun x hx hy => hx.2.2 (lU ht htc hy))
    · intro i p hp r hr
      cases i
      · exact cAe p hp r hr
      · exact F.positive t ht htc p (hst hp) r hr
    · intro i p hp r hr
      cases i
      · exact gbq p hp r hr
      · exact F.negative t ht htc p (hst hp) r hr
    · intro u hu huc hsu
      have he := hunique u hu hsu huc
      subst u
      exact ⟨true, rfl, fun _ _ => rfl⟩
    · intro _
      exact ⟨false, rfl, cUu⟩
  · have bYT := T.e4m hs hsF
    have hcs : s.centroid ℝ id ∈ (T.ambient.m6 s).space :=
      (T.ambient.m6 s).vertices_subset_space
        (T.ambient.blJ (T.aQa hs))
    have nZ : (convexHull ℝ (s : Set E) ∩ interior R).Nonempty :=
      ⟨s.centroid ℝ id, s.centroid_mem_convexHull (T.disk.nonempty_of_mem_faces hs), bYT hcs⟩
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
      T.riA kZ hs hcard nZ
    have hne : t.centroid ℝ id ≠ u.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : T.disk.faces) = ⟨u, hu⟩ := T.disk.aGt he
      exact htu (congrArg Subtype.val heq)
    obtain ⟨hbase, lW⟩ := iWN kZ hs hcard hne
      (hcenter ht htc hst) (hcenter hu huc hsu)
    have iWR : t ∪ u ∉ T.disk.faces := by
      intro n8
      have aq1 := T.cE2 n8
      have het : t = t ∪ u := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have heu : u = t ∪ u := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact htu (het.trans heu.symm)
    have hdis : Disjoint (T.ad3 t) (T.ad3 u) := by
      apply disjoint_iff_inter_eq_empty.mpr
      rw [T.duU]
      apply T.gbY
        ((T.disk.nonempty_of_mem_faces ht).mono Finset.subset_union_left) ?_ iWR
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact T.disk.ala ht hx
      · exact T.disk.ala hu hx
    let a : Bool → E := fun i => if i then u.centroid ℝ id else t.centroid ℝ id
    let g : Bool → ℝ → E := fun i => if i then F.map u else F.map t
    refine ⟨⟨a, hne, hbase, lW, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact F.afd t ht htc
      · exact F.afd u hu huc
    · intro i
      cases i
      · exact F.injective t ht htc
      · exact F.injective u hu huc
    · intro i
      cases i
      · exact F.central t ht htc
      · exact F.central u hu huc
    · intro i
      cases i
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
      · exact (F.image_eq u hu huc).subset.trans (htri hu huc hsu)
    · change Disjoint (F.map t '' I) (F.map u '' I)
      rwa [F.image_eq t ht htc, F.image_eq u hu huc]
    · intro i p hp r hr
      cases i
      · exact F.positive t ht htc p (hst hp) r hr
      · exact F.positive u hu huc p (hsu hp) r hr
    · intro i p hp r hr
      cases i
      · exact F.negative t ht htc p (hst hp) r hr
      · exact F.negative u hu huc p (hsu hp) r hr
    · intro v hv hvc hsv
      rcases k9 v hv hsv hvc with rfl | rfl
      · exact ⟨false, rfl, fun _ _ => rfl⟩
      · exact ⟨true, rfl, fun _ _ => rfl⟩
    · exact fun h => False.elim (hsF h)
end PoincareMT.aY.afP
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] (V2 × ℝ)}
  {C : cdk T c}
theorem dZV.iWW
    (P : dZV T C)
    (F : ∀ p : T.disk.vertices, knk P p) :
    Nonempty (iYa T) := by
  classical
  choose H hH hcenter kH kZ using fun p => (F p).iW0
  choose f hf hvalue using hH
  have hinj (p : T.disk.vertices) : InjOn (f p) (T.aV1 p ×ˢ I) := by
    intro x hx y hy he
    have hxy : H p ⟨x, hx⟩ = H p ⟨y, hy⟩ :=
      Subtype.ext ((hvalue p ⟨x, hx⟩).trans (he.trans (hvalue p ⟨y, hy⟩).symm))
    exact congrArg Subtype.val ((H p).injective hxy)
  have himage (p : T.disk.vertices) :
      f p '' (T.aV1 p ×ˢ I) = T.ad3 {(p : E)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hvalue p ⟨y, hy⟩]
      exact (H p ⟨y, hy⟩).property
    · intro hx
      let y := (H p).symm ⟨x, hx⟩
      refine ⟨y, y.property, ?_⟩
      rw [← hvalue p y]
      exact congrArg Subtype.val ((H p).apply_symm_apply ⟨x, hx⟩)
  have aas (p : T.disk.vertices) {s : Finset E} (hs : s ∈ T.disk.faces)
      (hcard : s.card = 2) (hps : (p : E) ∈ s)
      (x : E × ℝ) (hx : x ∈ T.apH s ×ˢ I) : f p x = P.map s x := by
    have hxq : x ∈ (T.ak6 {(p : E)} ∩ D) ×ˢ I :=
      ⟨(T.abGn p hs hcard hps).1 hx.1, hx.2⟩
    have hxB : x ∈ T.aV1 p ×ˢ I :=
      ⟨(T.duV p).1 hxq.1, hx.2⟩
    exact (hvalue p ⟨x, hxB⟩).symm.trans
      ((kH p x hxq).trans ((F p).fwX s hs (hcard.ge) hps x hx))
  have hbase (p : T.disk.vertices) :
      T.aV1 p = T.ad3 {(p : E)} ∩ D := by
    let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
    exact (T.kng {(p : E)}).symm
  have aqI (p q : T.disk.vertices) :
      T.aV1 p ∩ T.aV1 q = T.apH {(p : E), (q : E)} ∧
      T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} =
        T.ad3 {(p : E), (q : E)} := by
    have he : T.ad3 {(p : E)} ∩ T.ad3 {(q : E)} =
        T.ad3 {(p : E), (q : E)} := by
      simpa only [Finset.singleton_union] using T.duU {(p : E)} {(q : E)}
    refine ⟨?_, he⟩
    rw [hbase p, hbase q]
    change (T.ad3 {(p : E)} ∩ D) ∩ (T.ad3 {(q : E)} ∩ D) =
      T.ad3 {(p : E), (q : E)} ∩ D
    rw [← he]
    ext x
    simp only [mem_inter_iff]
    tauto
  have hempty (p q : T.disk.vertices)
      (hs : ({(p : E), (q : E)} : Finset E) ∉ T.disk.faces) :
      T.ad3 {(p : E), (q : E)} = ∅ := by
    apply T.gbY
      ⟨p, Finset.mem_insert_self _ _⟩ ?_ hs
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact p.property
    · exact q.property
  refine ⟨{
    map := f
    afd := hf
    injective := hinj
    image_eq := himage
    central := ?_
    proper := ?_
    agrees := ?_
    cEu := ?_ }⟩
  · intro p x hx
    exact (hvalue p ⟨(x, 0), ⟨hx, by norm_num⟩⟩).symm.trans (hcenter p x hx)
  · intro p x hx
    rw [← hvalue p ⟨x, hx⟩]
    exact kZ p ⟨x, hx⟩
  · intro p q x hx
    by_cases hpq : p = q
    · subst q
      rfl
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ T.disk.faces
    · have hxs : x ∈ T.apH {(p : E), (q : E)} ×ˢ I :=
        ⟨(aqI p q).1.subset hx.1, hx.2⟩
      exact (aas p hs hcard (Finset.mem_insert_self _ _) x hxs).trans
        (aas q hs hcard (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) x hxs).symm
    · have hxs := (aqI p q).1.subset hx.1
      have hxN : x.1 ∈ T.ad3 {(p : E), (q : E)} := hxs.1
      rw [hempty p q hs] at hxN
      exact False.elim hxN
  · intro p q
    by_cases hpq : p = q
    · subst q
      simpa only [inter_self] using himage p
    have hpq' : (p : E) ≠ (q : E) := fun he => hpq (Subtype.ext he)
    have hcard : ({(p : E), (q : E)} : Finset E).card = 2 := Finset.card_pair hpq'
    rw [(aqI p q).1, (aqI p q).2]
    by_cases hs : ({(p : E), (q : E)} : Finset E) ∈ T.disk.faces
    · rw [← P.image_eq _ hs hcard.ge]
      exact image_congr (fun x hx => aas p hs hcard (Finset.mem_insert_self _ _) x hx)
    · have iW1 : T.apH {(p : E), (q : E)} = ∅ := by
        change T.ad3 {(p : E), (q : E)} ∩ D = ∅
        rw [hempty p q hs, empty_inter]
      rw [iW1, empty_prod, image_empty, hempty p q hs]
theorem dZV.e3Z
    (P : dZV T C)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1) :
    Nonempty (iYa T) := by
  classical
  exact P.iWW
    (fun p => Classical.choice (P.f7X kZ p))
end PoincareMT.aY.afP
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem abKH {D S : Set V3}
    (hD : IsCompact D) (cW : frontier D = S) (hp : aPk V3 D S) :
    IsConnected (interior D) ∧ closure (interior D) = D := by
  obtain ⟨_, e, heb⟩ := hp
  have hiff (x : D) : (x : V3) ∈ interior D ↔ (e x : V3) ∈ ball (0 : V3) 1 := by
    rw [← self_sdiff_frontier D, cW, mem_ball_zero_iff]
    change ((x : V3) ∈ D ∧ (x : V3) ∉ S) ↔ ‖(e x : V3)‖ < 1
    have hle := mem_closedBall_zero_iff.mp (e x).property
    simp only [x.property, true_and]
    rw [heb x, mem_sphere_zero_iff_norm]
    exact ⟨fun h => lt_of_le_of_ne hle h, fun h => ne_of_lt h⟩
  let q : interior D ≃ₜ ball (0 : V3) 1 :=
    e.aqz interior_subset ball_subset_closedBall hiff
  have hconn : IsConnected (interior D) := by
    let : ConnectedSpace (ball (0 : V3) 1) := isConnected_iff_connectedSpace.mp
      ((convex_ball (0 : V3) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩)
    let : ConnectedSpace (interior D) := q.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  let I : Set (closedBall (0 : V3) 1) := Subtype.val ⁻¹' ball (0 : V3) 1
  have e0o : (Subtype.val : closedBall (0 : V3) 1 → V3) '' I = ball (0 : V3) 1 :=
    image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩)
  have e0p : closure I = univ := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, e0o,
      closure_ball (0 : V3) one_ne_zero]
    ext x
    simp only [mem_preimage, x.property, mem_univ]
  let g : closedBall (0 : V3) 1 → V3 := fun y => e.symm y
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = interior D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : V3) ∈ ball (0 : V3) 1 := hy
      exact (hiff (e.symm y)).mpr (by simpa only [e.apply_symm_apply] using hy')
    · intro hx
      refine ⟨e ⟨x, interior_subset hx⟩, (hiff _).mp hx, ?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨hconn, Subset.antisymm (closure_minimal interior_subset hD.isClosed) ?_⟩
  intro x hx
  have him : x ∈ g '' closure I := by
    rw [e0p]
    exact ⟨e ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.symm_apply_apply _)⟩
  rw [← hgI]
  exact image_closure_subset_closure_image hg him
private theorem rkj {D : Set V3} (hD : IsClosed D)
    (hreg : closure (interior D) = D) {x : V3} (hx : x ∈ frontier D)
    (B : Qa V3 V3) (hxB : x ∈ B.source)
    (ell : V3 →ᴬ[ℝ] ℝ)
    (cW : ∀ y ∈ B.source, y ∈ frontier D ↔ ell (B y) = 0)
    (kH : ∀ y ∈ interior D, y ∈ B.source → 0 < ell (B y)) :
    ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧ U ⊆ B.source ∧
      ∀ y ∈ U, 0 ≤ ell (B y) → y ∈ D := by
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp B.open_target (B x) (B.map_source hxB)
  let U := B.source ∩ B ⁻¹' ball (B x) r
  have hU : IsOpen U :=
    B.continuousOn_toFun.isOpen_inter_preimage B.open_source isOpen_ball
  have hxU : x ∈ U := ⟨hxB, mem_ball_self hr⟩
  have an3 : x ∈ closure (interior D) := hreg.symm ▸ hD.frontier_subset hx
  obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.mp an3 U hU hxU
  let P := ball (B x) r ∩ {w | 0 < ell w}
  have iMv : Convex ℝ P := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).affine_preimage ell.toAffineMap)
  have bFN : P ⊆ B.target := inter_subset_left.trans hrB
  have himage : IsPreconnected (B.symm '' P) := iMv.isPreconnected.image B.symm
    (B.continuousOn_invFun.mono bFN)
  have kO : Disjoint (frontier (interior D)) (B.symm '' P) := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨w, hw, rfl⟩
    have hzero := (cW _ (B.map_target (bFN hw))).mp
      (frontier_interior_subset hy)
    rw [B.right_inv (bFN hw)] at hzero
    exact (ne_of_gt hw.2) hzero
  have nZ : ((B.symm '' P) ∩ interior D).Nonempty := by
    refine ⟨z, ⟨B z, ⟨hzU.2, kH z hzD hzU.1⟩, B.left_inv hzU.1⟩, hzD⟩
  have hsub := himage.aTT isOpen_interior kO nZ
  refine ⟨U, hU, hxU, inter_subset_left, ?_⟩
  intro y hy hle
  rcases lt_or_eq_of_le hle with hpos | hzero
  · exact interior_subset (hsub ⟨B y, ⟨hy.2, hpos⟩, B.left_inv hy.1⟩)
  · exact hD.frontier_subset ((cW y hy.1).mpr hzero.symm)
private theorem abKI {K D : Set V3}
    (hK : IsCompact K) (hD : IsCompact D) (cW : frontier D = frontier K)
    (hconn : IsConnected (interior D)) (hreg : closure (interior D) = D)
    (kF : ∀ x ∈ frontier K,
      ∃ B : Qa V3 V3, x ∈ B.source ∧
        B x 0 = 0 ∧ ∀ y ∈ B.source, y ∈ K ↔ 0 ≤ B y 0) : D = K := by
  let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 3)).toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have h : ell.toAffineMap.linear (fun _ => 1) = 1 := rfl
    rw [hz] at h
    norm_num at h
  have kO : Disjoint (frontier (interior K)) (interior D) := by
    apply Set.disjoint_left.mpr
    intro x hxK hxD
    have hx : x ∈ frontier D := cW.symm ▸ frontier_interior_subset hxK
    exact hx.2 hxD
  rcases hconn.isPreconnected.e0n isOpen_interior kO
      with hin | hout
  · have hDK : D ⊆ K := by
      rw [← hreg]
      exact closure_minimal (hin.trans interior_subset) hK.isClosed
    have hf : frontier (K \ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxK : x ∈ frontier K := by
        rcases frontier_inter_subset K Dᶜ hx with hx | hx
        · exact hx.1
        · exact cW ▸ (show x ∈ frontier D from by
            simpa only [frontier_compl] using hx.2)
      obtain ⟨B, hxB, _, eaK⟩ := kF x hxK
      have himage := B.aN7 ell hell eaK
      obtain ⟨U, hU, hxU, hUB, aAc⟩ := rkj hD.isClosed hreg
        (cW.symm ▸ hxK) B hxB ell
        (fun y hy => by rw [cW]; exact (himage.apply_mem_iff hy).symm) (by
          intro y hy hyB
          have hle : 0 ≤ ell (B y) := (eaK y hyB).mp (interior_subset (hin hy))
          have hne : ell (B y) ≠ 0 := by
            intro hz
            have hyf := (himage.apply_mem_iff hyB).mp hz
            exact hyf.2 (hin hy)
          exact lt_of_le_of_ne hle (Ne.symm hne))
      obtain ⟨y, hyU, rkk⟩ := mem_closure_iff.mp hx.1 U hU hxU
      exact rkk.2 (aAc y hyU ((eaK y (hUB hyU)).mp rkk.1))
    have hempty : K \ D = ∅ := by
      by_contra hne
      have hall := (isClopen_iff_frontier_eq_empty.mpr hf).eq_univ
        (Set.nonempty_iff_ne_empty.mpr hne)
      exact NormedSpace.unbounded_univ ℝ V3
        (hall ▸ hK.isBounded.subset sdiff_subset)
    exact Subset.antisymm hDK (sdiff_eq_empty.mp hempty)
  · have abKJ : interior D ⊆ Kᶜ := by
      intro x hx hxK
      by_cases aga : x ∈ interior K
      · exact hout hx (subset_closure aga)
      · have hxf : x ∈ frontier K := ⟨hK.isClosed.closure_eq.symm ▸ hxK, aga⟩
        exact (cW.symm ▸ hxf).2 hx
    have hf : frontier (K ∪ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxK : x ∈ frontier K := by
        rcases frontier_union_subset K D hx with hx | hx
        · exact hx.1
        · exact cW ▸ hx.2
      obtain ⟨B, hxB, _, eaK⟩ := kF x hxK
      have himage := B.aN7 ell hell eaK
      obtain ⟨U, hU, hxU, hUB, aAc⟩ := rkj hD.isClosed hreg
        (cW.symm ▸ hxK) B hxB (-ell)
        (fun y hy => by
          rw [cW]
          change y ∈ frontier K ↔ -(ell (B y)) = 0
          rw [neg_eq_zero]
          exact (himage.apply_mem_iff hy).symm) (by
          intro y hy hyB
          have hnot : ¬ 0 ≤ ell (B y) := fun h => abKJ hy ((eaK y hyB).mpr h)
          change 0 < -ell (B y)
          exact neg_pos.mpr (not_le.mp hnot))
      have hsub : U ⊆ K ∪ D := by
        intro y hy
        by_cases hle : 0 ≤ ell (B y)
        · exact Or.inl ((eaK y (hUB hy)).mpr hle)
        · exact Or.inr (aAc y hy (by
            change 0 ≤ -ell (B y)
            exact neg_nonneg.mpr (not_le.mp hle).le))
      exact hx.2 ((hU.subset_interior_iff.mpr hsub) hxU)
    have hall := (isClopen_iff_frontier_eq_empty.mpr hf).eq_univ
      ((hconn.nonempty.mono interior_subset).mono subset_union_right)
    exact (NormedSpace.unbounded_univ ℝ V3 (hall ▸ (hK.union hD).isBounded)).elim
theorem rjw
    (brown : dhy) {K : Set V3} (hK : IsCompact K)
    (s : sphere (0 : V3) 1 ≃ₜ frontier K)
    (kF : ∀ x ∈ frontier K,
      ∃ B : Qa V3 V3, x ∈ B.source ∧
        B x 0 = 0 ∧ ∀ y ∈ B.source, y ∈ K ↔ 0 ≤ B y 0) :
    aPk V3 K (frontier K) := by
  let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 3)).toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have h : ell.toAffineMap.linear (fun _ => 1) = 1 := rfl
    rw [hz] at h
    norm_num at h
  have hflat : Nonempty (bh0 (frontier K)) := by
    refine ⟨⟨s, ?_⟩⟩
    intro x hx
    obtain ⟨B, hxB, _, hB⟩ := kF x hx
    refine ⟨B, hxB, fun y hy => ?_⟩
    exact ((B.aN7 ell hell hB).apply_mem_iff hy).symm
  obtain ⟨D, hD, cW, hp⟩ := brown _ hflat
  obtain ⟨hconn, hreg⟩ := abKH hD cW hp
  have heq := abKI hK hD cW hconn hreg kF
  exact heq ▸ hp
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
variable {X : Type*} [TopologicalSpace X] {Y : Set X} {ι : Type*}
theorem j3.abJ0
    (hY : IsOpen Y) {e : ι → Qa Y V3} {K : Set Y}
    (hKD : j3 e K) {D : Set X} (y : Y) (hy : y ∈ frontier K)
    (N : Set Y) (hN : IsOpen N) (hyN : y ∈ N)
    (hlocal : ∀ z ∈ N, (z : X) ∈ D ↔ z ∉ interior K) :
    ∃ (B0 : Qa Y V3) (a : V3 ≃ᴬ[ℝ] (ℝ × V2))
        (C : Qa X (ℝ × V2)),
      (∀ i, (e i).symm.trans B0 ∈ Geometry.jz V3) ∧
      C.source = (Subtype.val : Y → X) '' (B0.source ∩ N) ∧
      (∀ z : Y, z ∈ B0.source ∩ N → C z = a (B0 z)) ∧
      (∀ z ∈ C.target, a.symm z ∈ B0.target ∧
        B0.symm (a.symm z) ∈ N ∧ C.symm z = (B0.symm (a.symm z) : X)) ∧
      (y : X) ∈ C.source ∧ (C y).1 = 0 ∧
      (∀ z ∈ C.source, z ∈ D ↔ (C z).1 ≤ 0) ∧
      (∀ z ∈ C.source, z ∈ (interior D)ᶜ ↔ 0 ≤ (C z).1) ∧
      ∀ z ∈ C.source, z ∈ frontier D ↔ (C z).1 = 0 := by
  classical
  let : Nonempty Y := ⟨y⟩
  let j : Qa Y X :=
    hY.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Y → X)
  have hjs : j.source = univ := rfl
  obtain ⟨ell, v, B0, hv, knE, hy0, lV, kF⟩ := hKD.halfspace y hy
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [hz] at hv'
    norm_num at hv'
  obtain ⟨a, ha⟩ := abJX ell hell
  let B := B0.restrOpen N hN
  let C := (j.symm.trans B).transHomeomorph a.toHomeomorph
  have hCs : C.source = (Subtype.val : Y → X) '' (B0.source ∩ N) := by
    ext z
    constructor
    · intro hz
      exact ⟨j.symm z, hz.2, j.right_inv hz.1⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨j.map_source (hjs.symm ▸ mem_univ z), ?_⟩
      change j.symm (j z) ∈ B.source
      rw [j.left_inv (hjs.symm ▸ mem_univ z)]
      exact hz
  have aMK (z : Y) (hz : z ∈ B0.source ∩ N) : C z = a (B0 z) := by
    change a (B (j.symm (j z))) = a (B0 z)
    rw [j.left_inv (hjs.symm ▸ mem_univ z)]
    rfl
  have aHi (z : ℝ × V2) (hz : z ∈ C.target) : a.symm z ∈ B0.target ∧
      B0.symm (a.symm z) ∈ N ∧ C.symm z = (B0.symm (a.symm z) : X) := by
    have hzB : a.symm z ∈ B.target := hz.1
    exact ⟨hzB.1, hzB.2, rfl⟩
  have hyC : (y : X) ∈ C.source := hCs.symm ▸ ⟨y, ⟨knE, hyN⟩, rfl⟩
  have m5m : (C y).1 = 0 := by rw [aMK y ⟨knE, hyN⟩, ha, hy0]
  have hBD : ∀ z ∈ C.source, z ∈ D ↔ (C z).1 ≤ 0 := by
    intro z hz
    have hzj : z ∈ j.target := hz.1
    have hzB : j.symm z ∈ B.source := hz.2
    have aOM : (j.symm z : X) = z := j.right_inv hzj
    have himage : B.IsImage K {w | 0 ≤ ell w} := by
      intro w hw
      exact (kF w hw.1).symm
    have hopen : IsOpenMap (ell : V3 → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
      (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
    have hint : interior {w | 0 ≤ ell w} = {w | 0 < ell w} := by
      change interior ((ell : V3 → ℝ) ⁻¹' Ici 0) = (ell : V3 → ℝ) ⁻¹' Ioi 0
      rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
    have hBi := himage.interior.apply_mem_iff hzB
    rw [hint] at hBi
    change 0 < ell (B (j.symm z)) ↔ j.symm z ∈ interior K at hBi
    change z ∈ D ↔ (a (B (j.symm z))).1 ≤ 0
    rw [ha]
    have bbJ : z ∈ D ↔ j.symm z ∉ interior K := by
      simpa only [aOM] using hlocal (j.symm z) hzB.2
    exact bbJ.trans (hBi.not.symm.trans not_lt)
  have hDi : C.IsImage D {z | z.1 ≤ 0} := fun {z} hz => (hBD z hz).symm
  have hpos : ∀ z ∈ C.source, z ∈ (interior D)ᶜ ↔ 0 ≤ (C z).1 := by
    have hint : interior {z : ℝ × V2 | z.1 ≤ 0} = {z | z.1 < 0} := by
      change interior ((Prod.fst : ℝ × V2 → ℝ) ⁻¹' Iic 0) =
        (Prod.fst : ℝ × V2 → ℝ) ⁻¹' Iio 0
      rw [← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst, interior_Iic]
    intro z hz
    have hi := hDi.interior.apply_mem_iff hz
    rw [hint] at hi
    change (C z).1 < 0 ↔ z ∈ interior D at hi
    exact hi.not.symm.trans not_lt
  have cW : ∀ z ∈ C.source, z ∈ frontier D ↔ (C z).1 = 0 := by
    have hf : frontier {z : ℝ × V2 | z.1 ≤ 0} = {z | z.1 = 0} := by
      change frontier ((Prod.fst : ℝ × V2 → ℝ) ⁻¹' Iic 0) =
        (Prod.fst : ℝ × V2 → ℝ) ⁻¹' {0}
      rw [← isOpenMap_fst.preimage_frontier_eq_frontier_preimage continuous_fst, frontier_Iic]
    intro z hz
    have hh := hDi.frontier.apply_mem_iff hz
    rw [hf] at hh
    exact hh.symm
  exact ⟨B0, a, C, lV, hCs, aMK, aHi, hyC, m5m, hBD, hpos, cW⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem abJ1
    {K D S : Set X} (hK : IsClosed K) (hD : IsClosed D)
    (hcover : K ∪ D = univ) (hS : S = K ∩ D)
    (C : Qa X (ℝ × E))
    (hCK : ∀ z ∈ C.source, z ∈ K ↔ 0 ≤ (C z).1)
    (hCD : ∀ z ∈ C.source, z ∈ D ↔ (C z).1 ≤ 0)
    (x : S) (hx : (x : X) ∈ C.source)
    {eps : ℝ} (oQ : 0 < eps) {U : Set D} (hU : IsOpen U)
    (g : (S × Ico (0 : ℝ) eps) ≃ₜ U)
    (aLD : ∀ p : S × Ico (0 : ℝ) eps,
      (p.2 : ℝ) = 0 → ((g p : D) : X) = (p.1 : X))
    (hgS : ∀ p : S × Ico (0 : ℝ) eps,
      ((g p : D) : X) ∈ S ↔ (p.2 : ℝ) = 0) :
    ∃ c : cE5 (E := E) (D := D) (fun p => ((g p : D) : X)),
      c.original = C ∧ (x : X) ∈ c.chart.source := by
  let ell := (ContinuousLinearMap.fst ℝ ℝ E).toContinuousAffineMap
  have himage : C.IsImage S {z | ell z = 0} := by
    intro z hz
    change (C z).1 = 0 ↔ z ∈ S
    rw [hS, mem_inter_iff, hCK z hz, hCD z hz]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  let a : E →ᴬ[ℝ] (ℝ × E) :=
    (0 : E →L[ℝ] ℝ).toContinuousAffineMap.prod
      (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  let r0 := (ContinuousLinearMap.snd ℝ ℝ E).toContinuousAffineMap
  obtain ⟨b, hbs, hbt, hbf, hbi⟩ := C.ftk ell himage a r0
    (fun _ => rfl) (fun z hz => Prod.ext hz.symm rfl) (fun _ => rfl) x
  have hx0 : (C x).1 = 0 := (himage.apply_mem_iff hx).mpr x.property
  have cVa : C x = (0, (C x).2) := Prod.ext hx0 rfl
  obtain ⟨r, O, hr, hre, hO, xQ, afm⟩ := abJY C.open_target
    (cVa ▸ C.map_source hx) oQ
  obtain ⟨H, hHt, hHs, a8C, c1j⟩ := abJ2
    hK hD hcover hS C hCK hCD b hbt hbi hr hre hO ⟨(C x).2, xQ⟩ afm
    hU g aLD hgS
  let N := Set.prod (Ioc (-r) (0 : ℝ)) O
  let I := Ico (0 : ℝ) eps
  let j : N → S × I := fun p => (b.symm (p : ℝ × E).2,
    ⟨-(p : ℝ × E).1, by
      constructor <;> linarith [p.property.1.1, p.property.1.2]⟩)
  have abJ3 : range (fun p : N => ((g (j p) : D) : X)) =
      {y | ∃ z ∈ O, ∃ t : I, (t : ℝ) < r ∧ ((g (b.symm z, t) : D) : X) = y} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p : ℝ × E).2, p.property.2, (j p).2,
        by change -(p : ℝ × E).1 < r; linarith [p.property.1.1], rfl⟩
    · rintro ⟨z, hz, t, ht, rfl⟩
      let p : N := ⟨(-(t : ℝ), z), ⟨⟨by linarith, by linarith [t.property.1]⟩, hz⟩⟩
      refine ⟨p, ?_⟩
      apply congrArg (fun q : S × I => ((g q : D) : X))
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact neg_neg (t : ℝ)
  have hsource : H.source = C.symm '' Set.prod (Ico (0 : ℝ) r) O ∪
      {y | ∃ z ∈ O, ∃ t : I, (t : ℝ) < r ∧ ((g (b.symm z, t) : D) : X) = y} := by
    rw [← abJ3]
    exact hHs
  have hxH : (x : X) ∈ H.source := by
    rw [hsource]
    refine Or.inl ⟨C x, ?_, C.left_inv hx⟩
    exact ⟨⟨hx0.ge, by simpa only [hx0] using hr⟩, xQ⟩
  have abH : ∀ z ∈ O, ∀ t : I, (t : ℝ) < r →
      H ((g (b.symm z, t) : D) : X) = (-(t : ℝ), z) := by
    intro z hz t ht
    let p : N := ⟨(-(t : ℝ), z), ⟨⟨by linarith, by linarith [t.property.1]⟩, hz⟩⟩
    have hjp : j p = (b.symm z, t) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact neg_neg (t : ℝ)
    have hp := c1j p
    change H ((g (j p) : D) : X) = (p : ℝ × E) at hp
    rw [hjp] at hp
    exact hp
  let c : cE5 (E := E) (D := D) (fun p => ((g p : D) : X)) := {
    original := C
    boundary := b
    chart := H
    radius := r
    arn := O
    radius_pos := hr
    euZ := hre
    arn_open := hO
    rectangle := afm
    abJi := hbs
    knH := hbt
    abJj := hbf
    knF := hbi
    knI := hCD
    target := hHt
    source := hsource
    positive := a8C
    negative := abH }
  exact ⟨c, rfl, hxH⟩
theorem j3.abJJ
    (hY : IsOpen Y) {e : ι → Qa Y V3} {K : Set Y}
    (hKD : j3 e K) {D : Set X} (hD : IsClosed D)
    (y : Y) (hy : y ∈ frontier K) (N : Set Y) (hN : IsOpen N) (hyN : y ∈ N)
    (hlocal : ∀ z ∈ N, (z : X) ∈ D ↔ z ∉ interior K)
    {eps : ℝ} (oQ : 0 < eps) {U : Set D} (hU : IsOpen U)
    (g : (frontier D × Ico (0 : ℝ) eps) ≃ₜ U)
    (aLD : ∀ p : frontier D × Ico (0 : ℝ) eps,
      (p.2 : ℝ) = 0 → ((g p : D) : X) = (p.1 : X))
    (hgS : ∀ p : frontier D × Ico (0 : ℝ) eps,
      ((g p : D) : X) ∈ frontier D ↔ (p.2 : ℝ) = 0) :
    ∃ (B0 : Qa Y V3) (a : V3 ≃ᴬ[ℝ] (ℝ × V2))
        (c : cE5 (E := V2) (D := D) (fun p => ((g p : D) : X))),
      (∀ i, (e i).symm.trans B0 ∈ Geometry.jz V3) ∧
      c.original.source = (Subtype.val : Y → X) '' (B0.source ∩ N) ∧
      (∀ z : Y, z ∈ B0.source ∩ N → c.original z = a (B0 z)) ∧
      (∀ z ∈ c.original.target, a.symm z ∈ B0.target ∧
        B0.symm (a.symm z) ∈ N ∧ c.original.symm z = (B0.symm (a.symm z) : X)) ∧
      (y : X) ∈ c.chart.source := by
  obtain ⟨B0, a, C, lV, hCs, aMK, aHi, hyC, hy0, hCD, hCK, cW⟩ :=
    hKD.abJ0 hY y hy N hN hyN hlocal
  have hyS : (y : X) ∈ frontier D := (cW y hyC).mpr hy0
  have hcover : (interior D)ᶜ ∪ D = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ interior D
    · exact Or.inr (interior_subset hz)
    · exact Or.inl hz
  have hS : frontier D = (interior D)ᶜ ∩ D := by
    rw [hD.frontier_eq]
    exact inter_comm _ _
  obtain ⟨c, hc, hyc⟩ := abJ1
    isOpen_interior.isClosed_compl hD hcover hS C hCK hCD ⟨y, hyS⟩ hyC
    oQ hU g aLD hgS
  exact ⟨B0, a, c, lV, hc.symm ▸ hCs, hc.symm ▸ aMK,
    hc.symm ▸ aHi, hyc⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (ℝ × ℝ)
local notation "W" => (ℝ × V2)
def aoP : Set W := Icc (-1) 1 ×ˢ closedBall 0 2
def aV2 : Set W := ({-1, 1} : Set ℝ) ×ˢ closedBall 0 (3 / 2)
def bc7 : Set W := ({-1, 1} : Set ℝ) ×ˢ sphere 0 (3 / 2)
def cE4 : Set W :=
  {x | x ∈ frontier aoP ∧ (3 / 2 : ℝ) ≤ ‖x.2‖}
def aCJ (B : Set W) : Set W := closure (interior aoP \ B)
private theorem kn0 :
    interior aoP = Ioo (-1) 1 ×ˢ ball (0 : V2) 2 := by
  rw [aoP, interior_prod_eq, interior_Icc, interior_closedBall _ (by norm_num)]
private theorem rkF : IsClosed aoP :=
  isClosed_Icc.prod isClosed_closedBall
private theorem abLz : closure (interior aoP) = aoP := by
  rw [kn0, closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1),
    closure_ball _ (by norm_num)]
  rfl
private theorem abLA : Convex ℝ aoP :=
  (convex_Icc (-1 : ℝ) 1).prod (convex_closedBall (0 : V2) 2)
private theorem abLB : aV2 ⊆ frontier aoP := by
  intro x hx
  have hs : x.1 = -1 ∨ x.1 = 1 := by simpa only [aV2,
    mem_prod, mem_insert_iff, mem_singleton_iff] using hx.1
  have hv : ‖x.2‖ ≤ (3 / 2 : ℝ) := mem_closedBall_zero_iff.mp hx.2
  refine ⟨subset_closure ⟨?_, mem_closedBall_zero_iff.mpr (by linarith)⟩, ?_⟩
  · rcases hs with hs | hs <;> rw [hs] <;> norm_num
  · intro hi
    rw [kn0] at hi
    rcases hs with hs | hs
    · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hi.1.1)
    · exact (lt_irrefl (1 : ℝ)) (hs ▸ hi.1.2)
private theorem abLC
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L B T : Set E} (hL : Convex ℝ L) (hBL : B ⊆ L)
    (bLL : closure (interior B) = B) (hT : IsClosed T)
    (cW : frontier B ⊆ T ∪ frontier L) :
    closure (interior L \ B) ∩ B ⊆ T := by
  intro x hx
  by_contra hxT
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT.isOpen_compl x hxT
  let U := interior L ∩ ball x r
  have hconn : IsPreconnected U := (hL.interior.inter (convex_ball x r)).isPreconnected
  have kO : Disjoint (frontier (interior B)) U := by
    apply Set.disjoint_left.mpr
    intro y hy hyU
    rcases cW (frontier_interior_subset hy) with hyT | hyL
    · exact hball hyU.2 hyT
    · exact hyL.2 hyU.1
  have hxB : x ∈ closure (interior B) := bLL.symm ▸ hx.2
  obtain ⟨y, hyr, hyB⟩ := mem_closure_iff.mp hxB (ball x r) isOpen_ball (mem_ball_self hr)
  have lU : U ⊆ interior B := hconn.aTT isOpen_interior
    kO ⟨y, ⟨interior_mono hBL hyB, hyr⟩, hyB⟩
  obtain ⟨z, hzr, hz⟩ := mem_closure_iff.mp hx.1 (ball x r) isOpen_ball (mem_ball_self hr)
  exact hz.2 (interior_subset (lU ⟨hz.1, hzr⟩))
private theorem rkG {B : Set W} (hB : IsClosed B) :
    aoP \ B ⊆ aCJ B := by
  intro x hx
  have an3 : x ∈ closure (interior aoP) := abLz.symm ▸ hx.1
  have hx' : x ∈ closure (Bᶜ ∩ interior aoP) :=
    hB.isOpen_compl.inter_closure ⟨hx.2, an3⟩
  have hsub : Bᶜ ∩ interior aoP ⊆ interior aoP \ B :=
    fun _ hy => ⟨hy.2, hy.1⟩
  exact closure_mono hsub hx'
private theorem rkH {B : Set W} (hB : IsClosed B)
    (kS : B ∩ frontier aoP = aV2) :
    bc7 ⊆ aCJ B := by
  intro x hx
  have hs : x.1 = -1 ∨ x.1 = 1 := by simpa only [bc7,
    mem_prod, mem_insert_iff, mem_singleton_iff] using hx.1
  have hv : ‖x.2‖ = (3 / 2 : ℝ) := mem_sphere_zero_iff_norm.mp hx.2
  let f : ℝ → W := fun t => (x.1, (t / (3 / 2 : ℝ)) • x.2)
  have hf : Continuous f := continuous_const.prodMk
    ((continuous_id.div_const _).smul continuous_const)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖(f t).2‖ = t := by
    change ‖(t / (3 / 2 : ℝ)) • x.2‖ = t
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht (by norm_num)), hv]
    ring
  have hmaps : MapsTo f (Ioc (3 / 2 : ℝ) 2) (aCJ B) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hyL : f t ∈ aoP := by
      refine ⟨?_, mem_closedBall_zero_iff.mpr ?_⟩
      · rcases hs with hs | hs <;> change -1 ≤ x.1 ∧ x.1 ≤ 1 <;> rw [hs] <;> norm_num
      · rw [hnorm t ht0]
        exact ht.2
    have auv : f t ∈ frontier aoP := by
      refine ⟨subset_closure hyL, ?_⟩
      intro hi
      rw [kn0] at hi
      rcases hs with hs | hs
      · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hi.1.1)
      · exact (lt_irrefl (1 : ℝ)) (hs ▸ hi.1.2)
    have hyB : f t ∉ B := by
      intro hy
      have hc : f t ∈ aV2 := kS ▸ ⟨hy, auv⟩
      have hb := mem_closedBall_zero_iff.mp hc.2
      rw [hnorm t ht0] at hb
      exact (not_lt_of_ge hb) ht.1
    exact rkG hB ⟨hyL, hyB⟩
  have hbase : (3 / 2 : ℝ) ∈ closure (Ioc (3 / 2 : ℝ) 2) := by
    rw [closure_Ioc (by norm_num : (3 / 2 : ℝ) ≠ 2)]
    constructor <;> norm_num
  have hlim := hf.continuousWithinAt.mem_closure hbase hmaps
  rw [(show IsClosed (aCJ B) from isClosed_closure).closure_eq] at hlim
  simpa only [f, div_self (by norm_num : (3 / 2 : ℝ) ≠ 0), one_smul, Prod.mk.eta] using hlim
theorem iYM {B T : Set W}
    (hB : IsClosed B) (bLL : closure (interior B) = B) (hBL : B ⊆ aoP)
    (hT : IsClosed T) (cW : frontier B = T ∪ aV2)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7) :
    IsCompact (aCJ B) ∧
      closure (interior (aCJ B)) = aCJ B ∧
      frontier (aCJ B) = T ∪ cE4 := by
  have hEL : aCJ B ⊆ aoP :=
    closure_minimal (fun _ hx => interior_subset hx.1) rkF
  have hEB : aCJ B ∩ B ⊆ T :=
    abLC abLA hBL bLL hT (by
      rw [cW]
      exact union_subset subset_union_left (abLB.trans subset_union_right))
  have m5D : aCJ B ⊆ (interior B)ᶜ :=
    closure_minimal (fun _ hx hy => hx.2 (interior_subset hy)) isOpen_interior.isClosed_compl
  have abLD : interior (aCJ B) ⊆ Bᶜ := by
    have h := interior_mono m5D
    rwa [interior_compl, bLL] at h
  have hTB : T ⊆ B := fun x hx => hB.frontier_subset (cW.symm ▸ Or.inl hx)
  have hTE : T ⊆ aCJ B := by
    intro x hx
    by_cases hxi : x ∈ interior aoP
    · have hxf : x ∈ frontier B := cW.symm ▸ Or.inl hx
      have an3 : x ∈ closure Bᶜ := by rw [closure_compl]; exact hxf.2
      exact isOpen_interior.inter_closure ⟨hxi, an3⟩
    · have hxf : x ∈ frontier aoP := ⟨subset_closure (hBL (hTB hx)), hxi⟩
      exact rkH hB kS (apy ▸ ⟨hx, hxf⟩)
  have hreg : closure (interior (aCJ B)) = aCJ B := by
    apply Subset.antisymm isClosed_closure.closure_interior_subset
    exact closure_mono ((isOpen_interior.sdiff hB).subset_interior_closure)
  refine ⟨(isCompact_Icc.prod (isCompact_closedBall (0 : V2) 2)).of_isClosed_subset
    isClosed_closure hEL, hreg, ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hxE : x ∈ aCJ B := isClosed_closure.frontier_subset hx
    by_cases hxB : x ∈ B
    · exact Or.inl (hEB ⟨hxE, hxB⟩)
    · right
      have hxf : x ∈ frontier aoP := by
        refine ⟨subset_closure (hEL hxE), ?_⟩
        intro hi
        have hio : x ∈ interior (aCJ B) :=
          (isOpen_interior.sdiff hB).subset_interior_closure ⟨hi, hxB⟩
        exact hx.2 hio
      refine ⟨hxf, ?_⟩
      by_contra hn
      have hv : ‖x.2‖ ≤ (3 / 2 : ℝ) := (lt_of_not_ge hn).le
      have hxL := hEL hxE
      have hs : x.1 = -1 ∨ x.1 = 1 := by
        by_contra h
        push Not at h
        apply hxf.2
        rw [kn0]
        exact ⟨⟨lt_of_le_of_ne hxL.1.1 (Ne.symm h.1),
          lt_of_le_of_ne hxL.1.2 h.2⟩, mem_ball_zero_iff.mpr (by linarith)⟩
      have hc : x ∈ aV2 :=
        ⟨by simpa only [mem_insert_iff, mem_singleton_iff] using hs,
          mem_closedBall_zero_iff.mpr hv⟩
      exact hxB ((kS.symm ▸ hc).1)
  · rintro x (hxT | xQ)
    · exact ⟨subset_closure (hTE hxT), fun hi => abLD hi (hTB hxT)⟩
    · have hxE : x ∈ aCJ B := by
        by_cases hxB : x ∈ B
        · have hc : x ∈ aV2 := kS ▸ ⟨hxB, xQ.1⟩
          have hv : ‖x.2‖ = (3 / 2 : ℝ) :=
            le_antisymm (mem_closedBall_zero_iff.mp hc.2) xQ.2
          exact rkH hB kS
            ⟨hc.1, mem_sphere_zero_iff_norm.mpr hv⟩
        · exact rkG hB
            ⟨rkF.frontier_subset xQ.1, hxB⟩
      exact ⟨subset_closure hxE, fun hi => xQ.1.2 (interior_mono hEL hi)⟩
end PoincareMT.aY.afP
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
noncomputable def coI (C : ahm A)
    (p : aqG.{u}.carrier) :
    ak4 A aqG.{u}
      (C.map '' Metric.ball 0 2) ((bBj p).map '' Metric.ball 0 2) := by
  let K := bBj p
  exact {
    map := fun x => K.map (C.inverse x)
    inverse := fun y => C.map (K.inverse y)
    aoi := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨C.inverse x, cUV C hx, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨C.map z, ⟨z, hz, rfl⟩, ?_⟩
        change K.map (C.inverse (C.map z)) = K.map z
        rw [C.tA hz]
    axZ := by
      apply Set.Subset.antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨K.inverse y, cUV K hy, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨K.map z, ⟨z, hz, rfl⟩, ?_⟩
        change C.map (K.inverse (K.map z)) = C.map z
        rw [K.tA hz]
    tA := by
      intro x hx
      change C.map (K.inverse (K.map (C.inverse x))) = x
      rw [K.tA (cUV C hx), C.z7 hx]
    z7 := by
      intro y hy
      change K.map (C.inverse (C.map (K.inverse y))) = y
      rw [C.tA (cUV K hy), K.z7 hy]
    agA := K.agA.comp C.yF (fun _ hx => cUV C hx)
    yF := C.agA.comp K.yF
      (fun _ hy => cUV K hy) }
theorem kbj (C : ahm A)
    (p : aqG.{u}.carrier) {x : cZ} (hx : x ∈ Metric.ball 0 2) :
    (coI C p).map (C.map x) = (bBj p).map x := by
  change (bBj p).map (C.inverse (C.map x)) = _
  rw [C.tA hx]
theorem aag0 (C : ahm A)
    (p : aqG.{u}.carrier) :
    (coI C p).map '' (C.map '' Metric.ball 0 1) =
      (bBj p).map '' Metric.ball 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [kbj C p
      (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz)]
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨C.map z, ⟨z, hz, rfl⟩, kbj C p
      (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hz)⟩
private theorem dXj {a : ℝ} (ha8 : a ≤ 1 / 8) : a < 1 := by
  linarith
variable (B C : ahm A) (p : aqG.{u}.carrier)
  {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (hBC : B.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
include ha ha8 hBC in
theorem qJL :
    (coE ha (dXj ha8) B).map '' Metric.ball 0 2 ⊆
      C.map '' Metric.ball 0 1 := by
  rw [kba]
  apply Set.Subset.trans (Set.image_mono ?_) hBC
  exact (Metric.ball_subset_ball (by linarith : 1 + a ≤ 5 / 4)).trans
    Metric.ball_subset_closedBall
include ha ha8 hBC in
theorem mBW :
    (coE ha (dXj ha8) B).map '' Metric.ball 0 2 ⊆
      C.map '' Metric.ball 0 2 :=
  (qJL B C ha ha8 hBC).trans
    (Set.image_mono (Metric.ball_subset_ball (by norm_num)))
include hBC in
theorem qJK : B.closedBall ⊆ C.map '' Metric.ball 0 2 := by
  change B.map '' Metric.closedBall 0 1 ⊆ _
  exact ((Set.image_mono (Metric.closedBall_subset_closedBall
    (by norm_num : (1 : ℝ) ≤ 5 / 4))).trans hBC).trans
    (Set.image_mono (Metric.ball_subset_ball (by norm_num)))
noncomputable def bNa : ahm aqG.{u} :=
  f4K
    (coE ha (dXj ha8) B)
    (coI C p) (c4i C)
    (c4i (bBj p))
    (mBW B C ha ha8 hBC)
theorem qJJ :
    (bNa B C p ha ha8 hBC).closedBall =
      (coI C p).map '' B.closedBall := by
  unfold bNa
  rw [ka0, dW9]
theorem qJF :
    (bNa B C p ha ha8 hBC).map '' Metric.ball 0 2 ⊆
      (bBj p).map '' Metric.ball 0 1 := by
  rw [← aag0 C p]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(coE ha (dXj ha8) B).map x,
    qJL B C ha ha8 hBC ⟨x, hx, rfl⟩, rfl⟩
theorem aag1 (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (bNa B C p ha ha8 hBC).map ((1 + s) • z.val) =
      (bBj p).map (C.inverse (B.map ((1 + a * s) • z.val))) := by
  change (coI C p).map
    ((coE ha (dXj ha8) B).map ((1 + s) • z.val)) = _
  rw [iKM ha (dXj ha8) B z hs]
  rfl
theorem aag2 (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    (bNa B C p ha ha8 hBC).map ((1 - s) • z.val) =
      (bBj p).map (C.inverse (B.map ((1 - a * s) • z.val))) := by
  change (coI C p).map
    ((coE ha (dXj ha8) B).map ((1 - s) • z.val)) = _
  rw [qFR ha (dXj ha8) B z hs]
  rfl
variable (B₀ B₁ : ahm A)
  (hB₀ : B₀.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
  (hB₁ : B₁.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
include hB₀ hB₁ in
theorem aagG
    (hdisjoint : Disjoint (B₀.map '' Metric.ball 0 2) (B₁.map '' Metric.ball 0 2)) :
    Disjoint ((bNa B₀ C p ha ha8 hB₀).map '' Metric.ball 0 2)
      ((bNa B₁ C p ha ha8 hB₁).map '' Metric.ball 0 2) := by
  let D₀ := coE ha (dXj ha8) B₀
  let D₁ := coE ha (dXj ha8) B₁
  let E := coI C p
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
  have hmaps : E.map (D₀.map x) = E.map (D₁.map z) := hxy.trans hzy.symm
  have heq : D₀.map x = D₁.map z := E.tA.injOn
    (mBW B₀ C ha ha8 hB₀ ⟨x, hx, rfl⟩)
    (mBW B₁ C ha ha8 hB₁ ⟨z, hz, rfl⟩) hmaps
  have hzero : D₀.map x ∈ B₀.map '' Metric.ball 0 2 :=
    ⟨_, iLC ha (dXj ha8) hx, rfl⟩
  have hone : D₁.map z ∈ B₁.map '' Metric.ball 0 2 :=
    ⟨_, iLC ha (dXj ha8) hz, rfl⟩
  exact Set.disjoint_left.mp hdisjoint hzero (heq.symm ▸ hone)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M38
variable {A D : l5.{u}} {ι : Type v}
  (B : ι → ahm A) (C : ι → ahm D)
  (E : ak4 A D (⋃ i, (B i).closedBall)ᶜ
    (⋃ i, (C i).closedBall)ᶜ)
noncomputable def eZV (x : A.carrier) : D.carrier := by
  classical
  exact if h : ∃ i, x ∈ (B i).closedBall then
    (C (Classical.choose h)).map ((B (Classical.choose h)).inverse x)
  else E.map x
theorem iLD {x : A.carrier}
    (hx : x ∈ (⋃ i, (B i).closedBall)ᶜ) :
    eZV B C E x = E.map x := by
  classical
  exact dif_neg (by simpa only [mem_compl_iff, mem_iUnion] using hx)
variable
  (hB : ∀ i j, i ≠ j →
    Disjoint ((B i).map '' Metric.ball 0 2) ((B j).map '' Metric.ball 0 2))
  (hC : ∀ i j, i ≠ j →
    Disjoint ((C i).map '' Metric.ball 0 2) ((C j).map '' Metric.ball 0 2))
  (hmatch : ∀ i (z : cZ), z ∈ Metric.ball 0 2 → 1 < ‖z‖ →
    E.map ((B i).map z) = (C i).map z)
include hB in
theorem aag9 {i : ι} {x : A.carrier}
    (hx : x ∈ (B i).map '' Metric.ball 0 2) :
    x ∈ ⋃ j, (B j).closedBall ↔ x ∈ (B i).closedBall := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    by_cases hji : j = i
    · simpa only [hji] using hj
    · exact (disjoint_left.mp (hB j i hji)
        (cwb (B j) hj) hx).elim
  · exact fun h => mem_iUnion.mpr ⟨i, h⟩
variable [Finite ι]
omit [Finite ι] in
include hB hmatch in
theorem mB3 (i : ι) {x : A.carrier}
    (hx : x ∈ (B i).map '' Metric.ball 0 2) :
    eZV B C E x = (C i).map ((B i).inverse x) := by
  classical
  by_cases h : ∃ j, x ∈ (B j).closedBall
  · have hi : Classical.choose h = i := by
      by_contra hne
      exact disjoint_left.mp (hB (Classical.choose h) i hne)
        (cwb _ (Classical.choose_spec h)) hx
    simp only [eZV, dif_pos h, hi]
  · have atQ : x ∈ (⋃ j, (B j).closedBall)ᶜ := by
      simpa only [mem_compl_iff, mem_iUnion] using h
    rw [iLD B C E atQ]
    have hxB : x ∉ (B i).closedBall := fun hxi => h ⟨i, hxi⟩
    have hnorm : 1 < ‖(B i).inverse x‖ :=
      lt_of_not_ge (fun hn => hxB ((gQk (B i) hx).mpr hn))
    simpa only [(B i).z7 hx] using
      hmatch i ((B i).inverse x) (cUV (B i) hx) hnorm
omit [Finite ι] in
include hB hmatch in
theorem qJQ (i : ι) (z : cZ)
    (hz : z ∈ Metric.ball 0 2) :
    eZV B C E ((B i).map z) = (C i).map z := by
  rw [mB3 B C E hB hmatch i ⟨z, hz, rfl⟩,
    (B i).tA hz]
include hB hmatch in
theorem qJR :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (eZV B C E) := by
  intro x
  by_cases hx : x ∈ ⋃ i, (B i).closedBall
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hxi := cwb (B i) hi
    have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        ((C i).map ∘ (B i).inverse) ((B i).map '' Metric.ball 0 2) :=
      (C i).agA.comp (B i).yF
        (fun _ hy => cUV (B i) hy)
    apply (hs.congr ?_).contMDiffAt ((c4i (B i)).mem_nhds hxi)
    intro y hy
    exact mB3 B C E hB hmatch i hy
  · have hopen : IsOpen (⋃ i, (B i).closedBall)ᶜ :=
      (isClosed_iUnion_of_finite (fun i =>
        (bGR (B i) 1 (by norm_num)).isClosed)).isOpen_compl
    apply (E.agA.congr ?_).contMDiffAt (hopen.mem_nhds hx)
    intro y hy
    exact iLD B C E hy
omit [Finite ι] in
include hB hmatch in
theorem mB4 (i : ι) (z : cZ)
    (hz : z ∈ Metric.ball 0 2) (hn : 1 < ‖z‖) :
    E.inverse ((C i).map z) = (B i).map z := by
  have hmem : (B i).map z ∈ (⋃ j, (B j).closedBall)ᶜ := by
    intro h
    have hi := (aag9 B hB ⟨z, hz, rfl⟩).mp h
    have hn' := (gQk (B i) ⟨z, hz, rfl⟩).mp hi
    rw [(B i).tA hz] at hn'
    exact hn.not_ge hn'
  rw [← hmatch i z hz hn]
  exact E.tA hmem
omit [Finite ι] in
include hB hC hmatch in
theorem qJS :
    Function.LeftInverse (eZV C B (bYu E))
      (eZV B C E) := by
  intro x
  have yQ := mB4 B C E hB hmatch
  by_cases hx : x ∈ ⋃ i, (B i).closedBall
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hxi := cwb (B i) hi
    rw [mB3 B C E hB hmatch i hxi,
      qJQ C B (bYu E) hC yQ i
        ((B i).inverse x) (cUV (B i) hxi)]
    exact (B i).z7 hxi
  · have hy : E.map x ∈ (⋃ i, (C i).closedBall)ᶜ :=
      E.aoi.subset ⟨x, hx, rfl⟩
    rw [iLD B C E hx,
      iLD C B (bYu E) hy]
    exact E.tA hx
noncomputable def mB2 :
    Diffeomorph (𝓡 3) (𝓡 3) A.carrier D.carrier ∞ where
  toEquiv := {
    toFun := eZV B C E
    invFun := eZV C B (bYu E)
    left_inv := qJS B C E hB hC hmatch
    right_inv := qJS C B (bYu E) hC hB
      (mB4 B C E hB hmatch) }
  contMDiff_toFun := qJR B C E hB hmatch
  contMDiff_invFun := qJR C B (bYu E) hC
    (mB4 B C E hB hmatch)
theorem aag6 {x : A.carrier}
    (hx : x ∈ (⋃ i, (B i).closedBall)ᶜ) :
    mB2 B C E hB hC hmatch x = E.map x :=
  iLD B C E hx
theorem aag7 (i : ι) (z : cZ)
    (hz : z ∈ Metric.ball 0 2) :
    mB2 B C E hB hC hmatch ((B i).map z) = (C i).map z :=
  qJQ B C E hB hmatch i z hz
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem aaiA (p : (F.slice T).carrier) :
    (∃ y : cwf F T hT, c4k F T hT P p =
      aNk F T hT P Set.univ (c4l F T hT P y)) ∨
    ∃ i : Fin (F.event T hT).w6, ∃ x : auW,
      c4k F T hT P p = a5Z F T hT P Set.univ
        (.inr (⟨i, Set.mem_univ i⟩, false)) x := by
  obtain ⟨j, hj⟩ := mBI F T hT P p
  have hp := mem_of_mem_nhds hj
  cases j with
  | none => exact Or.inl ⟨⟨p, hp⟩, mCb F T hT P ⟨p, hp⟩⟩
  | some i =>
      obtain ⟨x, hx⟩ := (eBi F T hT P i).surjective ⟨p, hp⟩
      have hval : (P i).ball.map x.val = p := congrArg Subtype.val hx
      exact Or.inr ⟨i, x, hval ▸ mCc F T hT P i x⟩
theorem qKp (p : bDO F T hT P) :
    (∃ y : azS F T hT,
      dsS F T hT P p =
        aNk F T hT P Set.univ (dsT F T hT P y)) ∨
    ∃ i : Fin (F.event T hT).w6, ∃ x : auW,
      dsS F T hT P p = a5Z F T hT P Set.univ
        (.inr (⟨i, Set.mem_univ i⟩, true)) x := by
  induction p using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      cases j with
      | inl y => exact Or.inl ⟨a8g F T hT P (.inl y) x,
          kbq F T hT P (.inl y) x⟩
      | inr i => exact Or.inr ⟨i, x, qKq F T hT P i x⟩
theorem qKr :
    Disjoint (Set.range (c4k F T hT P))
      (Set.range (dsS F T hT P)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨p, rfl⟩ ⟨d, hd⟩
  have h := hd.symm
  rcases aaiA F T hT P p with ⟨y, hy⟩ | ⟨i, x, hx⟩
  · rcases qKp F T hT P d with ⟨z, hz⟩ | ⟨j, x, hx⟩
    · rw [hy, hz] at h
      have he := (dHr F T hT P Set.univ).injective h
      exact Set.disjoint_left.mp (mCd F T hT P)
        (Set.mem_range_self y) (he.symm ▸ Set.mem_range_self z)
    · rw [hy, hx] at h
      obtain ⟨hn, he⟩ := (f5m F T hT P Set.univ
        (c4l F T hT P y) (⟨j, Set.mem_univ j⟩, true) x).mp h
      rw [qKs F T hT P j x hn] at he
      exact Set.disjoint_left.mp (mCd F T hT P)
        (Set.mem_range_self y) (he.symm ▸ Set.mem_range_self ((P j).aL8 x))
  · rcases qKp F T hT P d with ⟨z, hz⟩ | ⟨j, y, hy⟩
    · rw [hx, hz] at h
      obtain ⟨hn, he⟩ := (f5m F T hT P Set.univ
        (dsT F T hT P z) (⟨i, Set.mem_univ i⟩, false) x).mp h.symm
      rw [mCe F T hT P i x hn] at he
      exact Set.disjoint_left.mp (mCd F T hT P)
        (he.symm ▸ Set.mem_range_self
          (⟨(P i).ball.map x.val, ((P i).iLz x.property).mpr hn⟩ :
            cwf F T hT)) (Set.mem_range_self z)
    · rw [hx, hy] at h
      exact Set.disjoint_left.mp (f41 F T hT P Set.univ
        (⟨i, Set.mem_univ i⟩, false) (⟨j, Set.mem_univ j⟩, true) (by simp))
          (Set.mem_range_self x) (h.symm ▸ Set.mem_range_self y)
theorem aaiB :
    Set.range (c4k F T hT P) ∪
      Set.range (dsS F T hT P) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      cases j with
      | inl y =>
          let z := a9w F T hT P Set.univ (.inl y) x
          have hz : z ∈ Set.range (c4l F T hT P) ∪
              Set.range (dsT F T hT P) := by
            rw [aaiC]
            exact Set.mem_univ z
          rcases hz with ⟨r, hr⟩ | ⟨d, hd⟩
          · refine Or.inl ⟨r.val, ?_⟩
            rw [mCb, hr]
            exact cLk F T hT P Set.univ y x
          · refine Or.inr ⟨azT F T hT P d, ?_⟩
            rw [aaiD, hd]
            exact cLk F T hT P Set.univ y x
      | inr a =>
          rcases a with ⟨i, positive⟩
          cases positive with
          | false => exact Or.inl ⟨(P i.val).ball.map x.val,
              mCc F T hT P i.val x⟩
          | true => exact Or.inr ⟨bue F T hT P (.inr i.val) x,
              qKq F T hT P i.val x⟩
noncomputable def iLL :
    (a5Y (F.slice T) (aN6 F T hT P)).carrier →
      (aN5 F T hT P Set.univ).carrier :=
  Sum.elim (c4k F T hT P) (dsS F T hT P)
theorem aaiE : Function.Injective (iLL F T hT P) := by
  intro x y h
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          exact congrArg Sum.inl
            ((aaiF F T hT P).injective h)
      | inr y =>
          exact (Set.disjoint_left.mp (qKr F T hT P)
            (Set.mem_range_self x) ⟨y, h.symm⟩).elim
  | inr x =>
      cases y with
      | inl y =>
          exact (Set.disjoint_left.mp (qKr F T hT P)
            ⟨y, h.symm⟩ (Set.mem_range_self x)).elim
      | inr y =>
          exact congrArg Sum.inr
            ((aaiG F T hT P).injective h)
theorem aaiH : Function.Surjective (iLL F T hT P) := by
  intro q
  have hq : q ∈ Set.range (c4k F T hT P) ∪
      Set.range (dsS F T hT P) := by
    rw [aaiB]
    exact Set.mem_univ q
  rcases hq with ⟨p, hp⟩ | ⟨d, hd⟩
  · exact ⟨.inl p, hp⟩
  · exact ⟨.inr d, hd⟩
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable local instance afxs :
    ChartedSpace cZ (by9 F T hT P Set.univ) :=
  fr9 F T hT P Set.univ
noncomputable local instance afxt :
    ChartedSpace cZ (bDO F T hT P) :=
  f5a F T hT P
noncomputable def aaiL :
    Diffeomorph (𝓡 3) (𝓡 3)
      (bQD F T hT) (cwf F T hT) ∞ where
  toEquiv := (fsn F T hT).toEquiv
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (cwf F T hT)
      (fsn F T hT)).mp
    exact (gP9 F T hT).agA.comp_contMDiff
      contMDiff_subtype_val (fun x => x.property)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (bQD F T hT)
      (fsn F T hT).symm).mp
    exact (gP9 F T hT).yF.comp_contMDiff
      contMDiff_subtype_val (fun x => x.property)
theorem aaiM :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (c4l F T hT P) := by
  intro x
  exact ((aaiL F T hT).symm.isLocalDiffeomorph x).comp
    (𝓡 3) (aEE F T hT P Set.univ)
    (mBD (F.slice (F.event T hT).kQ)
      (bQD F T hT) (aEE F T hT P Set.univ)
      (kar F T hT P) ((fsn F T hT).symm x))
theorem aaiN :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (c4k F T hT P) := by
  intro p
  obtain ⟨j, hj⟩ := mBI F T hT P p
  have hp := mem_of_mem_nhds hj
  cases j with
  | none =>
      let x : cwf F T hT := ⟨p, hp⟩
      have hq := aaiO (F.slice T) (cwf F T hT) x
      have hf := (aaiM F T hT P x).comp
        (𝓡 3) (by9 F T hT P Set.univ)
        (iKT F T hT P Set.univ (c4l F T hT P x))
      have heq : c4k F T hT P ∘
          (Subtype.val : cwf F T hT → (F.slice T).carrier) =
            aNk F T hT P Set.univ ∘ c4l F T hT P :=
        funext (mCb F T hT P)
      exact hq.of_comp (f := c4k F T hT P) (by rw [heq]; exact hf)
  | some i =>
      obtain ⟨z, hz, hzp⟩ := hp
      let x : auW := ⟨z, hz⟩
      letI : Nonempty auW := coF
      letI := auW.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      have hq := aaiP (F.slice T) (P i).ball x
      have heq : c4k F T hT P ∘ (fun x : auW => (P i).ball.map x.val) =
          a5Z F T hT P Set.univ (.inr (⟨i, Set.mem_univ i⟩, false)) :=
        funext (mCc F T hT P i)
      have h := hq.of_comp (f := c4k F T hT P) (by
        rw [heq]
        exact iKS F T hT P Set.univ
          (.inr (⟨i, Set.mem_univ i⟩, false)) x)
      change IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c4k F T hT P)
        ((P i).ball.map z) at h
      rwa [hzp] at h
theorem aaiQ (j : ciE F T hT) :
    letI := (a9x F T hT j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fsp F T hT P j) := by
  cases j with
  | inl y =>
      letI : Nonempty (a9x F T hT (.inl y)) :=
        gQj F T hT (.inl y)
      letI := (a9x F T hT
        (.inl y)).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      intro x
      let e := a8g F T hT P (.inl y)
      let d : PartialDiffeomorph (𝓡 3) (𝓡 3)
          (a9x F T hT (.inl y)) (azS F T hT) ∞ := {
        toPartialEquiv := e.toPartialEquiv
        open_source := e.open_source
        open_target := e.open_target
        contMDiffOn_toFun := (gQi F T hT P (.inl y)).1
        contMDiffOn_invFun := (gQi F T hT P (.inl y)).2 }
      have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e x :=
        ⟨d, by change x ∈ e.source; rw [eZR]; exact Set.mem_univ _,
          fun _ _ => rfl⟩
      have hi := mBD (F.slice (F.event T hT).kQ)
        (azS F T hT) (aEE F T hT P Set.univ)
        (kas F T hT P) (e x)
      have ho := iKT F T hT P Set.univ
        (dsT F T hT P (e x))
      exact hd.comp (𝓡 3) (by9 F T hT P Set.univ)
        (hi.comp (𝓡 3) (by9 F T hT P Set.univ) ho)
  | inr i =>
      exact iKS F T hT P Set.univ
        (.inr (⟨i, Set.mem_univ i⟩, true))
theorem aaiR :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (dsS F T hT P) := by
  intro p
  induction p using Quotient.inductionOn with
  | h a =>
      rcases a with ⟨j, x⟩
      letI := (a9x F T hT j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      have hq := qJc F T hT P j x
      have heq : dsS F T hT P ∘ bue F T hT P j =
          fsp F T hT P j :=
        funext (kbq F T hT P j)
      exact hq.of_comp (f := dsS F T hT P) (by
        rw [heq]
        exact aaiQ F T hT P j x)
end PoincareMT.M38
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aaeD
    (A : l5.{u}) (C : bhy A.carrier)
    {O : Set aTR.{u}.carrier} (hO : IsOpen O)
    (hp : ULift.up C.cI9 ∈ O) :
    let E := dXf A C.cJa
    ∃ (H : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞)
      (K : Set aTR.{u}.carrier) (δ : ℝ)
      (c : OpenPartialHomeomorph e8 aTR.{u}.carrier),
      IsCompact K ∧ K ⊆ O ∧ closure (interior K) = K ∧
      Kᶜ = E.inverse '' (H '' C.ayh) ∧
      H '' closure C.ayh ⊆ C.ayh ∧
      0 < δ ∧ c.source = univ ×ˢ Ioo (-δ) δ ∧ c.target ⊆ O ∧
      ContMDiffOn CylModel (𝓡 3) ∞ c c.source ∧
      ContMDiffOn (𝓡 3) CylModel ∞ c.symm c.target ∧
      frontier K = range (fun z : aZ => c (z, 0)) ∧
      (∀ y ∈ c.target, y ∈ K ↔ (c.symm y).2 ≤ 0) ∧
      ∀ z : e8, c z = E.inverse (H (C.collar (z.1, -z.2))) := by
  classical
  let E := dXf A C.cJa
  let f := bM7 E isClosed_singleton.isOpen_compl C.bC6
  obtain ⟨_, H, K, _, _, _, hHU, hK, hKO, gQf, _, qIJ, aUt⟩ :=
    aaeE A C hO hp
  let q := ((kal.toPartialDiffeomorph.trans
    (gQd C)).trans H.toPartialDiffeomorph).trans f.symm
  let b := q.toOpenPartialHomeomorph
  have oA (z : e8) :
      b z = E.inverse (H (C.collar (z.1, -z.2))) := rfl
  have hzero (z : aZ) : (z, (0 : ℝ)) ∈ b.source := by
    refine ⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, ?_⟩
    · change (z, -(0 : ℝ)) ∈ univ ×ˢ Ioo (-1 : ℝ) 1
      norm_num
    · change H (C.collar (z, -(0 : ℝ))) ∈ C.ayh
      rw [neg_zero]
      exact hHU ⟨C.collar (z, 0),
        (mBm C
          ((iLo C z (by norm_num)).mpr rfl)).1, rfl⟩
  have cW : frontier K = range (fun z : aZ => b (z, 0)) := by
    rw [aUt]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨z, rfl⟩ := (mBe C).symm.subset hx
      refine ⟨z, ?_⟩
      change E.inverse (H (C.collar (z, -(0 : ℝ)))) = E.inverse (H (C.collar (z, 0)))
      rw [neg_zero]
    · rintro _ ⟨z, rfl⟩
      change E.inverse (H (C.collar (z, -(0 : ℝ)))) ∈ E.inverse '' (H '' C.sphere)
      rw [neg_zero]
      exact ⟨H (C.collar (z, 0)), ⟨C.collar (z, 0),
        ((iLo C z (by norm_num)).mpr rfl), rfl⟩, rfl⟩
  let W := b.source ∩ b ⁻¹' O
  have hW : IsOpen W := b.isOpen_inter_preimage hO
  have aTp : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨z, s⟩ ⟨_, hs⟩
    have hs0 : s = 0 := hs
    subst s
    refine ⟨hzero z, hKO (hK.isClosed.frontier_subset ?_)⟩
    rw [cW]
    exact mem_range_self z
  obtain ⟨U, V, _, hV, hU, hV0, hUV⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set aZ)) isCompact_singleton hW aTp
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hV 0 (hV0 (by simp))
  have aa9 : univ ×ˢ Ioo (-r) r ⊆ W := by
    intro z hz
    exact hUV ⟨hU (mem_univ _), hrv (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hz.2)⟩
  let c := b.restrOpen (univ ×ˢ Ioo (-r) r) (isOpen_univ.prod isOpen_Ioo)
  have hcs : c.source = univ ×ˢ Ioo (-r) r :=
    inter_eq_right.mpr (fun _ hz => (aa9 hz).1)
  have hct : c.target ⊆ O := by
    intro y hy
    have h := (aa9 hy.2).2
    change b (b.symm y) ∈ O at h
    rwa [b.right_inv hy.1] at h
  have kH {z : e8} (hz : z ∈ b.source) : b z ∈ K ↔ z.2 ≤ 0 := by
    have hzs : (z.1, -z.2) ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := hz.1.1.2
    have htarget : H (C.collar (z.1, -z.2)) ∈ C.ayh := hz.2
    have hcomp : b z ∈ Kᶜ ↔ C.collar (z.1, -z.2) ∈ C.ayh := by
      rw [qIJ, oA]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
        have hxU : H x ∈ C.ayh := hHU ⟨x, subset_closure hx, rfl⟩
        have h := f.symm.toOpenPartialHomeomorph.injOn hxU htarget heq
        exact H.injective h ▸ hx
      · intro hx
        exact ⟨H (C.collar (z.1, -z.2)),
          ⟨C.collar (z.1, -z.2), hx, rfl⟩, rfl⟩
    have hmem : b z ∈ K ↔ ¬ C.collar (z.1, -z.2) ∈ C.ayh := by
      simpa only [mem_compl_iff, not_not] using hcomp.not
    rw [hmem, ka3 C z.1 hzs.2, not_lt, neg_nonneg]
  refine ⟨H, K, r, c, hK, hKO, gQf, qIJ, hHU, hr, hcs, hct,
    q.contMDiffOn_toFun.mono inter_subset_left,
    q.contMDiffOn_invFun.mono inter_subset_left, cW, ?_, oA⟩
  intro y hy
  have h := kH (c.map_target hy).1
  change b (c.symm y) ∈ K ↔ (c.symm y).2 ≤ 0 at h
  change c (c.symm y) ∈ K ↔ (c.symm y).2 ≤ 0 at h
  rwa [c.right_inv hy] at h
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S R : Set (Fin (F.event T hT).w6)) (hSR : S ⊆ R)
noncomputable def bM9 : TopologicalSpace.Opens (aN5 F T hT P R).carrier :=
  ⟨⋃ j, Set.range (dXi F T hT P S R hSR j),
    isOpen_iUnion (fun j => (mBE F T hT P S R hSR j).isOpen_range)⟩
theorem mBG :
    ∃ f : bM9 F T hT P S R hSR → (aN5 F T hT P S).carrier,
      IsOpenEmbedding f ∧ ∀ j (x : efL F T hT P S R hSR j),
        f ⟨dXi F T hT P S R hSR j x,
          Set.mem_iUnion.mpr ⟨j, Set.mem_range_self x⟩⟩ = eZT F T hT P S R hSR j x :=
  Poincare.Gluing.gJ3
    (mBE F T hT P S R hSR)
    (qJl F T hT P S R hSR) (aafU F T hT P S R hSR)
noncomputable def efK :
    bM9 F T hT P S R hSR → (aN5 F T hT P S).carrier :=
  Classical.choose (mBG F T hT P S R hSR)
theorem qJn :
    IsOpenEmbedding (efK F T hT P S R hSR) :=
  (Classical.choose_spec (mBG F T hT P S R hSR)).1
theorem iLw (j : efJ F T hT P S R)
    (x : efL F T hT P S R hSR j) :
    efK F T hT P S R hSR
      ⟨dXi F T hT P S R hSR j x, Set.mem_iUnion.mpr ⟨j, Set.mem_range_self x⟩⟩ =
        eZT F T hT P S R hSR j x :=
  (Classical.choose_spec (mBG F T hT P S R hSR)).2 j x
theorem aafQ :
    Set.range (efK F T hT P S R hSR) =
      ⋃ j, Set.range (eZT F T hT P S R hSR j) := by
  apply Set.Subset.antisymm
  · rintro q ⟨x, rfl⟩
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp x.property
    have hx : x = ⟨dXi F T hT P S R hSR j z,
        Set.mem_iUnion.mpr ⟨j, Set.mem_range_self z⟩⟩ := Subtype.ext hz.symm
    rw [hx, iLw]
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_range_self z⟩
  · intro q hq
    obtain ⟨j, z, rfl⟩ := Set.mem_iUnion.mp hq
    exact ⟨⟨dXi F T hT P S R hSR j z,
      Set.mem_iUnion.mpr ⟨j, Set.mem_range_self z⟩⟩,
        iLw F T hT P S R hSR j z⟩
theorem fsl (y : aEE F T hT P R) :
    aNk F T hT P R y ∈ bM9 F T hT P S R hSR := by
  let x : blE F T hT P R (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  refine Set.mem_iUnion.mpr ⟨Sum.inl y, x, ?_⟩
  change a5Z F T hT P R (.inl y) x = _
  rw [← cLk, eA9]
theorem qJj (y : aEE F T hT P R) :
    efK F T hT P S R hSR
      ⟨aNk F T hT P R y, fsl F T hT P S R hSR y⟩ =
        aNk F T hT P S (dfJ F T hT P S R hSR y) := by
  let x : blE F T hT P R (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  have hx := iLw F T hT P S R hSR (.inl y) x
  have heq : dXi F T hT P S R hSR (.inl y) x =
      aNk F T hT P R y := by
    change a5Z F T hT P R (.inl y) x = _
    rw [← cLk, eA9]
  have hsource : (⟨dXi F T hT P S R hSR (.inl y) x,
      Set.mem_iUnion.mpr ⟨Sum.inl y, Set.mem_range_self x⟩⟩ : bM9 F T hT P S R hSR) =
      ⟨aNk F T hT P R y, fsl F T hT P S R hSR y⟩ :=
    Subtype.ext heq
  rw [hsource] at hx
  change _ = aNk F T hT P S
    (dfJ F T hT P S R hSR (a9w F T hT P R (.inl y) x)) at hx
  rwa [eA9] at hx
theorem aafR (a : S × Bool) (x : auW) :
    efK F T hT P S R hSR
      ⟨a5Z F T hT P R (.inr (dfK F T hT S R hSR a)) x,
        Set.mem_iUnion.mpr ⟨Sum.inr a, Set.mem_range_self x⟩⟩ =
          a5Z F T hT P S (.inr a) x :=
  iLw F T hT P S R hSR (.inr a) x
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def gP8
    (B : ahm aqG.{u}) :
    ak4 aqG.{u} aQM.{u} B.closedBallᶜ Set.univ :=
  cDF (aade B) (qGp (B.map 0))
variable (B₀ B₁ : ahm aqG.{u})
  (hdisjoint : Disjoint (B₀.map '' Metric.ball 0 2) (B₁.map '' Metric.ball 0 2))
noncomputable def f5d : ahm aQM.{u} :=
  f4K B₁ (gP8 B₀)
    (bGR B₀ 1 (by norm_num)).isClosed.isOpen_compl
    isOpen_univ (qH0 B₀ B₁ hdisjoint)
theorem qH1 :
    (gP8 B₀).map '' (B₀.closedBall ∪ B₁.closedBall)ᶜ =
      (f5d B₀ B₁ hdisjoint).closedBallᶜ := by
  have hsource : B₀.closedBallᶜ \ B₁.closedBall = (B₀.closedBall ∪ B₁.closedBall)ᶜ := by
    ext x
    exact not_or.symm
  have h := qH2 B₁ (gP8 B₀)
    (bGR B₀ 1 (by norm_num)).isClosed.isOpen_compl
    isOpen_univ (qH0 B₀ B₁ hdisjoint)
  rw [hsource, ← Set.compl_eq_univ_sdiff] at h
  exact h
noncomputable def kaS :
    ak4 aqG.{u} aQM.{u}
      (B₀.closedBall ∪ B₁.closedBall)ᶜ
      (f5d B₀ B₁ hdisjoint).closedBallᶜ := by
  let E := gP8 B₀
  have hsub : (B₀.closedBall ∪ B₁.closedBall)ᶜ ⊆ B₀.closedBallᶜ :=
    fun _ hx h => hx (Or.inl h)
  refine {
    map := E.map
    inverse := E.inverse
    aoi := qH1 B₀ B₁ hdisjoint
    axZ := ?_
    tA := E.tA.mono hsub
    z7 := E.z7.mono (Set.subset_univ _)
    agA := E.agA.mono hsub
    yF := E.yF.mono (Set.subset_univ _) }
  rw [← qH1 B₀ B₁ hdisjoint]
  exact E.tA.image_image' hsub
theorem aac2 (x : aqG.{u}.carrier) :
    (kaS B₀ B₁ hdisjoint).map x =
      cDM (B₀.map 0) (cUU B₀ x) := rfl
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
def dHA {A : l5.{u}} (D : l5.{u})
    (U : Set A.carrier) : Set (a5Y A D).carrier :=
  Sum.inl '' U ∪ Set.range Sum.inr
theorem qId {A B : l5.{u}}
    (D : l5.{u}) {U : Set A.carrier} (hU : IsOpen U)
    {f : A.carrier → B.carrier} (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Sum.map f id :
      (a5Y A D).carrier → (a5Y B D).carrier) (dHA D U) := by
  intro q hq
  cases q with
  | inl x =>
      have hx : x ∈ U := by simpa [dHA] using hq
      let r : (a5Y A D).carrier → A.carrier := Sum.elim id (fun _ => x)
      have hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r :=
        ContMDiff.sumElim contMDiff_id contMDiff_const
      have hf' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (r (Sum.inl x)) :=
        hf.contMDiffAt (hU.mem_nhds hx)
      have hlocal : ContMDiffAt (𝓡 3) (𝓡 3) ∞
          (fun q => (Sum.inl (f (r q)) : (a5Y B D).carrier)) (Sum.inl x) :=
        ContMDiff.inl.contMDiffAt.comp _ (hf'.comp _ (hr _))
      apply (hlocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [isOpen_range_inl.mem_nhds (Set.mem_range_self x)] with q hq
      obtain ⟨y, rfl⟩ := hq
      rfl
  | inr x =>
      let r : (a5Y A D).carrier → D.carrier := Sum.elim (fun _ => x) id
      have hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r :=
        ContMDiff.sumElim contMDiff_const contMDiff_id
      have hlocal : ContMDiffAt (𝓡 3) (𝓡 3) ∞
          (fun q => (Sum.inr (r q) : (a5Y B D).carrier)) (Sum.inr x) :=
        ContMDiff.inr.contMDiffAt.comp _ (hr _)
      apply (hlocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [isOpen_range_inr.mem_nhds (Set.mem_range_self x)] with q hq
      obtain ⟨y, rfl⟩ := hq
      rfl
def qIe {A B : l5.{u}}
    (D : l5.{u}) {U : Set A.carrier} {V : Set B.carrier}
    (E : ak4 A B U V) (hU : IsOpen U) (hV : IsOpen V) :
    ak4 (a5Y A D) (a5Y B D)
      (dHA D U) (dHA D V) where
  map := Sum.map E.map id
  inverse := Sum.map E.inverse id
  aoi := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      rcases hq with ⟨x, hx, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨E.map x, E.aoi.subset ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr (Set.mem_range_self x)
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := E.aoi.symm ▸ hx
        exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨Sum.inr x, Or.inr (Set.mem_range_self x), rfl⟩
  axZ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      rcases hq with ⟨x, hx, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨E.inverse x, E.axZ.subset ⟨x, hx, rfl⟩, rfl⟩
      · exact Or.inr (Set.mem_range_self x)
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, rfl⟩)
      · obtain ⟨a, ha, rfl⟩ := E.axZ.symm ▸ hx
        exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨Sum.inr x, Or.inr (Set.mem_range_self x), rfl⟩
  tA := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, rfl⟩)
    · exact congrArg Sum.inl (E.tA hx)
    · rfl
  z7 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, rfl⟩)
    · exact congrArg Sum.inl (E.z7 hx)
    · rfl
  agA := qId D hU E.agA
  yF := qId D hV E.yF
theorem qIf {A : l5.{u}}
    (D : l5.{u}) {U : Set A.carrier} (hU : IsOpen U) :
    IsOpen (dHA D U) :=
  (isOpenMap_inl _ hU).union isOpen_range_inr
theorem aadI {A : l5.{u}}
    (D : l5.{u}) {U : Set A.carrier} (hU : IsClosed U) :
    IsClosed (dHA D U) :=
  (isClosedMap_inl _ hU).union isClosed_range_inr
theorem qIg {A : l5.{u}}
    (D : l5.{u}) {U V : Set A.carrier} (h : Disjoint U V) :
    Disjoint (dHA D U) (Sum.inl '' V) := by
  apply Set.disjoint_left.mpr
  rintro _ (hx | ⟨d, hd⟩) ⟨v, hv, rfl⟩
  · obtain ⟨a, ha, hav⟩ := hx
    exact Set.disjoint_left.mp h ha ((Sum.inl_injective hav).symm ▸ hv)
  · cases hd
noncomputable def mBa {A : l5.{u}}
    (B : ahm A) (D : l5.{u}) :
    ahm (a5Y A D) :=
  f4K B (f4N A D ⟨B.map 0⟩)
    isOpen_univ isOpen_range_inl (Set.subset_univ _)
theorem aadJ {A : l5.{u}}
    (B : ahm A) (D : l5.{u}) :
    (mBa B D).closedBall = Sum.inl '' B.closedBall := by
  exact ka0 B
    (f4N A D ⟨B.map 0⟩) isOpen_univ isOpen_range_inl (Set.subset_univ _)
theorem ka1 {A : l5.{u}}
    (B : ahm A) (D : l5.{u}) :
    (mBa B D).closedBallᶜ = dHA D B.closedBallᶜ := by
  rw [aadJ]
  ext q
  cases q with
  | inl x =>
      constructor
      · intro hx
        exact Or.inl ⟨x, fun h => hx ⟨x, h, rfl⟩, rfl⟩
      · rintro (⟨y, hy, heq⟩ | ⟨y, heq⟩) ⟨z, hz, hzx⟩
        · have hyx : y = x := Sum.inl_injective heq
          have bcz : z = x := Sum.inl_injective hzx
          exact hy (hyx.symm ▸ bcz ▸ hz)
        · cases heq
  | inr x =>
      constructor
      · intro _
        exact Or.inr (Set.mem_range_self x)
      · rintro _ ⟨z, _, heq⟩
        cases heq
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (B : ahm A)
theorem aae8 (v : cZ)
    (hv : v ∈ Metric.ball 0 2) (hv0 : v ≠ 0) : B.map v ≠ B.map 0 := by
  intro heq
  have jU := congrArg B.inverse heq
  rw [B.tA hv, B.tA (by simp)] at jU
  exact hv0 jU
theorem aae9
    (q : A.carrier) (hq : q ∈ connectedComponent (B.map 0)) (hq0 : q ≠ B.map 0)
    (v : cZ) (hv : v ∈ Metric.ball 0 2) (hv0 : v ≠ 0) :
    ∃ e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
      e (B.map 0) = B.map 0 ∧ e q = B.map v ∧
        ∀ x : A.carrier, x ∉ connectedComponent (B.map 0) → e x = x := by
  let O : Set A.carrier := connectedComponent (B.map 0) \ {B.map 0}
  have hopen : IsOpen (connectedComponent (B.map 0)) := (bDL A (B.map 0)).isOpen
  have hO : IsOpen O := IsOpen.sdiff hopen isClosed_singleton
  have hconn : IsPreconnected O := aafa A (B.map 0)
  have hqO : q ∈ O := ⟨hq, hq0⟩
  have hvO : B.map v ∈ O :=
    ⟨iKB B (Set.mem_image_of_mem B.map hv),
      aae8 B v hv hv0⟩
  obtain ⟨e, he, hfix⟩ :=
    qIW hO hconn q hqO (B.map v) hvO
  refine ⟨e, hfix _ (fun h => h.2 rfl), he, ?_⟩
  intro x hx
  exact hfix x (fun h => hx h.1)
theorem aafb (D : ahm A)
    (hD : D.map 0 ∈ connectedComponent (B.map 0)) (hne : D.map 0 ≠ B.map 0)
    (v : cZ) (hv : v ∈ Metric.ball 0 2) (hv0 : v ≠ 0) :
    ∃ e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
      e (B.map 0) = B.map 0 ∧ e (D.map 0) = B.map v ∧
        ∀ x : A.carrier, x ∉ connectedComponent (B.map 0) → e x = x :=
  aae9 B (D.map 0) hD hne v hv hv0
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
noncomputable def z8T :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (aEE F T hT P S)
      (aN5 F T hT P S).carrier ∞ :=
  bM7 (z8U F T hT P S) isOpen_univ (by
    rw [← iKD]
    exact (dHr F T hT P S).isOpen_range)
variable (i : Fin (F.event T hT).w6) (hi : i ∉ S)
include hi
theorem z8V : (P i).b7v.target ⊆ aEE F T hT P S := by
  intro x hx hbad
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbad
  have hij : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
  apply Set.disjoint_left.mp ((P i).f4P (P j.val) hij) hx
  apply Set.image_mono _ hj
  intro z hz
  have hz0 : z.2 = 0 := hz.2
  exact ⟨hz.1, by simpa only [hz0] using (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)⟩
noncomputable def c4f :
    Qa e8 (aEE F T hT P S) :=
  ((P i).b7v.symm.subtypeRestr (iKE F T hT P S i false)).symm
theorem mz4 :
    (c4f F T hT P S i).source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  change ((P i).b7v.symm.subtypeRestr _).target = _
  apply Set.Subset.antisymm ((P i).b7v.symm.subtypeRestr_target_subset _)
  intro z hz
  refine ⟨hz, ?_⟩
  simpa only [Set.mem_preimage, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    using z8V F T hT P S i hi ((P i).b7v.symm.map_target hz)
theorem z8W :
    (c4f F T hT P S i).target =
      Subtype.val ⁻¹' ((P i).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  change ((P i).b7v.symm.subtypeRestr _).source = _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl
theorem iKF (z : e8)
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    (c4f F T hT P S i z).val = (P i).collar z := by
  apply (P i).b7v.symm.subtypeRestr_symm_apply
    (iKE F T hT P S i false)
  change z ∈ (c4f F T hT P S i).source
  rwa [mz4 F T hT P S i hi]
noncomputable def z8X :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (aEE F T hT P S) ∞ where
  toPartialEquiv := (c4f F T hT P S i).toPartialEquiv
  open_source := (c4f F T hT P S i).open_source
  open_target := (c4f F T hT P S i).open_target
  contMDiffOn_toFun := by
    change ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (c4f F T hT P S i) (c4f F T hT P S i).source
    rw [mz4 F T hT P S i hi]
    have hv : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (Subtype.val ∘ c4f F T hT P S i) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
      (fr5 F T hT i (P i).anr (P i).bQE (P i).ccL).congr
        (fun z hz => iKF F T hT P S i hi z hz)
    intro z hz
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (aEE F T hT P S)
      (c4f F T hT P S i) (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) z).mp (hv z hz)
  contMDiffOn_invFun := by
    change ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      ((P i).cwa ∘ Subtype.val) (c4f F T hT P S i).target
    apply (iKy F T hT i
      (P i).anr (P i).bQE (P i).ccL).comp contMDiff_subtype_val.contMDiffOn
    intro y hy
    rwa [z8W F T hT P S i hi] at hy
noncomputable def bQF :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (aN5 F T hT P S).carrier ∞ :=
  (z8X F T hT P S i hi).trans (z8T F T hT P S)
theorem iKG :
    (bQF F T hT P S i hi).source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
  change (c4f F T hT P S i).source ∩
    (c4f F T hT P S i) ⁻¹' Set.univ = _
  rw [Set.preimage_univ, Set.inter_univ, mz4 F T hT P S i hi]
theorem mz5 (z : e8) :
    bQF F T hT P S i hi z =
      aNk F T hT P S (c4f F T hT P S i z) := rfl
theorem mz6 :
    bQF F T hT P S i hi '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) =
      (bQF F T hT P S i hi).target := by
  rw [← iKG F T hT P S i hi]
  exact (bQF F T hT P S i hi).toOpenPartialHomeomorph.image_source_eq_target
theorem z8Y :
    IsOpen (bQF F T hT P S i hi '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  rw [mz6]
  exact (bQF F T hT P S i hi).open_target
theorem z8Z :
    bQF F T hT P S i hi '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      aNk F T hT P S ''
        {y : aEE F T hT P S | y.val ∈ (P i).collar '' (Set.univ ×ˢ ({0} : Set ℝ))} := by
  have hsub : (Set.univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    have hz0 : z.2 = 0 := hz.2
    exact ⟨hz.1, by simpa only [hz0] using (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)⟩
  apply Set.Subset.antisymm
  · rintro q ⟨z, hz, rfl⟩
    exact ⟨c4f F T hT P S i z,
      ⟨z, hz, (iKF F T hT P S i hi z (hsub hz)).symm⟩, rfl⟩
  · rintro q ⟨y, ⟨z, hz, hzy⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [mz5]
    exact congrArg (aNk F T hT P S)
      (Subtype.ext ((iKF F T hT P S i hi z (hsub hz)).trans hzy))
end PoincareMT.M38
end
