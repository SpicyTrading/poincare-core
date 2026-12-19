/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.SeparatedMap
import PoincareCore.Part106
import PoincareCore.Part107
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => Continuous
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => LocallyPathConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem abBl
    {E V X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qg E]
    [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
    [Qd X] {e : ι → Qc X V}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2)
    (a b : {s : K.faces // s.val.card = 2} → K.vertices)
    (hab : ∀ k, (a k : E) ≠ b k)
    (hpair : ∀ k, ({(a k : E), (b k : E)} : Finset E) = k.val.val)
    (T : SimplicialComplex ℝ E) (hT : T.faces.Finite)
    (hTS : T.space = ⋃ k, segment ℝ (a k : E) (b k : E))
    (G : C(I × T.space, X)) (f g : E → X)
    (hG0 : ∀ x : T.space, G (0, x) = f x)
    (hG1 : ∀ x : T.space, G (1, x) = g x)
    (hg : e5 e g T.space)
    (C : {s : K.faces // s.val.card = 3} → Qc X V)
    (lV : ∀ s i, (e i).symm.trans (C s) ∈ jz V)
    (W : {s : K.faces // s.val.card = 3} → Set V)
    (adh : ∀ s k, k.val.val ⊆ s.val.val → ∀ (t r : I)
      (hx : AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈ T.space),
      G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩) ∈ (C s).source ∧
      C s (G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩)) ∈ W s) :
    ∃ (R : SimplicialComplex ℝ E)
      (L : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
      (Q : {s : K.faces // s.val.card = 2} → SimplicialComplex ℝ E)
      (D : ∀ s : {s : K.faces // s.val.card = 3},
        C(I × frontier (convexHull ℝ (s.val.val : Set E)), X)),
      R.faces.Finite ∧ R.aqi T ∧
      (∀ s, L s ≤ R ∧ (L s).space = frontier (convexHull ℝ (s.val.val : Set E)) ∧
        (∀ z ∈ R.faces, (∀ v ∈ z, v ∈ (L s).vertices) → z ∈ (L s).faces) ∧
        (L s).n9 (C s ∘ g)) ∧
      (∀ k, Q k ≤ R ∧ (Q k).space = segment ℝ (a k : E) (b k : E) ∧
        ∀ z ∈ R.faces, (∀ v ∈ z, v ∈ (Q k).vertices) → z ∈ (Q k).faces) ∧
      (∀ s : {s : K.faces // s.val.card = 3},
        frontier (convexHull ℝ (s.val.val : Set E)) ⊆ T.space) ∧
      (∀ (s : {s : K.faces // s.val.card = 3}) (t : I)
        (u : frontier (convexHull ℝ (s.val.val : Set E))) (hu : (u : E) ∈ T.space),
        D s (t, u) = G (t, ⟨u, hu⟩)) ∧
      (∀ (s : {s : K.faces // s.val.card = 3})
        (u : frontier (convexHull ℝ (s.val.val : Set E))), D s (0, u) = f u) ∧
      (∀ (s : {s : K.faces // s.val.card = 3})
        (u : frontier (convexHull ℝ (s.val.val : Set E))), D s (1, u) = g u) ∧
      ∀ s z, D s z ∈ (C s).source ∧ C s (D s z) ∈ W s := by
  classical
  let : Finite K.faces := hK.to_subtype
  have u6 (k : {s : K.faces // s.val.card = 2}) : {(a k : E), (b k : E)} ∈ K.faces :=
    (hpair k).symm ▸ k.val.property
  have acW (k : {s : K.faces // s.val.card = 2}) :
      segment ℝ (a k : E) (b k : E) = convexHull ℝ (k.val.val : Set E) := by
    rw [← hpair k]
    simp only [Finset.coe_pair, convexHull_pair]
  have khg (s : {s : K.faces // s.val.card = 3}) {x : E}
      (hx : x ∈ frontier (convexHull ℝ (s.val.val : Set E))) :
      ∃ k : {s : K.faces // s.val.card = 2}, k.val.val ⊆ s.val.val ∧
        x ∈ segment ℝ (a k : E) (b k : E) := by
    rw [K.kmU hdim s.val.property s.property] at hx
    obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
    obtain ⟨he, hc, hsub⟩ := K.gWL s.val.property s.property p.property
    let k : {s : K.faces // s.val.card = 2} := ⟨⟨s.val.val.erase p, he⟩, hc⟩
    exact ⟨k, hsub, (acW k).symm.subset hxp⟩
  have eiZ (s : {s : K.faces // s.val.card = 3}) :
      frontier (convexHull ℝ (s.val.val : Set E)) ⊆ T.space := by
    intro x hx
    obtain ⟨k, _, hk⟩ := khg s hx
    exact hTS.symm.subset (mem_iUnion.mpr ⟨k, hk⟩)
  let D (s : {s : K.faces // s.val.card = 3}) :
      C(I × frontier (convexHull ℝ (s.val.val : Set E)), X) :=
    G.comp ⟨fun z => (z.1, ⟨z.2, eiZ s z.2.property⟩),
      continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have gWK (s : {s : K.faces // s.val.card = 3})
      (z : I × frontier (convexHull ℝ (s.val.val : Set E))) :
      D s z ∈ (C s).source ∧ C s (D s z) ∈ W s := by
    obtain ⟨k, hks, hxk⟩ := khg s z.2.property
    rw [segment_eq_image_lineMap] at hxk
    obtain ⟨r, hr, heq⟩ := hxk
    have hrT : AffineMap.lineMap (a k : E) (b k : E) r ∈ T.space :=
      heq.symm ▸ eiZ s z.2.property
    simpa only [D, ContinuousMap.comp_apply, ContinuousMap.coe_mk, heq] using
      adh s k hks z.1 ⟨r, hr⟩ hrT
  choose J hJ hJK hJS kmV rgx afz2 using
    fun s : {s : K.faces // s.val.card = 3} =>
      K.m2H hdim s.val.property s.property
  have hJT (s : {s : K.faces // s.val.card = 3}) : (J s).space ⊆ T.space :=
    (hJS s).subset.trans (eiZ s)
  have eAQ (s : {s : K.faces // s.val.card = 3}) : MapsTo g (J s).space (C s).source := by
    intro x hx
    have h := (gWK s (1, ⟨x, (hJS s).subset hx⟩)).1
    change G (1, ⟨x, eiZ s ((hJS s).subset hx)⟩) ∈ (C s).source at h
    rw [hG1] at h
    exact h
  choose P l hP hPK hPS hPa hPb qe3 dHX czK using
    fun k : {s : K.faces // s.val.card = 2} =>
      K.rgy (hab k) (u6 k)
  have hPT (k : {s : K.faces // s.val.card = 2}) : (P k).space ⊆ T.space := by
    intro x hx
    exact hTS.symm.subset (mem_iUnion.mpr ⟨k, (hPS k).subset hx⟩)
  obtain ⟨R, L, Q, hR, hRT, hL, hQ⟩ :=
    hg.abBi T hT J hJ hJT C lV eAQ P hP hPT
  refine ⟨R, L, Q, D, hR, hRT, ?_, ?_, eiZ, ?_, ?_, ?_, gWK⟩
  · intro s
    exact ⟨(hL s).1, (hL s).2.1.trans (hJS s), (hL s).2.2⟩
  · intro k
    exact ⟨(hQ k).1, (hQ k).2.1.trans (hPS k), (hQ k).2.2⟩
  · intro s t u hu
    rfl
  · intro s u
    exact hG0 ⟨u, eiZ s u.property⟩
  · intro s u
    exact hG1 ⟨u, eiZ s u.property⟩
end Geometry.SimplicialComplex
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
theorem abAU
    {V : Type*} [Fintype V] [DecidableEq V] (A : AbstractSimplicialComplex V)
    (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card = 2)
    (P : SimpleGraph V) (hP : P ≤ A.pZ) (hPc : P.Connected)
    (D : SimpleGraph (Triangle A.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq A.toPreAbstractSimplicialComplex P)
    (hDc : D.Connected)
    (s : (ayq A.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet) :
    let q := br2 A.toPreAbstractSimplicialComplex P k9
    let e := (q s).val
    ∃ (v : V) (c : A.pZ.Walk v v)
      (t : Triangle A.toPreAbstractSimplicialComplex)
      (d : (ayq A.toPreAbstractSimplicialComplex P).Walk t t),
      c.IsCycle ∧ d.IsCycle ∧
      (∃ p ∈ c.edges, p.toFinset = e.val) ∧ s.val ∈ d.edges ∧
      (∀ p ∈ c.edges, p ∈ P.edgeSet ∨ p.toFinset = e.val) ∧
      (∀ r ∈ d.edges, r ∈ D.edgeSet ∨ r = s.val) ∧
      (∀ f : Edge A.toPreAbstractSimplicialComplex,
        ((∃ p ∈ c.edges, p.toFinset = f.val) ∧
          ∃ r : (ayq A.toPreAbstractSimplicialComplex P).edgeSet,
            r.val ∈ d.edges ∧ (q r).val = f) ↔ f = e) := by
  classical
  intro q e
  obtain ⟨u, w, huw, he⟩ := Finset.card_eq_two.mp e.property.2
  have hadj : A.pZ.Adj u w := ⟨huw, he ▸ e.property.1⟩
  let p : A.pZ.edgeSet := ⟨s(u, w), hadj⟩
  have hpP : p.val ∉ P.edgeSet := by
    intro hp
    apply (q s).property
    refine ⟨u, w, P.mem_edgeSet.mp hp, ?_⟩
    change e.val = _
    ext x
    rw [he]
    simp
  obtain ⟨v, c, hc, hpc, abAV⟩ :=
    SimpleGraph.rgr A.pZ P hP hPc p hpP
  obtain ⟨t, d, hd, hsd, abAW⟩ :=
    SimpleGraph.rgr
      (ayq A.toPreAbstractSimplicialComplex P) D hD hDc s hs
  have anH : p.val.toFinset = e.val := by
    exact Sym2.toFinset_mk_eq.trans he.symm
  have hcs (r : Sym2 V) (hr : r ∈ c.edges) :
      r ∈ P.edgeSet ∨ r.toFinset = e.val := by
    rcases abAV r hr with h | rfl
    · exact Or.inl h
    · exact Or.inr anH
  refine ⟨v, c, t, d, hc, hd, ⟨p.val, hpc, anH⟩, hsd, hcs, abAW, ?_⟩
  intro f
  constructor
  · rintro ⟨⟨r, hrc, hrf⟩, a, had, haf⟩
    rcases hcs r hrc with hrP | hre
    · obtain ⟨f', hf', hmark⟩ := A.kko P hP ⟨r, hrP⟩
      have hff : f' = f := Subtype.ext (hf'.trans hrf)
      have hfP : bEb A.toPreAbstractSimplicialComplex P f := hff ▸ hmark
      exact False.elim ((q a).property (haf.symm ▸ hfP))
    · exact Subtype.ext (hrf.symm.trans hre)
  · rintro rfl
    exact ⟨⟨p.val, hpc, anH⟩, s, hsd, rfl⟩
end AbstractSimplicialComplex
end
section
open Set
namespace Set
theorem rht
    {X κ : Type*} [Qd X] [Finite κ]
    (S : κ → Set X) (hS : ∀ i, IsClosed (S i))
    (hconn : ∀ i, IsConnected (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    {B F : Set X} (hB : IsClosed B) (hF : IsClosed F)
    (hBF : Disjoint B F) (hcover : (⋃ i, S i) = B ∪ F) (hFne : F.Nonempty) :
    ∃ (n : ℕ) (pick : Fin n ↪ κ), 0 < n ∧
      (⋃ i, S (pick i)) = F ∧
      ∀ i, ∀ x ∈ S (pick i), connectedComponentIn F x = S (pick i) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  have kH (i : κ) : S i ⊆ B ∨ S i ⊆ F := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (hconn i).isPreconnected
      B F hB hF
    · exact fun _ hx => hcover.subset (mem_iUnion.mpr ⟨i, hx⟩)
    · rw [disjoint_iff_inter_eq_empty.mp hBF, inter_empty]
  have ao3 : ∀ x ∈ F, ∃ i, S i ⊆ F ∧ x ∈ S i := by
    intro x hxF
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover.symm.subset (Or.inr hxF))
    rcases kH i with hiB | hiF
    · exact False.elim (disjoint_left.mp hBF (hiB hxi) hxF)
    · exact ⟨i, hiF, hxi⟩
  let chosen := {i : κ // S i ⊆ F}
  let n := Fintype.card chosen
  let index : Fin n ≃ chosen := (Fintype.equivFin chosen).symm
  let pick : Fin n ↪ κ :=
    ⟨fun i => (index i).val, fun _ _ h => index.injective (Subtype.ext h)⟩
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := hFne
    obtain ⟨i, hi, _⟩ := ao3 x hx
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have aeG (i : Fin n) : S (pick i) ⊆ F := (index i).property
  have hunion : (⋃ i, S (pick i)) = F := by
    apply Subset.antisymm (iUnion_subset aeG)
    intro x hx
    obtain ⟨i, hi, hxi⟩ := ao3 x hx
    refine mem_iUnion.mpr ⟨index.symm ⟨i, hi⟩, ?_⟩
    change x ∈ S (index (index.symm ⟨i, hi⟩)).val
    simpa only [index.apply_symm_apply] using hxi
  refine ⟨n, pick, hn, hunion, ?_⟩
  intro i x hx
  have hxF : x ∈ F := aeG i hx
  apply Subset.antisymm
  · have hC := isConnected_connectedComponentIn_iff.mpr hxF
    have btb : connectedComponentIn F x ⊆ ⋃ j, S j := by
      intro y hy
      exact hcover.symm.subset (Or.inr (connectedComponentIn_subset F x hy))
    have hpair : Pairwise (fun j k => S j ∩ S k ⊆ (∅ : Set X)) :=
      fun _ _ hjk => (disjoint_iff_inter_eq_empty.mp (hdisjoint hjk)).subset
    obtain ⟨j, hj⟩ := hC.eh6
      S hS btb hpair (disjoint_empty _)
    have hxj : x ∈ S j := hj (subset_closure (mem_connectedComponentIn hxF))
    have hji : j = pick i := by
      by_contra hne
      exact disjoint_left.mp (hdisjoint hne) hxj hx
    exact subset_closure.trans (hji ▸ hj)
  · exact (hconn (pick i)).isPreconnected.subset_connectedComponentIn hx (aeG i)
end Set
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.m0X
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {K Y F : Set X}
    (hK : j3 e K) (j8 : Y ∩ frontier K = F)
    {f : V2 → X} (hf : Qh f D) (hfY : MapsTo f D Y)
    (kZ : ∀ z : D, f z ∈ F ↔ (z : V2) ∈ Q) :
    (MapsTo f D K ∧ MapsTo f (ball (0 : V2) 1) (interior K)) ∨
      (MapsTo f D (interior K)ᶜ ∧ MapsTo f (ball (0 : V2) 1) Kᶜ) := by
  have kO {z : V2} (hz : z ∈ ball (0 : V2) 1) : f z ∉ frontier K := by
    intro hzF
    have hzD := ball_subset_closedBall hz
    have hF : f z ∈ F := j8 ▸ ⟨hfY hzD, hzF⟩
    have lW := (kZ ⟨z, hzD⟩).mp hF
    have hlt : dist z 0 < 1 := hz
    have heq : dist z 0 = 1 := lW
    exact (ne_of_lt hlt) heq
  have hcover : f '' ball (0 : V2) 1 ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hk : f z ∈ K
    · exact Or.inl ((mem_interior_iff_notMem_frontier hk).mpr (kO hz))
    · exact Or.inr hk
  have hdisjoint : Disjoint (interior K) Kᶜ := by
    exact Set.disjoint_left.mpr (fun _ hi hc => hc (interior_subset hi))
  have hconn : IsPreconnected (f '' ball (0 : V2) 1) :=
    (convex_ball (0 : V2) 1).isPreconnected.image f (hf.mono ball_subset_closedBall)
  have lW {z : V2} (hz : z ∈ D) (hout : z ∉ ball (0 : V2) 1) :
      f z ∈ frontier K := by
    have hzQ : z ∈ Q := le_antisymm hz (le_of_not_gt hout)
    exact (j8.symm ▸ (kZ ⟨z, hz⟩).mpr hzQ).2
  rcases hconn.subset_or_subset isOpen_interior hK.closed.isOpen_compl
      hdisjoint hcover with lU | abY
  · refine Or.inl ⟨?_, fun z hz => lU ⟨z, hz, rfl⟩⟩
    intro z hz
    by_cases hi : z ∈ ball (0 : V2) 1
    · exact interior_subset (lU ⟨z, hi, rfl⟩)
    · exact hK.closed.frontier_subset (lW hz hi)
  · refine Or.inr ⟨?_, fun z hz => abY ⟨z, hz, rfl⟩⟩
    intro z hz hi
    by_cases hzint : z ∈ ball (0 : V2) 1
    · exact abY ⟨z, hzint, rfl⟩ (interior_subset hi)
    · exact Set.disjoint_left.mp disjoint_interior_frontier hi (lW hz hzint)
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {f : E → E}
theorem n9.rfh
    (hf : K.n9 f) (hi : InjOn f K.space)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ E)
    (htc : t.card = Module.finrank ℝ E + 1)
    (huc : u.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A B : E →ᴬ[ℝ] E)
    (hA : EqOn f A (convexHull ℝ (t : Set E)))
    (hB : EqOn f B (convexHull ℝ (u : Set E))) :
    LinearMap.det A.toAffineMap.linear ≠ 0 ∧
      LinearMap.det B.toAffineMap.linear ≠ 0 ∧
      0 < LinearMap.det A.toAffineMap.linear * LinearMap.det B.toAffineMap.linear := by
  classical
  obtain ⟨p, hpS, hpt⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst, by omega⟩
  have hpT : p ∈ t := by rw [← hpt]; exact Finset.mem_insert_self p s
  obtain ⟨q, hqS⟩ := K.nonempty_of_mem_faces hs
  let b : AffineBasis t ℝ E := (K.indep ht).bY5 htc
  let i : t := ⟨p, hpT⟩
  let j : t := ⟨q, hst hqS⟩
  have hij : i ≠ j := by
    intro h
    have hpq : p = q := congrArg Subtype.val h
    exact hpS (hpq.symm ▸ hqS)
  let ell := b.coord i
  have hzero (x : E) (hx : x ∈ s) : ell x = 0 := by
    change b.coord i (b ⟨x, hst hx⟩) = 0
    apply b.coord_apply_ne
    intro h
    have hpx : p = x := congrArg Subtype.val h
    exact hpS (hpx.symm ▸ hx)
  have hell : ell.linear ≠ 0 := by
    intro h
    have hv := ell.linearMap_vsub (b i) (b j)
    rw [h, LinearMap.zero_apply] at hv
    have hi1 : ell (b i) = 1 := b.coord_apply_eq i
    have hj0 : ell (b j) = 0 := b.coord_apply_ne hij
    rw [hi1, hj0] at hv
    norm_num at hv
  have hspan : affineSpan ℝ (t : Set E) = ⊤ := by
    have hrange : Set.range b = (t : Set E) := Subtype.range_coe
    simpa only [hrange] using b.tot
  have dmc : Function.Injective A := by
    have aJQ : InjOn A (convexHull ℝ (t : Set E)) := by
      intro x hx y hy hxy
      exact hi (K.convexHull_subset_space ht hx) (K.convexHull_subset_space ht hy)
        ((hA hx).trans (hxy.trans (hA hy).symm))
    have hall := A.toAffineMap.bYI
      (convex_convexHull ℝ (t : Set E))
      (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces ht)).convexHull aJQ
    rw [affineSpan_convexHull, hspan] at hall
    exact fun x y hxy => hall (by simp) (by simp) hxy
  have aj7 : Function.Injective A.toAffineMap.linear :=
    A.toAffineMap.linear_injective_iff.mpr dmc
  have kmA : LinearMap.det A.toAffineMap.linear ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr aj7)
  have hK8 : Function.Surjective A :=
    A.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective_of_injective aj7)
  let e : E ≃ᵃ[ℝ] E := AffineEquiv.ofBijective (φ := A.toAffineMap) ⟨dmc, hK8⟩
  let inverse : E →ᴬ[ℝ] E :=
    ⟨e.symm.toAffineMap, e.symm.toAffineMap.continuous_of_finiteDimensional⟩
  let g : E → E := inverse ∘ f
  let T : E →ᵃ[ℝ] E := e.symm.toAffineMap.comp B.toAffineMap
  have hg : K.n9 g := hf.postcomp inverse
  have hginj : InjOn g K.space := fun x hx y hy hxy => hi hx hy (e.symm.injective hxy)
  have hgt {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) : g x = x := by
    change e.symm (f x) = x
    rw [hA hx]
    exact e.symm_apply_apply x
  have hgu {x : E} (hx : x ∈ convexHull ℝ (u : Set E)) : g x = T x := by
    change e.symm (f x) = e.symm (B x)
    rw [hB hx]
  have abyb (x : E) (hx : x ∈ s) : T x = x := by
    rw [← hgu (subset_convexHull ℝ _ (hsu hx))]
    exact hgt (subset_convexHull ℝ _ (hst hx))
  have hfix (k : t) (hki : k ≠ i) : T (b k) = b k := by
    have hk : k.val ∈ insert p s := hpt.symm ▸ k.property
    rcases Finset.mem_insert.mp hk with hk | hk
    · exact (hki (Subtype.ext hk)).elim
    · exact abyb k.val hk
  let c := ell (T (b i))
  have abyc : ell.comp T = c • ell := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨k, rfl⟩
    change ell (T (b k)) = c * ell (b k)
    by_cases hki : k = i
    · subst k
      rw [show ell (b i) = 1 from b.coord_apply_eq i, mul_one]
    · rw [hfix k hki, show ell (b k) = 0 from b.coord_apply_ne (Ne.symm hki), mul_zero]
  have jg (x : E) : ell (T x) = c * ell x :=
    congrArg (fun L : E →ᵃ[ℝ] ℝ => L x) abyc
  have hsource := K.m1U
    hs ht hu hsc htc huc hst hsu htu ell hell hzero
  have himage := hg.cWc hginj
    hs ht hu hsc htc huc hst hsu htu ell hell (by
      intro x hx
      rw [hgt (subset_convexHull ℝ _ (hst hx)), hzero x hx])
  rw [hgt (t.centroid_mem_convexHull (K.nonempty_of_mem_faces ht)),
    hgu (u.centroid_mem_convexHull (K.nonempty_of_mem_faces hu)), jg] at himage
  have hc : 0 < c := by
    rcases hsource with ⟨aOw, hupos⟩ | ⟨htpos, frS⟩
    · rcases himage with ⟨_, hprod⟩ | ⟨htpos, _⟩
      · exact (mul_pos_iff_of_pos_right hupos).mp hprod
      · exact (not_lt_of_ge aOw.le htpos).elim
    · rcases himage with ⟨aOw, _⟩ | ⟨_, hprod⟩
      · exact (not_lt_of_ge aOw.le htpos).elim
      · by_contra hnot
        have hnonneg := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hnot) frS.le
        exact (not_lt_of_ge hnonneg hprod).elim
  have abyd : 0 < LinearMap.det T.linear := by
    rw [b.abya i j hij T hfix]
    exact hc
  have hcomp : A.toAffineMap.comp T = B.toAffineMap := by
    ext x
    change e (e.symm (B x)) = B x
    exact e.apply_symm_apply (B x)
  have abye : A.toAffineMap.linear.comp T.linear = B.toAffineMap.linear :=
    congrArg AffineMap.linear hcomp
  have hdet : LinearMap.det A.toAffineMap.linear * LinearMap.det T.linear =
      LinearMap.det B.toAffineMap.linear := by
    rw [← LinearMap.det_comp, abye]
  have ad7 : 0 < LinearMap.det A.toAffineMap.linear *
      LinearMap.det B.toAffineMap.linear := by
    rw [← hdet, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr kmA) abyd
  refine ⟨kmA, ?_, ad7⟩
  intro dcg
  rw [dcg, mul_zero] at ad7
  exact (lt_irrefl 0) ad7
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY
theorem j3.rfJ
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X (Fin 3 → ℝ)} {R C L F : Set X}
    (hL : j3 e L) (hLc : Qe L) (hLR : L ⊆ R)
    (beF : IsConnected R) (j6 : bKn R)
    (bgj : IsConnected C) (hCR : C ⊆ R) (hBC : frontier R ⊆ C)
    (hF : Qe F) (hFi : F ⊆ interior R)
    (cW : frontier L = frontier R ∪ F)
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' L) = (Subtype.val : R → X) ⁻¹' F)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' L)) :
    ∃ (x : X) (M : Set X), x ∈ C ∧ M = _root_.connectedComponentIn L x ∧
      Qe M ∧ IsConnected M ∧ j3 e M ∧
      C ⊆ M ∧ M ⊆ L ∧ M ⊆ R ∧
      (F ∩ M).Nonempty ∧ Qe (F ∩ M) ∧ F ∩ M ⊆ interior R ∧
      Disjoint (frontier R) (F ∩ M) ∧
      frontier M = frontier R ∪ (F ∩ M) ∧
      frontier ((Subtype.val : R → X) ⁻¹' M) = (Subtype.val : R → X) ⁻¹' (F ∩ M) ∧
      ((Subtype.val : R → X) ⁻¹' C ⊆ interior ((Subtype.val : R → X) ⁻¹' M)) ∧
      (Subtype.val : R → X) ⁻¹' frontier R ⊆
        interior ((Subtype.val : R → X) ⁻¹' M) := by
  let : ConnectedSpace R := isConnected_iff_connectedSpace.mp beF
  let : Qi L := hL.locallyPathConnectedSpace
  have hCL : C ⊆ L := by
    intro y hy
    have hh := aHb (show (⟨y, hCR hy⟩ : R) ∈
      (Subtype.val : R → X) ⁻¹' C from hy)
    exact (interior_subset hh : (⟨y, hCR hy⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' L)
  obtain ⟨x, hxC⟩ := bgj.nonempty
  have hxL : x ∈ L := hCL hxC
  let M := _root_.connectedComponentIn L x
  have hMc : Qe M := Set.bnk hLc hxL
  have bNd : IsConnected M := isConnected_connectedComponentIn_iff.mpr hxL
  have hML : M ⊆ L := connectedComponentIn_subset L x
  have hMR : M ⊆ R := hML.trans hLR
  have hCM : C ⊆ M := bgj.isPreconnected.subset_connectedComponentIn hxC hCL
  have a3u := Set.m1P hL.closed hMc.isClosed hML
    (Set.bNc hxL) (hBC.trans hCM) cW hrel
  have dZN : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' M) := by
    rw [a3u.2.2]
    exact fun _ hy => ⟨hCM hy, aHb hy⟩
  have abzn : Qe ((Subtype.val : R → X) ⁻¹' M) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hMc
      (by simpa only [Subtype.range_coe] using hMR)
  have abzo : ((Subtype.val : R → X) ⁻¹' M).Nonempty :=
    ⟨⟨x, hCR hxC⟩, hCM hxC⟩
  have hFne : (F ∩ M).Nonempty := by
    have hh := j6.rdG abzn abzo
    rw [a3u.2.1] at hh
    obtain ⟨y, hy⟩ := hh
    exact ⟨y, hy⟩
  refine ⟨x, M, hxC, rfl, hMc, bNd, hL.connectedComponentIn hLc hxL,
    hCM, hML, hMR, hFne, hF.inter_right hMc.isClosed,
    inter_subset_left.trans hFi, ?_, a3u.1, a3u.2.1, dZN, ?_⟩
  · exact disjoint_left.mpr (fun _ hb hf => hb.2 (hFi hf.1))
  · exact fun _ hb => dZN (hBC hb)
end PoincareMT.aY
end
section
open Set Geometry Topology
open scoped Topology
namespace PoincareMT.aY.dO.Annuli
open Classical in
theorem abdr
    {E X : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {f : E → X}
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite) (hGS : G.space ⊆ S)
    (hcard : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (ae4 : G.space ≃ₜ G.space) (hp : ae4.f8)
    (hp2 : Function.Involutive ae4)
    (bGc : ∀ x : G.space, f (ae4 x) = f x)
    (bFW : ∀ (x : G.space) (y : E), y ∈ S → (x : E) ≠ y →
      f x = f y → y = (ae4 x : E)) :
    ∃ (n : G.lJ.pZ.ConnectedComponent → ℕ)
      (P : ∀ A, Polygon E (n A + 3))
      (mate : Equiv.Perm G.lJ.pZ.ConnectedComponent),
      Finite G.lJ.pZ.ConnectedComponent ∧
      (∀ A, Function.Injective (P A) ∧ (P A).vH ∧
        (P A).boundary ℝ =
          A.toSimpleGraph.akK (fun v ↦ (v.val : E))) ∧
      G.space = ⋃ A, (P A).boundary ℝ ∧
      Pairwise (fun A B ↦ Disjoint ((P A).boundary ℝ) ((P B).boundary ℝ)) ∧
      (∀ A, Qe ((P A).boundary ℝ) ∧ IsConnected ((P A).boundary ℝ) ∧
        IsClopen ((Subtype.val : G.space → E) ⁻¹' (P A).boundary ℝ)) ∧
      Function.Involutive mate ∧
      (∀ A (x : G.space), (x : E) ∈ (P A).boundary ℝ ↔
        (ae4 x : E) ∈ (P (mate A)).boundary ℝ) ∧
      (∀ A, f '' (P (mate A)).boundary ℝ = f '' (P A).boundary ℝ) ∧
      ∀ A B, A ≠ B → mate A ≠ B →
        Disjoint (f '' (P A).boundary ℝ) (f '' (P B).boundary ℝ) := by
  classical
  let : Finite G.vertices := (G.asy hG).to_subtype
  let Γ := G.lJ.pZ
  let pieces := fun A : Γ.ConnectedComponent ↦
    A.toSimpleGraph.akK (fun v ↦ (v.val : E))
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
    norm_num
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
  obtain ⟨n, P, hP, _, _⟩ := Γ.f6X
    (Subtype.val : G.vertices → E) hdegree Subtype.val_injective
      (fun {_ _ _ _} h h' ↦ hinter h h')
  have hPs (A : Γ.ConnectedComponent) : (P A).boundary ℝ = pieces A := (hP A).2.2
  have htop (A : Γ.ConnectedComponent) : Qe (pieces A) ∧ IsConnected (pieces A) := by
    obtain ⟨eP⟩ := (P A).blL (hP A).2.1 (hP A).1
    have hc : IsConnected ((P A).boundary ℝ) := isConnected_iff_connectedSpace.mpr
      (eP.connectedSpace_iff.mpr inferInstance)
    exact ⟨hPs A ▸ (P A).bJ6, hPs A ▸ hc⟩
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
  obtain ⟨sigma, oO, bKk⟩ := hp
  have fvL {x : E} (hx : x ∈ G.space) : sigma x ∈ G.space := by
    rw [← bKk ⟨x, hx⟩]
    exact (ae4 ⟨x, hx⟩).property
  have ddx {x : E} (hx : x ∈ G.space) : sigma (sigma x) = x := by
    rw [← bKk ⟨x, hx⟩, ← bKk (ae4 ⟨x, hx⟩)]
    exact congrArg Subtype.val (hp2 ⟨x, hx⟩)
  have avi : ∀ A : Γ.ConnectedComponent, ∃ B, sigma '' pieces A ⊆ pieces B := by
    intro A
    have hc := (htop A).2.image sigma (oO.continuousOn.mono (hsub A))
    obtain ⟨B, hB⟩ := hc.eh6 pieces
      (fun B => (htop B).1.isClosed)
      (by rintro _ ⟨x, hx, rfl⟩; exact hcover.subset (fvL (hsub A hx)))
      (g := ∅) (fun A B hAB => (disjoint_iff_inter_eq_empty.mp (hdisj hAB)).subset)
      (disjoint_empty _)
    exact ⟨B, subset_closure.trans hB⟩
  choose mate avi using avi
  have duq (A : Γ.ConnectedComponent) : mate (mate A) = A := by
    obtain ⟨x, hx⟩ := (htop A).2.nonempty
    have h1 := avi A (mem_image_of_mem sigma hx)
    have h2 := avi (mate A) (mem_image_of_mem sigma h1)
    rw [ddx (hsub A hx)] at h2
    exact aap h2 hx
  let perm : Equiv.Perm Γ.ConnectedComponent :=
    { toFun := mate, invFun := mate, left_inv := duq, right_inv := duq }
  have hmem (A : Γ.ConnectedComponent) (x : G.space) :
      (x : E) ∈ pieces A ↔ (ae4 x : E) ∈ pieces (perm A) := by
    rw [bKk]
    constructor
    · exact fun hx => avi A (mem_image_of_mem sigma hx)
    · intro hx
      have h := avi (mate A) (mem_image_of_mem sigma hx)
      rwa [duq, ddx x.property] at h
  have gF4 {x : E} (hx : x ∈ G.space) : f (sigma x) = f x := by
    rw [← bKk ⟨x, hx⟩]
    exact bGc ⟨x, hx⟩
  have a6E (A : Γ.ConnectedComponent) : f '' pieces (perm A) = f '' pieces A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub (perm A) hx
      have hxA := (hmem A ⟨sigma x, fvL hxG⟩).mpr (by
        rw [bKk, ddx hxG]
        exact hx)
      exact ⟨sigma x, hxA, gF4 hxG⟩
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub A hx
      refine ⟨sigma x, ?_, gF4 hxG⟩
      simpa only [bKk] using (hmem A ⟨x, hxG⟩).mp hx
  have iTC (A B : Γ.ConnectedComponent) (hAB : A ≠ B) (f44 : perm A ≠ B) :
      Disjoint (f '' pieces A) (f '' pieces B) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxG := hsub A hx
    have hzG := hsub B hz
    by_cases hxz : x = z
    · exact hAB (aap hx (hxz.symm ▸ hz))
    · have heq := bFW ⟨x, hxG⟩ z (hGS hzG) hxz (hxy.trans hzy.symm)
      exact f44 (aap ((hmem A ⟨x, hxG⟩).mp hx) (heq ▸ hz))
  refine ⟨n, P, perm, inferInstance, hP, ?_, ?_, ?_, duq, ?_, ?_, ?_⟩
  · simpa only [hPs] using hcover
  · simpa only [hPs] using hdisj
  · intro A
    simpa only [hPs] using ⟨(htop A).1, (htop A).2, hclopen A⟩
  · simpa only [hPs] using hmem
  · simpa only [hPs] using a6E
  · simpa only [hPs] using iTC
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace PoincareMT.aY.dO
local notation "I01" => Icc (0 : ℝ) 1
local notation "I12" => Icc (1 : ℝ) 2
theorem mSq
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} {a b c : E} (p : I01 ≃ₜ U) (q : I01 ≃ₜ V)
    (hp : p.f8) (hq : q.f8)
    (hp0 : (p (0 : unitInterval) : E) = a) (hp1 : (p (1 : unitInterval) : E) = b)
    (hq0 : (q (0 : unitInterval) : E) = b) (hq1 : (q (1 : unitInterval) : E) = c)
    (hUV : U ∩ V = {b}) : c8 ℝ (U ∪ V) {a, c} := by
  obtain ⟨r, hr, hr0, hr1⟩ :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).aDH
      (show (0 : ℝ) ≠ 1 by norm_num)
  obtain ⟨s, hs, hs0, hs1⟩ :=
    (aa2 (show (1 : ℝ) < 2 by norm_num)).aDH
      (show (1 : ℝ) ≠ 2 by norm_num)
  change (r (0 : unitInterval) : ℝ) = 0 at hr0
  change (r (1 : unitInterval) : ℝ) = 1 at hr1
  change (s (0 : unitInterval) : ℝ) = 1 at hs0
  change (s (1 : unitInterval) : ℝ) = 2 at hs1
  let e := p.symm.trans r
  let f := q.symm.trans s
  have oq : I01 ∩ I12 = ({1} : Set ℝ) := by
    ext x
    constructor
    · intro hx
      exact le_antisymm hx.1.2 hx.2.1
    · rintro rfl
      norm_num
  have adq (x : U) : (x : E) ∈ V ↔ (e x : ℝ) ∈ I12 := by
    obtain ⟨t, rfl⟩ := p.surjective x
    have hleft : (p t : E) ∈ V ↔ t = 1 := by
      have hmem : (p t : E) ∈ V ↔ (p t : E) = b := by
        rw [← mem_singleton_iff, ← hUV]
        simp only [mem_inter_iff, (p t).property, true_and]
      rw [hmem, ← hp1]
      exact Subtype.coe_injective.eq_iff.trans p.injective.eq_iff
    have hright : (r t : ℝ) ∈ I12 ↔ t = 1 := by
      have hmem : (r t : ℝ) ∈ I12 ↔ (r t : ℝ) = 1 := by
        rw [← mem_singleton_iff, ← oq]
        simp only [mem_inter_iff, (r t).property, true_and]
      rw [hmem]
      exact ⟨fun h ↦ r.injective (Subtype.ext (h.trans hr1.symm)), fun h ↦ h ▸ hr1⟩
    simpa only [e, Homeomorph.trans_apply, p.symm_apply_apply] using hleft.trans hright.symm
  have hagree (x : E) (hxU : x ∈ U) (hxV : x ∈ V) :
      (e ⟨x, hxU⟩ : ℝ) = f ⟨x, hxV⟩ := by
    have hx : x = b := hUV.subset ⟨hxU, hxV⟩
    have hpX : (⟨x, hxU⟩ : U) = p 1 := Subtype.ext (hx.trans hp1.symm)
    have hqX : (⟨x, hxV⟩ : V) = q 0 := Subtype.ext (hx.trans hq0.symm)
    simp only [hpX, hqX, e, f, Homeomorph.trans_apply, p.symm_apply_apply,
      q.symm_apply_apply, hr1, hs0]
  obtain ⟨H, hH, hHU, hHV⟩ := Homeomorph.a8h e f
    (hp.symm.trans hr) (hq.symm.trans hs) adq hagree
  have hcover : I01 ∪ I12 = Icc (0 : ℝ) 2 := Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have abhs : c8 ℝ (I01 ∪ I12) {(0 : ℝ), 2} := by
    rw [hcover]
    exact aa2 (by norm_num)
  have haU : a ∈ U := hp0 ▸ (p 0).property
  have hcV : c ∈ V := hq1 ▸ (q 1).property
  have hHa : (H ⟨a, Or.inl haU⟩ : ℝ) = 0 := by
    have h := hHU (p 0)
    simpa only [hp0, e, Homeomorph.trans_apply, p.symm_apply_apply, hr0] using h
  have hHc : (H ⟨c, Or.inr hcV⟩ : ℝ) = 2 := by
    have h := hHV (q 1)
    simpa only [hq1, f, Homeomorph.trans_apply, q.symm_apply_apply, hs1] using h
  apply abhs.bnm (by
    rintro x (rfl | hx)
    · exact Or.inl haU
    · exact Or.inr (mem_singleton_iff.mp hx ▸ hcV)) H hH
  intro x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hx | hx)
    · left
      have heq : x = ⟨a, Or.inl haU⟩ := Subtype.ext hx
      rw [heq]
      exact hHa
    · right
      have heq : x = ⟨c, Or.inr hcV⟩ := Subtype.ext hx
      rw [heq]
      exact hHc
  · rintro (hx | hx)
    · exact Or.inl (congrArg Subtype.val (H.injective (Subtype.ext (hx.trans hHa.symm))))
    · exact Or.inr (congrArg Subtype.val (H.injective (Subtype.ext (hx.trans hHc.symm))))
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
noncomputable def bNm (second : Bool) (t : unitInterval) : unitInterval :=
  ⟨if second then 1 - (t : ℝ) / 2 else (t : ℝ) / 2, by
    cases second <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith [t.property.1, t.property.2]⟩
noncomputable def cVv (second : Bool) (t : unitInterval) : V2 :=
  acZ (bNm second t)
def cLW (second : Bool) : Set V2 := range (cVv second)
theorem egP (second : Bool) (t : unitInterval) :
    cVv second t =
      if second then
        if (t : ℝ) ≤ 1 / 2 then ![-1, -1 + 4 * (t : ℝ)]
        else ![-3 + 4 * (t : ℝ), 1]
      else
        if (t : ℝ) ≤ 1 / 2 then ![-1 + 4 * (t : ℝ), -1]
        else ![1, -3 + 4 * (t : ℝ)] := by
  unfold cVv
  rw [Wall.dYM]
  cases second <;> simp only [bNm, Bool.false_eq_true, if_false, if_true]
  all_goals
    split_ifs <;> ext j <;> fin_cases j <;> norm_num <;>
      linarith [t.property.1, t.property.2]
@[simp] theorem gSt (second : Bool) :
    cVv second 0 = (ajf : V2) := by
  rw [egP]
  cases second <;> norm_num [ajf, bQS]
@[simp] theorem mSH (second : Bool) :
    cVv second 1 = (bQS 2 : V2) := by
  rw [egP]
  cases second <;> norm_num [bQS] <;> rfl
theorem kkq (second : Bool) (t : unitInterval) :
    (cVv second t 0 + cVv second t 1 + 2) / 4 = (t : ℝ) := by
  rw [egP]
  cases second <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals split_ifs <;> norm_num <;> ring
theorem abht (second : Bool) :
    Function.Injective (cVv second) := by
  intro s t h
  apply Subtype.ext
  rw [← kkq second s, ← kkq second t, h]
theorem mJn (second : Bool) : Qf (cVv second) := by
  apply continuous_subtype_val.comp (acZ.continuous.comp _)
  apply Continuous.subtype_mk
  cases second <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact continuous_subtype_val.div_const 2
  · exact continuous_const.sub (continuous_subtype_val.div_const 2)
noncomputable def gSd (second : Bool) :
    I01 ≃ₜ cLW second :=
  ((mJn second).isClosedEmbedding
    (abht second)).isEmbedding.toHomeomorph
@[simp] theorem afzz (second : Bool) (t : I01) :
    (gSd second t : V2) = cVv second t := rfl
theorem q8H (second : Bool) :
    (gSd second).f8 := by
  let A : ℝ →ᴬ[ℝ] ℝ := if second then
    ContinuousAffineMap.const ℝ ℝ 1 - (1 / 2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
    else (1 / 2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
  obtain ⟨K, hK, oD, _⟩ := khG
  have hA : fF A I01 :=
    ⟨K, hK, oD, K.wY A⟩
  have hmap : MapsTo A I01 I01 := by
    intro t ht
    cases second <;> change _ ≤ _ ∧ _ ≤ _ <;>
      simp only [A, Bool.false_eq_true, if_false, if_true,
        ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_smul,
        ContinuousAffineMap.coe_const, ContinuousAffineMap.coe_id,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, id_eq, Function.const_apply] <;>
      constructor <;> linarith [ht.1, ht.2]
  refine ⟨dYL ∘ A,
    khG.comp hA hmap, ?_⟩
  intro t
  change cVv second t = dYL (A t)
  have heq : A t = (bNm second t : ℝ) := by
    cases second <;> simp [A, bNm] <;> ring
  rw [heq, khF]
  rfl
theorem mJ0 (second : Bool) : cLW second ⊆ Q := by
  rintro x ⟨t, rfl⟩
  exact (acZ (bNm second t)).property
theorem mJo :
    cLW false ∪ cLW true = Q := by
  apply Subset.antisymm
  · exact union_subset (mJ0 false) (mJ0 true)
  · intro x hx
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hb (i : Fin 2) : -1 ≤ x i ∧ x i ≤ 1 := by
      apply abs_le.mp
      simpa only [Real.norm_eq_abs, hn] using norm_le_pi_norm x i
    have he : x 1 = -1 ∨ x 0 = 1 ∨ x 0 = -1 ∨ x 1 = 1 := by
      by_contra! he
      have hlt : ‖x‖ < 1 := (pi_norm_lt_iff (by norm_num)).mpr (by
        intro i
        rw [Real.norm_eq_abs, abs_lt]
        fin_cases i <;> constructor <;> rcases hb 0 with ⟨h00, h01⟩ <;>
          rcases hb 1 with ⟨h10, h11⟩ <;> grind)
      linarith
    let t : unitInterval := ⟨(x 0 + x 1 + 2) / 4,
      ⟨by linarith [(hb 0).1, (hb 1).1], by linarith [(hb 0).2, (hb 1).2]⟩⟩
    have hf (h : x 1 = -1 ∨ x 0 = 1) : cVv false t = x := by
      rw [egP]
      simp only [Bool.false_eq_true, if_false]
      rcases h with h | h <;> split_ifs <;> ext i <;> fin_cases i <;>
        norm_num [t] at * <;> linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]
    have ht (h : x 0 = -1 ∨ x 1 = 1) : cVv true t = x := by
      rw [egP]
      simp only [if_true]
      rcases h with h | h <;> split_ifs <;> ext i <;> fin_cases i <;>
        norm_num [t] at * <;> linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]
    rcases he with h | h | h | h
    · exact Or.inl ⟨t, hf (Or.inl h)⟩
    · exact Or.inl ⟨t, hf (Or.inr h)⟩
    · exact Or.inr ⟨t, ht (Or.inl h)⟩
    · exact Or.inr ⟨t, ht (Or.inr h)⟩
theorem mJm :
    cLW false ∩ cLW true =
      {(ajf : V2), (bQS 2 : V2)} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, t, h⟩
    have hst : s = t := by
      apply Subtype.ext
      rw [← kkq false s, ← kkq true t, h]
    subst t
    have h0 := congrFun h 0
    rw [egP, egP] at h0
    simp only [Bool.false_eq_true, if_false, if_true] at h0
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [if_pos hs, if_pos hs] at h0
      change (-1 : ℝ) = -1 + 4 * (s : ℝ) at h0
      have hs0 : s = 0 := by
        apply Subtype.ext
        change (s : ℝ) = 0
        linarith
      simp [hs0]
    · rw [if_neg hs, if_neg hs] at h0
      change -3 + 4 * (s : ℝ) = (1 : ℝ) at h0
      have hs1 : s = 1 := by
        apply Subtype.ext
        change (s : ℝ) = 1
        linarith
      simp [hs1]
  · intro hx
    rcases hx with hx | hx
    · subst x
      exact ⟨⟨0, gSt false⟩, ⟨0, gSt true⟩⟩
    · change x = (bQS 2 : V2) at hx
      subst x
      exact ⟨⟨1, mSH false⟩, ⟨1, mSH true⟩⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem abjo {f : ℝ → E}
    (hf : fF f (Icc (0 : ℝ) 1))
    (abD : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f x = f y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) :
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ) (Q : Polygon E (n + 1)),
      3 ≤ n + 1 ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧
      Function.Injective Q ∧ Q.vH ∧
      Q.boundary ℝ = f '' Icc (0 : ℝ) 1 ∧
      (∀ j, Q j = f (t j.castSucc)) ∧
      ∀ j, Q.edgeSet ℝ j = f '' Icc (t j.castSucc) (t j.succ) := by
  classical
  obtain ⟨B, hB, hB0, hB1, oA⟩ := hf.mXO zero_le_one
  let T := B ∪ ({(1 : ℝ) / 3, 2 / 3} : Finset ℝ)
  have hBT : (B : Set ℝ) ⊆ T := fun x hx => Finset.mem_union_left _ hx
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hB hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num
  obtain ⟨n, t, ht, ht0, ht1, hrange, o8⟩ := T.iUL
    zero_lt_one hT (hBT hB0) (hBT hB1)
  have hmem (j : Fin (n + 2)) : t j ∈ Icc (0 : ℝ) 1 := hT (hrange ▸ mem_range_self j)
  have hsize : 3 ≤ n + 1 := by
    obtain ⟨j, hj⟩ := hrange.symm ▸ (show (1 : ℝ) / 3 ∈ (T : Set ℝ) by simp [T])
    obtain ⟨k, hk⟩ := hrange.symm ▸ (show (2 : ℝ) / 3 ∈ (T : Set ℝ) by simp [T])
    have h0j : (0 : Fin (n + 2)) < j := ht.lt_iff_lt.mp (by rw [ht0, hj]; norm_num)
    have hjk : j < k := ht.lt_iff_lt.mp (by rw [hj, hk]; norm_num)
    have hkl : k < Fin.last (n + 1) := ht.lt_iff_lt.mp (by rw [ht1, hk]; norm_num)
    change 0 < j.val at h0j
    change j.val < k.val at hjk
    change k.val < n + 1 at hkl
    omega
  let Q : Polygon E (n + 1) := ⟨fun j => f (t j.castSucc)⟩
  have j6 : f 0 = f 1 := (abD _ ⟨le_rfl, zero_le_one⟩ _ ⟨zero_le_one, le_rfl⟩).mpr
    (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have cHf (j : Fin (n + 1)) : Q (finRotate _ j) = f (t j.succ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [finRotate_last]
      change f (t 0) = f (t (Fin.last (n + 1)))
      rw [ht0, ht1]
      exact j6
    · have hk : finRotate (n + 1) k.castSucc = k.succ := finRotate_of_lt k.isLt
      rw [hk]
      rfl
  have hQ (j : Fin (n + 1)) : Q j = f (t j.castSucc) := rfl
  have u6 (j : Fin (n + 1)) : Q.edgeSet ℝ j = f '' Icc (t j.castSucc) (t j.succ) := by
    obtain ⟨A, hA⟩ := oA _ _ (hmem _).1 (hmem _).2
      (ht Fin.castSucc_lt_succ) ((o8 j).mono_right hBT)
    have acW : A '' affineSegment ℝ (t j.castSucc) (t j.succ) =
        affineSegment ℝ (A (t j.castSucc)) (A (t j.succ)) :=
      affineSegment_image A.toAffineMap _ _
    rw [Polygon.edgeSet, hQ, cHf, hA (left_mem_Icc.mpr (ht Fin.castSucc_lt_succ).le),
      hA (right_mem_Icc.mpr (ht Fin.castSucc_lt_succ).le), ← acW,
      affineSegment_eq_segment, segment_eq_Icc (ht Fin.castSucc_lt_succ).le]
    exact hA.image_eq.symm
  have hQi : Function.Injective Q := by
    intro j k hjk
    rcases (abD _ (hmem _) _ (hmem _)).mp hjk with heq | ⟨_, hk⟩ | ⟨hj, _⟩
    · exact Fin.castSucc_injective _ (ht.injective heq)
    · have hlt := ht (show k.castSucc < Fin.last (n + 1) from k.isLt)
      rw [ht1, hk] at hlt
      exact (lt_irrefl _ hlt).elim
    · have hlt := ht (show j.castSucc < Fin.last (n + 1) from j.isLt)
      rw [ht1, hj] at hlt
      exact (lt_irrefl _ hlt).elim
  have oL (j : Fin (n + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ)) : r ∈ Icc (0 : ℝ) 1 :=
    ⟨(hmem _).1.trans hr.1, hr.2.trans (hmem _).2⟩
  have agu (j : Fin (n + 1)) {r : ℝ}
      (hr : r = t j.castSucc ∨ r = t j.succ) : f r ∈ (Q.aq4 j : Set E) := by
    rcases hr with rfl | rfl
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · rw [← cHf]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have kkI (j : Fin (n + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ)) (he : r = 0 ∨ r = 1) :
      r = t j.castSucc ∨ r = t j.succ := by
    rcases he with rfl | rfl
    · exact Or.inl (le_antisymm (hmem _).1 hr.1)
    · exact Or.inr (le_antisymm hr.2 (hmem _).2)
  have hQs : Q.vH := by
    intro j k x hx
    by_cases hjk : j = k
    · subst k
      rw [inter_self, ← Q.brM]
      exact hx.1
    · obtain ⟨r, hr, hrx⟩ := (u6 j).subset hx.1
      obtain ⟨s, hs, hsx⟩ := (u6 k).subset hx.2
      apply subset_convexHull ℝ _
      rcases (abD _ (oL j hr) _ (oL k hs)).mp (hrx.trans hsx.symm) with
        hrs | ⟨hr0, hs1⟩ | ⟨hr1, hs0⟩
      · subst s
        obtain ⟨hj, hk⟩ := ht.mXP hjk hr hs
        exact ⟨hrx ▸ agu j hj, hsx ▸ agu k hk⟩
      · exact ⟨hrx ▸ agu j (kkI j hr (Or.inl hr0)),
          hsx ▸ agu k (kkI k hs (Or.inr hs1))⟩
      · exact ⟨hrx ▸ agu j (kkI j hr (Or.inr hr1)),
          hsx ▸ agu k (kkI k hs (Or.inl hs0))⟩
  have hQb : Q.boundary ℝ = f '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨r, hr, rfl⟩ := (u6 j).subset hj
      exact ⟨r, oL j hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨j, hj⟩ := ht.monotone.bpv
        (show r ∈ Icc (t 0) (t (Fin.last (n + 1))) by rwa [ht0, ht1])
      exact mem_iUnion.mpr ⟨j, (u6 j).symm.subset ⟨r, hj, rfl⟩⟩
  exact ⟨n, t, Q, hsize, ht, ht0, ht1, hQi, hQs, hQb, hQ, u6⟩
theorem mD5 {f : ℝ → E}
    (hf : fF f (Icc (0 : ℝ) 1))
    (abD : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f x = f y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Function.Injective Q ∧
      Q.vH ∧ Q.boundary ℝ = f '' Icc (0 : ℝ) 1 := by
  obtain ⟨n, _, Q, hsize, _, _, _, hQi, hQs, hQb, _, _⟩ :=
    abjo hf abD
  refine ⟨n + 1 - 3, ?_⟩
  rw [Nat.sub_add_cancel hsize]
  exact ⟨Q, hQi, hQs, hQb⟩
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
theorem e5.gRM
    {E F X ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    {e : ι → Qc X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (Q : Qc X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ L : SimplicialComplex ℝ F, L.faces.Finite ∧
      L.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space := by
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.adC hK)
  let A : Set K.space := (fun x => f x) ⁻¹' (Q.symm '' J.space)
  let O : Set K.space := (fun x => f x) ⁻¹' Q.source
  have hcompact : Qe (Q.symm '' J.space) :=
    (J.adC hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)
  have hA : Qe A :=
    (hcompact.isClosed.preimage hf.continuousOn.domRestrict).isCompact
  have hO : IsOpen O := Q.open_source.preimage hf.continuousOn.domRestrict
  have hAO : A ⊆ O := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hx
    change Q.symm y = f x at heq
    change f x ∈ Q.source
    rw [← heq]
    exact Q.map_target (hJQ hy)
  obtain ⟨N, V, hN, hNK, _, hAV, hVN, hNO⟩ :=
    K.kdB hK hA hO hAO
  have hNQ : MapsTo f N.space Q.source := by
    intro x hx
    exact hNO (show (⟨x, hNK hx⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hx)
  have hfN := hf.restrict_finite N hN hNK
  have aae := hfN.c4F N hN Q hQ hNQ
  obtain ⟨B, hB, hBs⟩ := aae.a9z
  obtain ⟨L, hL, hLs⟩ := B.a2f J hB hJ
  refine ⟨L, hL, hLs.trans ?_⟩
  rw [hBs]
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    exact ⟨⟨f x, ⟨mem_image_of_mem f (hNK hx), hNQ hx⟩, rfl⟩, hz⟩
  · rintro ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hz⟩
    have hxA : (⟨x, hx⟩ : K.space) ∈ A :=
      ⟨Q (f x), hz, Q.left_inv hfx⟩
    have hxN : x ∈ N.space :=
      hVN (mem_image_of_mem Subtype.val (hAV hxA))
    exact ⟨⟨x, hxN, rfl⟩, hz⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
theorem kiB {D s : Set P2}
    (H : (I ×ˢ I : Set P2) ≃ₜ D) (p : I ≃ₜ s) {c : ℝ} (hc : c ∈ I)
    (kH : ∀ t : I, (H ⟨(t, c), t.property, hc⟩ : P2) = p t)
    (z : (I ×ˢ I : Set P2)) : (H z : P2) ∈ s ↔ (z : P2).2 = c := by
  constructor
  · intro hz
    let t := p.symm ⟨H z, hz⟩
    have hh : H z = H ⟨(t, c), t.property, hc⟩ := by
      apply Subtype.ext
      rw [kH]
      exact (congrArg Subtype.val (p.apply_symm_apply ⟨H z, hz⟩)).symm
    exact congrArg (fun w : (I ×ˢ I : Set P2) ↦ (w : P2).2) (H.injective hh)
  · intro hz
    have hh : z = ⟨(z.val.1, c), z.property.1, hc⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl hz
    rw [hh, kH ⟨z.val.1, z.property.1⟩]
    exact (p ⟨z.val.1, z.property.1⟩).property
theorem q3l {D s : Set P2}
    (H : (I ×ˢ I : Set P2) ≃ₜ D) (p : I ≃ₜ s) {c : ℝ} (hc : c ∈ I)
    (kH : ∀ t : I, (H ⟨(c, t), hc, t.property⟩ : P2) = p t)
    (z : (I ×ˢ I : Set P2)) : (H z : P2) ∈ s ↔ (z : P2).1 = c := by
  constructor
  · intro hz
    let t := p.symm ⟨H z, hz⟩
    have hh : H z = H ⟨(c, t), hc, t.property⟩ := by
      apply Subtype.ext
      rw [kH]
      exact (congrArg Subtype.val (p.apply_symm_apply ⟨H z, hz⟩)).symm
    exact congrArg (fun w : (I ×ˢ I : Set P2) ↦ (w : P2).1) (H.injective hh)
  · intro hz
    have hh : z = ⟨(c, z.val.2), hc, z.property.2⟩ := by
      apply Subtype.ext
      exact Prod.ext hz rfl
    rw [hh, kH ⟨z.val.2, z.property.2⟩]
    exact (p ⟨z.val.2, z.property.2⟩).property
theorem mSE {D s₀ s₁ l r : Set P2} {a b c d : P2}
    (hD : c8 P2 D ((s₀ ∪ s₁) ∪ (l ∪ r)))
    (p₀ : I ≃ₜ s₀) (p₁ : I ≃ₜ s₁) (q₀ : I ≃ₜ l) (q₁ : I ≃ₜ r)
    (hp₀ : p₀.f8) (hp₁ : p₁.f8)
    (hq₀ : q₀.f8) (hq₁ : q₁.f8)
    (hp₀a : (p₀ ⟨0, by norm_num⟩ : P2) = a)
    (hp₀b : (p₀ ⟨1, by norm_num⟩ : P2) = b)
    (hp₁c : (p₁ ⟨0, by norm_num⟩ : P2) = c)
    (hp₁d : (p₁ ⟨1, by norm_num⟩ : P2) = d)
    (q3r : (q₀ ⟨0, by norm_num⟩ : P2) = a)
    (q3s : (q₀ ⟨1, by norm_num⟩ : P2) = c)
    (q3t : (q₁ ⟨0, by norm_num⟩ : P2) = b)
    (q3u : (q₁ ⟨1, by norm_num⟩ : P2) = d)
    (hs : Disjoint s₀ s₁) (hlr : Disjoint l r)
    (h₀l : s₀ ∩ l = {a}) (h₀r : s₀ ∩ r = {b})
    (h₁l : s₁ ∩ l = {c}) (h₁r : s₁ ∩ r = {d}) :
    ∃ H : (I ×ˢ I : Set P2) ≃ₜ D, H.f8 ∧
      (∀ t : I, (H ⟨(t, 0), t.property, by norm_num⟩ : P2) = p₀ t) ∧
      (∀ t : I, (H ⟨(t, 1), t.property, by norm_num⟩ : P2) = p₁ t) ∧
      (∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) = q₀ t) ∧
      (∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) = q₁ t) := by
  classical
  let A : P2 → ℝ := fun z ↦ if hz : z ∈ l then (q₀.symm ⟨z, hz⟩ : ℝ)
    else if hz : z ∈ r then (q₁.symm ⟨z, hz⟩ : ℝ) else if z ∈ s₁ then 1 else 0
  have hleft (t : I) : A (q₀ t) = t := by simp [A, (q₀ t).property]
  have hright (t : I) : A (q₁ t) = t := by
    have hn : (q₁ t : P2) ∉ l := fun h ↦ disjoint_left.mp hlr h (q₁ t).property
    simp [A, hn, (q₁ t).property]
  have acR (t : I) : A (p₀ t) = 0 := by
    by_cases hl : (p₀ t : P2) ∈ l
    · have hh : (p₀ t : P2) = a := h₀l.subset ⟨(p₀ t).property, hl⟩
      rw [hh, ← q3r, hleft]
    by_cases hr : (p₀ t : P2) ∈ r
    · have hh : (p₀ t : P2) = b := h₀r.subset ⟨(p₀ t).property, hr⟩
      rw [hh, ← q3t, hright]
    have hn : (p₀ t : P2) ∉ s₁ := disjoint_left.mp hs (p₀ t).property
    simp [A, hl, hr, hn]
  have htop (t : I) : A (p₁ t) = 1 := by
    by_cases hl : (p₁ t : P2) ∈ l
    · have hh : (p₁ t : P2) = c := h₁l.subset ⟨(p₁ t).property, hl⟩
      rw [hh, ← q3s, hleft]
    by_cases hr : (p₁ t : P2) ∈ r
    · have hh : (p₁ t : P2) = d := h₁r.subset ⟨(p₁ t).property, hr⟩
      rw [hh, ← q3u, hright]
    simp [A, hl, hr, (p₁ t).property]
  obtain ⟨B, hB, _, hB₀, hB₁, hBl, hBr⟩ :=
    Homeomorph.iPC zero_lt_one p₀ p₁ q₀ q₁
      hp₀ hp₁ hq₀ hq₁ A acR htop hleft hright hlr
      (hp₀a.trans q3r.symm) (hp₀b.trans q3t.symm)
      (hp₁c.trans q3s.symm) (hp₁d.trans q3u.symm)
  have agg : c8 P2 (I ×ˢ I : Set P2)
      (((I ×ˢ {0}) ∪ (I ×ˢ {1})) ∪ (({0} ×ˢ I) ∪ ({1} ×ˢ I))) := by
    have h := (aa2 zero_lt_one).prod (aa2 zero_lt_one)
    convert h using 1
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨H, hH, hHB, _⟩ := agg.exists_extension hD B hB
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (congrArg Subtype.val (hHB ⟨(t, 0), Or.inl (Or.inl ⟨t.property, rfl⟩)⟩)).trans (hB₀ t)
  · intro t
    exact (congrArg Subtype.val (hHB ⟨(t, 1), Or.inl (Or.inr ⟨t.property, rfl⟩)⟩)).trans (hB₁ t)
  · intro t
    exact (congrArg Subtype.val (hHB ⟨(0, t), Or.inr (Or.inl ⟨rfl, t.property⟩)⟩)).trans (hBl t)
  · intro t
    exact (congrArg Subtype.val (hHB ⟨(1, t), Or.inr (Or.inr ⟨rfl, t.property⟩)⟩)).trans (hBr t)
end PoincareMT.aY.dO
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def source : Set P2 := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
def iG : Set C3 := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
noncomputable def height (b u : ℝ) : ℝ := max |u| b
noncomputable def bEe (b : ℝ) (positive : Bool) (u : ℝ) : ℝ :=
  if positive then height b u else -height b u
noncomputable def strip (b : ℝ) (positive : Bool) (p : P2) : C3 :=
  ((p.2, bEe b positive p.2), p.1)
noncomputable def alternate (b : ℝ) (positive : Bool) (p : P2) : C3 :=
  ((bEe b positive p.2, p.2), p.1)
private theorem jJ4 (b u : ℝ) : 0 ≤ height b u :=
  (abs_nonneg u).trans (le_max_left _ _)
private theorem abps (b : ℝ) (positive : Bool) (u : ℝ) :
    |bEe b positive u| = height b u := by
  cases positive <;> simp [bEe, abs_of_nonneg (jJ4 b u)]
theorem iUq (b : ℝ) (positive : Bool) :
    Qf (strip b positive) ∧ Qf (alternate b positive) := by
  constructor
  · cases positive with
    | false =>
      change Qf (fun p : P2 => ((p.2, -max |p.2| b), p.1))
      fun_prop
    | true =>
      change Qf (fun p : P2 => ((p.2, max |p.2| b), p.1))
      fun_prop
  · cases positive with
    | false =>
      change Qf (fun p : P2 => ((-max |p.2| b, p.2), p.1))
      fun_prop
    | true =>
      change Qf (fun p : P2 => ((max |p.2| b, p.2), p.1))
      fun_prop
theorem mRA (b : ℝ) (positive : Bool) :
    IsEmbedding (strip b positive) ∧ IsEmbedding (alternate b positive) := by
  have hs : Function.LeftInverse (fun z : C3 => (z.2, z.1.1)) (strip b positive) :=
    fun _ => rfl
  have ha : Function.LeftInverse (fun z : C3 => (z.2, z.1.2)) (alternate b positive) :=
    fun _ => rfl
  exact ⟨hs.isEmbedding (by fun_prop) (iUq b positive).1,
    ha.isEmbedding (by fun_prop) (iUq b positive).2⟩
theorem iRw (b : ℝ) (positive : Bool) :
    fF (strip b positive) source ∧
      fF (alternate b positive) source := by
  have afm := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, e, he, _⟩ := afm
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
  have ht := (K.wY
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hu := (K.wY
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hn := (K.wY
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have habs : fF (fun p : P2 => |p.2|) K.space := by
    apply (hu.max hn).congr
    intro p _
    exact (abs_eq_max_neg (a := p.2)).symm
  have hb := (K.wY
    (ContinuousAffineMap.const ℝ P2 b)).afb hK
  have hh : fF (fun p : P2 => height b p.2) K.space := habs.max hb
  have hsign : fF
      (fun p : P2 => bEe b positive p.2) K.space := by
    cases positive with
    | false => exact (hh.postcomp (-ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
    | true => exact hh
  change K.space = source at hKs
  rw [← hKs]
  exact ⟨(hu.prod_mk hsign).prod_mk ht, (hsign.prod_mk hu).prod_mk ht⟩
theorem aa5d {b : ℝ} (hb : 0 < b) :
    (∀ p q : P2, 2 * b ≤ (strip b true p).1.2 - (strip b false q).1.2) ∧
      Disjoint (range (strip b true)) (range (strip b false)) ∧
      Disjoint (range (alternate b true)) (range (alternate b false)) := by
  have o8 (p q : P2) : 2 * b ≤ height b p.2 - -height b q.2 := by
    have hp : b ≤ height b p.2 := le_max_right _ _
    have hq : b ≤ height b q.2 := le_max_right _ _
    linarith
  have hne (p q : P2) : height b p.2 ≠ -height b q.2 := by
    intro heq
    have hbound := o8 p q
    linarith
  refine ⟨o8, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro z ⟨p, hp⟩ ⟨q, hq⟩
    exact hne p q (congrArg (fun w : C3 => w.1.2) (hp.trans hq.symm))
  · rintro z ⟨p, hp⟩ ⟨q, hq⟩
    exact hne p q (congrArg (fun w : C3 => w.1.1) (hp.trans hq.symm))
theorem kkh {b : ℝ} (positive : Bool) (p : P2) (hp : b ≤ |p.2|) :
    strip b positive p = strip 0 positive p ∧
      alternate b positive p = alternate 0 positive p := by
  have h : height b p.2 = height 0 p.2 := by
    rw [height, height, max_eq_left hp, max_eq_left (abs_nonneg p.2)]
  constructor
  · simp only [strip, bEe, h]
  · simp only [alternate, bEe, h]
theorem b7W {b : ℝ} (hb : b < 1) (t : ℝ) :
    strip b true (t, -1) = ((-1, 1), t) ∧
      strip b true (t, 1) = ((1, 1), t) ∧
      strip b false (t, -1) = ((-1, -1), t) ∧
      strip b false (t, 1) = ((1, -1), t) ∧
      alternate b true (t, -1) = ((1, -1), t) ∧
      alternate b true (t, 1) = ((1, 1), t) ∧
      alternate b false (t, -1) = ((-1, -1), t) ∧
      alternate b false (t, 1) = ((-1, 1), t) := by
  simp [strip, alternate, bEe, height, max_eq_left hb.le]
theorem b3q {b : ℝ} (hb : b ≤ 1) (positive : Bool) :
    MapsTo (strip b positive) source iG ∧ MapsTo (alternate b positive) source iG := by
  have hsign (p : P2) (hp : p ∈ source) : bEe b positive p.2 ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abps]
    exact max_le (abs_le.mpr hp.2) hb
  exact ⟨fun p hp => ⟨⟨hp.2, hsign p hp⟩, hp.1⟩,
    fun p hp => ⟨⟨hsign p hp, hp.2⟩, hp.1⟩⟩
end PoincareMT.aY.dO.aef
end
section
open Set
namespace Geometry
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem fF.f73
    {f : E → F} {S : Set E} (hf : fF f S)
    (H : Finset (F →ᵃ[ℝ] ℝ)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = S ∩ {x | ∀ A ∈ H, A (f x) ≤ 0} := by
  classical
  obtain ⟨K, hK, rfl, q7⟩ := hf
  let : Finite K.faces := hK.to_subtype
  have aqP (s : K.faces) : ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.space = convexHull ℝ (s.val : Set E) ∩
        {x | ∀ A ∈ H, A (f x) ≤ 0} := by
    obtain ⟨a, ha⟩ := q7 s.val s.property
    obtain ⟨aa2n, b6E⟩ :=
      s.val.cLO (K.indep s.property)
    have hcompact := s.val.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨C, hC, hCs⟩ :=
      hcompact.b3f aa2n b6E
    let pull := H.image (fun A => A.comp a.toAffineMap)
    obtain ⟨L, hL, hLs⟩ := C.bKa hC pull
    refine ⟨L, hL, hLs.trans ?_⟩
    rw [hCs]
    ext x
    constructor
    · rintro ⟨hx, f8A⟩
      refine ⟨hx, fun A hA => ?_⟩
      have h := f8A (A.comp a.toAffineMap)
        (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
      change A (a x) ≤ 0 at h
      rwa [← ha hx] at h
    · rintro ⟨hx, f8A⟩
      refine ⟨hx, ?_⟩
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      change A (a x) ≤ 0
      rw [← ha hx]
      exact f8A A hA
  choose L hL hLs using aqP
  obtain ⟨J, hJ, hJs, _⟩ :=
    SimplicialComplex.bcW L hL
  refine ⟨J, hJ, hJs.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    rw [hLs s] at hs
    exact ⟨K.convexHull_subset_space s.property hs.1, hs.2⟩
  · rintro ⟨hx, f8A⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    refine mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    rw [hLs]
    exact ⟨hxs, f8A⟩
theorem fF.mI8
    [FiniteDimensional ℝ F] {f : E → F} {S : Set E}
    (hf : fF f S) (c : F) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = S ∩ {x | f x = c} := by
  classical
  obtain ⟨H, hH⟩ := ({c} : Finset F).cLO
    (affineIndependent_of_subsingleton ℝ _)
  have f8A (x : E) : (∀ A ∈ H, A (f x) ≤ 0) ↔ f x = c := by
    change f x ∈ {y | ∀ A ∈ H, A y ≤ 0} ↔ f x = c
    rw [← hH]
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
  obtain ⟨L, hL, hLs⟩ := hf.f73 H
  exact ⟨L, hL, hLs.trans (by ext x; simp only [mem_inter_iff,
    mem_ofPred_eq, f8A])⟩
theorem fF.q09
    [FiniteDimensional ℝ F] [Qa G] [Qb ℝ G]
    [FiniteDimensional ℝ G] {f : E → G} {g : F → G} {S : Set E} {T : Set F}
    (hf : fF f S) (hg : fF g T) :
    ∃ L : SimplicialComplex ℝ (E × F), L.faces.Finite ∧
      L.space = {z | z.1 ∈ S ∧ z.2 ∈ T ∧ f z.1 = g z.2} := by
  let difference : G × G →ᴬ[ℝ] G :=
    (ContinuousLinearMap.fst ℝ G G - ContinuousLinearMap.snd ℝ G G).toContinuousAffineMap
  have hdiff := (hf.prodMap hg).postcomp difference
  obtain ⟨L, hL, hLs⟩ := hdiff.mI8 0
  refine ⟨L, hL, hLs.trans ?_⟩
  ext z
  change ((z.1 ∈ S ∧ z.2 ∈ T) ∧ f z.1 - g z.2 = 0) ↔
    z.1 ∈ S ∧ z.2 ∈ T ∧ f z.1 = g z.2
  simp only [sub_eq_zero, and_assoc]
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K : SimplicialComplex ℝ E)
theorem abk9
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ K.vertices := by
  classical
  have hcard : (s ∩ t).card ≤ 1 := by
    by_contra h
    have htwo : 2 ≤ (s ∩ t).card := by omega
    have hs' : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      ((hdim s hs).trans htwo)
    have ht' : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      ((hdim t ht).trans htwo)
    exact hne (hs'.symm.trans ht')
  have hcv : Convex ℝ ((s ∩ t : Finset E) : Set E) :=
    (Finset.card_le_one_iff_subsingleton.mp hcard).convex
  intro x hx
  have h := K.inter_subset_convexHull hs ht hx
  rw [← Finset.coe_inter, hcv.convexHull_eq] at h
  exact K.down_closed hs
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp h).1)
    (Finset.singleton_nonempty x)
theorem abhU [Qg E]
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    {a b : E} (ha : a ∈ K.vertices) (hb : b ∈ K.vertices)
    (ahG : segment ℝ a b ⊆ K.space)
    (kO : Disjoint (openSegment ℝ a b) K.vertices) :
    ({a, b} : Finset E) ∈ K.faces := by
  classical
  let : Finite K.faces := hK.to_subtype
  have hconnected : IsConnected (openSegment ℝ a b) :=
    (convex_openSegment a b).isConnected ⟨midpoint ℝ a b, midpoint_mem_openSegment a b⟩
  have hcover : openSegment ℝ a b ⊆
      ⋃ s : K.faces, convexHull ℝ (s.val : Set E) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp
      (ahG (openSegment_subset_segment ℝ a b hx))
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨s, hs⟩ := hconnected.eh6
    (fun s : K.faces => convexHull ℝ (s.val : Set E))
    (fun s => s.val.finite_toSet.isClosed_convexHull ℝ) hcover
    (fun s t hst => K.abk9 hdim s.property t.property
      (fun h => hst (Subtype.ext h))) kO
  have oL : segment ℝ a b ⊆ convexHull ℝ (s.val : Set E) :=
    segment_subset_closure_openSegment.trans hs
  have has : a ∈ s.val := (K.vertex_mem_convexHull_iff ha s.property).mp
    (oL (left_mem_segment ℝ a b))
  have hbs : b ∈ s.val := (K.vertex_mem_convexHull_iff hb s.property).mp
    (oL (right_mem_segment ℝ a b))
  exact K.down_closed s.property
    (Finset.insert_subset_iff.mpr ⟨has, Finset.singleton_subset_iff.mpr hbs⟩)
    (Finset.insert_nonempty _ _)
end Geometry.SimplicialComplex
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
theorem abkZ
    (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected)
    (aJE : LinearMap.ker
      (ak5 K.lJ.toPreAbstractSimplicialComplex) =
      LinearMap.range (apR K.lJ.toPreAbstractSimplicialComplex)) :
    ∃ T : SimpleGraph (K.abX C).vertices,
      T ≤ (K.abX C).lJ.pZ ∧ T.IsTree ∧
      (ayq
        (K.abX C).lJ.toPreAbstractSimplicialComplex T).IsTree :=
  by
    classical
    let J := K.abX C
    let i := K.cVR J (K.aqj C)
    let : Fintype J.vertices := Fintype.ofInjective i i.injective
    exact J.lJ.mVP
      (K.gTN C)
      (K.f8B C k9)
      (K.khA C hpure abz)
      (K.aa2o C hpure k9 abz aJE)
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.aCl
theorem abhm {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {C P : Set E} {ε : ℝ} (H : aCl C P ε) (t : I) :
    (H.map t).toOpenPartialHomeomorph ∈ jz E := by
  apply (amL _).mpr
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.a3s
      (E := E) isCompact_singleton isOpen_univ (subset_univ {x})
  obtain ⟨L, hL, hLs, iUB⟩ :=
    (H.q8B t K hK).1
  refine ⟨L, hL, ?_, subset_univ _, iUB⟩
  rw [hLs]
  exact hxK (mem_singleton x)
end Geometry.aCl
end
section
open Set Geometry
namespace ContinuousLinearMap
theorem abhZ
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ (w : E) (H : E ≃ₜ E), w ≠ 0 ∧
      H.toOpenPartialHomeomorph ∈ jz E ∧ H 0 = 0 ∧
      ∀ x : E,
        ((∃ t : ℝ, 0 ≤ t ∧ x = t • u) ∨ (∃ t : ℝ, 0 ≤ t ∧ x = t • v)) ↔
          ∃ t : ℝ, H x = t • w := by
  obtain ⟨ell, w, q8Q, afzA, jBc, H, hPL, hzero, _, abH, mo⟩ :=
    q8R hu hv hne
  have hw : w ≠ 0 := by
    intro h
    have h01 : (0 : ℝ) = 1 := by simpa only [h, map_zero] using jBc
    exact zero_ne_one h01
  refine ⟨w, H, hw, hPL, hzero, ?_⟩
  intro x
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t * ell u, abH t ht⟩
    · exact ⟨t, mo t ht⟩
  · rintro ⟨t, ht⟩
    by_cases ht0 : 0 ≤ t
    · exact Or.inr ⟨t, ht0, H.injective (ht.trans (mo t ht0).symm)⟩
    · have aOw : t < 0 := lt_of_not_ge ht0
      have hquot : 0 ≤ t / ell u := div_nonneg_of_nonpos aOw.le q8Q.le
      have heq : (t / ell u) * ell u = t := div_mul_cancel₀ t (ne_of_lt q8Q)
      refine Or.inl ⟨t / ell u, hquot, H.injective ?_⟩
      rw [ht, abH _ hquot, heq]
theorem abh0
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ, 0 < t → u ≠ t • v) :
    ∃ (w : E) (H : (E × ℝ) ≃ₜ (E × ℝ)), w ≠ 0 ∧
      H.toOpenPartialHomeomorph ∈ jz (E × ℝ) ∧ H 0 = 0 ∧
      (∀ x : E × ℝ, (H x).2 = x.2) ∧
      ∀ x : E × ℝ,
        ((∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u) ∨
          (∃ t : ℝ, 0 ≤ t ∧ x.1 = t • v)) ↔
          ∃ t : ℝ, (H x).1 = t • w := by
  obtain ⟨w, F, hw, akw, avB, oL⟩ :=
    abhZ hu hv hne
  let H := F.prodCongr (Homeomorph.refl ℝ)
  refine ⟨w, H, hw, ?_, ?_, fun _ => rfl, fun x => oL x.1⟩
  · have hF : k7 F univ ∧
        k7 F.symm univ := akw
    have hid : k7 (id : ℝ → ℝ) univ :=
      adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
    constructor
    · change k7 (Prod.map F id) univ
      simpa only [univ_prod_univ] using hF.1.prodMap hid
    · change k7 (Prod.map F.symm id) univ
      simpa only [univ_prod_univ] using hF.2.prodMap hid
  · change (F 0, (0 : ℝ)) = 0
    rw [avB]
    rfl
end ContinuousLinearMap
end
section
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
local notation "AA" => A.lJ.toPreAbstractSimplicialComplex
open Classical in
theorem q7H (hAK : A ≤ K)
    (k9 : ∀ t : Triangle KA, (cED KA t).card =
      if t.val.map (Function.Embedding.subtype _) ∈ A.faces then 1 else 2)
    (hconn : (dt4 KA).Connected)
    (f9Y : ∀ e : Edge AA, (azV AA e).card = 2)
    (t : Triangle AA) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA).dualMap) +
        Nat.card (bgo KA) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 KA).dualMap) + 1 := by
  classical
  let B : Triangle KA → Prop := fun q =>
    q.val.map (Function.Embedding.subtype _) ∈ A.faces
  let W := K.klB A hAK
  let T := LinearMap.range (cMk KA).dualMap
  let Z := LinearMap.ker (ak5 KA).dualMap
  have hW : Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (LinearMap.ker (ak5 AA).dualMap) :=
    (Submodule.equivMapOfInjective
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (K.a9C A hAK 3)).dualMap
      (aa3i _) (LinearMap.ker (ak5 AA).dualMap)).finrank_eq.symm
  have ht : B (K.a9C A hAK 3 t) := by
    change (K.a9C A hAK 3 t).val.map
      (Function.Embedding.subtype _) ∈ A.faces
    rw [K.e2m]
    exact t.property.1
  have hinj := aa28 KA B k9 hconn
    ⟨K.a9C A hAK 3 t, ht⟩
  have hT : Module.finrank (ZMod 2) T = Nat.card (bgo KA) := by
    have h := LinearMap.finrank_range_of_inj hinj
    rw [Subspace.dual_finrank_eq, Module.finrank_pi] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have hInf : Module.finrank (ZMod 2) (W ⊓ T : Submodule (ZMod 2) _) = 1 := by
    change Module.finrank (ZMod 2)
      (K.klB A hAK ⊓ LinearMap.range (cMk KA).dualMap :
        Submodule (ZMod 2) (Module.Dual (ZMod 2) (Triangle KA → ZMod 2))) = 1
    rw [K.abqy A hAK k9 hconn f9Y]
    exact finrank_span_singleton (K.abgl A hAK t)
  have hWZ : W ≤ Z := K.abqx A hAK
  have hTZ : T ≤ Z := by
    rintro z ⟨c, rfl⟩
    exact aa2V KA c
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W T
  have hle := Submodule.finrank_mono (sup_le hWZ hTZ)
  rw [hInf, hW, hT] at hdim
  dsimp only [Z] at hle
  omega
end Geometry.SimplicialComplex
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {V : Type*} [Qg V] (A : AbstractSimplicialComplex V)
  (T : SimpleGraph V) (hT : T ≤ A.pZ)
theorem q8j (s : A.faces) :
    s ∈ Set.range (A.cMF T hT) ↔ s.val.card = 1 ∨
      ∃ e : Edge A.toPreAbstractSimplicialComplex,
        bEb A.toPreAbstractSimplicialComplex T e ∧ s.val = e.val := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with v | q
    · exact Or.inl (Finset.card_singleton v)
    · obtain ⟨e, he, hmark⟩ := A.kko T hT q
      exact Or.inr ⟨e, hmark, he.symm⟩
  · rintro (hcard | ⟨e, he, hs⟩)
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      exact ⟨Sum.inl v, Subtype.ext hv.symm⟩
    · obtain ⟨u, v, huv, he⟩ := he
      refine ⟨Sum.inr ⟨s(u, v), T.mem_edgeSet.mpr huv⟩, Subtype.ext ?_⟩
      change (s(u, v)).toFinset = s.val
      rw [Sym2.toFinset_mk_eq, hs, he]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
variable [Fintype V]
  (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
    (azV A.toPreAbstractSimplicialComplex e).card = 2)
omit [Qg V] in
theorem abgY (s : A.faces) :
    s ∈ Set.range (cWg A.toPreAbstractSimplicialComplex T k9) ↔
      s.val.card = 3 ∨ ∃ e : Edge A.toPreAbstractSimplicialComplex,
        ¬bEb A.toPreAbstractSimplicialComplex T e ∧ s.val = e.val := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with q | t
    · exact Or.inl q.property.2
    · exact Or.inr ⟨(br2
        A.toPreAbstractSimplicialComplex T k9 t).val,
        (br2
          A.toPreAbstractSimplicialComplex T k9 t).property, rfl⟩
  · rintro (hcard | ⟨e, he, hs⟩)
    · exact ⟨Sum.inl ⟨s.val, s.property, hcard⟩, rfl⟩
    · refine ⟨Sum.inr ((br2
        A.toPreAbstractSimplicialComplex T k9).symm ⟨e, he⟩), Subtype.ext ?_⟩
      change ((br2 A.toPreAbstractSimplicialComplex T k9)
        ((br2 A.toPreAbstractSimplicialComplex T k9).symm
          ⟨e, he⟩)).val.val = s.val
      rw [Equiv.apply_symm_apply]
      exact hs.symm
theorem q8k
    (hbound : ∀ s ∈ A.faces, s.card ≤ 3) :
    Set.range (cWg A.toPreAbstractSimplicialComplex T k9) =
      (Set.range (A.cMF T hT))ᶜ := by
  classical
  ext s
  change s ∈ Set.range (cWg A.toPreAbstractSimplicialComplex T k9) ↔
    ¬s ∈ Set.range (A.cMF T hT)
  rw [A.abgY T k9,
    A.q8j T hT]
  constructor
  · rintro (aGy | ⟨e, he, hse⟩) (hone | ⟨f, hf, hsf⟩)
    · omega
    · have htwo : s.val.card = 2 := by rw [hsf]; exact f.property.2
      omega
    · have htwo : s.val.card = 2 := by rw [hse]; exact e.property.2
      omega
    · have hef : e = f := Subtype.ext (hse.symm.trans hsf)
      exact he (hef.symm ▸ hf)
  · intro hnot
    have hone : s.val.card ≠ 1 := fun h => hnot (Or.inl h)
    by_cases htwo : s.val.card = 2
    · let e : Edge A.toPreAbstractSimplicialComplex := ⟨s.val, s.property, htwo⟩
      refine Or.inr ⟨e, ?_, rfl⟩
      intro he
      exact hnot (Or.inr ⟨e, he, rfl⟩)
    · have hpos : 0 < s.val.card :=
        Finset.card_pos.mpr (A.isRelLowerSet_faces s.property).1
      have hle := hbound s.val s.property
      exact Or.inl (by omega)
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E)
theorem eCq :
    (⋃ C : K.lJ.pZ.ConnectedComponent,
      (K.abX C).space) = K.space := by
  ext x
  constructor
  · rintro hx
    obtain ⟨C, hC⟩ := mem_iUnion.mp hx
    exact zV (K.aqj C) hC
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs
    have hv : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
    let C := K.lJ.pZ.connectedComponentMk ⟨v, hv⟩
    have hvC : v ∈ (K.abX C).vertices :=
      (K.gTQ C ⟨v, hv⟩).mpr rfl
    have hsC : s ∈ (K.abX C).faces :=
      K.cc8 C hvC hs (Finset.singleton_subset_iff.mpr hvs)
    exact mem_iUnion.mpr ⟨C, (K.abX C).convexHull_subset_space hsC hxs⟩
theorem c4W :
    Pairwise (fun C D : K.lJ.pZ.ConnectedComponent =>
      Disjoint (K.abX C).space (K.abX D).space) := by
  intro C D hCD
  apply disjoint_left.mpr
  intro x hxC hxD
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxC
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxD
  have hx := K.inter_subset_convexHull hs.1 ht.1 ⟨hxs, hxt⟩
  obtain ⟨v, hvs, hvt⟩ := convexHull_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨a, haC, hav⟩ := hs.2 v hvs
  obtain ⟨b, hbD, hbv⟩ := ht.2 v hvt
  have hab : a = b := Subtype.ext (hav.trans hbv.symm)
  exact disjoint_left.mp
    (K.lJ.pZ.pairwise_disjoint_supp_connectedComponent hCD)
    haC (hab.symm ▸ hbD)
theorem fvN
    (hK : K.faces.Finite) {s : Set E} (hs : IsConnected s) (hsK : s ⊆ K.space) :
    ∃ C : K.lJ.pZ.ConnectedComponent,
      s ⊆ (K.abX C).space := by
  let : Finite K.vertices := (K.asy hK).to_subtype
  have hclosed (C : K.lJ.pZ.ConnectedComponent) :
      IsClosed (K.abX C).space :=
    ((K.abX C).adC
      (hK.subset (fun _ ht => ht.1))).isClosed
  have hcover : s ⊆ ⋃ C : K.lJ.pZ.ConnectedComponent,
      (K.abX C).space := by
    rw [K.eCq]
    exact hsK
  have hpair : Pairwise (fun C D : K.lJ.pZ.ConnectedComponent =>
      (K.abX C).space ∩ (K.abX D).space ⊆ (∅ : Set E)) :=
    fun _ _ h => (disjoint_iff_inter_eq_empty.mp
      (K.c4W h)).subset
  obtain ⟨C, hC⟩ := hs.eh6
    (fun C => (K.abX C).space) hclosed hcover hpair (disjoint_empty s)
  exact ⟨C, subset_closure.trans hC⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {V E : Type*} [Qa V] [Qb ℝ V]
  [FiniteDimensional ℝ V] [Qg V]
  [Qa E] [Qb ℝ E]
theorem n9.iN0 [Qg E]
    {K : SimplicialComplex ℝ V} {f : V → E} (hf : K.n9 f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) {s : Finset V} (hs : s ∈ K.faces)
    (hconn : IsConnected ((hf.afc hinj).aaQ (s.image f)).space) :
    IsConnected (K.aaQ s).space := by
  rw [(hf.gVo hinj hs).1] at hconn
  have hfL : (K.aaQ s).n9 f := fun t ht => hf t ht.1
  have bjP : InjOn f (K.aaQ s).space :=
    hinj.mono (zV (fun _ ht => ht.1))
  exact isConnected_iff_connectedSpace.mpr
    ((hfL.homeomorphImage (cwM hK s) bjP).connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp hconn))
variable [FiniteDimensional ℝ E]
theorem iQg
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (ac6 : ∀ p : V, {p} ∈ K.faces → ∃ a : V → E,
      (K.ags {p}).n9 a ∧
      InjOn a (K.ags {p}).space ∧
      a p ∈ interior (a '' (K.ags {p}).space)) :
    ∀ s ∈ K.faces, s.card < Module.finrank ℝ E → IsConnected (K.aaQ s).space := by
  classical
  intro s hs hscard
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨p, hps⟩
  have hp : {p} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  obtain ⟨a, hf, hinj, hint⟩ := ac6 p hp
  let S := K.ags {p}
  have hS : S.faces.Finite := gZf hK {p}
  have hsS : s ∈ S.faces := ⟨hs, by simpa [Finset.singleton_union, hps] using hs⟩
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hS
  have hsJ : s.image a ∈ J.faces :=
    (hf.aNm hinj (S.subset_space hsS)).mpr hsS
  have cEc : a p ∈ interior J.space := by
    rw [hf.akX hinj]
    exact hint
  have dtr : (s.image a).card = s.card :=
    Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS))
  have hdim : Module.finrank ℝ (affineSpan ℝ ((s.image a : Finset E) : Set E)).direction =
      s.card - 1 := J.bzb hsJ (by omega)
  have hcodim : Module.finrank ℝ (affineSpan ℝ ((s.image a : Finset E) : Set E)).direction + 1 <
      Module.finrank ℝ E := by rw [hdim]; omega
  have ace := J.kkr hJ hsJ hcodim
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  have hsource := hf.iN0 hinj hS hsS ace
  exact (K.coZ
    (Finset.singleton_subset_iff.mpr hps)) ▸ hsource
theorem abTl
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (ac6 : ∀ p : V, {p} ∈ K.faces → ∃ a : V →ᴬ[ℝ] E,
      InjOn a (K.ags {p}).space ∧
      a p ∈ interior (a '' (K.ags {p}).space)) :
    ∀ s ∈ K.faces, s.card < Module.finrank ℝ E → IsConnected (K.aaQ s).space := by
  apply K.iQg hK
  intro p hp
  obtain ⟨a, hinj, hint⟩ := ac6 p hp
  exact ⟨a, (K.ags {p}).wY a, hinj, hint⟩
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acWW (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : Qe s) (hcv : Convex ℝ s)
    (hs0 : (0 : E) ∈ interior s) (L : E →ₗ[ℝ] ℝ)
    (oD : K.space = frontier s ∩ {x | 1 ≤ L x}) :
    ∃ e : (frontier s ∩ {x | 1 ≤ L x} : Set E) ≃ₜ (s ∩ {x | L x = 1} : Set E),
      e.f8 ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 → (e x : E) = x) ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 ↔ (e x : E) ∈ frontier s) := by
  classical
  have aUt : K.space ⊆ frontier s := oD.subset.trans inter_subset_left
  have hlin := K.cLu hcv hs0 aUt
  have hinj := (hcv.bNb hs0).mono aUt
  let r : E → ℝ := fun x => (L x)⁻¹
  have hLx (x : E) (hx : x ∈ K.space) : 1 ≤ L x := (oD ▸ hx).2
  have hr (x : E) (hx : x ∈ K.vertices) : 0 < r x :=
    inv_pos.mpr (zero_lt_one.trans_le (hLx x (K.vertices_subset_space hx)))
  let R := K.cxv hlin hinj r hr
  have agu (x : E) (hx : x ∈ K.space) : r x • x ∈ s ∩ {y | L y = 1} := by
    have hp : 0 < L x := zero_lt_one.trans_le (hLx x hx)
    have hle : r x ≤ 1 := (inv_le_one₀ hp).mpr (hLx x hx)
    refine ⟨?_, ?_⟩
    · simpa only [smul_zero, zero_add] using hcv (interior_subset hs0)
        (hs.isClosed.frontier_subset (aUt hx))
        (sub_nonneg.mpr hle) (inv_nonneg.mpr hp.le) (sub_add_cancel 1 (r x))
    · change L ((L x)⁻¹ • x) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  have aJ4 : R.space ⊆ s ∩ {x | L x = 1} := by
    intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hyu
    exact convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact agu v (K.subset_space hu hv))
      (hcv.inter ((convex_singleton (1 : ℝ)).linear_preimage L)) hyu
  have fmY : R.space = s ∩ {x | L x = 1} := by
    apply Subset.antisymm aJ4
    rintro y ⟨hyS, hyL⟩
    have hy0 : y ≠ 0 := by intro he; simp [he] at hyL
    obtain ⟨x, hx, a, ha, hya⟩ := hs.fxN hcv hs0 hyS hy0
    have hprod : a * L x = 1 := by
      simpa only [mem_ofPred_eq, hya, map_smul, smul_eq_mul] using hyL
    have hxp : 0 < L x := (mul_pos_iff.mp (hprod.symm ▸ zero_lt_one)).resolve_right
      (fun h => (not_lt_of_ge ha.1.le) h.1) |>.2
    have hxL : 1 ≤ L x := by nlinarith [mul_le_mul_of_nonneg_right ha.2 hxp.le]
    have hxK : x ∈ K.space := oD.symm ▸ And.intro hx hxL
    have hxy : NormedSpace.normalize x = NormedSpace.normalize y := by
      rw [hya, normalize_smul_of_pos ha.1]
    have hnorm : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space := by
      rw [K.ge1 hlin hinj r hr]
      exact ⟨x, hxK, hxy⟩
    obtain ⟨z, hz, hzy⟩ := hnorm
    have heq : z = y := L.rLN
      (s := s ∩ {x | L x = 1}) (fun _ hw => hw.2) (aJ4 hz) ⟨hyS, hyL⟩ hzy
    exact heq ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    K.geW hK hlin hinj r hr
  have hfix (x : E) (hx : x ∈ K.space) (hxL : L x = 1) : f x = x := by
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hx
    let A : E →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ E 1
    let v := u.filter (fun z => A z = 0)
    have hxv : x ∈ convexHull ℝ (v : Set E) := by
      have hv : (v : Set E) = (u : Set E) ∩ {z | A z = 0} := by
        ext z
        simp only [v, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      rw [hv]
      exact u.ciY A
        (fun z hz => sub_nonneg.mpr (hLx z (K.subset_space hu hz))) hxu
        (by change L x - 1 = 0; rw [hxL, sub_self])
    have aZy := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxv⟩)
    have hvK := K.down_closed hu (Finset.filter_subset _ _) aZy
    obtain ⟨a, ha⟩ := hf v hvK
    have hav (z : E) (hz : z ∈ v) : a z = z := by
      have hzA := (Finset.mem_filter.mp hz).2
      have hzL : L z = 1 := sub_eq_zero.mp hzA
      rw [← ha (subset_convexHull ℝ _ hz), hfv (K.ala hvK hz)]
      simp only [r, hzL, inv_one, one_smul]
    exact (ha hxv).trans ((AffineMap.eqOn_affineSpan
      (f := a.toAffineMap) (g := AffineMap.id ℝ E) hav) (convexHull_subset_affineSpan _ hxv))
  let G := (Homeomorph.setCongr oD.symm).trans (e.trans (Homeomorph.setCongr fmY))
  have he : e.f8 := ⟨f, ⟨K, hK, rfl, hf⟩, hef⟩
  have axV (x : (frontier s ∩ {x | 1 ≤ L x} : Set E)) : (G x : E) = f x :=
    hef ⟨x, oD.symm ▸ x.property⟩
  have atp (x : (frontier s ∩ {x | 1 ≤ L x} : Set E)) (hxL : L (x : E) = 1) :
      (G x : E) = x := (axV x).trans (hfix x (oD.symm ▸ x.property) hxL)
  refine ⟨G, he.setCongr oD fmY, atp, fun x => ?_⟩
  constructor
  · intro hx
    rw [atp x hx]
    exact x.property.1
  · intro hx
    let z : (frontier s ∩ {x | 1 ≤ L x} : Set E) := ⟨G x, hx, (G x).property.2.ge⟩
    have hGz : G z = G x := Subtype.ext (atp z (G x).property.2)
    have hz : (z : E) = x := congrArg Subtype.val (G.injective hGz)
    exact hz ▸ (G x).property.2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
theorem gYE (i : ι ⊕ ι) : bwR i ≠ 0 := by
  intro h
  have hv := congrArg (fun L : (ι → ℝ) →ₗ[ℝ] ℝ => L (fun _ => 1)) h
  cases i <;> simp [bwR] at hv
theorem gb5 :
    Metric.closedBall (0 : ι → ℝ) 1 = {x | ∀ i, bwR i x ≤ 1} := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx i
    exact (eg8 i x).trans hx
  · intro hx
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hp : x i ≤ 1 := hx (.inl i)
    have hn : -x i ≤ 1 := hx (.inr i)
    exact abs_le.mpr ⟨by linarith, hp⟩
end Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem IsCompact.rmp {s : Set E} (hs : Qe s)
    (hcv : Convex ℝ s) (hne : (interior s).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (oD : K.space = s)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ e : s ≃ₜ Metric.closedBall (0 : ι → ℝ) 1, e.f8 ∧
      ∀ x : s, (x : E) ∈ frontier s ↔
        (e x : ι → ℝ) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1) := by
  classical
  obtain ⟨p, hp⟩ := hne
  let a : E ≃ᴬ[ℝ] (ι → ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ E (-p)).trans c.toContinuousAffineEquiv
  have hap : a p = 0 := by change c (-p + p) = 0; simp
  let C := a '' s
  have hC : Qe C := hs.image a.continuous
  have a3t : Convex ℝ C := hcv.affine_image a.toAffineEquiv.toAffineMap
  have hC0 : (0 : ι → ℝ) ∈ interior C := by
    change (0 : ι → ℝ) ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hp, hap⟩
  have aWW : K.n9 a := K.wY a.toContinuousAffineMap
  let J := aWW.afc a.injective.injOn
  have hJ : J.faces.Finite := aWW.apx _ hK
  have hJC : J.space = C := by rw [aWW.akX, oD]
  have hb := J.a8j hC.isClosed a3t ⟨0, hC0⟩ hJC
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : Qe T := isCompact_closedBall _ _
  have bun : Convex ℝ T := convex_closedBall _ _
  have hT0 : (0 : ι → ℝ) ∈ interior T :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  obtain ⟨eb, heb⟩ := (J.aVZ C).ac2e
    (J.a8i C hJ) hC hT a3t bun hC0 hT0 hb
    bwR gYE gb5
  obtain ⟨H, hH, _, hHb⟩ := heb.nl2 hC hT a3t bun
    ⟨0, hC0⟩ ⟨0, hT0⟩
  let ea := a.toHomeomorph.image s
  have hea : ea.f8 := ⟨a, ⟨K, hK, oD, aWW⟩, fun _ => rfl⟩
  refine ⟨ea.trans H, hea.trans hH, fun x => ?_⟩
  have hx : (x : E) ∈ frontier s ↔ (ea x : ι → ℝ) ∈ frontier C := by
    change (x : E) ∈ frontier s ↔ a x ∈ frontier (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_frontier]
    exact a.injective.mem_set_image.symm
  exact hx.trans (hHb (ea x))
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem nl9
    (H : Finset (E →ₗ[ℝ] ℝ)) {p : E}
    (hp : p ∈ frontier {x : E | ∀ A ∈ H, A x ≤ 1}) :
    (∀ A ∈ H, A p ≤ 1) ∧ ∃ A ∈ H, A p = 1 := by
  have hclosed : IsClosed {x : E | ∀ A ∈ H, A x ≤ 1} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun A _ =>
      isClosed_le A.continuous_of_finiteDimensional continuous_const
  have hbound : ∀ A ∈ H, A p ≤ 1 := hclosed.frontier_subset hp
  refine ⟨hbound, ?_⟩
  by_contra aaD
  have hstrict : ∀ A ∈ H, A p < 1 := by
    intro A hAH
    exact lt_of_le_of_ne (hbound A hAH) (fun heq => aaD ⟨A, hAH, heq⟩)
  have hopen : IsOpen {x : E | ∀ A ∈ H, A x < 1} := by
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun A _ =>
      isOpen_lt A.continuous_of_finiteDimensional continuous_const
  exact hp.2 (interior_maximal
    (fun x (hx : ∀ A ∈ H, A x < 1) A hA => (hx A hA).le) hopen hstrict)
end Set
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem abR3
    {C : Set E} (H : Finset (E →ₗ[ℝ] ℝ))
    (hC : C = {x | ∀ A ∈ H, A x ≤ 1})
    (ea eb : E ≃L[ℝ] F) {a b : E} {p q : F} {r : ℝ}
    (hr : 0 < r) (hpq : q = -(r • p))
    (ha : a ∈ frontier C) (hb : b ∈ frontier C)
    (hea : ea a = p) (heb : eb b = q) :
    ∃ (K : SimplicialComplex ℝ F) (U V : Set F),
      K.faces.Finite ∧ Qe K.space ∧ Convex ℝ K.space ∧
      (0 : F) ∈ interior K.space ∧ IsOpen U ∧ p ∈ U ∧
      IsOpen V ∧ q ∈ V ∧ Disjoint U V ∧
      K.space ∩ U = (ea '' C) ∩ U ∧
      K.space ∩ V = (eb '' C) ∩ V ∧
      frontier K.space ∩ U = (ea '' frontier C) ∩ U ∧
      frontier K.space ∩ V = (eb '' frontier C) ∩ V ∧
      p ∈ frontier K.space ∧ q ∈ frontier K.space := by
  classical
  have himage (e : E ≃L[ℝ] F) :
      e '' C = {y | ∀ A ∈ H.image (fun L => L.comp e.symm.toLinearMap), A y ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ A hA
      obtain ⟨L, hLH, rfl⟩ := Finset.mem_image.mp hA
      change L (e.symm (e x)) ≤ 1
      rw [e.symm_apply_apply]
      exact (hC ▸ hx) L hLH
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [hC]
      intro L hLH
      exact hy (L.comp e.symm.toLinearMap) (Finset.mem_image.mpr ⟨L, hLH, rfl⟩)
  let HA := H.image fun L => L.comp ea.symm.toLinearMap
  let HB := H.image fun L => L.comp eb.symm.toLinearMap
  have hpA : p ∈ frontier {y | ∀ A ∈ HA, A y ≤ 1} := by
    rw [← himage ea]
    change p ∈ frontier (ea.toHomeomorph '' C)
    rw [← ea.toHomeomorph.image_frontier]
    exact ⟨a, ha, hea⟩
  have hpB : q ∈ frontier {y | ∀ A ∈ HB, A y ≤ 1} := by
    rw [← himage eb]
    change q ∈ frontier (eb.toHomeomorph '' C)
    rw [← eb.toHomeomorph.image_frontier]
    exact ⟨b, hb, heb⟩
  have hA := nl9 HA hpA
  have hB := nl9 HB hpB
  obtain ⟨K, U, V, hK, hcompact, hconvex, hzero, hU, hpU, hV, hpV,
    hdis, i3P, ac1e, a6F, a80, hpK, hnK⟩ :=
    acWJ HA HB p q hr hpq
      hA.1 hB.1 hA.2 hB.2
  have ac1f : K.space ∩ U = (ea '' C) ∩ U := by
    rw [himage ea]
    exact i3P
  have ac1g : K.space ∩ V = (eb '' C) ∩ V := by
    rw [himage eb]
    exact ac1e
  have ac1h : frontier K.space ∩ U = (ea '' frontier C) ∩ U := by
    have heq : (ea '' frontier C) = frontier {y | ∀ A ∈ HA, A y ≤ 1} := by
      change (ea.toHomeomorph '' frontier C) = _
      rw [ea.toHomeomorph.image_frontier]
      change frontier (ea '' C) = _
      rw [himage ea]
    rw [heq]
    exact a6F
  have ac1i : frontier K.space ∩ V = (eb '' frontier C) ∩ V := by
    have heq : (eb '' frontier C) = frontier {y | ∀ A ∈ HB, A y ≤ 1} := by
      change (eb.toHomeomorph '' frontier C) = _
      rw [eb.toHomeomorph.image_frontier]
      change frontier (eb '' C) = _
      rw [himage eb]
    rw [heq]
    exact a80
  exact ⟨K, U, V, hK, hcompact, hconvex, hzero, hU, hpU, hV, hpV,
    hdis, ac1f, ac1g, ac1h, ac1i, hpK, hnK⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem fF.mQA
    {f : ℝ → E} (hf : fF f (Icc (0 : ℝ) 1)) :
    ∃ (n : ℕ) (t : Fin (n + 4) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      t (Fin.last (n + 3)) = 1 ∧
      ∀ i : Fin (n + 3), ∃ A : ℝ →ᴬ[ℝ] E,
        EqOn f A (Icc (t i.castSucc) (t i.succ)) := by
  classical
  obtain ⟨B, hB, hB0, hB1, oA⟩ := hf.mXO zero_le_one
  let Q : Finset ℝ := {0, 1 / 3, 2 / 3, 1}
  let T := B ∪ Q
  have hQT : Q ⊆ T := Finset.subset_union_right
  have acZJ : Q.card = 4 := by norm_num [Q]
  have hcard : 4 ≤ T.card := by
    rw [← acZJ]
    exact Finset.card_le_card hQT
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 4 := ⟨T.card - 4, by omega⟩
  let t := T.orderEmbOfFin hn
  have ht : StrictMono t := t.strictMono
  have hrange : range t = T := T.range_orderEmbOfFin hn
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hB hx
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hmem (i : Fin (n + 4)) : t i ∈ Icc (0 : ℝ) 1 :=
    hT (T.orderEmbOfFin_mem hn i)
  have ht0 : t 0 = 0 := by
    have hzero : (0 : ℝ) ∈ T := Finset.mem_union_left _ hB0
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show (0 : ℝ) ∈ (T : Set ℝ) from hzero)
    exact le_antisymm (hi ▸ ht.monotone (Fin.zero_le i)) (hmem 0).1
  have ht1 : t (Fin.last (n + 3)) = 1 := by
    have hone : (1 : ℝ) ∈ T := Finset.mem_union_left _ hB1
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show (1 : ℝ) ∈ (T : Set ℝ) from hone)
    exact le_antisymm (hmem _).2 (hi ▸ ht.monotone (Fin.le_last i))
  refine ⟨n, t, ht, ht0, ht1, fun i => ?_⟩
  apply oA _ _ (hmem _).1 (hmem _).2 (ht Fin.castSucc_lt_succ)
  apply Set.disjoint_left.mpr
  intro x hx hxB
  have hxT : x ∈ T := Finset.mem_union_left _ hxB
  obtain ⟨j, rfl⟩ := hrange.symm ▸ (show x ∈ (T : Set ℝ) from hxT)
  have hleft := ht.lt_iff_lt.mp hx.1
  have hright := ht.lt_iff_lt.mp hx.2
  have bxs : i.val < j.val := hleft
  have bN6 : j.val < i.val + 1 := hright
  omega
theorem fF.acZK
    {f : ℝ → E} (hf : fF f (Icc (0 : ℝ) 1))
    (hfi : InjOn f (Icc (0 : ℝ) 1)) :
    ∃ (n : ℕ) (p : Fin (n + 4) → E), Function.Injective p ∧
      p 0 = f 0 ∧ p (Fin.last (n + 3)) = f 1 ∧
      Polygon.auJ p = f '' Icc (0 : ℝ) 1 ∧
      (∀ i j : Fin (n + 3),
        segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
          convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ})) ∧
      ∀ (i : Fin (n + 3)) (j : Fin (n + 4)),
        p j ∈ segment ℝ (p i.castSucc) (p i.succ) →
          p j = p i.castSucc ∨ p j = p i.succ := by
  obtain ⟨n, t, ht, ht0, ht1, oA⟩ := hf.mQA
  let p := f ∘ t
  have u7 (i : Fin (n + 4)) : t i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
  have hold (i : Fin (n + 3)) {x : ℝ}
      (hx : x ∈ Icc (t i.castSucc) (t i.succ)) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(u7 _).1.trans hx.1, hx.2.trans (u7 _).2⟩
  have u6 (i : Fin (n + 3)) : segment ℝ (p i.castSucc) (p i.succ) =
      f '' Icc (t i.castSucc) (t i.succ) := by
    obtain ⟨A, hA⟩ := oA i
    have hle : t i.castSucc ≤ t i.succ := (ht Fin.castSucc_lt_succ).le
    have hleft := hA (left_mem_Icc.mpr hle)
    have hright := hA (right_mem_Icc.mpr hle)
    have acW : A '' affineSegment ℝ (t i.castSucc) (t i.succ) =
        affineSegment ℝ (A (t i.castSucc)) (A (t i.succ)) :=
      affineSegment_image A.toAffineMap _ _
    rw [affineSegment_eq_segment, affineSegment_eq_segment, segment_eq_Icc hle] at acW
    change segment ℝ (f (t i.castSucc)) (f (t i.succ)) = _
    rw [hleft, hright, ← acW]
    exact hA.image_eq.symm
  have hpi : Function.Injective p := by
    intro i j hij
    exact ht.injective (hfi (u7 i) (u7 j) hij)
  have o7 : Polygon.auJ p = f '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hyx⟩ := (u6 i) ▸ hi
      exact ⟨y, hold i hy, hyx⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ Icc (t 0) (t (Fin.last (n + 3))) := by rwa [ht0, ht1]
      obtain ⟨i, hi⟩ := ht.monotone.bpv hy'
      exact mem_iUnion.mpr ⟨i, (u6 i).symm ▸ mem_image_of_mem f hi⟩
  have j6 (i : Fin (n + 3)) (x : ℝ)
      (hx : x = t i.castSucc ∨ x = t i.succ) :
      f x ∈ ({p i.castSucc, p i.succ} : Set E) := by
    rcases hx with rfl | rfl <;> simp only [p, Function.comp_apply, mem_insert_iff,
      mem_singleton_iff, true_or, or_true]
  refine ⟨n, p, hpi, congrArg f ht0, congrArg f ht1, o7, ?_, ?_⟩
  · intro i j x hx
    by_cases hij : i = j
    · subst j
      simpa only [inter_self, convexHull_pair] using hx.1
    · obtain ⟨a, ha, hax⟩ := (u6 i) ▸ hx.1
      obtain ⟨b, hb, hbx⟩ := (u6 j) ▸ hx.2
      have hba : b = a := hfi (hold j hb) (hold i ha) (hbx.trans hax.symm)
      subst b
      obtain ⟨hi, hj⟩ := ht.mXP hij ha hb
      exact hax ▸ subset_convexHull ℝ _ ⟨j6 i a hi, j6 j a hj⟩
  · intro i j hj
    obtain ⟨x, hx, hxj⟩ := (u6 i) ▸ hj
    have hx' : x = t j := hfi (hold i hx) (u7 j) hxj
    subst x
    have hleft : i.castSucc ≤ j := ht.le_iff_le.mp hx.1
    have hright : j ≤ i.succ := ht.le_iff_le.mp hx.2
    have bxs : i.val ≤ j.val := hleft
    have bN6 : j.val ≤ i.val + 1 := hright
    have hj' : j = i.castSucc ∨ j = i.succ := by
      by_cases he : j.val = i.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by change j.val = i.val + 1; omega))
    exact hj'.imp (congrArg p) (congrArg p)
end Geometry
namespace Set
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.qPQ
    {s : Set E} {a b : E} (hs : c8 ℝ s {a, b}) (hab : a ≠ b) :
    ∃ (n : ℕ) (p : Fin (n + 4) → E), Function.Injective p ∧
      p 0 = a ∧ p (Fin.last (n + 3)) = b ∧ Polygon.auJ p = s ∧
      (∀ i j : Fin (n + 3),
        segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
          convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ})) ∧
      ∀ (i : Fin (n + 3)) (j : Fin (n + 4)),
        p j ∈ segment ℝ (p i.castSucc) (p i.succ) →
          p j = p i.castSucc ∨ p j = p i.succ := by
  obtain ⟨e, ⟨f, hf, hfe⟩, he0, he1⟩ := hs.aDH hab
  have hfi : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hfe, hfe]
      exact hxy
    exact congrArg Subtype.val (e.injective he)
  have hfs : f '' Icc (0 : ℝ) 1 = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hfe ⟨y, hy⟩ ▸ (e ⟨y, hy⟩).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, y.property, (hfe y).symm.trans (congrArg Subtype.val hy)⟩
  obtain ⟨n, p, hp, hp0, hp1, hps, hinter, agu⟩ := hf.acZK hfi
  refine ⟨n, p, hp, ?_, ?_, hps.trans hfs, hinter, agu⟩
  · exact hp0.trans ((hfe ⟨0, ⟨le_rfl, zero_le_one⟩⟩).symm.trans he0)
  · exact hp1.trans ((hfe ⟨1, ⟨zero_le_one, le_rfl⟩⟩).symm.trans he1)
end Set
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [Qa E] [Qb ℝ E]
theorem qQj (G : SimpleGraph V) (p : V → E)
    {n : ℕ} (e : Fin (n + 2) ≃ V)
    (he : ∀ v w, G.Adj v w ↔ ∃ i : Fin (n + 1),
      (e i.castSucc = v ∧ e i.succ = w) ∨ (e i.castSucc = w ∧ e i.succ = v)) :
    G.akK p = ⋃ i : Fin (n + 1), segment ℝ (p (e i.castSucc)) (p (e i.succ)) := by
  ext x
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (he v w).mp hvw
    · exact mem_iUnion.mpr ⟨i, hx⟩
    · exact mem_iUnion.mpr ⟨i, by simpa only [segment_symm] using hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨e i.castSucc, e i.succ, (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hi⟩
variable [Finite V] [FiniteDimensional ℝ E]
theorem kdC (G : SimpleGraph V) (p : V → E)
    (hconn : G.Connected) (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (aSm : ∃ v, (G.neighborSet v).ncard = 1) (hp : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    c8 ℝ (G.akK p) (p '' {v | (G.neighborSet v).ncard = 1}) := by
  obtain ⟨a, ha⟩ := aSm
  obtain ⟨n, e, _, he, rP⟩ :=
    G.qQi hconn hdegree ha
  have hadj (i : Fin (n + 1)) : G.Adj (e i.castSucc) (e i.succ) :=
    (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hball := ftg (fun i => p (e i))
    (hp.comp e.injective) (fun i j => hinter (hadj i) (hadj j))
  have hset : {v | (G.neighborSet v).ncard = 1} = {e 0, e (Fin.last (n + 1))} :=
    Set.ext (fun v => rP v)
  rw [hset, image_pair, G.qQj p e he]
  exact hball
end SimpleGraph
end
section
open Set Geometry
namespace wZ
def rectangle (L d : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc (-d) d
def trapezoid (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc (-d) d ∧ p.1 ∈ Icc p.2 (L - p.2)}
theorem rMt {L d : ℝ} (oT : 4 * d < L) :
    InjOn (aZk L) (rectangle L d) := by
  intro p hp q hq hpq
  have ht : 4 * |p.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) oT
  have h₂ : p.2 = q.2 := by
    simpa only [aZk] using congrArg (fun z : ℝ × ℝ => z.2) hpq
  have h₁ : coordinate L p.1 p.2 = coordinate L q.1 q.2 := congrArg Prod.fst hpq
  rw [← h₂] at h₁
  exact Prod.ext ((gcb ht).injOn hp.1 hq.1 h₁) h₂
theorem i1w {L d : ℝ} (oT : 4 * d < L) :
    aZk L '' rectangle L d = trapezoid L d := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have ht : 4 * |q.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) (by norm_num)) oT
    refine ⟨hq.2, ?_⟩
    change coordinate L q.1 q.2 ∈ Icc q.2 (L - q.2)
    rw [← fxE ht]
    exact mem_image_of_mem _ hq.1
  · rintro ⟨ht, hx⟩
    have hlt : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by norm_num)) oT
    rw [← fxE hlt] at hx
    obtain ⟨s, hs, he⟩ := hx
    exact ⟨(s, p.2), ⟨hs, ht⟩, Prod.ext he rfl⟩
theorem rIm {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ e : rectangle L d ≃ₜ trapezoid L d,
      e.f8 ∧ ∀ p : rectangle L d, (e p : ℝ × ℝ) = aZk L p := by
  have hL : 0 < L := by linarith
  have hex := bD2.kut
    (show (0 : ℝ) ≠ L by linarith) (show -d < d by linarith)
  rw [segment_eq_Icc hL.le] at hex
  obtain ⟨e₀, he₀, _⟩ := hex
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := he₀.symm
  have hPL : fF (aZk L) (rectangle L d) := by
    change fF (aZk L) (Icc 0 L ×ˢ Icc (-d) d)
    rw [← hKS]
    exact nkH K hK L
  have himage := hPL.akI (rMt oT)
  rw [i1w oT] at himage
  exact himage
end wZ
end
section
open Set Geometry AffineMap bD2
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.rJW {S : Set E} {e : square ≃ₜ S}
    (he : e.f8) (A : E → ℝ) {l r : E} (hlr : l ≠ r)
    {α β : ℝ} (hαβ : α < β) (L R : ℝ → E)
    (ju : ∀ p : square, A (e p) = α + (β - α) * (p : ℝ × ℝ).2)
    (hbase : ∀ (s : ℝ) (hs : s ∈ Icc 0 1),
      (e ⟨(s, 0), ⟨hs, ⟨le_rfl, zero_le_one⟩⟩⟩ : E) = lineMap l r s)
    (kH : ∀ (t : ℝ) (ht : t ∈ Icc 0 1),
      (e ⟨(0, t), ⟨⟨le_rfl, zero_le_one⟩, ht⟩⟩ : E) = L (α + (β - α) * t) ∧
      (e ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, ht⟩⟩ : E) = R (α + (β - α) * t)) :
    ∃ H : (segment ℝ l r ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ S,
      H.f8 ∧
      (∀ p, A (H p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ segment ℝ l r),
        (H ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc α β),
        (H ⟨(l, t), ⟨left_mem_segment ℝ l r, ht⟩⟩ : E) = L t ∧
        (H ⟨(r, t), ⟨right_mem_segment ℝ l r, ht⟩⟩ : E) = R t := by
  obtain ⟨f, hf, aeh⟩ := kut hlr hαβ
  let H := f.symm.trans e
  refine ⟨H, hf.symm.trans he, ?_, ?_, ?_⟩
  · intro p
    have hp := aeh (f.symm p)
    rw [f.apply_symm_apply] at hp
    change A (e (f.symm p)) = (p : E × ℝ).2
    rw [ju]
    exact (congrArg Prod.snd hp).symm
  · intro x hx
    let p : (segment ℝ l r ×ˢ Icc α β : Set (E × ℝ)) :=
      ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩
    have hp := aeh (f.symm p)
    rw [f.apply_symm_apply] at hp
    have hp0 : ((f.symm p : square) : ℝ × ℝ).2 = 0 := by
      have ht := congrArg Prod.snd hp
      change α = α + (β - α) * ((f.symm p : square) : ℝ × ℝ).2 at ht
      have hz : (β - α) * ((f.symm p : square) : ℝ × ℝ).2 = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hαβ.ne')
    have a5m : f.symm p =
        ⟨(((f.symm p : square) : ℝ × ℝ).1, 0),
          ⟨(f.symm p).property.1, ⟨le_rfl, zero_le_one⟩⟩⟩ :=
      Subtype.ext (Prod.ext rfl hp0)
    change (e (f.symm p) : E) = x
    rw [a5m, hbase _ (f.symm p).property.1]
    exact (congrArg Prod.fst hp).symm
  · intro t ht
    let z := (t - α) / (β - α)
    have hz : z ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hαβ).le,
        (div_le_one (sub_pos.mpr hαβ)).mpr (sub_le_sub_right ht.2 α)⟩
    have hzt : α + (β - α) * z = t := by
      dsimp only [z]
      field_simp [sub_ne_zero.mpr hαβ.ne']
      ring
    constructor
    · let q : square := ⟨(0, z), ⟨⟨le_rfl, zero_le_one⟩, hz⟩⟩
      have hq : f q = ⟨(l, t), ⟨left_mem_segment ℝ l r, ht⟩⟩ := by
        apply Subtype.ext
        rw [aeh]
        change (lineMap l r 0, α + (β - α) * z) = (l, t)
        rw [lineMap_apply_zero, hzt]
      change (e (f.symm _) : E) = L t
      rw [← hq, f.symm_apply_apply]
      exact (kH z hz).1.trans (congrArg L hzt)
    · let q : square := ⟨(1, z), ⟨⟨zero_le_one, le_rfl⟩, hz⟩⟩
      have hq : f q = ⟨(r, t), ⟨right_mem_segment ℝ l r, ht⟩⟩ := by
        apply Subtype.ext
        rw [aeh]
        change (lineMap l r 1, α + (β - α) * z) = (r, t)
        rw [lineMap_apply_one, hzt]
      change (e (f.symm _) : E) = R t
      rw [← hq, f.symm_apply_apply]
      exact (kH z hz).2.trans (congrArg R hzt)
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.qYe
    {α β : ℝ} (hαβ : α < β) {T : Set E}
    {G : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ)) ≃ₜ T}
    (hG : G.f8) (A : E → ℝ)
    (ju : ∀ p, A (G p) = (p : ℝ × ℝ).2) :
    ∃ C : ((T ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ T,
      C.f8 ∧ (∀ p, A (C p) = (p : E × ℝ).2) ∧
      (∀ (x : E) (hx : x ∈ T ∩ {x | A x = α}),
        (C ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = x) ∧
      ∀ (p : ((T ∩ {x | A x = α}) ×ˢ Icc α β : Set (E × ℝ)))
        (u : Icc (0 : ℝ) 1),
        (G ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) = (p : E × ℝ).1 →
        (C p : E) = G ⟨(u, (p : E × ℝ).2), ⟨u.property, p.property.2⟩⟩ := by
  have hcopy := hG
  obtain ⟨f, hf, hGf⟩ := hcopy
  have hI := aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  let i : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ α)
  have hi : fF i (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKs, K.wY i⟩
  have hFi : fF (f ∘ i) (Icc (0 : ℝ) 1) :=
    hf.comp hi (fun _ hx => ⟨hx, le_rfl, hαβ.le⟩)
  have hval (u : Icc (0 : ℝ) 1) : (f ∘ i) u =
      (G ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩ : E) := by
    exact (hGf ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩).symm
  have hinj : InjOn (f ∘ i) (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have heq : G ⟨(x, α), ⟨hx, ⟨le_rfl, hαβ.le⟩⟩⟩ =
        G ⟨(y, α), ⟨hy, ⟨le_rfl, hαβ.le⟩⟩⟩ :=
      Subtype.ext ((hval ⟨x, hx⟩).symm.trans (hxy.trans (hval ⟨y, hy⟩)))
    exact congrArg Prod.fst (congrArg Subtype.val (G.injective heq))
  have himage : (f ∘ i) '' Icc (0 : ℝ) 1 = T ∩ {x | A x = α} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hval ⟨u, hu⟩]
      exact ⟨(G ⟨(u, α), ⟨hu, ⟨le_rfl, hαβ.le⟩⟩⟩).property, ju _⟩
    · intro hx
      let p := G.symm ⟨x, hx.1⟩
      have hp : (G p : E) = x := congrArg Subtype.val (G.apply_symm_apply _)
      have hpa : (p : ℝ × ℝ).2 = α :=
        (ju p).symm.trans ((congrArg A hp).trans hx.2)
      have heq : (⟨((p : ℝ × ℝ).1, α),
          ⟨p.property.1, ⟨le_rfl, hαβ.le⟩⟩⟩ :
          (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ))) = p :=
        Subtype.ext (Prod.ext rfl hpa.symm)
      refine ⟨(p : ℝ × ℝ).1, p.property.1, ?_⟩
      rw [hval ⟨(p : ℝ × ℝ).1, p.property.1⟩, heq]
      exact hp
  have jqe := hFi.akI hinj
  rw [himage] at jqe
  obtain ⟨b, hb, acTI⟩ := jqe
  have atC (u : Icc (0 : ℝ) 1) : (b u : E) =
      G ⟨(u, α), ⟨u.property, ⟨le_rfl, hαβ.le⟩⟩⟩ := (acTI u).trans (hval u)
  have mUe := aa2 hαβ
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := mUe
  have hid : (Homeomorph.refl (Icc α β)).f8 :=
    ⟨id, ⟨J, hJ, hJs, J.wY (ContinuousAffineMap.id ℝ ℝ)⟩,
      fun _ => rfl⟩
  let P := (Homeomorph.Set.prod (T ∩ {x | A x = α}) (Icc α β)).trans
    ((b.symm.prodCongr (Homeomorph.refl (Icc α β))).trans
      (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc α β)).symm)
  let C := P.trans G
  refine ⟨C, (hb.symm.prod hid).trans hG, fun p => ju (P p), ?_, ?_⟩
  · intro x hx
    exact (atC (b.symm ⟨x, hx⟩)).symm.trans
      (congrArg Subtype.val (b.apply_symm_apply ⟨x, hx⟩))
  · intro p u hu
    have hbu : b u = ⟨(p : E × ℝ).1, p.property.1⟩ :=
      Subtype.ext ((atC u).trans hu)
    have fVE : b.symm ⟨(p : E × ℝ).1, p.property.1⟩ = u := by
      rw [← hbu, b.symm_apply_apply]
    change (G ⟨((b.symm ⟨(p : E × ℝ).1, p.property.1⟩ : ℝ), (p : E × ℝ).2), _⟩ : E) =
      G ⟨(u, (p : E × ℝ).2), _⟩
    exact congrArg (fun z : (Icc (0 : ℝ) 1 ×ˢ Icc α β : Set (ℝ × ℝ)) => (G z : E))
      (Subtype.ext (Prod.ext (congrArg Subtype.val fVE) rfl))
end Homeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.rGC
    {S s s' b : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hbs : b ⊆ s) (aDA : b ⊆ {x | A x = 0})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (Ks : SimplicialComplex ℝ E) (hKs : Ks.faces.Finite) (blV : Ks.space = s) :
    ∃ C : {p : E × ℝ | p.1 ∈ s ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)} ≃ₜ (M.collar ∩ s : Set E), C.f8 ∧
      (∀ p : {p : E × ℝ | p.1 ∈ s ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)},
        (C p : E) = M.chart ⟨p,
          ⟨hunion.subset (Or.inl p.property.1.1), p.property.1.2⟩, p.property.2⟩) ∧
      (∀ p : {p : E × ℝ | p.1 ∈ s ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)}, A (C p) = (p : E × ℝ).2) ∧
      ∀ p : {p : E × ℝ | p.1 ∈ s ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)}, (C p : E) ∈ M.residual ∩ s ↔
        (p : E × ℝ).2 = M.upper (p : E × ℝ).1 := by
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have aiS (p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)}) :
      (M.chart p : E) ∈ s ↔ (p : E × ℝ).1 ∈ s := by
    by_cases hpb : (p : E × ℝ).1 ∈ b
    · exact iff_of_true (aeG p hpb) (hbs hpb)
    · exact (M.chart.fy7 M.height M.bottom hs hs'
        (hTS.trans hunion.symm.subset) hinter aDA p hpb).1
  let B := s ∩ {x | A x = 0}
  have hB : B ⊆ S ∩ {x | A x = 0} :=
    fun _ hx => ⟨hunion.subset (Or.inl hx.1), hx.2⟩
  obtain ⟨K, hK, hKB⟩ := Ks.co9 hKs A 0
  rw [blV] at hKB
  obtain ⟨T, hT, C, hC, aMK, af3⟩ :=
    M.bG9.gZ0 M.anr
      (fun x hx => (M.bzr x hx).2) hB K hK hKB
  have htarget : T = M.collar ∩ s := by
    apply Subset.antisymm
    · intro x hx
      let p := M.chart.symm ⟨x, hT hx⟩
      have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
      have hbase := (af3 p).mp (hp.symm ▸ hx)
      exact ⟨hT hx, hp ▸ (aiS p).mpr hbase.1⟩
    · intro x hx
      let p := M.chart.symm ⟨x, hx.1⟩
      have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
      have hbase : (p : E × ℝ).1 ∈ B :=
        ⟨(aiS p).mp (hp.symm ▸ hx.2), p.property.1.2⟩
      exact hp ▸ (af3 p).mpr hbase
  let D := (Homeomorph.setCongr (rfl : {p : E × ℝ | p.1 ∈ B ∧
      p.2 ∈ Icc 0 (M.upper p.1)} = _)).trans
    (C.trans (Homeomorph.setCongr htarget))
  refine ⟨D, hC.setCongr rfl htarget, aMK, ?_, ?_⟩
  · intro p
    change A (C p) = _
    rw [aMK]
    exact M.height _
  · intro p
    constructor
    · intro hp
      change (C p : E) ∈ M.residual ∩ s at hp
      rw [aMK] at hp
      exact (M.avx_contact _).mp hp.1
    · intro hp
      refine ⟨?_, (D p).property.2⟩
      change (C p : E) ∈ M.residual
      rw [aMK]
      exact (M.avx_contact _).mpr hp
end Geometry
end
section
open Set Geometry
namespace alF
def base (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r
def bgk (r : ℝ) : Set (ℝ × ℝ) :=
  ({-r, r} ×ˢ Icc (-r) r) ∪ (Icc (-r) r ×ˢ {-r, r})
def box (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := base r ×ˢ Icc (-r) r
def cpZ (r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (bgk r ×ˢ Icc (-r) r) ∪ (base r ×ˢ {-r, r})
def disk (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := base r ×ˢ {0}
def rim (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := bgk r ×ˢ {0}
theorem b22 {r : ℝ} (hr : 0 < r) :
    c8 (ℝ × ℝ) (base r) (bgk r) :=
  (aa2 (show -r < r by linarith)).prod
    (aa2 (show -r < r by linarith))
theorem ei1 {r : ℝ} (hr : 0 < r) :
    c8 ((ℝ × ℝ) × ℝ) (box r) (cpZ r) :=
  (b22 hr).prod (aa2 (show -r < r by linarith))
theorem abOi {r : ℝ} (hr : 0 ≤ r) :
    box r ∩ {p | p.2 = 0} = disk r := by
  ext p
  change ((p.1 ∈ base r ∧ p.2 ∈ Icc (-r) r) ∧ p.2 = 0) ↔
    p.1 ∈ base r ∧ p.2 = 0
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hp, ht⟩
    rw [ht]
    exact ⟨⟨hp, neg_nonpos.mpr hr, hr⟩, rfl⟩
theorem bUT (r : ℝ) : box r = Metric.closedBall 0 r := by
  ext p
  simp only [box, base, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right,
    Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
theorem fxO {r : ℝ} (hr : 0 < r) :
    (0 : (ℝ × ℝ) × ℝ) ∈ interior (box r) := by
  rw [bUT]
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
theorem iOS {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ box r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rw [bUT]
  exact (Metric.closedBall_subset_ball (by linarith)).trans hεU
end alF
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acVM
    (A : E →ᵃ[ℝ] ℝ) {u q v : E} (hu : A u < 0) (hq : A q = 0) (hv : 0 < A v) :
    ∃ d : Icc (A u) (A v) ≃ₜ (segment ℝ u q ∪ segment ℝ q v : Set E),
      d.f8 ∧ (∀ t, A (d t) = (t : ℝ)) ∧
      (d ⟨A u, ⟨le_rfl, (hu.trans hv).le⟩⟩ : E) = u ∧
      (d ⟨0, ⟨hu.le, hv.le⟩⟩ : E) = q ∧
      (d ⟨A v, ⟨(hu.trans hv).le, le_rfl⟩⟩ : E) = v := by
  obtain ⟨e, he, heA, heu, heq⟩ := A.rMv hu rfl hq
  obtain ⟨f, hf, hfA, hfq, hfv⟩ := A.rMv hv hq rfl
  have hunion : Icc (A u) (0 : ℝ) ∪ Icc 0 (A v) = Icc (A u) (A v) :=
    Icc_union_Icc_eq_Icc hu.le hv.le
  have hI := aa2 (hu.trans hv)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have gYA : K.space = Icc (A u) 0 ∪ Icc 0 (A v) := hKs.trans hunion.symm
  have adq (t : Icc (A u) (0 : ℝ)) :
      (t : ℝ) ∈ Icc 0 (A v) ↔ (e t : E) ∈ segment ℝ q v := by
    constructor
    · intro ht
      have ht0 : (t : ℝ) = 0 := le_antisymm t.property.2 ht.1
      have hte : (e t : E) = q := by
        have hs : t = ⟨0, ⟨hu.le, le_rfl⟩⟩ := Subtype.ext ht0
        rw [hs]
        exact heq
      rw [hte]
      exact left_mem_segment ℝ q v
    · intro ht
      have hAt := mem_image_of_mem A ht
      rw [image_segment, hq, segment_eq_Icc hv.le, heA] at hAt
      exact hAt
  have hagree (t : ℝ) (ht : t ∈ Icc (A u) 0) (ht' : t ∈ Icc 0 (A v)) :
      (e ⟨t, ht⟩ : E) = f ⟨t, ht'⟩ := by
    have ht0 : t = 0 := le_antisymm ht.2 ht'.1
    subst t
    exact heq.trans hfq.symm
  obtain ⟨H, hH, hHe, hHf⟩ :=
    Homeomorph.kgI e f he hf K hK gYA adq hagree
  let d := (Homeomorph.setCongr hunion.symm).trans (H.trans (Homeomorph.setCongr rfl))
  refine ⟨d, hH.setCongr hunion rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    rcases hunion.symm.subset t.property with ht | ht
    · exact (congrArg A (hHe ⟨t, ht⟩)).trans (heA ⟨t, ht⟩)
    · exact (congrArg A (hHf ⟨t, ht⟩)).trans (hfA ⟨t, ht⟩)
  · exact (hHe ⟨A u, ⟨le_rfl, hu.le⟩⟩).trans heu
  · exact (hHe ⟨0, ⟨hu.le, le_rfl⟩⟩).trans heq
  · exact (hHf ⟨A v, ⟨hv.le, le_rfl⟩⟩).trans hfv
end AffineMap
end
section
open Set Geometry
namespace Set
local notation "I" => Icc (0 : ℝ) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.acPp
    {B q : Set E} (hB : c8 (ℝ × ℝ) B q)
    (F : E × ℝ → E) (hF : fF F (q ×ˢ I))
    (hi : InjOn F (q ×ˢ I)) (hzero : ∀ x ∈ q, F (x, 0) = x)
    (kS : ∀ x ∈ q ×ˢ I, F x ∈ B ↔ x.2 = 0) :
    ∃ H : (((B ×ˢ {(0 : ℝ)}) ∪ (q ×ˢ I)) : Set (E × ℝ)) ≃ₜ
        (B ∪ F '' (q ×ˢ I) : Set E), H.f8 ∧
      (∀ (x : E) (hx : x ∈ B),
        (H ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩ : E) = x) ∧
      (∀ (x : E × ℝ) (hx : x ∈ q ×ˢ I),
        (H ⟨x, Or.inr hx⟩ : E) = F x) ∧
      ∀ x : ((B ×ˢ {(0 : ℝ)}) ∪ (q ×ˢ I) : Set (E × ℝ)),
        (x : E × ℝ) ∈ q ×ˢ {1} ↔ (H x : E) ∈ F '' (q ×ˢ {1}) := by
  classical
  let base : Set (E × ℝ) := B ×ˢ {(0 : ℝ)}
  let side : Set (E × ℝ) := q ×ˢ I
  let rim : Set (E × ℝ) := q ×ˢ {(1 : ℝ)}
  let f : E × ℝ → E := fun x => if x.2 = 0 then x.1 else F x
  have bo8 (x : E × ℝ) (hx : x ∈ base) : f x = x.1 := if_pos hx.2
  have bKu (x : E × ℝ) (hx : x ∈ side) : f x = F x := by
    by_cases ht : x.2 = 0
    · change (if x.2 = 0 then x.1 else F x) = F x
      rw [if_pos ht]
      have he : x = (x.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [he, hzero x.1 hx.1]
    · exact if_neg ht
  have fxx := hB.prod_singleton (0 : ℝ)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKb, _⟩, _⟩, _⟩ := fxx
  have acPq : fF f base := by
    have hfst : fF (Prod.fst : E × ℝ → E) base :=
      ⟨K, hK, hKb, K.wY
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap⟩
    exact hfst.congr (fun x hx => (bo8 x hx).symm)
  have acPr : fF f side :=
    hF.congr (fun x hx => (bKu x hx).symm)
  have hf : fF f (base ∪ side) :=
    bJZ acPq acPr
  have mD (x y : E × ℝ) (hx : x ∈ base) (hy : y ∈ side)
      (he : f x = f y) : x = y := by
    have hyB : F y ∈ B := by rw [← bKu y hy, ← he, bo8 x hx]; exact hx.1
    have hyt : y.2 = 0 := (kS y hy).mp hyB
    have aos : F y = y.1 := by
      have he' : y = (y.1, (0 : ℝ)) := Prod.ext rfl hyt
      rw [he', hzero y.1 hy.1]
    exact Prod.ext ((bo8 x hx).symm.trans (he.trans ((bKu y hy).trans aos)))
      (hx.2.trans hyt.symm)
  have hfi : InjOn f (base ∪ side) := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Prod.ext ((bo8 x hx).symm.trans (he.trans (bo8 y hy)))
        (hx.2.trans hy.2.symm)
    · exact mD x y hx hy he
    · exact (mD y x hy hx he.symm).symm
    · exact hi hx hy ((bKu x hx).symm.trans (he.trans (bKu y hy)))
  have himage : f '' (base ∪ side) = B ∪ F '' side := by
    ext x
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · rw [bo8 y hy]
        exact Or.inl hy.1
      · exact Or.inr ⟨y, hy, (bKu y hy).symm⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨(x, 0), Or.inl ⟨hx, rfl⟩, bo8 (x, 0) ⟨hx, rfl⟩⟩
      · exact ⟨y, Or.inr hy, bKu y hy⟩
  have cVC : rim ⊆ side := by
    intro x hx
    exact ⟨hx.1, by rw [show x.2 = 1 from hx.2]; exact ⟨zero_le_one, le_rfl⟩⟩
  have eCM : f '' rim = F '' rim := image_congr (fun x hx => bKu x (cVC hx))
  obtain ⟨H0, _, m9D⟩ := hf.akI hfi
  let H := H0.trans (Homeomorph.setCongr himage)
  have anh (x : (base ∪ side : Set (E × ℝ))) : (H x : E) = f x := m9D x
  have hH : H.f8 := ⟨f, hf, anh⟩
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro x hx
    exact (anh ⟨(x, 0), Or.inl ⟨hx, rfl⟩⟩).trans (bo8 (x, 0) ⟨hx, rfl⟩)
  · intro x hx
    exact (anh ⟨x, Or.inr hx⟩).trans (bKu x hx)
  · intro x
    rw [anh, ← eCM]
    constructor
    · exact mem_image_of_mem f
    · rintro ⟨y, hy, hyx⟩
      have he : y = (x : E × ℝ) := hfi (Or.inr (cVC hy)) x.property hyx
      exact he ▸ hy
end Set
end
section
open Set
namespace Polygon
theorem aK1 {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    c8 (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact P.acPw hP hinj
    | succ N =>
      obtain ⟨a, b, hab, hba, hab', hd⟩ := P.rI0 hP hinj
      obtain ⟨m, n, u, v, hm, hn, hi, hs, fq, hins, _, hua, hvb⟩ :=
        P.acPx hP hinj a b hab hba hab'
      have hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside := by
        rw [hua, hvb, hins]
        exact hd
      have ahd : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0} := by
        rintro x ⟨hx, hxb⟩
        rw [← insert_endpoints_openSegment] at hx
        rcases hx with rfl | rfl | hx
        · simp
        · simp
        · exact ((hdiagonal hx).1 hxb).elim
      obtain ⟨hsQ, hsR⟩ := i4p u v hs hi ahd
      obtain ⟨hiQ, hiR⟩ := g0j u v hi
      have hQ := ih m (by omega) (mk (Fin.snoc u (v 0))) hsQ hiQ
      have hR := ih n (by omega) (mk (Fin.snoc v (u 0))) hsR hiR
      simpa only [hins, fq] using acPy u v hs hi hdiagonal hQ hR
end Polygon
end
section
open Set Geometry
namespace aoI
theorem acPs : ∃ e : base ≃ₜ disk, e.f8 ∧
    (∀ x : base, (e x : (ℝ × ℝ) × ℝ) = ((x : ℝ × ℝ), 0)) ∧
    ∀ x : base, (x : ℝ × ℝ) ∈ frontier base ↔ (e x : (ℝ × ℝ) × ℝ) ∈ rim := by
  unfold disk
  have hf : fF (fun _ : ℝ × ℝ => (0 : ℝ)) base :=
    i35.postcomp (ContinuousAffineMap.const ℝ ℝ 0)
  obtain ⟨e, he, hval⟩ := hf.graph.akI
    (fun _ _ _ _ h => congrArg Prod.fst h)
  refine ⟨e, he, hval, fun x => ?_⟩
  rw [hval, kuN, cVA]
  simp
theorem acPt :
    ∃ e : convexHull ℝ (range aDv.atV) ≃ₜ disk,
      e.f8 ∧ ∀ x : convexHull ℝ (range aDv.atV), (x : ℝ × ℝ) ∈
        frontier (convexHull ℝ (range aDv.atV)) ↔
        (e x : (ℝ × ℝ) × ℝ) ∈ rim := by
  obtain ⟨e, he, _, hb⟩ := acPs
  let G := (Homeomorph.setCongr bD3.symm).trans
    (e.trans (Homeomorph.setCongr (rfl : disk = disk)))
  refine ⟨G, he.setCongr bD3 rfl, fun x => ?_⟩
  change (x : ℝ × ℝ) ∈ frontier (convexHull ℝ (range aDv.atV)) ↔
    (e ⟨x, bD3.symm ▸ x.property⟩ : (ℝ × ℝ) × ℝ) ∈ rim
  rw [← congrArg frontier bD3]
  exact hb ⟨x, bD3.symm ▸ x.property⟩
end aoI
end
section
open Set
namespace Set
variable {E ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]
theorem aP9.rHT
    {S T r : Set E} {a : ℕ} (h : aP9 T a)
    (ha : a ≠ 0) (hTS : T ⊆ S)
    (n : ι → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    {q : E} (hr : r ⊆ {q}) (hcover : S = r ∪ ⋃ i, (P i).boundary ℝ)
    (hpair : Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q})) :
    ∃ (m : ℕ) (N : Fin m → ℕ) (Q : ∀ i, Polygon E (N i + 3)),
      0 < m ∧
      (∀ i, Function.Injective (Q i) ∧ (Q i).vH) ∧
      T = ⋃ i, (Q i).boundary ℝ ∧
      Pairwise (fun i j => (Q i).boundary ℝ ∩ (Q j).boundary ℝ ⊆ {q}) ∧
      (¬ Pairwise (fun i j => Disjoint ((Q i).boundary ℝ) ((Q j).boundary ℝ))) ∧
      aJW (fun i => (Q i).boundary ℝ) = a ∧
      q ∈ T ∧ q ∈ closure (T \ {q}) := by
  obtain ⟨m, N, Q, p, hm, hQ, kL, b1I, ajQ, hcount, hpT, hacc⟩ :=
    h.acMZ ha
  have hQS (i : Fin m) : (Q i).boundary ℝ ⊆ S :=
    fun x hx => hTS (kL.symm.subset (mem_iUnion.mpr ⟨i, hx⟩))
  have hpq : p = q := Polygon.acNj
    n P hP hr hcover hpair N Q hQ hQS b1I ajQ
  subst p
  exact ⟨m, N, Q, hm, hQ, kL, b1I, ajQ, hcount, hpT, hacc⟩
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E V : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa V] [Qb ℝ V]
  [FiniteDimensional ℝ V] {S : Set E} {T : Set V} {F : S ≃ₜ T}
omit [FiniteDimensional ℝ V] in
theorem f8.nko (hF : F.f8)
    (A : E →ᵃ[ℝ] ℝ) (B : V →ᵃ[ℝ] ℝ)
    (ju : ∀ x : S, B (F x) = A x) (a b : ℝ) :
    ∃ G : (S ∩ {x | A x ∈ Icc a b} : Set E) ≃ₜ
        (T ∩ {y | B y ∈ Icc a b} : Set V), G.f8 ∧
      (∀ x, (G x : V) = F ⟨x, x.property.1⟩) ∧
      ∀ x, B (G x) = A x := by
  have hcopy := hF
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, hJS⟩ := K.fs5 hK A a b
  rw [hKS] at hJS
  have hmem (x : S) : (x : E) ∈ S ∩ {x | A x ∈ Icc a b} ↔
      (F x : V) ∈ T ∩ {y | B y ∈ Icc a b} := by
    simp only [mem_inter_iff, mem_ofPred_eq, x.property, (F x).property,
      true_and, ju x]
  let G := F.aqz inter_subset_left inter_subset_left hmem
  exact ⟨G, hF.aqz inter_subset_left inter_subset_left hmem J hJ hJS,
    fun _ => rfl, fun x => ju ⟨x, x.property.1⟩⟩
end Homeomorph
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem fF.khH
    {f : E → F} {s : Set E} (hf : fF f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ A : ℝ →ᴬ[ℝ] F,
      EqOn (f ∘ a) A (Icc 0 δ) := by
  classical
  obtain ⟨n, t, ht, ht0, ht1, oA⟩ :=
    hf.rGO (ι := Unit) (fun _ => a) (fun _ => ha)
  have hδpos : 0 < t (1 : Fin (n + 2)) := by
    rw [← ht0]
    exact ht (by simp)
  have cX6 : t (1 : Fin (n + 2)) ≤ 1 := by
    rw [← ht1]
    exact ht.monotone (Fin.le_last _)
  refine ⟨t (1 : Fin (n + 2)), ⟨hδpos, cX6⟩, ?_⟩
  simpa [ht0] using oA () (0 : Fin (n + 1))
theorem fF.acKq
    {f : E → ℝ} {s : Set E} (hf : fF f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s)
    (hzero : f (a 0) = 0) (hpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < f (a t)) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ m : ℝ, 0 < m ∧
      ∀ t ∈ Icc 0 δ, f (a t) = t * m := by
  obtain ⟨δ, hδ, A, hA⟩ := hf.khH a ha
  have hA0 : A 0 = 0 := (hA ⟨le_rfl, hδ.1.le⟩).symm.trans hzero
  have hlin (t : ℝ) : A t = t * A 1 := by
    have h := A.toAffineMap.apply_lineMap (0 : ℝ) 1 t
    change A (AffineMap.lineMap 0 1 t) = AffineMap.lineMap (A 0) (A 1) t at h
    simpa [AffineMap.lineMap_apply_ring', hA0] using h
  have gJc : f (a δ) = δ * A 1 := (hA ⟨hδ.1.le, le_rfl⟩).trans (hlin δ)
  have hm : 0 < A 1 := by
    have hp := hpos δ hδ
    rw [gJc] at hp
    nlinarith [hδ.1]
  exact ⟨δ, hδ, A 1, hm, fun t ht => (hA ht).trans (hlin t)⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem abNz
    {f g : E → F} {U C S : Set E}
    (hf : k7 f U) (hg : fF g S)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (hC : C = {x | ∀ i, L i x ≤ 1}) (lU : U ∩ C ⊆ S)
    (nT : EqOn g f (U \ interior C)) : k7 g U := by
  classical
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  have c4V := hg
  obtain ⟨J, hJ, hJS, _⟩ := c4V
  obtain ⟨R, hR, hRs⟩ := K.a2f J hK hJ
  rw [hJS] at hRs
  have aEK : fF g (K.space ∩ S) := by
    rw [← hRs]
    exact hg.restrict R hR (hRs.subset.trans inter_subset_right)
  have abY (i : ι) (y : E) (hy : 1 ≤ L i y) : y ∉ interior C := by
    by_cases hyC : y ∈ C
    · have hbound : ∀ j, L j y ≤ 1 := by
        have hm : y ∈ {z | ∀ j, L j z ≤ 1} := hC ▸ hyC
        exact hm
      have auv : y ∈ frontier C := by
        rw [hC, eEE L hL]
        exact ⟨hbound, i, (hbound i).antisymm hy⟩
      exact auv.2
    · exact fun h => hyC (interior_subset h)
  have aiE (i : ι) :
      fF g (K.space ∩ {y | 1 ≤ L i y}) := by
    let A : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - (L i).toAffineMap
    obtain ⟨T, hT, hTs⟩ := K.bKa hK {A}
    have hTA : {y | ∀ a ∈ ({A} : Finset (E →ᵃ[ℝ] ℝ)), a y ≤ 0} =
        {y | 1 ≤ L i y} := by
      ext y
      simp only [Finset.mem_singleton, forall_eq, A, AffineMap.coe_sub,
        Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap, sub_nonpos]
    rw [hTA] at hTs
    have hfT := hfK.afb hK |>.restrict T hT
      (hTs.subset.trans inter_subset_left)
    rw [hTs] at hfT
    exact hfT.congr (fun y hy => (nT ⟨hKU hy.1, abY i y hy.2⟩).symm)
  have hcover : (K.space ∩ S) ∪ (⋃ i, K.space ∩ {y | 1 ≤ L i y}) = K.space := by
    apply Subset.antisymm
    · rintro y (hy | hy)
      · exact hy.1
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        exact hi.1
    · intro y hy
      by_cases hyC : y ∈ C
      · exact Or.inl ⟨hy, lU ⟨hKU hy, hyC⟩⟩
      · have hn : ¬ ∀ i, L i y ≤ 1 := fun h => hyC (hC.symm ▸ h)
        push Not at hn
        obtain ⟨i, hi⟩ := hn
        exact Or.inr (mem_iUnion.mpr ⟨i, hy, hi.le⟩)
  have ajC := bJZ aEK (fF.iUnion aiE)
  rw [hcover] at ajC
  obtain ⟨T, hT, hTs, hgT⟩ := ajC
  exact ⟨T, hT, hTs.symm ▸ hxK, hTs.subset.trans hKU, hgT⟩
end Geometry
end
section
open Set Geometry
namespace aJT
noncomputable def coordinate (a b s r : ℝ) : ℝ :=
  min (2 * b * s - r) (2 * a * s + r - 2 * a)
def ekp (a b : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a b
def ab0 (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc a b ∧ p.1 ∈ Icc (-p.2) p.2}
noncomputable def dvM (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (coordinate a b p.1 p.2, p.2)
theorem kuj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    StrictMono (fun s => coordinate a b s r) := by
  intro s t hst
  apply lt_min
  · exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith)
  · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
theorem bHg {a b r : ℝ} (hr : r ∈ Icc a b) :
    coordinate a b 0 r = -r ∧ coordinate a b 1 r = r := by
  constructor
  · unfold coordinate
    norm_num only [mul_zero, zero_sub, zero_add]
    exact min_eq_left (by linarith [hr.1])
  · unfold coordinate
    norm_num only [mul_one]
    have h : 2 * a + r - 2 * a = r := by ring
    rw [h]
    exact min_eq_right (by linarith [hr.2])
theorem fxE {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : r ∈ Icc a b) :
    (fun s => coordinate a b s r) '' Icc 0 1 = Icc (-r) r := by
  have hc : Continuous (fun s => coordinate a b s r) := by unfold coordinate; fun_prop
  rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one
    ((kuj ha hb r).monotone.monotoneOn _),
    (bHg hr).1, (bHg hr).2]
theorem rHa {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc 0 1) :
    coordinate a b s a = a * (2 * s - 1) := by
  unfold coordinate
  rw [min_eq_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) hs.1])]
  ring
theorem rHb {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc 0 1) :
    coordinate a b s b = b * (2 * s - 1) := by
  have hnonneg : 0 ≤ (b - a) * (1 - s) :=
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hs.2)
  unfold coordinate
  rw [min_eq_left (by nlinarith)]
  ring
theorem acMw {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (dvM a b) := by
  intro p q he
  have hr := congrArg Prod.snd he
  have hs := congrArg Prod.fst he
  change p.2 = q.2 at hr
  change coordinate a b p.1 p.2 = coordinate a b q.1 q.2 at hs
  rw [← hr] at hs
  exact Prod.ext ((kuj ha hb p.2).injective hs) hr
theorem njq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dvM a b '' ekp a b = ab0 a b := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨hq.2, ?_⟩
    change coordinate a b q.1 q.2 ∈ Icc (-q.2) q.2
    rw [← fxE ha hb hq.2]
    exact mem_image_of_mem _ hq.1
  · rintro ⟨hr, hs⟩
    rw [← fxE ha hb hr] at hs
    obtain ⟨s, hs, he⟩ := hs
    exact ⟨(s, p.2), ⟨hs, hr⟩, Prod.ext he rfl⟩
theorem acMx
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) (a b : ℝ) :
    fF (dvM a b) K.space := by
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let A := (2 * b) • x - y
  let B := (2 * a) • x + y - ContinuousAffineMap.const ℝ (ℝ × ℝ) (2 * a)
  have hA := (K.wY A).afb hK
  have hB := (K.wY B).afb hK
  have hy := (K.wY y).afb hK
  exact (hA.min hB).prod_mk hy
theorem niV {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ e : ekp a b ≃ₜ ab0 a b, e.f8 ∧
      ∀ p, (e p : ℝ × ℝ) = dvM a b p := by
  have hex := bD2.kut
    (show (0 : ℝ) ≠ 1 by norm_num) hab
  rw [segment_eq_Icc zero_le_one] at hex
  obtain ⟨D, hD, _⟩ := hex
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := hD.symm
  have hPL : fF (dvM a b) (ekp a b) := by
    change fF (dvM a b) (Icc 0 1 ×ˢ Icc a b)
    rw [← hKS]
    exact acMx K hK a b
  have he := hPL.akI (acMw ha (ha.trans hab)).injOn
  rw [njq ha (ha.trans hab)] at he
  exact he
end aJT
end
section
open Set Geometry AffineMap
namespace aKz
variable {E : Type*} [Qa E] [Qb ℝ E]
def cdE (q w : E) (β : ℝ) : Set (E × ℝ) :=
  convexHull ℝ (insert (q, 0) ({(w, 0), (w, β)} : Set (E × ℝ)))
theorem i4b (q w : E) {β : ℝ} (hβ : 0 < β) :
    bD2.gfh q w 0 1 '' domain β = cdE q w β := by
  let F := bD2.gfh q w 0 1
  change F.toAffineMap '' domain β = _
  rw [njZ hβ, F.toAffineMap.image_convexHull]
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
    image_insert_eq, image_singleton]
  change convexHull ℝ {F (0, 0), F (1, 0), F (1, β)} = _
  simp only [F, bD2.i4c, lineMap_apply_zero,
    lineMap_apply_one, sub_zero, one_mul, zero_add]
  rfl
theorem acNm {q w : E} (hqw : q ≠ w)
    {β : ℝ} (hβ : 0 < β) :
    ∃ e : domain β ≃ₜ cdE q w β, e.f8 ∧
      ∀ p : domain β, (e p : E × ℝ) = (lineMap q w (p : ℝ × ℝ).1, (p : ℝ × ℝ).2) := by
  obtain ⟨K, hK, oD⟩ := nj0 hβ
  have hf : fF (bD2.gfh q w 0 1) (domain β) :=
    ⟨K, hK, oD, K.wY _⟩
  obtain ⟨G, hG, axV⟩ := hf.akI
    (bD2.rHX hqw (by norm_num : (0 : ℝ) ≠ 1)).injOn
  let e := (Homeomorph.setCongr (rfl : domain β = domain β)).trans
    (G.trans (Homeomorph.setCongr (i4b q w hβ)))
  refine ⟨e, hG.setCongr rfl (i4b q w hβ), fun p => ?_⟩
  change (G p : E × ℝ) = _
  rw [axV, bD2.i4c]
  simp
end aKz
end
section
open Set Geometry
namespace Set
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem c8.e0f
    {s : Set E} {t : Set F} {a b : E} {c d : F}
    (hs : c8 ℝ s {a, b})
    (ht : c8 ℝ t {c, d}) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : s ≃ₜ t, e.f8 ∧
      (∀ x : s, (e x : F) = c ↔ (x : E) = a) ∧
      (∀ x : s, (e x : F) = d ↔ (x : E) = b) := by
  obtain ⟨es, hes, hesa, hesb⟩ := hs.aDH hab
  obtain ⟨et, het, hetc, hetd⟩ := ht.aDH hcd
  let e := es.symm.trans et
  have ha : a ∈ s := hs.1 (by simp)
  have hb : b ∈ s := hs.1 (by simp)
  have hea : (e ⟨a, ha⟩ : F) = c := by
    have h : (⟨a, ha⟩ : s) = es ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext hesa.symm
    rw [h]
    change (et (es.symm (es _)) : F) = c
    rw [es.symm_apply_apply]
    exact hetc
  have heb : (e ⟨b, hb⟩ : F) = d := by
    have h : (⟨b, hb⟩ : s) = es ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Subtype.ext hesb.symm
    rw [h]
    change (et (es.symm (es _)) : F) = d
    rw [es.symm_apply_apply]
    exact hetd
  refine ⟨e, hes.symm.trans het, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (e.injective (Subtype.ext (hx.trans hea.symm)))
    · intro hx
      have h : x = ⟨a, ha⟩ := Subtype.ext hx
      simpa only [h] using hea
  · intro x
    constructor
    · intro hx
      exact congrArg Subtype.val (e.injective (Subtype.ext (hx.trans heb.symm)))
    · intro hx
      have h : x = ⟨b, hb⟩ := Subtype.ext hx
      simpa only [h] using heb
theorem acQg {ι : Type*} [Finite ι]
    (S : ι → Set E) (T : ι → Set F) {a b : E} {c d : F}
    (hS : ∀ i, c8 ℝ (S i) {a, b})
    (hT : ∀ i, c8 ℝ (T i) {c, d})
    (hab : a ≠ b) (hcd : c ≠ d)
    (rNT : Pairwise (fun i j => S i ∩ S j = {a, b}))
    (es9 : Pairwise (fun i j => T i ∩ T j = {c, d})) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      (∀ x : ⋃ i, S i, (H x : F) = c ↔ (x : E) = a) ∧
      (∀ x : ⋃ i, S i, (H x : F) = d ↔ (x : E) = b) := by
  classical
  choose e he hea heb using fun i =>
    (hS i).e0f (hT i) hab hcd
  have adq (i j : ι) (x : S i) : (x : E) ∈ S j ↔ (e i x : F) ∈ T j := by
    by_cases hij : i = j
    · subst j
      exact iff_of_true x.property (e i x).property
    have hx : (x : E) ∈ S j ↔ (x : E) ∈ ({a, b} : Set E) := by
      rw [← rNT hij]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (e i x : F) ∈ ({c, d} : Set F) ↔ (e i x : F) ∈ T j := by
      rw [← es9 hij]
      simp only [mem_inter_iff, (e i x).property, true_and]
    have hmarks : (x : E) ∈ ({a, b} : Set E) ↔ (e i x : F) ∈ ({c, d} : Set F) := by
      simp only [mem_insert_iff, mem_singleton_iff, hea i x, heb i x]
    exact hx.trans (hmarks.trans hy)
  have hagree (i j : ι) (x : E) (hi : x ∈ S i) (hj : x ∈ S j) :
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩ := by
    by_cases hij : i = j
    · subst j
      rfl
    have hx : x ∈ ({a, b} : Set E) := (rNT hij).subset ⟨hi, hj⟩
    rcases hx with hx | hx
    · exact ((hea i ⟨x, hi⟩).mpr hx).trans ((hea j ⟨x, hj⟩).mpr hx).symm
    · exact ((heb i ⟨x, hi⟩).mpr hx).trans ((heb j ⟨x, hj⟩).mpr hx).symm
  obtain ⟨H, hH, aas⟩ := Homeomorph.cwF S T e he adq hagree
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro i x
    exact H.aH0 (e i)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y hy => mem_iUnion.mpr ⟨i, hy⟩)
      (fun y => Subtype.ext (aas i y)) x
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    have hx : (H x : F) = e i ⟨x, hi⟩ := aas i ⟨x, hi⟩
    rw [hx]
    exact hea i ⟨x, hi⟩
  · intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    have hx : (H x : F) = e i ⟨x, hi⟩ := aas i ⟨x, hi⟩
    rw [hx]
    exact heb i ⟨x, hi⟩
end Set
end
section
open Set Geometry Filter
open scoped Topology
namespace OpenPartialHomeomorph
variable {M E : Type*} [Qd M] [T2Space M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem nkJ
    (e : Qc M E) {A : Set M}
    (hA : Qe A) (hAe : A ⊆ e.source) :
    ∃ (f : M → ℝ × E) (C : Set M), Qe C ∧ C ⊆ e.source ∧
      Qf f ∧ (∀ x, x ∉ C → f x = 0) ∧
      EqOn f (fun x => (1, e x)) A ∧
      (∀ x, 0 ≤ (f x).1 ∧ (f x).1 ≤ 1) ∧
      (∀ x, (f x).1 = 1 → x ∈ e.source ∧ (f x).2 = e x) ∧
      (∀ d : Qc M E, d.symm.trans e ∈ jz E →
        k7 (f ∘ d.symm) d.target) := by
  classical
  have hQ : Qe (e '' A) :=
    hA.image_of_continuousOn (e.continuousOn.mono hAe)
  have hQt : e '' A ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.mapsTo (hAe hx)
  obtain ⟨g, K, hK, hKt, _, hgeq, b3C, bK4, abw, aUM, ac4c⟩ :=
    SimplicialComplex.rhC hQ e.open_target hQt
  let C : Set M := e.symm '' K.space
  have hC : Qe C := (K.adC hK).image_of_continuousOn
    (e.symm.continuousOn.mono hKt)
  have hCe : C ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.symm.mapsTo (hKt hy)
  let f : M → ℝ × E := e.source.indicator (fun x => g (e x))
  have ec8 (x : M) (hx : x ∈ e.source) : f x = g (e x) := indicator_of_mem hx _
  have nmE (x : M) (hx : x ∉ e.source) : f x = 0 := indicator_of_notMem hx _
  have hfzero (x : M) (hx : x ∉ C) : f x = 0 := by
    by_cases hxe : x ∈ e.source
    · rw [ec8 x hxe]
      apply b3C
      intro hxK
      exact hx ⟨e x, hxK, e.left_inv hxe⟩
    · exact nmE x hxe
  have hfcont : Qf f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxe : x ∈ e.source
    · apply (bK4.continuousAt.comp (e.continuousAt hxe)).congr
      filter_upwards [e.open_source.mem_nhds hxe] with y hye
      exact (ec8 y hye).symm
    · have hxC : x ∉ C := fun hx => hxe (hCe hx)
      apply (continuousAt_const : ContinuousAt (fun _ : M => (0 : ℝ × E)) x).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hyC
      exact hfzero y hyC
  refine ⟨f, C, hC, hCe, hfcont, hfzero, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [ec8 x (hAe hx)]
    exact hgeq ⟨x, hx, rfl⟩
  · intro x
    by_cases hx : x ∈ e.source
    · rw [ec8 x hx]
      exact aUM (e x)
    · simp [nmE x hx]
  · intro x bTG
    by_cases hx : x ∈ e.source
    · refine ⟨hx, ?_⟩
      rw [ec8 x hx] at bTG ⊢
      exact ac4c (e x) bTG
    · simp [nmE x hx] at bTG
  · intro d hde
    let t := d.symm.trans e
    have ef9 : k7 (t : E → E) t.source :=
      ((aTW E t).mp hde).1
    have hcomp : k7 (g ∘ t) t.source := by
      simpa only [preimage_univ, inter_univ] using abw.comp ef9
    have hlocal : k7 (f ∘ d.symm) t.source := by
      apply hcomp.congr
      intro y hy
      exact (ec8 (d.symm y) hy.2).symm
    let W : Set E := d.target ∩ d.symm ⁻¹' Cᶜ
    have hW : IsOpen W := d.symm.continuousOn.isOpen_inter_preimage
      d.open_target hC.isClosed.isOpen_compl
    have cU5 : k7 (f ∘ d.symm) W := by
      apply (adV
        (ContinuousAffineMap.const ℝ E (0 : ℝ × E)) hW).congr
      intro y hy
      exact (hfzero (d.symm y) hy.2).symm
    apply k7.locality
    intro y hy
    by_cases hye : d.symm y ∈ e.source
    · exact ⟨t.source, ⟨hy, hye⟩,
        hlocal.mono (d.open_target.inter t.open_source) inter_subset_right⟩
    · refine ⟨W, ⟨hy, ?_⟩,
        cU5.mono (d.open_target.inter hW) inter_subset_right⟩
      exact fun hyC => hye (hCe hyC)
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.rJQ
    {f : E → ℝ} {S U T : Set E} (hf : fF f S)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (bPz : ∀ x ∈ S ∩ Q.space, f x = 0)
    (hU : IsOpen U) (hSU : S ⊆ U) (hT : Qe T) :
    ∃ g : E → ℝ, (∀ x, 0 ≤ g x) ∧ EqOn g f S ∧
      (∀ x ∈ Q.space, g x = 0) ∧ (∀ x, x ∉ U → g x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        Qf (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qf (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
          S ∪ Q.space ∪ T ⊆ interior K.space ∧ fF g K.space ∧
          (∀ x, x ∉ K.space → g x = 0) ∧
          (∀ t : Icc (-ε) ε, fF (H t : E → E) K.space) ∧
          ∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H t : E → E) L.space := by
  obtain ⟨g, hgn, hgf, hgQ, hgU, ε, hε, H, hc, hci, oA,
      K, hK, hcv, hcover, _, hgK, hPL, ahv⟩ :=
    hf.qXA
      hnonneg v Q hQ bPz hU hSU hT
  let t : Icc (-ε) ε := ⟨ε, neg_le_self hε.le, le_rfl⟩
  let Ac : E →ᴬ[ℝ] ℝ := ⟨A, A.continuous_of_finiteDimensional⟩
  have hg : fF g K.space :=
    (hPL t).acYO Ac Ac hε.ne' (fun x _ => by
      change A (H t x) = A x + ε * g x
      rw [oA, add_comm x]
      change A ((ε * g x) • v +ᵥ x) = A x + ε * g x
      rw [A.map_vadd, map_smul, hv]
      change ε * g x * 1 + A x = A x + ε * g x
      ring)
  exact ⟨g, hgn, hgf, hgQ, hgU, ε, hε, H, hc, hci, oA,
    K, hK, hcv, hcover, hg, hgK, hPL, ahv⟩
end Geometry
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
open aLx
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem acHy (K : SimplicialComplex ℝ E) (m : ℕ)
    (kL : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = m + 1)
    (aeu : ∀ s ∈ K.faces, s.card = 1 →
      Nonempty (c5T m (K.ags s).space))
    (mo : ∀ s ∈ K.faces, 2 ≤ s.card →
      ContractibleSpace (c5T m (K.ags s).space))
    (S : Finset (Finset E)) (hSK : ∀ s ∈ S, s ∈ K.faces)
    (hdown : ∀ s ∈ S, ∀ t ∈ K.faces, t ⊆ s → t ∈ S) :
    ∃ U : Set E, IsOpen U ∧ (⋃ s ∈ S, convexHull ℝ (s : Set E)) ⊆ U ∧
      ∃ P : E → aLx E, a9G P U ∧
        (∀ x ∈ U, Module.finrank ℝ (P x).subspace + m = Module.finrank ℝ E) ∧
        ∀ s ∈ S, ∀ x ∈ convexHull ℝ (s : Set E),
          (P x).subspace.aHD (K.ags s).space := by
  classical
  revert hSK hdown
  induction S using Finset.induction_on_max_value (fun t : Finset E => t.card) with
  | empty =>
      intro _ _
      refine ⟨∅, isOpen_empty, by simp, fun _ => ⟨⊥⟩,
        a9G.const ⟨⊥⟩ ∅, ?_, ?_⟩ <;> simp
  | insert s S fyx hmax ih =>
      intro hSK hdown
      have hsK : s ∈ K.faces := hSK s (Finset.mem_insert_self s S)
      have fye : ∀ t ∈ S, t ∈ K.faces := fun t ht => hSK t (Finset.mem_insert_of_mem ht)
      have acHz : ∀ t ∈ S, ∀ r ∈ K.faces, r ⊆ t → r ∈ S := by
        intro t ht r hr hrt
        rcases Finset.mem_insert.mp (hdown t (Finset.mem_insert_of_mem ht) r hr hrt) with he | hrS
        · subst r
          have hts : t = s := (Finset.eq_of_subset_of_card_le hrt (hmax t ht)).symm
          exact False.elim (fyx (hts ▸ ht))
        · exact hrS
      obtain ⟨U, hU, hBU, P, hP, hdim, hPT⟩ := ih fye acHz
      let B := ⋃ t ∈ S, convexHull ℝ (t : Set E)
      have hB : IsClosed B :=
        (S.finite_toSet.isCompact_biUnion
          (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
      have kZ : ∀ t ∈ K.faces, t ⊂ s → t ∈ S := by
        intro t ht hts
        exact Finset.mem_of_mem_insert_of_ne
          (hdown s (Finset.mem_insert_self s S) t ht hts.subset) hts.ne
      have fq : intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ⊆ U := by
        intro x hx
        obtain ⟨t, ht, hts, hxt⟩ := K.iUn hsK hx
        exact hBU (mem_iUnion₂.mpr ⟨t, kZ t ht hts, hxt⟩)
      have hBS : B ∩ convexHull ℝ (s : Set E) ⊆
          intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
        rintro x ⟨hxB, hxs⟩
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxB
        exact K.rmf hsK (fye t ht)
          (fun he => fyx (he ▸ ht)) (hmax t ht) ⟨hxt, hxs⟩
      have hstep : ∃ W : Set E, IsOpen W ∧ B ∪ convexHull ℝ (s : Set E) ⊆ W ∧
          ∃ R : E → aLx E, a9G R W ∧
            (∀ x ∈ W, Module.finrank ℝ (R x).subspace + m = Module.finrank ℝ E) ∧
            R =ᶠ[𝓝ˢ B] P ∧ ∀ x ∈ convexHull ℝ (s : Set E),
              (R x).subspace.aHD (K.ags s).space := by
        by_cases hpos : 2 ≤ s.card
        · let := mo s hsK hpos
          obtain ⟨t, ht, hst, hcard⟩ := kL s hsK
          apply hP.acHA hU hB hBU K hsK ht hst m hcard
            fq hBS hdim
          intro x hx
          obtain ⟨r, hr, hrs, hxr⟩ := K.iUn hsK hx
          apply (hPT r (kZ r hr hrs) x hxr).mono
          intro y hy
          obtain ⟨q, hq, hyq⟩ := mem_space_iff.mp hy
          exact mem_space_iff.mpr ⟨q, K.rFg hrs.subset hq, hyq⟩
        · have hcard : s.card = 1 := by
            have := Finset.card_pos.mpr (K.nonempty_of_mem_faces hsK)
            omega
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
          obtain ⟨Q⟩ := aeu {v} hsK (by simp)
          have hinter : B ∩ {v} = ∅ := by
            apply subset_empty_iff.mp
            simpa only [Finset.coe_singleton, convexHull_singleton,
              intrinsicFrontier_singleton] using hBS
          have hPQ : P =ᶠ[𝓝ˢ (B ∩ {v})] (fun _ => Q.val) := by
            rw [hinter, nhdsSet_empty]
            exact Filter.eventually_bot
          obtain ⟨W, hW, hBW, R, hR, hsource, hRP, hRQ⟩ :=
            hP.rFh (a9G.const Q.val univ) hU isOpen_univ
              hB isClosed_singleton hBU (subset_univ _) hPQ
          simp only [Finset.coe_singleton, convexHull_singleton]
          refine ⟨W, hW, hBW, R, hR, ?_, hRP, ?_⟩
          · intro x hx
            rcases hsource x hx with ⟨hxU, hRx⟩ | ⟨_, hRx⟩
            · rw [hRx]
              exact hdim x hxU
            · rw [hRx]
              exact Q.property.1
          · intro x hx
            have hxv : x = v := hx
            subst x
            rw [hRQ.self_of_nhdsSet (mem_singleton v)]
            exact Q.property.2
      obtain ⟨W, hW, hcover, R, hR, iN8, hRP, hRT⟩ := hstep
      refine ⟨W, hW, ?_, R, hR, iN8, ?_⟩
      · intro x hx
        obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hcover (Or.inr hxt)
        · exact hcover (Or.inl (mem_iUnion₂.mpr ⟨t, ht, hxt⟩))
      · intro t ht x hx
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hRT x hx
        · rw [hRP.self_of_nhdsSet (show x ∈ B from mem_iUnion₂.mpr ⟨t, ht, hx⟩)]
          exact hPT t ht x hx
theorem abST (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (m : ℕ)
    (kL : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = m + 1)
    (aeu : ∀ s ∈ K.faces, s.card = 1 →
      Nonempty (c5T m (K.ags s).space))
    (mo : ∀ s ∈ K.faces, 2 ≤ s.card →
      ContractibleSpace (c5T m (K.ags s).space)) :
    ∃ U : Set E, IsOpen U ∧ K.space ⊆ U ∧
      ∃ P : E → aLx E, a9G P U ∧
        (∀ x ∈ U, Module.finrank ℝ (P x).subspace + m = Module.finrank ℝ E) ∧
        ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
          (P x).subspace.aHD (K.ags s).space := by
  classical
  have h := K.acHy m kL aeu mo hfinite.toFinset
    (by simp) (by intro _ _ _ ht _; exact hfinite.mem_toFinset.mpr ht)
  simpa only [Set.Finite.mem_toFinset, space] using h
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
theorem k7.max {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {U : Set E}
    (hf : k7 f U) (hg : k7 g U) :
    k7 (fun x => max (f x) (g x)) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hxL, _, hgL⟩ := hg x hx
  obtain ⟨R, hR, hxR, eku⟩ :=
    SimplicialComplex.a3s isCompact_singleton
      (isOpen_interior.inter isOpen_interior) (singleton_subset_iff.mpr ⟨hxK, hxL⟩)
  have hRf := (hfK.afb hK).restrict R hR
    (fun _ hp => interior_subset (eku hp).1)
  have hRg := (hgL.afb hL).restrict R hR
    (fun _ hp => interior_subset (eku hp).2)
  obtain ⟨T, hT, hTR, hfg⟩ := hRf.max hRg
  refine ⟨T, hT, ?_, ?_, hfg⟩
  · rw [hTR]
    exact hxR (mem_singleton x)
  · rw [hTR]
    exact fun _ hp => hKU (interior_subset (eku hp).1)
end Geometry
namespace gfc
noncomputable def fzb {X Y : Type*} (w : X → ℝ) (v : Y → ℝ) (z : X × Y) : ℝ :=
  max (w z.1) (v z.2)
theorem rHP {X Y : Type*} [Qd X] [Qd Y]
    (w : X → ℝ) (v : Y → ℝ) (hcw : Qf w) (hcv : Qf v)
    (hw : ∀ x, w x ∈ Icc 0 1) (hv : ∀ y, v y ∈ Icc 0 1)
    (U K : Set X) (V L : Set Y)
    (hwo : ∀ x, x ∉ U → w x = 0) (hvo : ∀ y, y ∉ V → v y = 0)
    (hwk : ∀ x ∈ K, w x = 1) (hvl : ∀ y ∈ L, v y = 1) :
    Qf (fzb w v) ∧
      (∀ z, fzb w v z ∈ Icc 0 1) ∧
      (∀ z, z ∉ (U ×ˢ univ) ∪ (univ ×ˢ V) → fzb w v z = 0) ∧
      ∀ z ∈ (K ×ˢ univ) ∪ (univ ×ˢ L), fzb w v z = 1 := by
  refine ⟨(hcw.comp continuous_fst).max (hcv.comp continuous_snd), ?_, ?_, ?_⟩
  · intro z
    exact ⟨(hw z.1).1.trans (le_max_left _ _), max_le (hw z.1).2 (hv z.2).2⟩
  · intro z hz
    have hx : z.1 ∉ U := fun h => hz (Or.inl ⟨h, mem_univ _⟩)
    have hy : z.2 ∉ V := fun h => hz (Or.inr ⟨mem_univ _, h⟩)
    simp only [fzb, hwo z.1 hx, hvo z.2 hy, max_self]
  · intro z hz
    rcases hz with hx | hy
    · exact (show max (w z.1) (v z.2) = 1 from
        (congrArg (fun r => max r (v z.2)) (hwk z.1 hx.1)).trans (max_eq_left (hv z.2).2))
    · exact (show max (w z.1) (v z.2) = 1 from
        (congrArg (max (w z.1)) (hvl z.2 hy.2)).trans (max_eq_right (hw z.1).2))
theorem rHQ
    {E F X Y : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] (w : X → ℝ) (v : Y → ℝ)
    (q : E → X) (d : F → Y) {U : Set E} {V : Set F}
    (hw : k7 (w ∘ q) U)
    (hv : k7 (v ∘ d) V) :
    k7 (fzb w v ∘ Prod.map q d) (U ×ˢ V) := by
  let a := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  have hUV := hw.isOpen.prod hv.isOpen
  have ha := (hw.comp (adV a isOpen_univ)).mono hUV
    (fun z hz => ⟨mem_univ _, hz.1⟩)
  have hb := (hv.comp (adV b isOpen_univ)).mono hUV
    (fun z hz => ⟨mem_univ _, hz.2⟩)
  exact ha.max hb
end gfc
end
section
open Set
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qa X] [Qb ℝ X] {d b c R : Set X}
theorem c8.acM2 (hd : c8 E d b)
    (f : X → ℝ) (hf : Qh f d) (aDA : ∀ x ∈ b, f x = 0)
    (rJG : ∀ x ∈ c, f x = 0) (rJH : c ∩ d ⊆ b)
    (q : X) (cxe : IsPreconnected (b \ {q})) (hR : IsClosed R)
    (hbR : b ∩ R ⊆ {q}) (aUI : (d ∩ {x | f x = 0}) \ b ⊆ R) :
    c ∩ closure ((d ∪ c) ∩ {x | f x < 0}) ⊆ {q} ∨
      c ∩ closure ((d ∪ c) ∩ {x | 0 < f x}) ⊆ {q} := by
  have hneg : (d ∪ c) ∩ {x | f x < 0} = d ∩ {x | f x < 0} := by
    ext x
    constructor
    · rintro ⟨hxd | hxc, hxneg⟩
      · exact ⟨hxd, hxneg⟩
      · exact (ne_of_lt hxneg (rJG x hxc)).elim
    · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
  have hpos : (d ∪ c) ∩ {x | 0 < f x} = d ∩ {x | 0 < f x} := by
    ext x
    constructor
    · rintro ⟨hxd | hxc, hxpos⟩
      · exact ⟨hxd, hxpos⟩
      · exact (ne_of_gt hxpos (rJG x hxc)).elim
    · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
  rw [hneg, hpos]
  rcases hd.acRy f hf aDA q cxe hR hbR aUI with hn | hp
  · left
    rintro x ⟨hxc, an3⟩
    have hxd : x ∈ d := closure_minimal inter_subset_left hd.isCompact.isClosed an3
    exact hn ⟨rJH ⟨hxc, hxd⟩, an3⟩
  · right
    rintro x ⟨hxc, an3⟩
    have hxd : x ∈ d := closure_minimal inter_subset_left hd.isCompact.isClosed an3
    exact hp ⟨rJH ⟨hxc, hxd⟩, an3⟩
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acRF
    {B T d b R : Set E} {upper g r : E → ℝ}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2) (hcap : d ∩ T = b)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    {t m c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hmc : t * m ≤ c)
    (hbound : ∀ x ∈ d, r x ≤ m) (hmax : ∀ x ∈ d, r x = m → x ∈ b)
    (hgB : ∀ x ∈ B, g x ≤ m) (bqD : ∀ x ∈ d, A (H x) = t * r x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    {L : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = c} : Set E)} (hL : L.f8)
    (cjF : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      (L x : E) ∈ R ↔ upper x = c)
    (hLp : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (upper x = c ↔ (p : E × ℝ).2 = upper x)) :
    ∃ F : ((T ∪ R) ∩ {x | A x = c} : Set E) ≃ₜ
        (((H '' (d ∪ T)) ∪ R) ∩ {x | A x = c} : Set E),
      F.f8 ∧
      (∀ x : (R ∩ {x | A x = c} : Set E),
        (F ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x) ∧
      ∀ (x : E) (hxB : x ∈ B) (hxu : c ≤ upper x),
        ∃ y : ((T ∪ R) ∩ {x | A x = c} : Set E),
          (y : E) = C ⟨(x, c), hxB, hc, hxu⟩ ∧
          (F y : E) = L ⟨x, hxB,
            (mul_le_mul_of_nonneg_left (hgB x hxB) ht.le).trans hmc, hxu⟩ := by
  let S₀ : Set E := {x | x ∈ B ∧ c ≤ upper x}
  let S₁ : Set E := {x | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)}
  let Rc : Set E := R ∩ {x | A x = c}
  have hS : S₁ = S₀ := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx =>
      ⟨hx.1, (mul_le_mul_of_nonneg_left (hgB x hx.1) ht.le).trans hmc, hx.2⟩⟩
  obtain ⟨L₀, hL₀, d00⟩ := hC.nkP A ju hc
  let L₁ := (Homeomorph.setCongr hS.symm).trans (L.trans (Homeomorph.setCongr rfl))
  have hL₁ : L₁.f8 := hL.setCongr hS rfl
  have aWG (x : S₀) : (L₀ x : E) ∈ Rc ↔ upper x = c := by
    have hmem : (L₀ x : E) ∈ R ↔ c = upper x := by rw [d00, aVp]
    exact ⟨fun hx => (hmem.mp hx.1).symm,
      fun hx => ⟨hmem.mpr hx.symm, (L₀ x).property.2⟩⟩
  have a4L (x : S₀) : (L₁ x : E) ∈ Rc ↔ upper x = c := by
    have hmem : (L₁ x : E) ∈ R ↔ upper x = c := cjF ⟨x, hS.symm.subset x.property⟩
    exact ⟨fun hx => hmem.mp hx.1, fun hx => ⟨hmem.mpr hx, (L₁ x).property.2⟩⟩
  have ayt (x : S₀) (hx : upper x = c) : (L₀ x : E) = L₁ x := by
    obtain ⟨p, aVK, anH, jw⟩ := hLp ⟨x, hS.symm.subset x.property⟩
    have hptop := jw.mp hx
    have hpR : (C p : E) ∈ R :=
      (aVp p).mpr (hptop.trans (congrArg upper aVK).symm)
    have hCp : (C p : E) = L₀ x := by
      rw [d00]
      exact congrArg (fun p => (C p : E))
        (Subtype.ext (Prod.ext aVK (hptop.trans hx)))
    exact hCp.symm.trans ((hfix _ hpR).symm.trans anH.symm)
  obtain ⟨Jc, hJc, i4x⟩ := J.co9 hJ A c
  have i4y : Jc.space = Rc := by rw [i4x, hJR]
  obtain ⟨G, hG, hGR, acRJ, _, _⟩ :=
    hL₀.kt6 (q := {x | upper x = c}) hL₁
      aWG a4L ayt Jc hJc i4y
  have acRK : (H '' d) ∩ {x | A x = c} ⊆ (H '' T) ∩ {x | A x = c} := by
    rintro y ⟨⟨x, hx, rfl⟩, oW⟩
    have hmul : t * r x = c := (bqD x hx).symm.trans oW
    have hrx : r x = m := le_antisymm (hbound x hx)
      (le_of_mul_le_mul_left (hmc.trans_eq hmul.symm) ht)
    exact ⟨mem_image_of_mem H (hcap.symm.subset (hmax x hx hrx)).2, oW⟩
  have hsource : (T ∩ {x | A x = c}) ∪ Rc = (T ∪ R) ∩ {x | A x = c} :=
    (union_inter_distrib_right T R _).symm
  have htarget : ((H '' T) ∩ {x | A x = c}) ∪ Rc =
      ((H '' (d ∪ T)) ∪ R) ∩ {x | A x = c} := by
    rw [image_union, union_inter_distrib_right, union_inter_distrib_right,
      union_eq_right.mpr acRK]
  let F := (Homeomorph.setCongr hsource.symm).trans
    (G.trans (Homeomorph.setCongr htarget))
  refine ⟨F, hG.setCongr hsource htarget, fun x => hGR x, ?_⟩
  intro x hxB hxu
  let z : S₀ := ⟨x, hxB, hxu⟩
  let y : ((T ∪ R) ∩ {x | A x = c} : Set E) :=
    ⟨L₀ z, Or.inl (L₀ z).property.1, (L₀ z).property.2⟩
  exact ⟨y, d00 z, acRJ z⟩
end Homeomorph
end
section
open Set Geometry
namespace aoI
def aK6 : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
theorem eE1 (p : ℝ × ℝ) : aK6 p = p.1 + 2 * p.2 := rfl
theorem acPP {p : ℝ × ℝ} (hp : p ∈ base) :
    aK6 p ∈ Icc 0 2 := by
  rw [bD3, aDv.b7C] at hp
  rw [eE1]
  constructor <;> linarith [hp.1, hp.2.1, hp.2.2]
theorem acPL {p : ℝ × ℝ} (hp : p ∈ base) :
    aK6 p = 0 ↔ p = (0, 0) := by
  rw [bD3, aDv.b7C] at hp
  constructor
  · intro h
    rw [eE1] at h
    apply Prod.ext <;> change _ = (0 : ℝ) <;> linarith [hp.1, hp.2.1]
  · rintro rfl
    norm_num [eE1]
theorem acPQ {p : ℝ × ℝ} (hp : p ∈ base) :
    aK6 p = 2 ↔ p = (0, 1) := by
  rw [bD3, aDv.b7C] at hp
  constructor
  · intro h
    rw [eE1] at h
    apply Prod.ext
    · change p.1 = 0
      linarith [hp.1, hp.2.1, hp.2.2]
    · change p.2 = 1
      linarith [hp.1, hp.2.1, hp.2.2]
  · rintro rfl
    norm_num [eE1]
theorem gfo {t : ℝ} (ht : t ∈ Ioo 0 2) :
    (interior base ∩ {p | aK6 p = t}).Nonempty := by
  let x := t * (2 - t) / 4
  have hx : 0 < x := div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (by norm_num)
  have hxt : x < t := by dsimp [x]; nlinarith [ht.1, sq_nonneg t]
  have hx2 : x < 2 - t := by dsimp [x]; nlinarith [ht.2, sq_nonneg (2 - t)]
  refine ⟨(x, (t - x) / 2), ?_, ?_⟩
  · rw [njJ]
    change 0 < min x (min ((t - x) / 2) (1 - x - (t - x) / 2))
    exact lt_min hx (lt_min (by linarith) (by linarith))
  · change x + 2 * ((t - x) / 2) = t
    ring
theorem acPR {t : ℝ} (ht : t ∈ Ioo 0 2) :
    c8 ℝ (base ∩ {p | aK6 p = t})
      (frontier base ∩ {p | aK6 p = t}) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := t⁻¹ • aK6
  have hL (p : ℝ × ℝ) : L p = 1 ↔ aK6 p = t := by
    change t⁻¹ * aK6 p = 1 ↔ aK6 p = t
    rw [inv_mul_eq_iff_eq_mul₀ ht.1.ne', mul_one]
  let a : ℝ →ᴬ[ℝ] (ℝ × ℝ) := (ContinuousAffineMap.id ℝ ℝ).prod
    ((1 / 2 : ℝ) • (ContinuousAffineMap.const ℝ ℝ t - ContinuousAffineMap.id ℝ ℝ))
  let r : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  have ha (u : ℝ) : a u = (u, (t - u) / 2) := by
    apply Prod.ext
    · rfl
    · change (1 / 2 : ℝ) * (t - u) = (t - u) / 2
      ring
  have hleft : Function.LeftInverse r a := fun _ => rfl
  have hright : LeftInvOn a r {p | L p = 1} := by
    intro p hp
    have h := (hL p).mp hp
    rw [eE1] at h
    rw [ha]
    apply Prod.ext
    · rfl
    · change (t - p.1) / 2 = p.2
      linarith
  have ju (u : ℝ) : L (a u) = 1 := by
    apply (hL _).mpr
    rw [ha, eE1]
    ring
  have hne : (interior base ∩ {p | L p = 1}).Nonempty := by
    obtain ⟨p, hp, hpt⟩ := gfo ht
    exact ⟨p, hp, (hL p).mpr hpt⟩
  have hcopy := bNf
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, a1w⟩ := K.co9 hK L.toAffineMap 1
  rw [oD] at a1w
  have hcv : Convex ℝ base := by rw [bD3]; exact convex_convexHull ℝ _
  have h := d0X.rmv hcv L a r
    hleft hright ju hne J hJ a1w
  have hset : {p : ℝ × ℝ | L p = 1} = {p | aK6 p = t} := Set.ext hL
  rwa [hset] at h
end aoI
end
section
open Set Geometry
open scoped NNReal
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem fF.acQE
    {f : E × ℝ → F} {B : Set E} {lower upper : E → ℝ}
    (hf : fF f
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
    ∃ L : ℝ≥0, ∀ x ∈ B,
      LipschitzOnWith L (fun t => f (x, t)) (Icc (lower x) (upper x)) := by
  obtain ⟨L, hL⟩ := hf.kuW
  refine ⟨L, fun x hx => LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_⟩
  have hsubset : ({x} ×ˢ Icc (lower x) (upper x) : Set (E × ℝ)) ⊆
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hyx : y = x := hy
    subst y
    exact ⟨hx, ht⟩
  have h := (hL ({x} ×ˢ Icc (lower x) (upper x)) hsubset
    ((convex_singleton x).prod (convex_Icc _ _))).dist_le_mul
      (x, u) ⟨mem_singleton x, hu⟩ (x, v) ⟨mem_singleton x, hv⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist u v)] using h
theorem fF.kup
    {g : E × ℝ → ℝ} {B : Set E} {lower upper : E → ℝ}
    (hg : fF g
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ x ∈ B,
      StrictMonoOn (fun t => t + ε * g (x, t)) (Icc (lower x) (upper x)) := by
  obtain ⟨L, hL⟩ := hg.acQE
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hden : 0 < (L : ℝ) + 1 := by positivity
  refine ⟨δ, one_div_pos.mpr hden, fun ε hε x hx => (hL x hx).acQF ?_⟩
  have cQ : |ε| * ((L : ℝ) + 1) < 1 := (lt_div_iff₀ hden).mp hε
  nlinarith [abs_nonneg ε]
theorem fF.njW
    {g : E × ℝ → ℝ} {B : Set E} {lower upper : E → ℝ}
    (hlu : ∀ x ∈ B, lower x ≤ upper x)
    (hg : fF g
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ →
      ∃ H : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ≃ₜ
          {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈
            Icc (lower p.1 + ε * g (p.1, lower p.1))
              (upper p.1 + ε * g (p.1, upper p.1))},
        H.f8 ∧ ∀ p, (H p : E × ℝ) =
          ((p : E × ℝ).1, (p : E × ℝ).2 + ε * g p) := by
  obtain ⟨δ, hδ, hmono⟩ := hg.kup
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  let S : Set (E × ℝ) := {p | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}
  let f : E × ℝ → E × ℝ := fun p => (p.1, p.2 + ε * g p)
  have hinj : InjOn f S := by
    rintro ⟨x, u⟩ hp ⟨y, v⟩ hq heq
    have hxy : x = y := congrArg Prod.fst heq
    subst y
    exact Prod.ext rfl ((hmono ε hε x hp.1).injOn hp.2 hq.2 (congrArg Prod.snd heq))
  have himage : f '' S = {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈
      Icc (lower p.1 + ε * g (p.1, lower p.1))
        (upper p.1 + ε * g (p.1, upper p.1))} := by
    ext p
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨hx, ?_, ?_⟩
      · exact (hmono ε hε x hx).monotoneOn ⟨le_rfl, hlu x hx⟩ ht ht.1
      · exact (hmono ε hε x hx).monotoneOn ht ⟨hlu x hx, le_rfl⟩ ht.2
    · rintro ⟨hx, ht⟩
      have hgc : Qh (fun t => g (p.1, t)) (Icc (lower p.1) (upper p.1)) :=
        hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨hx, ht⟩)
      have hc : Qh (fun t => t + ε * g (p.1, t))
          (Icc (lower p.1) (upper p.1)) :=
        continuousOn_id.add (continuousOn_const.mul hgc)
      obtain ⟨t, htd, htv⟩ := intermediate_value_Icc (hlu p.1 hx) hc ht
      exact ⟨(p.1, t), ⟨hx, htd⟩, Prod.ext rfl htv⟩
  obtain ⟨G, hG, axV⟩ := (hg.acQG ε).akI hinj
  exact ⟨(Homeomorph.setCongr (rfl : S = S)).trans
    (G.trans (Homeomorph.setCongr himage)), hG.setCongr rfl himage, fun p => axV p⟩
theorem fF.acLQ [FiniteDimensional ℝ E]
    {g : E × ℝ → ℝ} {B : Set E} {lower upper : E → ℝ}
    (hlu : ∀ x ∈ B, lower x ≤ upper x)
    (hg : fF g
      {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ c : ℝ,
      ∃ H : {x : E | x ∈ B ∧ c ∈ Icc (lower x + ε * g (x, lower x))
          (upper x + ε * g (x, upper x))} ≃ₜ
        ({p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ∩
          {p : E × ℝ | p.2 + ε * g p = c} : Set (E × ℝ)),
        H.f8 ∧ ∀ x, (H x : E × ℝ).1 = (x : E) := by
  obtain ⟨δ, hδ, aQl⟩ := hg.njW hlu
  refine ⟨δ, hδ, fun ε hε c => ?_⟩
  obtain ⟨H, hH, hval⟩ := aQl ε hε
  exact hH.acQH hval c
end Geometry
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem kud (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hq : A q = 0) (hw : A w = 0) {β : ℝ} (hβ : 0 < β) (hβv : β < A v) :
    A.bZf q w v '' aKz.cXh β (A v) =
      convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) := by
  let F := A.bZf q w v
  have h0 : F (0, 0) = q := by
    rw [ekv, lineMap_apply_zero]
  have h1 : F (1, β) = A.as1 w v β := A.ekm q w v hw β
  have h2 : F (β / A v, β) = A.as1 q v β := by
    simp only [F, fzq, bBC, as1, hq, hw, sub_zero,
      div_eq_mul_inv, mul_smul]
    module
  change F.toAffineMap '' aKz.cXh β (A v) = _
  rw [aKz.acU4 hβ hβv, F.toAffineMap.image_convexHull]
  simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
    image_insert_eq, image_singleton]
  change convexHull ℝ {F (0, 0), F (1, β), F (β / A v, β)} = _
  rw [h0, h1, h2]
theorem acUX (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0)
    {β : ℝ} (hβ : 0 < β) (hβv : β < A v) :
    (convexHull ℝ (insert q ({w, A.as1 w v β} : Set E)) ∪
        convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) =
      convexHull ℝ (insert q ({w, v} : Set E)) ∩ {x | A x ≤ β}) ∧
    (convexHull ℝ (insert q ({w, A.as1 w v β} : Set E)) ∩
        convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) =
      segment ℝ q (A.as1 w v β)) := by
  have hv : 0 < A v := hβ.trans hβv
  let F := A.bZf q w v
  have hinj : Function.Injective F := A.e5M hqw hq hw hv.ne'
  have hC := A.i4E q w v hw hβ
  have hR := A.kud hq hw hβ hβv
  have kL : F '' aKz.domain (A v) =
      convexHull ℝ (insert q ({w, v} : Set E)) := by
    rw [A.i4E q w v hw hv]
    have he : A.as1 w v (A v) = v := by
      rw [d0W, hw, sub_zero, div_self hv.ne', lineMap_apply_one]
    rw [he]
  constructor
  · rw [← hC, ← hR, ← image_union,
      ← aKz.acU5 hβ.le hβv.le]
    have oW : {p : ℝ × ℝ | p.2 ≤ β} = F ⁻¹' {x | A x ≤ β} := by
      ext p
      change p.2 ≤ β ↔ A (F p) ≤ β
      rw [A.fy5 hq hw hv.ne']
    rw [oW, image_inter_preimage, kL]
  · rw [← hC, ← hR, ← image_inter hinj,
      aKz.acU6 hβ.le hβv.le]
    change F.toAffineMap '' segment ℝ ((0, 0) : ℝ × ℝ) (1, β) = _
    rw [image_segment]
    change segment ℝ (F (0, 0)) (F (1, β)) = _
    rw [A.ekv q w v 0, lineMap_apply_zero,
      A.ekm q w v hw β]
end AffineMap
end
section
open Set Geometry
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}
theorem acUO (P : Polygon E (N + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (a b : Fin (N + 3)) (hab : a ≠ b) :
    ∃ U V : Set E, c8 ℝ U {P a, P b} ∧
      c8 ℝ V {P a, P b} ∧
      U ∪ V = P.boundary ℝ ∧ U ∩ V = {P a, P b} := by
  classical
  obtain ⟨m, n, e, he, hea, heb⟩ := Fin.acKs a b hab
  let u : Fin (m + 1) → E := fun i => P (e (i.castAdd (n + 1)))
  let v : Fin (n + 1) → E := fun i => P (e (Fin.natAdd (m + 1) i))
  let Q : Polygon E ((m + 1) + (n + 1)) := mk (Fin.append u v)
  let p : Fin (m + 2) → E := Fin.snoc u (v 0)
  let q : Fin (n + 2) → E := Fin.snoc v (u 0)
  have hfun : Fin.append u v = P ∘ e := by
    funext i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> rfl
  have am5 : Q = P.reindex e := congrArg mk hfun
  have hQ : Q.vH := by
    rw [am5]
    exact P.nk6 hP e he
  have hQi : Function.Injective Q := by
    change Function.Injective (Fin.append u v)
    rw [hfun]
    exact hinj.comp e.injective
  have fq : Q.boundary ℝ = P.boundary ℝ := by
    rw [am5, P.nk7 e he]
  have hrange : range Q = range P := by
    change range (Fin.append u v) = _
    rw [hfun]
    exact e.surjective.range_comp P
  have hu0 : u 0 = P a := congrArg P hea
  have hv0 : v 0 = P b := congrArg P heb
  have hleft (i : Fin (m + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) = Q.edgeSet ℝ (i.castAdd (n + 1)) := by
    have hi := nli u v i
    have alH : finRotate ((m + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simpa only [edgeSet, alH, affineSegment_eq_segment] using hi
  have hright (i : Fin (n + 1)) :
      segment ℝ (q i.castSucc) (q i.succ) = Q.edgeSet ℝ (Fin.natAdd (m + 1) i) := by
    have hi := nlj u v i
    have alH : finRotate ((n + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simpa only [edgeSet, alH, affineSegment_eq_segment] using hi
  have nlk (i : Fin (m + 1)) :
      (Q.aq4 (i.castAdd (n + 1)) : Set E) = {p i.castSucc, p i.succ} := by
    change ((mk (Fin.append u v)).aq4 (i.castAdd (n + 1)) : Set E) = _
    rw [← kvk u v i]
    have alH : finRotate ((m + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simp only [aq4, alH, Finset.coe_pair, p]
  have nll (i : Fin (n + 1)) :
      (Q.aq4 (Fin.natAdd (m + 1) i) : Set E) = {q i.castSucc, q i.succ} := by
    change ((mk (Fin.append u v)).aq4 (Fin.natAdd (m + 1) i) : Set E) = _
    rw [← kvl u v i]
    have alH : finRotate ((n + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simp only [aq4, alH, Finset.coe_pair, q]
  obtain ⟨hpi, hqi⟩ := g0j u v hQi
  have hU : c8 ℝ (auJ p) {P a, P b} := by
    have h := Set.ftg p hpi (fun i j => by
      rw [hleft, hleft, ← nlk, ← nlk]
      exact hQ _ _)
    simpa only [auJ, p, Fin.snoc_apply_zero, Fin.snoc_last, hu0, hv0] using h
  have hV : c8 ℝ (auJ q) {P a, P b} := by
    have h := Set.ftg q hqi (fun i j => by
      rw [hright, hright, ← nll, ← nll]
      exact hQ _ _)
    simpa only [auJ, q, Fin.snoc_apply_zero, Fin.snoc_last, hu0, hv0, pair_comm] using h
  refine ⟨auJ p, auJ q, hU, hV, ?_, ?_⟩
  · rw [← fq]
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.castAdd (n + 1), hleft i ▸ hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.natAdd (m + 1) i, hright i ▸ hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      induction i using Fin.addCases with
      | left i => exact Or.inl (mem_iUnion.mpr ⟨i, (hleft i).symm ▸ hi⟩)
      | right i => exact Or.inr (mem_iUnion.mpr ⟨i, (hright i).symm ▸ hi⟩)
  · apply Subset.antisymm
    · rintro x ⟨hxU, hxV⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
      rw [hleft] at hi
      rw [hright] at hj
      have hxv : x ∈ range P := by
        by_contra hx
        have hiP : x ∈ P.edgeSet ℝ (e (i.castAdd (n + 1))) := by
          rwa [am5, P.kvm e he] at hi
        have hjP : x ∈ P.edgeSet ℝ (e (Fin.natAdd (m + 1) j)) := by
          rwa [am5, P.kvm e he] at hj
        have heq := e.injective (P.dKD hP hinj hx hiP hjP)
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        have := i.isLt
        omega
      obtain ⟨k, hk⟩ := hrange.symm ▸ hxv
      have arW (l : Fin ((m + 1) + (n + 1))) (hl : x ∈ Q.edgeSet ℝ l) :
          x ∈ (Q.aq4 l : Set E) := by
        have hkl := (Q.aVV hQ hQi k l).mp (hk.symm ▸ hl)
        simp only [aq4, Finset.coe_pair, mem_insert_iff, mem_singleton_iff]
        rcases hkl with hkl | hkl
        · exact Or.inl (hk.symm.trans (congrArg Q hkl))
        · exact Or.inr (hk.symm.trans (congrArg Q hkl))
      have dA2 : x ∈ range p := by
        have hx := arW _ hi
        rw [nlk] at hx
        rcases hx with hx | hx
        · exact ⟨i.castSucc, hx.symm⟩
        · exact ⟨i.succ, hx.symm⟩
      have lg0 : x ∈ range q := by
        have hx := arW _ hj
        rw [nll] at hx
        rcases hx with hx | hx
        · exact ⟨j.castSucc, hx.symm⟩
        · exact ⟨j.succ, hx.symm⟩
      have hx : x ∈ ({u 0, v 0} : Set E) :=
        (rKH u v hQi).subset ⟨dA2, lg0⟩
      simpa only [hu0, hv0] using hx
    · intro x hx
      exact ⟨hU.1 hx, hV.1 hx⟩
theorem e1m (P : Polygon E (N + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {a b : E} (ha : a ∈ P.boundary ℝ) (hb : b ∈ P.boundary ℝ) (hab : a ≠ b) :
    ∃ U V : Set E, c8 ℝ U {a, b} ∧
      c8 ℝ V {a, b} ∧
      U ∪ V = P.boundary ℝ ∧ U ∩ V = {a, b} := by
  obtain ⟨M, Q, hQ, hQi, fq, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    P.acUP hP hinj ha hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans ((congrArg Q h).trans hj))
  simpa only [hi, hj, fq] using Q.acUO hQ hQi i j hij
end Polygon
end
section
open Set Geometry AffineMap
namespace Set
theorem e3t
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {a b c : E} (hab : a ≠ b) (hbc : b ≠ c)
    (hinter : segment ℝ a b ∩ segment ℝ b c = {b}) :
    c8 ℝ (segment ℝ a b ∪ segment ℝ b c) {a, c} := by
  have hac : a ≠ c := by
    intro hac
    have h : a ∈ segment ℝ a b ∩ segment ℝ b c :=
      ⟨left_mem_segment ℝ a b, hac.symm ▸ right_mem_segment ℝ b c⟩
    exact hab (hinter.subset h)
  let p : Fin 3 → E := ![a, b, c]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hchain (i j : Fin 2) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ}) := by
    fin_cases i <;> fin_cases j
    · change segment ℝ a b ∩ segment ℝ a b ⊆
        convexHull ℝ (({a, b} : Set E) ∩ {a, b})
      simp only [inter_self, convexHull_pair, subset_refl]
    · intro x hx
      have hxb : x = b := hinter.subset hx
      apply subset_convexHull ℝ _
      simp [p, hxb]
    · intro x hx
      have hxb : x = b := hinter.subset ⟨hx.2, hx.1⟩
      apply subset_convexHull ℝ _
      simp [p, hxb]
    · change segment ℝ b c ∩ segment ℝ b c ⊆
        convexHull ℝ (({b, c} : Set E) ∩ {b, c})
      simp only [inter_self, convexHull_pair, subset_refl]
  have h := ftg p hp hchain
  have o7 : (⋃ i : Fin 2, segment ℝ (p i.castSucc) (p i.succ)) =
      segment ℝ a b ∪ segment ℝ b c := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · exact mem_iUnion.mpr ⟨1, hx⟩
  rw [o7] at h
  exact h
end Set
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem gca (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    P.aT2 t i = segment ℝ (P.atc t i) (P (finRotate n i)) ∪
      segment ℝ (P (finRotate n i)) (P.atc t (finRotate n i)) := by
  have htail : lineMap (P i) (P (finRotate n i)) '' Icc (t i) 1 =
      segment ℝ (P.atc t i) (P (finRotate n i)) := by
    rw [← segment_eq_Icc (ht i).2, ← affineSegment_eq_segment, affineSegment_image,
      lineMap_apply_one, affineSegment_eq_segment]
    rfl
  have hhead : lineMap (P (finRotate n i)) (P (finRotate n (finRotate n i))) ''
      Icc 0 (t (finRotate n i)) =
        segment ℝ (P (finRotate n i)) (P.atc t (finRotate n i)) := by
    rw [← segment_eq_Icc (ht _).1, ← affineSegment_eq_segment, affineSegment_image,
      lineMap_apply_zero, affineSegment_eq_segment]
    rfl
  exact congrArg₂ (· ∪ ·) htail hhead
end Polygon
end
section
open Set Geometry
namespace Polygon
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F] {n : ℕ}
theorem brO (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {f : E → F} {s : Set E} (hf : fF f s)
    (hsub : P.boundary ℝ ⊆ s) (hfi : InjOn f (P.boundary ℝ)) :
    ∃ (N : ℕ) (Q : Polygon F (N + 3)), Function.Injective Q ∧ Q.vH ∧
      Q.boundary ℝ = f '' P.boundary ℝ := by
  let a (i : Fin (n + 3)) : ℝ →ᴬ[ℝ] E :=
    ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)),
      (AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) :
        ℝ →ᵃ[ℝ] E).continuous_of_finiteDimensional⟩
  obtain ⟨m, t, ht, ht0, ht1, oA⟩ := hf.rGO a
    (fun i r hr => hsub (mem_iUnion.mpr ⟨i, r, hr, rfl⟩))
  let R := P.bNB t
  have hRi : Function.Injective R := P.gVi hP hinj t ht ht0 ht1
  have hRs : R.vH := P.gVh hP hinj t ht ht0 ht1
  have hRb : R.boundary ℝ = P.boundary ℝ := P.gVj t ht ht0 ht1
  let Q : Polygon F ((n + 3) * (m + 1)) := ⟨f ∘ R⟩
  have hQi : Function.Injective Q := by
    intro i j hij
    apply hRi
    apply hfi
    · rw [← hRb]
      exact mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩
    · rw [← hRb]
      exact mem_iUnion.mpr ⟨j, left_mem_affineSegment ℝ _ _⟩
    · exact hij
  have u6 (k : Fin ((n + 3) * (m + 1))) : Q.edgeSet ℝ k = f '' R.edgeSet ℝ k := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨A, hA⟩ := oA i j
    have hle : t j.castSucc ≤ t j.succ := (ht Fin.castSucc_lt_succ).le
    have hleft := hA (left_mem_Icc.mpr hle)
    have hright := hA (right_mem_Icc.mpr hle)
    change f (a i (t j.castSucc)) = A (t j.castSucc) at hleft
    change f (a i (t j.succ)) = A (t j.succ) at hright
    change affineSegment ℝ (f (P.bNB t (finProdFinEquiv (i, j))))
      (f (P.bNB t (finRotate _ (finProdFinEquiv (i, j))))) =
        f '' (P.bNB t).edgeSet ℝ (finProdFinEquiv (i, j))
    rw [P.duC, P.iUs t ht0 ht1,
      P.gfw t ht ht0 ht1]
    change affineSegment ℝ (f (a i (t j.castSucc))) (f (a i (t j.succ))) =
      f '' (a i '' Icc (t j.castSucc) (t j.succ))
    have acW : A '' affineSegment ℝ (t j.castSucc) (t j.succ) =
        affineSegment ℝ (A (t j.castSucc)) (A (t j.succ)) :=
      affineSegment_image A.toAffineMap _ _
    rw [hleft, hright, ← acW, affineSegment_eq_segment, segment_eq_Icc hle, image_image]
    exact hA.image_eq.symm
  have hsize : 3 ≤ (n + 3) * (m + 1) :=
    (by omega : 3 ≤ n + 3).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
  have hQs : Q.vH := R.acVB Q hsize
    hRs hRi f (hRb ▸ hfi) (fun _ => rfl) u6
  have hQb : Q.boundary ℝ = f '' P.boundary ℝ := by
    rw [← hRb]
    simp only [boundary, u6, image_iUnion]
  refine ⟨(n + 3) * (m + 1) - 3, ?_⟩
  rw [Nat.sub_add_cancel hsize]
  exact ⟨Q, hQi, hQs, hQb⟩
end Polygon
end
section
open Set Geometry bD2
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acVq (A : E →ᵃ[ℝ] ℝ) {v u w : E} {α β : ℝ}
    (hv : A v < α) (hαβ : α < β) (hu : β < A u) (hw : β < A w) :
    (A.fzr v u w α β ∘ aZk (β - A v) (α - A v)) '' square =
      convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x ∈ Icc α β} := by
  rw [acVr (sub_pos.mpr (hv.trans hαβ)) (sub_pos.mpr hv)]
  ext x
  constructor
  · rintro ⟨t, ht, hx⟩
    rw [nlr, nls] at hx
    have hc : α + (β - α) * t ∈ Icc α β := by
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hαβ.le) ht.1,
        mul_nonneg (sub_nonneg.mpr hαβ.le) (sub_nonneg.mpr ht.2)]
    rw [← A.g0k (hv.trans_le hc.1)
      (hc.2.trans_lt hu) (hc.2.trans_lt hw)] at hx
    refine ⟨hx.1, ?_⟩
    change A x ∈ Icc α β
    rwa [hx.2]
  · rintro ⟨hx, hAx⟩
    let t := (A x - α) / (β - α)
    have ht : t ∈ Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hAx.1) (sub_pos.mpr hαβ).le,
        (div_le_one (sub_pos.mpr hαβ)).mpr (sub_le_sub_right hAx.2 α)⟩
    have hc : α + (β - α) * t = A x := by
      dsimp only [t]
      field_simp [sub_ne_zero.mpr hαβ.ne']
      ring
    refine ⟨t, ht, ?_⟩
    rw [nlr, nls, hc,
      ← A.g0k (hv.trans_le hAx.1)
        (hAx.2.trans_lt hu) (hAx.2.trans_lt hw)]
    exact ⟨hx, rfl⟩
theorem rJV (A : E →ᵃ[ℝ] ℝ) {v u w : E} {α β : ℝ}
    (hi : AffineIndependent ℝ ![v, u, w])
    (hv : A v < α) (hαβ : α < β) (hu : β < A u) (hw : β < A w) :
    ∃ e : square ≃ₜ (convexHull ℝ (insert v ({u, w} : Set E)) ∩
        {x | A x ∈ Icc α β} : Set E),
      e.f8 ∧
      (∀ p : square, (e p : E) = A.fzr v u w α β
        (aZk (β - A v) (α - A v) p)) ∧
      (∀ p : square, A (e p) = α + (β - α) * (p : ℝ × ℝ).2) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 1),
        (e ⟨(0, t), ⟨⟨le_rfl, zero_le_one⟩, ht⟩⟩ : E) =
          A.as1 v u (α + (β - α) * t) ∧
        (e ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, ht⟩⟩ : E) =
          A.as1 v w (α + (β - α) * t)) ∧
      ∀ (s : ℝ) (hs : s ∈ Icc 0 1),
        (e ⟨(s, 0), ⟨hs, ⟨le_rfl, zero_le_one⟩⟩⟩ : E) =
          lineMap (A.as1 v u α) (A.as1 v w α) s ∧
        (e ⟨(s, 1), ⟨hs, ⟨zero_le_one, le_rfl⟩⟩⟩ : E) =
          lineMap (A.as1 v u β) (A.as1 v w β) s := by
  have huu : A u ≠ A v := ne_of_gt (hv.trans (hαβ.trans hu))
  have hww : A w ≠ A v := ne_of_gt (hv.trans (hαβ.trans hw))
  have hex := acVs
    (sub_pos.mpr (hv.trans hαβ)) (sub_pos.mpr hv)
    (A.fzr v u w α β) (A.acVt hi huu hww hαβ.ne)
  rw [A.acVq hv hαβ hu hw] at hex
  obtain ⟨e, he, heval⟩ := hex
  refine ⟨e, he, heval, ?_, ?_, ?_⟩
  · intro p
    rw [heval, A.nlu huu hww]
    rfl
  · intro t ht
    constructor
    · rw [heval, nkF _ _ ht.1, nlr]
    · rw [heval, nkG _ _ ht.2, nls]
  · intro s hs
    constructor
    · rw [heval, acQU _ _ hs.1, gfu,
        as1, as1, lineMap_apply_module']
      module
    · rw [heval, acQV _ _ hs.2, gfu,
        as1, as1, lineMap_apply_module']
      module
end AffineMap
end
section
open Set Geometry
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acS4 (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0) (hv : 0 < A v)
    {β : ℝ} (hβv : β ≤ A v) {p : ℝ × ℝ} (hp : p ∈ aKz.domain β) :
    A.bZf q w v p ∈ segment ℝ w v ↔ p.1 = 1 := by
  have hvw : A v ≠ A w := by rw [hw]; exact hv.ne'
  constructor
  · intro hm
    have hspan : A.bZf q w v p ∈ affineSpan ℝ ({w, v} : Set E) :=
      convexHull_subset_affineSpan _ (by rwa [convexHull_pair])
    have hpoint := A.eEX hvw hspan
      (A.fy5 hq hw hv.ne' p)
    have u7 := A.e5M hqw hq hw hv.ne'
      (hpoint.trans (A.ekm q w v hw p.2).symm)
    exact congrArg Prod.fst u7
  · intro hs
    have hu : p.2 ≤ A v := by
      have h := hp.2.2
      rw [hs, mul_one] at h
      exact h.trans hβv
    have hp1 : p = (1, p.2) := Prod.ext hs rfl
    rw [hp1, ekm A q w v hw, d0W, hw,
      sub_zero, sub_zero]
    exact lineMap_mem_segment ℝ w v
      ⟨div_nonneg hp.2.1 hv.le, (div_le_one hv).mpr hu⟩
theorem acS5 (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hqw : q ≠ w) (hq : A q = 0) (hw : A w = 0) (hv : 0 < A v)
    {β : ℝ} (hβv : β < A v) {p : ℝ × ℝ} (hp : p ∈ aKz.domain β) :
    A.bZf q w v p ∈ segment ℝ q v ↔ p = (0, 0) := by
  let F := A.bZf q w v
  have h0 : F (0, 0) = q := by
    rw [ekv, lineMap_apply_zero]
  have h1 : F (1, A v) = v := by
    rw [ekm A q w v hw, d0W, hw,
      sub_zero, div_self hv.ne', lineMap_apply_one]
  have himage : F '' segment ℝ (0, 0) (1, A v) = segment ℝ q v := by
    change F.toAffineMap '' segment ℝ (0, 0) (1, A v) = _
    rw [image_segment ℝ F.toAffineMap]
    change segment ℝ (F (0, 0)) (F (1, A v)) = _
    rw [h0, h1]
  constructor
  · intro hm
    rw [← himage] at hm
    obtain ⟨z, hz, hzp⟩ := hm
    have j6T : z = p := A.e5M hqw hq hw hv.ne' hzp
    subst z
    have w8 : p.2 = A v * p.1 := by
      obtain ⟨a, b, _, _, _, rfl⟩ := hz
      change a * 0 + b * A v = A v * (a * 0 + b * 1)
      ring
    have hs : p.1 = 0 := by
      by_contra hs
      have agR : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hs)
      have aPA := mul_lt_mul_of_pos_right hβv agR
      have hu := hp.2.2
      rw [w8] at hu
      exact (not_lt_of_ge hu) aPA
    exact Prod.ext hs (by rw [w8, hs, mul_zero])
  · rintro rfl
    rw [h0]
    exact left_mem_segment ℝ q v
end AffineMap
end
section
open Set Geometry
namespace Set
theorem acWA {X : Type*} [Qd X]
    (f : X → ℝ) (hf : Qf f) :
    frontier {p : X × ℝ | p.2 ≤ f p.1} = {p | p.2 = f p.1} := by
  let h := Homeomorph.kt7 f hf
  have hpre : h ⁻¹' ((univ : Set X) ×ˢ Iic (0 : ℝ)) =
      {p : X × ℝ | p.2 ≤ f p.1} := by
    ext p
    change (True ∧ p.2 - f p.1 ≤ 0) ↔ p.2 ≤ f p.1
    simp only [true_and, sub_nonpos]
  rw [← hpre, ← h.preimage_frontier, frontier_univ_prod_eq, frontier_Iic]
  ext p
  change (True ∧ p.2 - f p.1 = 0) ↔ p.2 = f p.1
  simp only [true_and, sub_eq_zero]
end Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acWB
    (H : Finset ((E × ℝ) →ₗ[ℝ] ℝ)) (hH : H.Nonempty)
    (aaD : ∀ A ∈ H, A ((0 : E), (1 : ℝ)) = 1) :
    ∃ f : E → ℝ, Qf f ∧ f 0 = 1 ∧
      (∀ x y, (∀ A ∈ H, A (x, y) ≤ 1) ↔ y ≤ f x) ∧
      frontier {p : E × ℝ | ∀ A ∈ H, A p ≤ 1} = {p | p.2 = f p.1} ∧
      ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF f K.space := by
  classical
  let f : E → ℝ := fun x => H.inf' hH (fun A => 1 - A (x, 0))
  have hf : Qf f := Continuous.finset_inf'_apply hH fun A _ =>
    continuous_const.sub
      (A.continuous_of_finiteDimensional.comp (continuous_id.prodMk continuous_const))
  have hf0 : f 0 = 1 := by
    simp only [f, show ((0 : E), (0 : ℝ)) = (0 : E × ℝ) from rfl,
      map_zero, sub_zero, Finset.inf'_const]
  have oA (A : (E × ℝ) →ₗ[ℝ] ℝ) (hAH : A ∈ H) (x : E) (y : ℝ) :
      A (x, y) = A (x, 0) + y := by
    have hsplit : (x, y) = (x, 0) + y • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, aaD A hAH]
    simp only [smul_eq_mul, mul_one]
  have hbody (x : E) (y : ℝ) :
      (∀ A ∈ H, A (x, y) ≤ 1) ↔ y ≤ f x := by
    change (∀ A ∈ H, A (x, y) ≤ 1) ↔ y ≤ H.inf' hH (fun A => 1 - A (x, 0))
    rw [Finset.le_inf'_iff]
    constructor
    · intro h A hAH
      have hA := h A hAH
      rw [oA A hAH x y] at hA
      linarith
    · intro h A hAH
      rw [oA A hAH x y]
      linarith [h A hAH]
  have hset : {p : E × ℝ | ∀ A ∈ H, A p ≤ 1} = {p | p.2 ≤ f p.1} := by
    ext p
    exact hbody p.1 p.2
  refine ⟨f, hf, hf0, hbody, ?_, ?_⟩
  · rw [hset]
    exact acWA f hf
  · intro K hK
    let : Nonempty {A // A ∈ H} := ⟨⟨hH.choose, hH.choose_spec⟩⟩
    let B : {A // A ∈ H} → E →ᵃ[ℝ] ℝ := fun A =>
      AffineMap.const ℝ E 1 - (A.val.comp (LinearMap.inl ℝ E ℝ)).toAffineMap
    apply K.rHD hK B
    intro x _
    obtain ⟨A, hAH, hmin⟩ := Finset.exists_mem_eq_inf' hH (fun A => 1 - A (x, 0))
    refine ⟨⟨A, hAH⟩, ?_, ?_⟩
    · change f x = 1 - A (x, 0)
      exact hmin
    · intro j
      change H.inf' hH (fun A => 1 - A (x, 0)) ≤ 1 - j.val (x, 0)
      exact Finset.inf'_le _ j.property
theorem acPT
    (H : Finset ((E × ℝ) →ₗ[ℝ] ℝ))
    (hp : ∀ A ∈ H, A ((0 : E), (1 : ℝ)) ≤ 1)
    (aaD : ∃ A ∈ H, A ((0 : E), (1 : ℝ)) = 1)
    {U : Set (E × ℝ)} (hU : IsOpen U) (hpU : ((0 : E), (1 : ℝ)) ∈ U) :
    ∃ (f : E → ℝ) (V : Set (E × ℝ)),
      Qf f ∧ f 0 = 1 ∧ IsOpen V ∧ ((0 : E), (1 : ℝ)) ∈ V ∧ V ⊆ U ∧
      {p : E × ℝ | ∀ A ∈ H, A p ≤ 1} ∩ V = {p | p.2 ≤ f p.1} ∩ V ∧
      frontier {p : E × ℝ | ∀ A ∈ H, A p ≤ 1} ∩ V =
        {p | p.2 = f p.1} ∩ V ∧
      ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF f K.space := by
  classical
  let G := H.filter fun A => A ((0 : E), (1 : ℝ)) = 1
  let I := H.filter fun A => A ((0 : E), (1 : ℝ)) ≠ 1
  have hG : G.Nonempty := by
    obtain ⟨A, hAH, hAp⟩ := aaD
    exact ⟨A, Finset.mem_filter.mpr ⟨hAH, hAp⟩⟩
  obtain ⟨f, hf, hf0, hbody, cW, asx⟩ :=
    acWB G hG
      (fun A hA => (Finset.mem_filter.mp hA).2)
  let V := U ∩ {x : E × ℝ | ∀ A ∈ I, A x < 1}
  have hstrict : IsOpen {x : E × ℝ | ∀ A ∈ I, A x < 1} := by
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun A _ =>
      isOpen_lt A.continuous_of_finiteDimensional continuous_const
  have hV : IsOpen V := hU.inter hstrict
  have hpV : ((0 : E), (1 : ℝ)) ∈ V := by
    refine ⟨hpU, ?_⟩
    intro A hA
    have h := Finset.mem_filter.mp hA
    exact lt_of_le_of_ne (hp A h.1) h.2
  have heq : {p : E × ℝ | ∀ A ∈ H, A p ≤ 1} ∩ V =
      {p : E × ℝ | ∀ A ∈ G, A p ≤ 1} ∩ V := by
    apply Subset.antisymm
    · exact fun x hx => ⟨fun A hA => hx.1 A (Finset.mem_filter.mp hA).1, hx.2⟩
    · rintro x ⟨hx, hxV⟩
      refine ⟨?_, hxV⟩
      intro A hAH
      by_cases hAp : A ((0 : E), (1 : ℝ)) = 1
      · exact hx A (Finset.mem_filter.mpr ⟨hAH, hAp⟩)
      · exact (hxV.2 A (Finset.mem_filter.mpr ⟨hAH, hAp⟩)).le
  refine ⟨f, V, hf, hf0, hV, hpV, inter_subset_left, ?_, ?_, asx⟩
  · rw [heq]
    congr 1
    ext p
    exact hbody p.1 p.2
  · rw [nlG hV heq, cW]
end Geometry.SimplicialComplex
end
section
open Set
namespace dKA
variable {X Y : Type*} [Qd X] [Qd Y]
theorem ac2O
    (p : ℝ) [Fact (0 < p)] {delta : ℝ} (hd1 : delta ≤ 1) (hdp : delta < p / 2)
    (f : X × ℝ → Y × ℝ)
    (hf : IsLocalHomeomorphOn f (univ ×ˢ Ioo (-1) 1)) :
    let q := AddCircle.br6 p delta
    IsLocalHomeomorphOn
      (fun z : X × AddCircle p =>
        ((f (z.1, q.symm z.2)).1, ((f (z.1, q.symm z.2)).2 : AddCircle p)))
      (univ ×ˢ q.target) := by
  let q := AddCircle.br6 p delta
  let Q := (OpenPartialHomeomorph.refl X).prod q.symm
  have hQ : MapsTo Q Q.source (univ ×ˢ Ioo (-1) 1) := by
    intro z hz
    have hs : q.symm z.2 ∈ Ioo (-delta) delta := by
      rw [← AddCircle.d0n p hdp]
      exact q.map_target hz.2
    refine ⟨mem_univ _, ?_⟩
    change q.symm z.2 ∈ Ioo (-1) 1
    constructor <;> linarith [hs.1, hs.2]
  have hi : IsLocalHomeomorphOn (id : Y → Y) univ :=
    (Homeomorph.refl Y).isLocalHomeomorph.isLocalHomeomorphOn
  have hc : IsLocalHomeomorphOn ((↑) : ℝ → AddCircle p) univ :=
    (AddCircle.isLocalHomeomorph_coe p).isLocalHomeomorphOn
  have hp : IsLocalHomeomorphOn
      (fun z : Y × ℝ => (z.1, (z.2 : AddCircle p))) univ :=
    (hi.prodMap hc).mono (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  exact hp.comp (hf.comp (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn Q)
    hQ) (fun _ _ => mem_univ _)
theorem acZg
    (p : ℝ) [Fact (0 < p)] {delta a : ℝ}
    (_hd : 0 < delta) (hd1 : delta ≤ 1) (hdp : delta < p / 2) (hda : delta ≤ a)
    (L : (AddCircle p × ℝ) ≃ₜ (AddCircle p × ℝ))
    (hL : MapsTo L (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1))
    (alH : ∀ s : ℝ, |s| ≤ a → ∀ t : ℝ, |t| ≤ a →
      L ((s : AddCircle p), t) = (((-t : ℝ) : AddCircle p), s))
    (hinv : ∀ s : ℝ, |s| ≤ a → ∀ t : ℝ, |t| ≤ a →
      L.symm ((s : AddCircle p), t) = ((t : AddCircle p), -s))
    (f : X × ℝ → Y × ℝ) (g : X → Y) (U : Set X) (hU : IsOpen U)
    (hf : IsLocalHomeomorphOn f (univ ×ˢ Ioo (-1) 1))
    (hg : IsLocalHomeomorphOn g U)
    (hprod : EqOn f (fun z => (g z.1, z.2)) (U ×ˢ Ioo (-1) 1))
    (ju : ∀ x : X, ∀ s : ℝ, |s| ≤ delta → |(f (x, s)).2| ≤ a) :
    let A := ((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta
    let W := (U ×ˢ univ) ∪ (univ ×ˢ A)
    ∃ G : X × AddCircle p → Y × AddCircle p,
      IsLocalHomeomorphOn G W ∧
      EqOn G (fun z => (g z.1, z.2)) (U ×ˢ univ) ∧
      (∀ x : X, ∀ s ∈ Ioo (-delta) delta,
        G (x, (s : AddCircle p)) = ((f (x, s)).1, ((f (x, s)).2 : AddCircle p))) ∧
      EqOn (conjugation L f) (fun z => (G z.1, z.2)) (W ×ˢ Ioo (-delta) delta) ∧
      ∀ z ∈ W, ∃ t ∈ Ioo (-1) 1, (G z).1 = (f (z.1, t)).1 := by
  let q := AddCircle.br6 p delta
  let V := U ×ˢ (univ : Set (AddCircle p))
  let N := (univ : Set X) ×ˢ q.target
  let g0 : X × AddCircle p → Y × AddCircle p := fun z => (g z.1, z.2)
  let g1 : X × AddCircle p → Y × AddCircle p := fun z =>
    ((f (z.1, q.symm z.2)).1, ((f (z.1, q.symm z.2)).2 : AddCircle p))
  have hqT : q.target = ((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta :=
    AddCircle.eEt p hdp
  have hqS : q.source = Ioo (-delta) delta := AddCircle.d0n p hdp
  have aG1 {s : ℝ} (hs : s ∈ Ioo (-delta) delta) : s ∈ Ioo (-1) 1 := by
    constructor <;> linarith [hs.1, hs.2]
  have hagree : EqOn g0 g1 (V ∩ N) := by
    intro z hz
    have hs : q.symm z.2 ∈ Ioo (-delta) delta := hqS ▸ q.map_target hz.2.2
    have aeh : f (z.1, q.symm z.2) = (g z.1, q.symm z.2) :=
      hprod ⟨hz.1.1, aG1 hs⟩
    change (g z.1, z.2) =
      ((f (z.1, q.symm z.2)).1, ((f (z.1, q.symm z.2)).2 : AddCircle p))
    rw [aeh]
    exact Prod.ext rfl (q.right_inv hz.2.2).symm
  obtain ⟨G, hG, hG0, hG1⟩ := hg.prod_id.rNr
    (ac2O p hd1 hdp f hf)
    (hU.prod isOpen_univ) (isOpen_univ.prod q.open_target) hagree
  have dKj (x : X) (s : ℝ) (hs : s ∈ Ioo (-delta) delta) :
      G (x, (s : AddCircle p)) = ((f (x, s)).1, ((f (x, s)).2 : AddCircle p)) := by
    rw [hG1 ⟨mem_univ _, q.map_source (hqS.symm ▸ hs)⟩]
    change ((f (x, q.symm (s : AddCircle p))).1,
      ((f (x, q.symm (s : AddCircle p))).2 : AddCircle p)) = _
    rw [AddCircle.kua p hdp hs]
  change ∃ G : X × AddCircle p → Y × AddCircle p, _
  have hW : (U ×ˢ univ) ∪
      (univ ×ˢ (((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta)) = V ∪ N := by
    rw [← hqT]
  rw [hW]
  refine ⟨G, hG, hG0, dKj, ?_, ?_⟩
  · intro z hz
    change conjugation L f z = (G z.1, z.2)
    rcases hz.1 with hzo | hzn
    · rw [ac2P L hL f g U hprod hzo.1 z.1.2 (aG1 hz.2), hG0 hzo]
    · obtain ⟨s, hs, he⟩ := hqT ▸ hzn.2
      have aB0 : z = ((z.1.1, (s : AddCircle p)), z.2) :=
        Prod.ext (Prod.ext rfl he.symm) rfl
      rw [aB0, ac2Q L ((↑) : ℝ → AddCircle p) f hda alH hinv
        ju z.1.1 (abs_lt.mpr hs).le (abs_lt.mpr hz.2).le, dKj z.1.1 s hs]
  · intro z hz
    rcases hz with hzo | hzn
    · refine ⟨0, by norm_num, ?_⟩
      rw [hG0 hzo, hprod ⟨hzo.1, by norm_num⟩]
    · have hs : q.symm z.2 ∈ Ioo (-delta) delta := hqS ▸ q.map_target hzn.2
      exact ⟨q.symm z.2, aG1 hs, congrArg Prod.fst (hG1 hzn)⟩
end dKA
end
section
open Set
namespace Geometry
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem fF.kkG
    {f : E → F} {S : Set E} (hf : fF f S)
    (hcv : Convex ℝ S) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f S) {x : E} (hx : x ∈ interior S) :
    f x ∈ interior (f '' S) := by
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  exact hfK.rN3 hK hcv hdim hinj hx
theorem fF.ciM
    {f : E → F} {S : Set E} (hf : fF f S)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f S) {x : E} (hx : x ∈ interior S) :
    f x ∈ interior (f '' S) := by
  obtain ⟨K, hK, hcv, hxK, hKS⟩ := isOpen_interior.bYC hx
  have hsub : K.space ⊆ S := hKS.trans interior_subset
  have hlocal := (hf.restrict K hK hsub).kkG
    hcv hdim (hinj.mono hsub) hxK
  exact interior_mono (image_mono hsub) hlocal
end Geometry
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem rmT (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space)
    {D U S : Set E} (hHD : H '' D = D)
    (hU : IsOpen U) (hUD : closure U ⊆ interior D)
    (hUf : frontier U = H '' S)
    (hUB : c8 F (closure U) (H '' S))
    (hUE : c8 F
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((H '' S) ×ˢ {1})) :
    IsOpen (H ⁻¹' U) ∧ frontier (H ⁻¹' U) = S ∧
      closure (H ⁻¹' U) ⊆ interior D ∧
      c8 F (closure (H ⁻¹' U)) S ∧
      c8 F
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ (H ⁻¹' U) ×ˢ {1}) (S ×ˢ {1}) := by
  have mNV : H ⁻¹' D = D := by
    exact (congrArg (fun s : Set E => H ⁻¹' s) hHD.symm).trans (H.preimage_image D)
  have ac4T : H ⁻¹' interior D = interior D := by
    rw [H.preimage_interior, mNV]
  have ac4U : closure (H ⁻¹' U) ⊆ interior D := by
    rw [← H.preimage_closure]
    exact (preimage_mono hUD).trans ac4T.subset
  have ac4V : frontier (H ⁻¹' U) = S := by
    rw [← H.preimage_frontier, hUf, H.preimage_image]
  have hB := hUB.rKh H hH
  rw [H.preimage_closure, H.preimage_image] at hB
  have rOb := H.rhE (V := F)
    hH hHD (Icc (-1 : ℝ) 1) (1 : ℝ) (H ⁻¹' U) S
  simp only [← Set.prod_singleton, H.image_preimage] at rOb
  exact ⟨hU.preimage H.continuous, ac4V, ac4U, hB, rOb.mp hUE⟩
end Homeomorph
end
section
open Set Geometry
namespace aoI
def aqr (h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ h * p.2 ∧ h * p.2 ≤ avx p.1}
def ci2 (h : ℝ) : Fin 4 → ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ :=
  Fin.cases (-(h • (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap)) fun i =>
    h • (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap -
      (coordinates i).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap
theorem cMe (h : ℝ) :
    aqr h = {p | ∀ i, ci2 h i p ≤ 0} := by
  ext p
  simp [aqr, ci2, avx, coordinates, Fin.forall_fin_succ]
theorem ac4P {h : ℝ} (hh : h ≠ 0) (i : Fin 4) :
    (ci2 h i).linear ≠ 0 := by
  intro hzero
  have hz := LinearMap.congr_fun hzero (((0, 0), 1) : (ℝ × ℝ) × ℝ)
  apply hh
  have hz0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
  cases i using Fin.cases <;> simpa [ci2, hz0] using hz
theorem rN4 (h : ℝ) : IsClosed (aqr h) := by
  rw [cMe]
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (ci2 h i).continuous_of_finiteDimensional
    continuous_const
theorem rN5 {h : ℝ} (hh : h ≠ 0) :
    interior (aqr h) = {p | 0 < h * p.2 ∧ h * p.2 < avx p.1} := by
  rw [cMe, eCy _
    (ac4P hh)]
  ext p
  simp [ci2, avx, coordinates, Fin.forall_fin_succ]
theorem fsS {h : ℝ} (hh : h = 1 ∨ h = -1) :
    frontier (aqr h) = cap h ∪ disk := by
  have hsq : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hn : h ≠ 0 := by intro hz; simp [hz] at hsq
  rw [frontier, (rN4 h).closure_eq, rN5 hn]
  ext p
  change ((0 ≤ h * p.2 ∧ h * p.2 ≤ avx p.1) ∧
    ¬ (0 < h * p.2 ∧ h * p.2 < avx p.1)) ↔ p ∈ cap h ∪ disk
  rw [mem_union, i4m, gXu]
  constructor
  · rintro ⟨hp, hstrict⟩
    have hb := (b76 p.1).mp (hp.1.trans hp.2)
    by_cases hz : h * p.2 = 0
    · exact Or.inr ⟨hb, (mul_eq_zero.mp hz).resolve_left hn⟩
    · have hpos : 0 < h * p.2 := lt_of_le_of_ne hp.1 (fun he => hz he.symm)
      have htop : h * p.2 = avx p.1 :=
        le_antisymm hp.2 (not_lt.mp (fun ht => hstrict ⟨hpos, ht⟩))
      left
      refine ⟨hb, ?_⟩
      calc
        p.2 = h * (h * p.2) := by rw [← mul_assoc, hsq, one_mul]
        _ = h * avx p.1 := by rw [htop]
  · rintro (⟨hb, hz⟩ | ⟨hb, hz⟩)
    · have htop : h * p.2 = avx p.1 := by rw [hz, ← mul_assoc, hsq, one_mul]
      exact ⟨⟨htop.symm ▸ (b76 p.1).mpr hb, htop.le⟩,
        fun hstrict => (ne_of_lt hstrict.2) htop⟩
    · refine ⟨⟨by simp [hz], ?_⟩, ?_⟩
      · simpa [hz] using (b76 p.1).mpr hb
      · intro hstrict
        simpa [hz] using hstrict.1
theorem cMf {h : ℝ} (hh : h = 1 ∨ h = -1) : Qe (aqr h) := by
  have hc : Qe (Icc (((0, 0), -1) : (ℝ × ℝ) × ℝ) ((1, 1), 1)) := isCompact_Icc
  apply hc.of_isClosed_subset (rN4 h)
  intro p hp
  change 0 ≤ h * p.2 ∧ h * p.2 ≤ avx p.1 at hp
  have hb := (b76 p.1).mp (hp.1.trans hp.2)
  rw [bD3] at hb
  obtain ⟨hx, hy, hxy⟩ := (aDv.b7C p.1).mp hb
  have hr : avx p.1 ≤ 1 := (njK p.1 0).trans (by
    change p.1.1 ≤ 1
    linarith)
  have hz : -1 ≤ p.2 ∧ p.2 ≤ 1 := by
    rcases hh with rfl | rfl
    · simp only [one_mul] at hp
      constructor <;> linarith [hp.1, hp.2]
    · simp only [neg_one_mul] at hp
      constructor <;> linarith [hp.1, hp.2]
  exact ⟨⟨⟨hx, hy⟩, hz.1⟩, ⟨⟨by linarith, by linarith⟩, hz.2⟩⟩
theorem c43 {h : ℝ} (hh : h = 1 ∨ h = -1) :
    (interior (aqr h)).Nonempty := by
  have hsq : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hn : h ≠ 0 := by intro hz; simp [hz] at hsq
  refine ⟨((1 / 3, 1 / 3), h * (1 / 6)), ?_⟩
  rw [rN5 hn]
  change 0 < h * (h * (1 / 6)) ∧ h * (h * (1 / 6)) < avx (1 / 3, 1 / 3)
  rw [← mul_assoc, hsq, one_mul]
  norm_num [avx]
theorem eBN {h : ℝ} (hh : h = 1 ∨ h = -1) :
    c8 ((ℝ × ℝ) × ℝ) (aqr h) (cap h ∪ disk) := by
  classical
  let H := Finset.univ.image (ci2 h)
  have hrep : aqr h = {p | ∀ A ∈ H, A p ≤ 0} := by
    rw [cMe]
    ext p
    simp [H]
  have hpair := e11 (cMf hh)
    H hrep (c43 hh)
  rwa [fsS hh] at hpair
end aoI
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem abBn
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 2) (R T : SimplicialComplex ℝ E)
    (L C : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (Q : {s : K.faces // s.val.card = 2} → SimplicialComplex ℝ E)
    (hLR : ∀ s, L s ≤ R)
    (hLS : ∀ s, (L s).space = frontier (convexHull ℝ (s.val.val : Set E)))
    (hQR : ∀ s, Q s ≤ R)
    (hQS : ∀ s, (Q s).space = convexHull ℝ (s.val.val : Set E))
    (hC : ∀ s, (C s).faces.Finite)
    (hCS : ∀ s, (C s).space = convexHull ℝ (s.val.val : Set E))
    (hLC : ∀ s, L s ≤ C s)
    (aeu : ∀ s, (C s).vertices = insert (s.val.val.centroid ℝ id) (L s).vertices)
    (q7 : ∀ s z, z ∈ (C s).faces ↔ z.Nonempty ∧
      (z.erase (s.val.val.centroid ℝ id) = ∅ ∨
        z.erase (s.val.val.centroid ℝ id) ∈ (L s).faces))
    (hTS : T.space = K.space) (du1 : T.faces = ⋃ s, (C s).faces)
    (Z : Set E) (acXe : Disjoint K.vertices Z)
    (acXf : ∀ s : {s : K.faces // s.val.card = 3}, s.val.val.centroid ℝ id ∉ Z)
    (gaI : Disjoint (frontier K.space) Z)
    {q : E} (hq : q ∈ T.vertices) (hqZ : q ∈ Z) :
    ∃ (e : {s : K.faces // s.val.card = 2})
      (s t : {s : K.faces // s.val.card = 3}) (u v : E),
      q ∈ intrinsicInterior ℝ (convexHull ℝ (e.val.val : Set E)) ∧
      s ≠ t ∧ e.val.val ⊆ s.val.val ∧ e.val.val ⊆ t.val.val ∧
      q ≠ u ∧ q ≠ v ∧ u ≠ v ∧ s.val.val.centroid ℝ id ≠ t.val.val.centroid ℝ id ∧
      {r : Finset E | r ∈ (Q e).faces ∧ r.card = 2 ∧ q ∈ r} =
        {({q, u} : Finset E), {q, v}} ∧
      ({q, s.val.val.centroid ℝ id, u} : Finset E) ∈ (C s).faces ∧
      ({q, s.val.val.centroid ℝ id, u} : Finset E).card = 3 ∧
      ({q, s.val.val.centroid ℝ id, v} : Finset E) ∈ (C s).faces ∧
      ({q, s.val.val.centroid ℝ id, v} : Finset E).card = 3 ∧
      ({q, t.val.val.centroid ℝ id, u} : Finset E) ∈ (C t).faces ∧
      ({q, t.val.val.centroid ℝ id, u} : Finset E).card = 3 ∧
      ({q, t.val.val.centroid ℝ id, v} : Finset E) ∈ (C t).faces ∧
      ({q, t.val.val.centroid ℝ id, v} : Finset E).card = 3 ∧
      {r : Finset E | r ∈ T.faces ∧ r.card = 3 ∧ q ∈ r} =
        {({q, s.val.val.centroid ℝ id, u} : Finset E), {q, s.val.val.centroid ℝ id, v},
          {q, t.val.val.centroid ℝ id, u}, {q, t.val.val.centroid ℝ id, v}} ∧
      {r : Finset E | r ∈ T.faces ∧ r.card = 3 ∧ q ∈ r}.ncard = 4 := by
  classical
  let τ := {s : K.faces // s.val.card = 3}
  have hCT (s : τ) : C s ≤ T := by
    intro r hr
    change r ∈ T.faces
    rw [du1]
    exact mem_iUnion.mpr ⟨s, hr⟩
  have hqK : q ∈ K.space := hTS.subset (T.vertices_subset_space hq)
  have hqv : q ∉ K.vertices := fun h => disjoint_left.mp acXe h hqZ
  have aEo : q ∈ interior K.space := by
    by_contra h
    exact disjoint_left.mp gaI ⟨subset_closure hqK, h⟩ hqZ
  have i4T : q ∈ ⋃ e : {s : K.faces // s.val.card = 2},
      convexHull ℝ (e.val.val : Set E) := by
    have aRd : ({q} : Finset E) ∈ ⋃ s, (C s).faces := du1 ▸ hq
    obtain ⟨i, hqi⟩ := mem_iUnion.mp aRd
    have cMi : q ∈ (C i).vertices := hqi
    rw [aeu i] at cMi
    have hqL : q ∈ (L i).vertices := cMi.resolve_left (fun h => acXf i (h ▸ hqZ))
    have aCe := (hLS i).subset ((L i).vertices_subset_space hqL)
    rw [K.kmU hdim i.val.property i.property] at aCe
    obtain ⟨p, hqp⟩ := mem_iUnion.mp aCe
    obtain ⟨he, bgi, _⟩ := K.gWL i.val.property i.property p.property
    exact mem_iUnion.mpr ⟨⟨⟨i.val.val.erase p, he⟩, bgi⟩, hqp⟩
  obtain ⟨e, hqe, _, s, t, hst, hes, het, cwI, ac6⟩ :=
    K.acXg hK hdim R L hLR hLS Q hQR hQS
      i4T hqv aEo
  have hcenter (i : τ) : i.val.val.centroid ℝ id ∈ interior (C i).space := by
    rw [hCS i]
    exact K.gbE hdim i.val.property i.property
  have hbound (i : τ) : (L i).space ⊆ frontier (C i).space := by
    rw [hLS i, hCS i]
  have rLK (i : τ) : i.val.val.centroid ℝ id ∉ (L i).vertices := fun h =>
    (hbound i ((L i).vertices_subset_space h)).2 (hcenter i)
  have acXh (i : τ) : ∀ z ∈ (L i).faces, z.card ≤ 2 :=
    (L i).nlO (C i) hdim (rLK i) (q7 i)
  have rLL (i : τ) (hei : e.val.val ⊆ i.val.val) : q ∈ (L i).vertices := by
    have kZ : e.val.val ⊂ i.val.val := Finset.ssubset_iff_subset_ne.mpr ⟨hei, by
      intro h
      have hh := congrArg Finset.card h
      have hec := e.property
      have hic := i.property
      omega⟩
    have aCe := intrinsicFrontier_subset_frontier
      ((K.indep i.val.property).bGV kZ (intrinsicInterior_subset hqe))
    obtain ⟨r, hr, hqr⟩ := mem_space_iff.mp ((hLS i).symm.subset aCe)
    have hqr' := (T.vertex_mem_convexHull_iff hq (hCT i (hLC i hr))).mp hqr
    exact (L i).down_closed hr (Finset.singleton_subset_iff.mpr hqr') (Finset.singleton_nonempty q)
  obtain ⟨u, v, hqu, ekh, huv, acXi, nlP, _⟩ :=
    (L s).acXj (C s) hdim (hC s) (hcenter s)
      (hbound s) (q7 s) (rLL s hes)
  have fdF := (ac6 s hes).symm.trans acXi
  have eeA := (ac6 t het).trans fdF
  have nlQ := (L t).rLM (C t) (rLK t)
    (rLL t het) (q7 t) (acXh t) eeA
  have hcne : s.val.val.centroid ℝ id ≠ t.val.val.centroid ℝ id := by
    intro heq
    have hcs := K.gbE hdim s.val.property s.property
    have hct := K.gbE hdim t.val.property t.property
    have hh := K.m2G s.val.property t.val.property
      s.property t.property (fun h => hst (Subtype.ext (Subtype.ext h)))
      ⟨interior_subset hcs, heq.symm ▸ interior_subset hct⟩
    exact hh.1.2 hcs
  have hsu : ({q, s.val.val.centroid ℝ id, u} : Finset E) ∈ (C s).faces ∧
      ({q, s.val.val.centroid ℝ id, u} : Finset E).card = 3 ∧
      q ∈ ({q, s.val.val.centroid ℝ id, u} : Finset E) := by
    change _ ∈ {r : Finset E | r ∈ (C s).faces ∧ r.card = 3 ∧ q ∈ r}
    rw [nlP]
    simp
  have hsv : ({q, s.val.val.centroid ℝ id, v} : Finset E) ∈ (C s).faces ∧
      ({q, s.val.val.centroid ℝ id, v} : Finset E).card = 3 ∧
      q ∈ ({q, s.val.val.centroid ℝ id, v} : Finset E) := by
    change _ ∈ {r : Finset E | r ∈ (C s).faces ∧ r.card = 3 ∧ q ∈ r}
    rw [nlP]
    simp
  have htu : ({q, t.val.val.centroid ℝ id, u} : Finset E) ∈ (C t).faces ∧
      ({q, t.val.val.centroid ℝ id, u} : Finset E).card = 3 ∧
      q ∈ ({q, t.val.val.centroid ℝ id, u} : Finset E) := by
    change _ ∈ {r : Finset E | r ∈ (C t).faces ∧ r.card = 3 ∧ q ∈ r}
    rw [nlQ]
    simp
  have htv : ({q, t.val.val.centroid ℝ id, v} : Finset E) ∈ (C t).faces ∧
      ({q, t.val.val.centroid ℝ id, v} : Finset E).card = 3 ∧
      q ∈ ({q, t.val.val.centroid ℝ id, v} : Finset E) := by
    change _ ∈ {r : Finset E | r ∈ (C t).faces ∧ r.card = 3 ∧ q ∈ r}
    rw [nlQ]
    simp
  have ahv : {r : Finset E | r ∈ T.faces ∧ r.card = 3 ∧ q ∈ r} =
      {({q, s.val.val.centroid ℝ id, u} : Finset E), {q, s.val.val.centroid ℝ id, v},
        {q, t.val.val.centroid ℝ id, u}, {q, t.val.val.centroid ℝ id, v}} := by
    ext r
    constructor
    · rintro ⟨hr, cv7, hqr⟩
      rw [du1] at hr
      obtain ⟨i, hri⟩ := mem_iUnion.mp hr
      have hqCi := (C i).convexHull_subset_space hri (subset_convexHull ℝ _ hqr)
      have hei := K.aIr e.val.property i.val.property hqe
        ((hCS i).subset hqCi)
      rcases (cwI i).mp hei with his | hit
      · subst i
        have hh : r ∈ {r : Finset E | r ∈ (C s).faces ∧ r.card = 3 ∧ q ∈ r} :=
          ⟨hri, cv7, hqr⟩
        rw [nlP] at hh
        simp only [mem_insert_iff, mem_singleton_iff] at hh
        rcases hh with hh | hh <;> simp [hh]
      · subst i
        have hh : r ∈ {r : Finset E | r ∈ (C t).faces ∧ r.card = 3 ∧ q ∈ r} :=
          ⟨hri, cv7, hqr⟩
        rw [nlQ] at hh
        simp only [mem_insert_iff, mem_singleton_iff] at hh
        rcases hh with hh | hh <;> simp [hh]
    · intro hr
      simp only [mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨hCT s hsu.1, hsu.2⟩
      · exact ⟨hCT s hsv.1, hsv.2⟩
      · exact ⟨hCT t htu.1, htu.2⟩
      · exact ⟨hCT t htv.1, htv.2⟩
  have hpair (a : E) (hcard : ({q, a, u} : Finset E).card = 3) :
      ({q, a, u} : Finset E) ≠ {q, a, v} := by
    intro h
    have hu : u ∈ ({q, a, v} : Finset E) := h ▸ (by simp : u ∈ ({q, a, u} : Finset E))
    have aDj := Finset.card_triple_eq_three_iff.mp hcard
    simp [aDj.2.1.symm, aDj.2.2.symm, huv] at hu
  have mD {r w : Finset E} (hr : r ∈ (C s).faces) (hw : w ∈ (C t).faces)
      (cv7 : r.card = 3) : r ≠ w := by
    intro h
    exact hst (K.rgJ hdim C (fun i => (hCS i).subset)
      hr (h.symm ▸ hw) cv7)
  have hcount : {r : Finset E | r ∈ T.faces ∧ r.card = 3 ∧ q ∈ r}.ncard = 4 :=
    Set.ncard_eq_four.mpr ⟨_, _, _, _, hpair _ hsu.2.1,
      mD hsu.1 htu.1 hsu.2.1, mD hsu.1 htv.1 hsu.2.1,
      mD hsv.1 htu.1 hsv.2.1, mD hsv.1 htv.1 hsv.2.1, hpair _ htu.2.1, ahv⟩
  exact ⟨e, s, t, u, v, hqe, hst, hes, het, hqu, ekh, huv, hcne, fdF,
    hsu.1, hsu.2.1, hsv.1, hsv.2.1, htu.1, htu.2.1, htv.1, htv.2.1, ahv, hcount⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
variable {X : Type*} [Qd X]
theorem dgS {U C : Set X} (hUC : U ⊆ C) :
    U ×ˢ {(1 : ℝ)} ⊆ frontier (C ×ˢ Icc (-1 : ℝ) 1) := by
  rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht' : t = 1 := ht
  subst t
  exact Or.inl ⟨subset_closure (hUC hx), by simp⟩
theorem nk2 {U C : Set X}
    (hUC : U ⊆ interior C) :
    (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹' (U ×ˢ {1}) =
      (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹' (U ×ˢ Ioi 0) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, by rw [show (x : X × ℝ).2 = 1 from hx.2]; norm_num⟩
  · intro hx
    refine ⟨hx.1, ?_⟩
    have cW : (x : X × ℝ) ∈
        (closure C ×ˢ {(-1 : ℝ), 1}) ∪ (frontier C ×ˢ closure (Icc (-1 : ℝ) 1)) := by
      simpa only [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] using
        (frontier_prod_eq           C (Icc (-1 : ℝ) 1)).subset x.property
    rcases cW with htop | kH
    · have ht : (x : X × ℝ).2 = -1 ∨ (x : X × ℝ).2 = 1 := by
        simpa only [mem_insert_iff, mem_singleton_iff] using htop.2
      rcases ht with ht | ht
      · have hpos : 0 < (x : X × ℝ).2 := hx.2
        rw [ht] at hpos
        norm_num at hpos
      · exact ht
    · exact (kH.1.2 (hUC hx.1)).elim
theorem gTs {U C : Set X} (hU : IsOpen U)
    (hUC : U ⊆ interior C) :
    IsOpen ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) := by
  rw [nk2 hUC]
  exact (hU.prod isOpen_Ioi).preimage continuous_subtype_val
theorem rKf {U C : Set X} (hUC : U ⊆ C) :
    closure ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) =
      (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (closure U ×ˢ {1}) := by
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by
      simpa using dgS hUC),
    closure_prod_eq, isClosed_singleton.closure_eq]
theorem mN8 {U C : Set X} (hU : IsOpen U)
    (hUC : U ⊆ interior C) :
    frontier ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) =
      (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (frontier U ×ˢ {1}) := by
  change closure ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) \
      interior ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (U ×ˢ {1})) = _
  rw [rKf (hUC.trans interior_subset),
    (gTs hU hUC).interior_eq, ← preimage_sdiff]
  congr 1
  rw [frontier, hU.interior_eq]
  ext p
  simp only [mem_sdiff, mem_prod]
  tauto
theorem acT0 [T2Space X] {U C : Set X}
    (hC : Qe C) (hU : IsOpen U) (hUC : U ⊆ interior C) :
    Qe (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) := by
  have heq : frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1} =
      frontier (C ×ˢ Icc (-1 : ℝ) 1) ∩ (U ×ˢ Ioi (0 : ℝ))ᶜ := by
    ext x
    by_cases hx : x ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1)
    · have hmem := Set.ext_iff.mp (nk2 hUC)
        ⟨x, hx⟩
      change (x ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1) ∧ x ∉ U ×ˢ {1}) ↔
        (x ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1) ∧ x ∉ U ×ˢ Ioi (0 : ℝ))
      exact and_congr_right fun _ => not_congr hmem
    · simp only [mem_sdiff, mem_inter_iff, hx, false_and]
  rw [heq]
  have cW : Qe (frontier (C ×ˢ Icc (-1 : ℝ) 1)) :=
    (hC.prod isCompact_Icc).of_isClosed_subset isClosed_frontier
      (hC.isClosed.prod isClosed_Icc).frontier_subset
  exact cW.inter_right (hU.prod isOpen_Ioi).isClosed_compl
theorem rlY {U V C b c d q : Set X}
    (hV : IsOpen V) (hUV : U ⊆ V) (hUC : closure U ⊆ C)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hbc : b ∩ c = q) (hqd : q ⊆ d) :
    (closure U ×ˢ {(1 : ℝ)}) ∩
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) = d ×ˢ {1} := by
  have hinter := acT1 hV hUV hUf hVf hbc hqd
  have htop := dgS hUC
  ext x
  constructor
  · intro hx
    refine ⟨hinter.subset ⟨hx.1.1, ?_⟩, hx.1.2⟩
    intro hxV
    exact hx.2.2 ⟨hxV, hx.1.2⟩
  · intro hx
    have hxU := hinter.symm.subset hx.1
    refine ⟨⟨hxU.1, hx.2⟩, htop ⟨hxU.1, hx.2⟩, ?_⟩
    exact fun hxV => hxU.2 hxV.1
end Set
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem acW3
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hconn : IsConnected (K.link 0).space)
    (hpos : (0 : E) ∈ closure (K.space ∩ {y | 0 < L y}))
    (hneg : (0 : E) ∈ closure (K.space ∩ {y | L y < 0})) :
    (0 : E) ∈ closure ((K.space ∩ {y | L y = 0}) \ {0}) := by
  by_contra hnot
  have hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {y | L y = 0} → x = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with x hx hxS
    by_contra amE
    exact hx (subset_closure ⟨hxS, amE⟩)
  have r7 := (K.link 0).bns (bGT hK 0)
    hconn
  obtain ⟨ε, hε, hmin | hmax⟩ :=
    K.acMf hK hzero L r7 hlocal
  · obtain ⟨x, apn, hxS, hxL⟩ := mem_closure_iff.mp hneg
      (Metric.ball 0 ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    change L x < 0 at hxL
    have amE : x ≠ 0 := by
      intro heq
      simp only [heq, map_zero, lt_self_iff_false] at hxL
    exact lt_asymm (hmin x ⟨hxS, apn⟩ amE) hxL
  · obtain ⟨x, apn, hxS, hxL⟩ := mem_closure_iff.mp hpos
      (Metric.ball 0 ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
    change 0 < L x at hxL
    have amE : x ≠ 0 := by
      intro heq
      simp only [heq, map_zero, lt_self_iff_false] at hxL
    exact lt_asymm hxL (hmax x ⟨hxS, apn⟩ amE)
theorem rlW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) (A : E →ᵃ[ℝ] ℝ)
    (hconn : IsConnected (K.link p).space)
    (hpos : p ∈ closure (K.space ∩ {y | A p < A y}))
    (hneg : p ∈ closure (K.space ∩ {y | A y < A p})) :
    p ∈ closure ((K.space ∩ {y | A y = A p}) \ {p}) := by
  classical
  let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hep : e p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have ju (x : E) : A.linear (e x) = A x - A p := by
    change A.linear (-p + x) = A x - A p
    simpa only [vsub_eq_sub, sub_eq_add_neg, add_comm] using A.linearMap_vsub x p
  let hf := K.wY e.toContinuousAffineMap
  let J := hf.afc e.injective.injOn
  have hJ : J.faces.Finite := hf.apx e.injective.injOn hK
  have a1w : J.space = e '' K.space := hf.akX e.injective.injOn
  have hpJ : (0 : E) ∈ J.vertices := by
    rw [hf.aTS e.injective.injOn]
    exact ⟨p, hp, hep⟩
  have a2e : (J.link 0).space = e '' (K.link p).space := by
    have h := hf.blI e.injective.injOn hp
    change (J.link (e p)).space = e '' (K.link p).space at h
    simpa only [hep] using h
  have iTL : IsConnected (J.link 0).space := by
    rw [a2e]
    exact hconn.image e e.continuous.continuousOn
  have himage (U : Set ℝ) :
      e '' (K.space ∩ (fun x => A x - A p) ⁻¹' U) =
        J.space ∩ A.linear ⁻¹' U := by
    rw [a1w]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, by simpa only [mem_preimage, ju] using hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, by simpa only [mem_preimage, ju] using hy⟩, rfl⟩
  have nWL : (0 : E) ∈ closure (J.space ∩ {y | 0 < A.linear y}) := by
    change (0 : E) ∈ closure (J.space ∩ A.linear ⁻¹' Ioi 0)
    rw [← himage (Ioi 0)]
    apply image_closure_subset_closure_image e.continuous
    refine ⟨p, ?_, hep⟩
    change p ∈ closure (K.space ∩ {x | 0 < A x - A p})
    simpa only [sub_pos] using hpos
  have acW4 : (0 : E) ∈ closure (J.space ∩ {y | A.linear y < 0}) := by
    change (0 : E) ∈ closure (J.space ∩ A.linear ⁻¹' Iio 0)
    rw [← himage (Iio 0)]
    apply image_closure_subset_closure_image e.continuous
    refine ⟨p, ?_, hep⟩
    change p ∈ closure (K.space ∩ {x | A x - A p < 0})
    simpa only [sub_neg] using hneg
  have eZr : e '' (K.space ∩ {y | A y = A p}) =
      J.space ∩ {y | A.linear y = 0} := by
    have h := himage {0}
    change e '' (K.space ∩ {x | A x - A p = 0}) = J.space ∩ {x | A.linear x = 0} at h
    simpa only [sub_eq_zero] using h
  have bHC : e '' ((K.space ∩ {y | A y = A p}) \ {p}) =
      (J.space ∩ {y | A.linear y = 0}) \ {0} := by
    rw [image_sdiff e.injective, eZr, image_singleton, hep]
  have ni6 := J.acW3 hJ hpJ A.linear
    iTL nWL acW4
  have ni7 : e p ∈ e '' closure ((K.space ∩ {y | A y = A p}) \ {p}) := by
    change e p ∈ e.toHomeomorph '' closure ((K.space ∩ {y | A y = A p}) \ {p})
    rw [e.toHomeomorph.image_closure]
    change e p ∈ closure (e '' ((K.space ∩ {y | A y = A p}) \ {p}))
    rw [bHC, hep]
    exact ni6
  obtain ⟨x, hx, hxp⟩ := ni7
  exact e.injective hxp ▸ hx
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem qQI
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Set E} (hs : Qe s) (hcv : Convex ℝ s) (oD : K.space = s)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hne : ∃ x ∈ interior s, A x = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    c8 F (s ∩ {x | A x = 0}) (frontier s ∩ {x | A x = 0}) := by
  classical
  obtain ⟨J, hJ, hJs⟩ := K.bKa hK {A, -A}
  have adi : J.space = s ∩ {x | A x = 0} := by
    rw [hJs, oD]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, AffineMap.coe_neg, Pi.neg_apply]
    exact and_congr_right (fun _ => ⟨fun h => le_antisymm h.1 (neg_nonpos.mp h.2),
      fun h => by simp [h]⟩)
  obtain ⟨a, r, hleft, hright, ha⟩ := A.ccX hA hdim
  let T := s ∩ {x | A x = 0}
  let C := a ⁻¹' s
  have hrC : r '' T = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ s
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, ha y⟩, hleft y⟩
  have hT : Qe T := hs.inter_right
    (isClosed_eq A.continuous_of_finiteDimensional continuous_const)
  have hC : Qe C := hrC ▸ hT.image r.continuous
  obtain ⟨w, hw, hAw⟩ := hne
  have hrange : ∃ y, a y ∈ interior s :=
    ⟨r w, by rw [hright hAw]; exact hw⟩
  have aYC : (interior C).Nonempty := by
    obtain ⟨y, hy⟩ := hrange
    exact ⟨y, preimage_interior_subset_interior_preimage a.continuous hy⟩
  have hf : fF r T :=
    ⟨J, hJ, adi, J.wY r⟩
  have hinj : InjOn r T := by
    intro x hx y hy hxy
    have h := congrArg a hxy
    rwa [hright hx.2, hright hy.2] at h
  obtain ⟨e, he, hval⟩ := hf.akI hinj
  let G := e.trans (Homeomorph.setCongr hrC)
  have axV (x : T) : (G x : F) = r x := hval x
  refine ⟨fun x hx => ⟨hs.isClosed.frontier_subset hx.1, hx.2⟩,
    C, hC, hcv.affine_preimage a.toAffineMap, aYC, G,
    he.setCongr rfl hrC, ?_⟩
  intro x
  rw [axV, a.gRQ hs.isClosed hcv hrange]
  change ((x : E) ∈ frontier s ∧ A (x : E) = 0) ↔ a (r x) ∈ frontier s
  rw [hright x.property.2]
  exact and_iff_left x.property.2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.qM3.eBF
def base : Set (ℝ × ℝ) := segment ℝ (1, 0) (0, 1)
theorem qQf : convexJoin ℝ {(0 : ℝ × ℝ)} base =
    convexHull ℝ (range aDv.atV) := by
  rw [base, convexJoin_singleton_segment]
  congr 1
  ext x
  simp [aDv.atV, Prod.zero_eq_mk, or_comm, or_left_comm]
theorem aayn : frontier (convexJoin ℝ {(0 : ℝ × ℝ)} base) =
    base ∪ convexJoin ℝ {0} {(1, 0), (0, 1)} := by
  rw [qQf,
    aDv.atV.dgk
      aDv.ciL]
  have hp : ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) = {(1, 0)} ∪ {(0, 1)} := by
    ext x
    simp [or_comm]
  rw [hp, convexJoin_union_right, convexJoin_singletons, convexJoin_singletons]
  ext x
  simp only [Polygon.boundary, Polygon.edgeSet, mem_iUnion, mem_union]
  simp [aDv.atV, Fin.exists_fin_succ,
    affineSegment_eq_segment, base, Prod.zero_eq_mk, segment_symm,
    or_comm, or_left_comm, or_assoc]
theorem kcj :
    c8 (ℝ × ℝ) (convexJoin ℝ {(0 : ℝ × ℝ)} base)
      (base ∪ convexJoin ℝ {0} {(1, 0), (0, 1)}) := by
  rw [← aayn, qQf]
  exact aDv.atV.dgr
    aDv.ciL
theorem bNf :
    c8 ℝ base ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  let f : ℝ →ᴬ[ℝ] (ℝ × ℝ) := ContinuousAffineMap.lineMap (1, 0) (0, 1)
  have hf : InjOn f (Icc (0 : ℝ) 1) :=
    (AffineMap.lineMap_injective ℝ (by norm_num : ((1, 0) : ℝ × ℝ) ≠ (0, 1))).injOn
  have h := bNe zero_lt_one f hf
  change c8 ℝ ((AffineMap.lineMap (1, 0) (0, 1)) '' Icc 0 1)
    {AffineMap.lineMap (1, 0) (0, 1) (0 : ℝ),
      AffineMap.lineMap (1, 0) (0, 1) (1 : ℝ)} at h
  simpa only [segment_eq_image_lineMap, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, base] using h
theorem aapH {x : ℝ × ℝ} (hx : x ∈ base) :
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) x = 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  simpa using hab
end PoincareMT.aY.qM3.eBF
end
section
open Set Geometry Metric
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem mGM
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K)
    {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    x ∈ A.space ↔ s ∈ A.faces := by
  constructor
  · intro hxA
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxA
    exact A.down_closed ht
      (K.aIr hs (hAK ht) hx hxt)
      (K.nonempty_of_mem_faces hs)
  · exact fun hsA => convexHull_subset_space hsA (intrinsicInterior_subset hx)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
local notation "I" => Icc (0 : ℝ) 1
theorem f8.qNp
    {A : Set E} {T B : Set F}
    {C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ T} (hC : C.f8)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKs : K.space = A)
    (b : A ≃ₜ B)
    (hb : ∀ x : A, (C ⟨((x : E), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : F) = b x) :
    ∃ D : (B ×ˢ I : Set (F × ℝ)) ≃ₜ T,
      D.f8 ∧
      (∀ x : B, (D ⟨((x : F), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : F) = x) ∧
      (∀ (x : A) (r : I),
        (D ⟨((b x : F), (r : ℝ)), ⟨(b x).property, r.property⟩⟩ : F) =
          C ⟨((x : E), (r : ℝ)), ⟨x.property, r.property⟩⟩) ∧
      ∀ J : Set ℝ,
        (fun z : (B ×ˢ I : Set (F × ℝ)) => (D z : F)) ''
            {z | (z : F × ℝ).2 ∈ J} =
          (fun z : (A ×ˢ I : Set (E × ℝ)) => (C z : F)) ''
            {z | (z : E × ℝ).2 ∈ J} := by
  obtain ⟨f, hf, hfv⟩ := hC
  let a : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have ha : fF a A :=
    ⟨K, hK, hKs, K.wY a⟩
  have coX : b.f8 := by
    refine ⟨f ∘ a, hf.comp ha (fun x hx => ⟨hx, le_rfl, zero_le_one⟩), ?_⟩
    intro x
    exact (hb x).symm.trans (hfv ⟨((x : E), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KI, hKI, aXA, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : (0 : ℝ) < 1)
  have hid : (Homeomorph.refl I).f8 :=
    ⟨id, ⟨KI, hKI, aXA, KI.wY (ContinuousAffineMap.id ℝ ℝ)⟩,
      fun _ => rfl⟩
  let P := (Homeomorph.Set.prod B I).trans
    ((b.symm.prodCongr (Homeomorph.refl I)).trans (Homeomorph.Set.prod A I).symm)
  let D := P.trans C
  refine ⟨D, (coX.symm.prod hid).trans ⟨f, hf, hfv⟩, ?_, ?_, ?_⟩
  · intro x
    exact (hb (b.symm x)).trans (congrArg Subtype.val (b.apply_symm_apply x))
  · intro x r
    change (C ⟨((b.symm (b x) : E), (r : ℝ)), _⟩ : F) = _
    simp only [b.symm_apply_apply]
  · intro J
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨P z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨P.symm z, hz, ?_⟩
      change (C (P (P.symm z)) : F) = C z
      rw [P.apply_symm_apply]
omit [FiniteDimensional ℝ E] in
theorem f8.aaLB
    {B T : Set E} {D : (B ×ˢ I : Set (E × ℝ)) ≃ₜ T} (hD : D.f8)
    (hD0 : ∀ x : B,
      (D ⟨((x : E), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩ : E) = x) :
    ∃ (f : E × ℝ → E) (H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ f '' (B ×ˢ I)),
      H.f8 ∧ (∀ z, (H z : E) = f z) ∧
      f '' (B ×ˢ I) = T ∧
      (∀ x ∈ B, f (x, 0) = x) ∧
      (∀ z ∈ B ×ˢ I, f z ∈ B ↔ z.2 = 0) ∧
      (∀ z : (B ×ˢ I : Set (E × ℝ)), f z = D z) ∧
      ∀ J : Set ℝ,
        f '' (B ×ˢ (I ∩ J)) =
          (fun z : (B ×ˢ I : Set (E × ℝ)) => (D z : E)) ''
            {z | (z : E × ℝ).2 ∈ J} := by
  obtain ⟨f, hf, hfv⟩ := hD
  have himage : f '' (B ×ˢ I) = T := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hfv ⟨z, hz⟩ ▸ (D ⟨z, hz⟩).property
    · intro y hy
      obtain ⟨z, hz⟩ := D.surjective ⟨y, hy⟩
      exact ⟨z, z.property, (hfv z).symm.trans (congrArg Subtype.val hz)⟩
  let H := D.trans (Homeomorph.setCongr himage.symm)
  have hf0 (x : E) (hx : x ∈ B) : f (x, 0) = x :=
    (hfv ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩).symm.trans (hD0 ⟨x, hx⟩)
  refine ⟨f, H, (show D.f8 from ⟨f, hf, hfv⟩).setCongr rfl himage.symm,
    hfv, himage, hf0, ?_, (fun z => (hfv z).symm), ?_⟩
  · intro z hz
    constructor
    · intro hb
      have heq : D ⟨z, hz⟩ = D ⟨(f z, 0), ⟨hb, le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext ((hfv ⟨z, hz⟩).trans (hD0 ⟨f z, hb⟩).symm)
      exact congrArg (fun w : (B ×ˢ I : Set (E × ℝ)) => (w : E × ℝ).2)
        (D.injective heq)
    · intro ht
      have heq : f z = z.1 := by
        simpa only [← ht, Prod.eta] using hf0 z.1 hz.1
      exact heq ▸ hz.1
  · intro J
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ⟨hz.1, hz.2.1⟩⟩, hz.2.2, hfv _⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.property.1, z.property.2, hz⟩, (hfv z).symm⟩
end Homeomorph
end
section
open Set Geometry
namespace Set
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
private theorem aaZv
    {E F : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    {rE : Set E} {Band : Set F} (caps q : Bool → Set E) (af4 Q : Bool → Set F)
    (adJ : ∀ b, c8 P2 (caps b) (q b))
    (bnx : ∀ b, c8 P2 (af4 b) (Q b))
    (nZ : ∀ b, caps b ∩ rE = q b) (cpv : ∀ b, af4 b ∩ Band = Q b)
    (hdis : Disjoint (caps true) (caps false)) (bc2 : Disjoint (af4 true) (af4 false))
    (e : rE ≃ₜ Band) (he : e.f8)
    (hmem : ∀ b (x : rE), (x : E) ∈ q b ↔ (e x : F) ∈ Q b) :
    ∃ H : (caps false ∪ (caps true ∪ rE) : Set E) ≃ₜ
        (af4 false ∪ (af4 true ∪ Band) : Set F), H.f8 ∧
      (∀ x : rE, (H ⟨x,Or.inr (Or.inr x.property)⟩ : F) = e x) ∧
      ∀ b (x : (caps false ∪ (caps true ∪ rE) : Set E)),
        (x : E) ∈ caps b ↔ (H x : F) ∈ af4 b := by
  obtain ⟨G,hG,aas,b0u,dWG⟩ :=
    (adJ true).dgR (bnx true)
      (nZ true) (cpv true) e he (hmem true)
  have bGH (b : Bool) : q b ⊆ rE := by rw [← nZ b]; exact inter_subset_right
  have igc (b : Bool) : Q b ⊆ Band := by rw [← cpv b]; exact inter_subset_right
  have hinter : caps false ∩ (caps true ∪ rE) = q false := by
    rw [inter_union_distrib_left,hdis.symm.inter_eq,empty_union,nZ false]
  have aDG : af4 false ∩ (af4 true ∪ Band) = Q false := by
    rw [inter_union_distrib_left,bc2.symm.inter_eq,empty_union,cpv false]
  have mN2 (x : (caps true ∪ rE : Set E)) :
      (x : E) ∈ q false ↔ (G x : F) ∈ Q false := by
    by_cases hx : (x : E) ∈ rE
    · have hv := congrArg Subtype.val (aas ⟨x,hx⟩)
      change (G x : F) = e ⟨x,hx⟩ at hv
      rw [hv]
      exact hmem false ⟨x,hx⟩
    · exact iff_of_false (fun h => hx (bGH false h))
        (fun h => hx ((dWG x).mpr (igc false h)))
  obtain ⟨H,hH,bNs,mN3,_⟩ :=
    (adJ false).dgR (bnx false)
      hinter aDG G hG mN2
  let g := G.aqz subset_union_left subset_union_left b0u
  have mN4 (x : caps true) :
      H ⟨x,Or.inr (Or.inl x.property)⟩ = ⟨g x,Or.inr (Or.inl (g x).property)⟩ := by
    apply Subtype.ext
    exact congrArg Subtype.val (bNs ⟨x,Or.inl x.property⟩)
  have mN5 := H.aH0 g
    (subset_union_left.trans subset_union_right)
    (subset_union_left.trans subset_union_right) mN4
  refine ⟨H,hH,?_,fun b => by cases b; exact mN3; exact mN5⟩
  intro x
  exact (congrArg Subtype.val (bNs ⟨x,Or.inr x.property⟩)).trans
    (congrArg Subtype.val (aas x))
theorem c8.mLp
    {E M : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa M] [Qb ℝ M] [FiniteDimensional ℝ M]
    {B rE : Set E} (caps q : Bool → Set E)
    (hB : c8 M B (rE ∪ (caps false ∪ caps true)))
    (adJ : ∀ b, c8 P2 (caps b) (q b))
    (nZ : ∀ b, caps b ∩ rE = q b)
    (hdis : Disjoint (caps true) (caps false))
    (e : rE ≃ₜ (q false ×ˢ I : Set (E × ℝ))) (he : e.f8)
    (hmem : ∀ b (x : rE), (x : E) ∈ q b ↔
      (e x : E × ℝ) ∈ q false ×ˢ {if b then (1 : ℝ) else 0}) :
    ∃ H : B ≃ₜ (caps false ×ˢ I : Set (E × ℝ)), H.f8 ∧
      (∀ x : rE, (H ⟨x,hB.1 (Or.inl x.property)⟩ : E × ℝ) = e x) ∧
      (∀ b (x : B), (x : E) ∈ caps b ↔
        (H x : E × ℝ) ∈ caps false ×ˢ {if b then (1 : ℝ) else 0}) ∧
      ∀ x : B, (x : E) ∈ rE ↔ (H x : E × ℝ) ∈ q false ×ˢ I := by
  let af4 := fun b : Bool => caps false ×ˢ {if b then (1 : ℝ) else 0}
  let Q := fun b : Bool => q false ×ˢ {if b then (1 : ℝ) else 0}
  let Band := q false ×ˢ I
  have bnx (b : Bool) : c8 P2 (af4 b) (Q b) :=
    (adJ false).prod_singleton _
  have cpv (b : Bool) : af4 b ∩ Band = Q b := by
    ext z
    constructor
    · exact fun hz => ⟨hz.2.1,hz.1.2⟩
    · intro hz
      refine ⟨⟨(adJ false).1 hz.1,hz.2⟩,hz.1,?_⟩
      rw [show z.2 = if b then (1 : ℝ) else 0 from hz.2]
      cases b <;> norm_num
  have bc2 : Disjoint (af4 true) (af4 false) := by
    apply disjoint_left.mpr
    intro z hz ht
    have h1 : z.2 = 1 := hz.2
    have h0 : z.2 = 0 := ht.2
    linarith
  obtain ⟨eb,heb,kgW,aaZw⟩ :=
    aaZv caps q af4 Q adJ bnx nZ cpv hdis bc2 e he hmem
  have hsrc : caps false ∪ (caps true ∪ rE) = rE ∪ (caps false ∪ caps true) := by
    ac_rfl
  have aKg : af4 false ∪ (af4 true ∪ Band) =
      (q false ×ˢ I) ∪ (caps false ×ˢ ({0,1} : Set ℝ)) := by
    ext z
    simp only [af4,Band,Bool.false_eq_true,if_false,if_true,mem_union,mem_prod,
      mem_insert_iff,mem_singleton_iff]
    tauto
  let eB := (Homeomorph.setCongr hsrc.symm).trans (eb.trans (Homeomorph.setCongr aKg))
  have heB : eB.f8 := heb.setCongr hsrc aKg
  have hP := (adJ false).prod (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨H,hH,aas,_⟩ := hB.exists_extension hP eB heB
  have gQB : rE ⊆ B := subset_union_left.trans hB.1
  have aaZx : Band ⊆ caps false ×ˢ I := prod_mono (adJ false).1 subset_rfl
  have bNs (x : rE) : (H ⟨x,gQB x.property⟩ : E × ℝ) = e x :=
    (congrArg Subtype.val (aas ⟨x,Or.inl x.property⟩)).trans (kgW x)
  refine ⟨H,hH,bNs,?_,?_⟩
  · intro b
    have hcs : caps b ⊆ rE ∪ (caps false ∪ caps true) := by
      cases b
      · exact subset_union_left.trans subset_union_right
      · exact subset_union_right.trans subset_union_right
    have hcT : af4 b ⊆ (q false ×ˢ I) ∪ (caps false ×ˢ ({0,1} : Set ℝ)) := by
      intro x hx
      refine Or.inr ⟨hx.1,?_⟩
      cases b
      · exact Or.inl hx.2
      · exact Or.inr hx.2
    have aaZy (x : (rE ∪ (caps false ∪ caps true) : Set E)) :
        (x : E) ∈ caps b ↔ (eB x : E × ℝ) ∈ af4 b :=
      aaZw b ⟨x,hsrc.symm.subset x.property⟩
    let ec := eB.aqz hcs hcT aaZy
    exact H.aH0 ec (hcs.trans hB.1) (hcT.trans hP.1)
      (fun x => aas ⟨x,hcs x.property⟩)
  · exact H.aH0 e gQB aaZx
      (fun x => Subtype.ext (bNs x))
end Set
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaYu
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X V3} {Q : Set X}
    (hQ : Qe Q) (he : j3 e Q)
    (a : Bool → X) (ha : ∀ b, a b ∈ Q)
    (C k cap : Bool → Set X)
    (hC : ∀ b, C b = connectedComponentIn Q (a b))
    (hdis : Disjoint (C false) (C true))
    (hk : ∀ b, IsPreconnected (k b))
    (hcap : ∀ b, cap b ⊆ C b)
    (nZ : ∀ b, (k b ∩ cap b).Nonempty)
    (fq : frontier Q =
      (k false ∪ cap false) ∪ (k true ∪ cap true)) :
    ∀ b, Qe (C b) ∧ j3 e (C b) ∧ IsConnected (C b) ∧
      k b ⊆ C b ∧ frontier (C b) = k b ∪ cap b := by
  let : Qi Q := he.locallyPathConnectedSpace
  have hsub (b : Bool) : C b ⊆ Q := by
    rw [hC]
    exact connectedComponentIn_subset Q (a b)
  have hcompact (b : Bool) : Qe (C b) := by
    rw [hC]
    exact bnk hQ (ha b)
  have hpart (b : Bool) : k b ∪ cap b ⊆ frontier Q := by
    rw [fq]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hkC (b : Bool) : k b ⊆ C b := by
    obtain ⟨x, hxk, aLX⟩ := nZ b
    have hxC : x ∈ connectedComponentIn Q (a b) := (hC b) ▸ hcap b aLX
    have oL := (hk b).subset_connectedComponentIn hxk
      ((subset_union_left.trans (hpart b)).trans hQ.isClosed.frontier_subset)
    rw [hC]
    rw [connectedComponentIn_eq hxC]
    exact oL
  have cW (b : Bool) : frontier (C b) = C b ∩ frontier Q := by
    have hopen : IsOpen ((Subtype.val : Q → X) ⁻¹' C b) := by
      rw [hC]
      exact bNc (ha b)
    obtain ⟨U, hU, hCU⟩ := b2Z (hsub b) hopen
    exact b20 hQ.isClosed (hcompact b).isClosed hU hCU
  have hpC (b : Bool) : k b ∪ cap b ⊆ C b := union_subset (hkC b) (hcap b)
  have hd (b : Bool) : Disjoint (C b) (k (!b) ∪ cap (!b)) := by
    cases b
    · exact hdis.mono_right (hpC true)
    · exact hdis.symm.mono_right (hpC false)
  intro b
  refine ⟨hcompact b, ?_, ?_, hkC b, ?_⟩
  · rw [hC]
    exact he.connectedComponentIn hQ (ha b)
  · rw [hC]
    exact isConnected_connectedComponentIn_iff.mpr (ha b)
  · rw [cW, fq]
    have bO9 : C b ∩ (k b ∪ cap b) = k b ∪ cap b :=
      inter_eq_right.mpr (hpC b)
    have abZ : C b ∩ (k (!b) ∪ cap (!b)) = ∅ := (hd b).inter_eq
    rw [inter_union_distrib_left]
    cases b
    · change C false ∩ (k true ∪ cap true) = ∅ at abZ
      rw [bO9, abZ, union_empty]
    · change C true ∩ (k false ∪ cap false) = ∅ at abZ
      rw [bO9, abZ, empty_union]
theorem aaYv
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X V3} {Q : Set X}
    (hQ : Qe Q) (he : j3 e Q)
    (a : Bool → X) (ha : ∀ b, a b ∈ Q)
    (C k cap q : Bool → Set X)
    (hC : ∀ b, C b = connectedComponentIn Q (a b))
    (hdis : Disjoint (C false) (C true))
    (hk : ∀ b, IsPreconnected (k b))
    (hcap : ∀ b, cap b ⊆ C b)
    (lW : ∀ b, k b ∩ cap b = q b) (hq : ∀ b, (q b).Nonempty)
    (fq : frontier Q =
      (k false ∪ cap false) ∪ (k true ∪ cap true)) :
    ∀ b, Qe (C b) ∧ j3 e (C b) ∧ IsConnected (C b) ∧
      k b ⊆ C b ∧ frontier (C b) = k b ∪ cap b :=
  aaYu hQ he a ha C k cap hC hdis hk hcap
    (fun b => (lW b).symm ▸ hq b) fq
end PoincareMT.aY
end
section
open Set Module
namespace Geometry.SimplicialComplex
theorem aayY
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (J P P₀ T : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite)
    (hP₀ : P₀.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P₀.space T.vertices)
    (alO : ∀ t ∈ T.faces, t.card = 2 →
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : aCl J.space P₀.space ε) (A : SimplicialComplex ℝ E),
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ s ∈ A.faces, s.card ≤ 3) ∧
      (∀ s ∈ A.faces,
        convexHull ℝ (s : Set E) ⊆ P₀.space ∨
          ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
              (convexHull ℝ (t : Set E))) ∧
      Disjoint A.space T.vertices ∧
      (∀ t ∈ T.faces, t.card ≤ 2 →
        (A.space ∩ convexHull ℝ (t : Set E)).Finite) ∧
      {x | x ∈ A.space ∧ ∃ t ∈ T.faces, t.card ≤ 2 ∧
        x ∈ convexHull ℝ (t : Set E)}.Finite ∧
      ∀ t ∈ T.faces, t.card = 2 →
        ∀ p ∈ A.space ∩ convexHull ℝ (t : Set E), p ∉ P₀.space →
          ∃ (U : Set E) (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E),
            IsOpen U ∧ p ∈ U ∧ F 0 = p ∧
              (∀ z, F z ∈ U → (F z ∈ A.space ↔ z.2 = 0)) ∧
              ∀ z, F z ∈ U → (F z ∈ convexHull ℝ (t : Set E) ↔ z.1 = 0) := by
  obtain ⟨H, A, hA, hAs, hAc, hpos, hAv, hAe, hfinite⟩ :=
    aaoi hdim J P P₀ T hJ hP hP₀ hT
      hcv aGq hPJ cW hcard aeu alO hε
  refine ⟨H, A, hA, hAs, hAc, hpos, hAv, hAe, hfinite, ?_⟩
  intro t ht htc p hp hpZ
  exact A.aakC T hA hT hdim hAc hAv hpos
    ht htc hp.1 hp.2 hpZ
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.a2b
local notation "V3" => (Fin 3 → ℝ)
theorem aam7
    {X V I ι : Type*} [Qd X]
    [Fintype V] [Fintype I] [Qg V] [Qg I]
    {e : ι → Qc X V3}
    (R : Set X) (D : V → Set X) (C : I → Set X)
    (hD : ∀ v, j3 e (D v)) (hconn : ∀ v, IsConnected (D v))
    (hDR : ∀ v, D v ⊆ R) (hCR : ∀ i, C i ⊆ R)
    (Y : I → Type*) [∀ i, Qd (Y i)] [∀ i, Nonempty (Y i)]
    (W : ∀ i, (Y i × unitInterval) ≃ₜ C i) (ends : I → Bool → V)
    (bza : ∀ i b y, (W i (y, if b then 1 else 0) : X) ∈ D (ends i b)) :
    ∃ (p : ∀ v, D v) (y : ∀ i, Y i) (s : C(carrier ends, R)),
      (∀ v (x : carrier ends), (x : Ambient V I) = vertex v → (s x : X) = p v) ∧
      (∀ i b (x : carrier ends), (x : Ambient V I) ∈ arm ends i b →
        (s x : X) ∈ D (ends i b)) ∧
      (∀ i (x : carrier ends) (hx : (x : Ambient V I) ∈ bridge i),
        (s x : X) = W i (y i, cwg (J := Coordinate V I)
          {Sum.inr (i, false), Sum.inr (i, true)} (Sum.inr (i, true))
          ⟨(x : Ambient V I), hx⟩)) := by
  obtain ⟨p, y, arms, cores, amI, bgX, _, _⟩ :=
    aalX D C hD hconn Y W ends bza
  let a (v : V) : R := ⟨p v, hDR v (p v).property⟩
  let u (i : I) (b : Bool) : R :=
    ⟨W i (y i, if b then 1 else 0), hCR i (W i (y i, if b then 1 else 0)).property⟩
  let A (i : I) (b : Bool) : Path (a (ends i b)) (u i b) := {
    toFun := fun t => ⟨arms i b t, hDR _ (amI i b (mem_range_self t))⟩
    continuous_toFun := (arms i b).continuous.subtype_mk _
    source' := Subtype.ext (arms i b).source
    target' := Subtype.ext (arms i b).target }
  let K (i : I) : Path (u i false) (u i true) := {
    toFun := fun t => ⟨W i (y i, t), hCR i (W i (y i, t)).property⟩
    continuous_toFun := (continuous_subtype_val.comp
      ((W i).continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
    source' := rfl
    target' := rfl }
  obtain ⟨s, hsv, hsa, hsk⟩ := mCR ends a u A K
  refine ⟨p, y, s, ?_, ?_, ?_⟩
  · intro v x hx
    exact congrArg Subtype.val (hsv v x hx)
  · intro i b x hx
    rw [hsa i b x hx]
    exact amI i b (mem_range_self _)
  · intro i x hx
    exact congrArg Subtype.val (hsk i x hx)
end PoincareMT.aY.a2b
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aanx
    {X ι J : Type*} [Qd X] [T2Space X] [Finite J] [Nonempty J]
    {e : ι → Qc X V3} {Q D : Set X}
    (hQ : Qe Q) (hPL : j3 e Q) (hD : IsClosed D)
    (hDc : IsConnected D) (oL : IsConnected (Q ∪ D))
    (p : J → Set X) (hp : ∀ i, IsConnected (p i))
    (bwI : Q ∩ D = ⋃ i, p i) :
    ∃ (a : J → X) (C : J → Set X),
      (∀ i, a i ∈ p i ∧ a i ∈ Q ∧ C i = _root_.connectedComponentIn Q (a i)) ∧
      (∀ i, Qe (C i) ∧ j3 e (C i) ∧ IsConnected (C i) ∧
        C i ⊆ Q ∧ p i ⊆ C i) ∧
      Q = ⋃ i, C i ∧
      (∀ i j, C i = C j ∨ Disjoint (C i) (C j)) ∧
      (∀ i, frontier (C i) = C i ∩ frontier Q) ∧
      (∀ i, C i ∩ D = ⋃ j ∈ {j | C j = C i}, p j) ∧
      (∀ x ∈ Q, ∃ i, _root_.connectedComponentIn Q x = C i) := by
  classical
  let : Qi Q := hPL.locallyPathConnectedSpace
  choose a ha using fun i => (hp i).nonempty
  have hpQ (i : J) : p i ⊆ Q :=
    (subset_iUnion p i).trans (bwI.symm.subset.trans inter_subset_left)
  have haQ (i : J) : a i ∈ Q := hpQ i (ha i)
  let C := fun i => _root_.connectedComponentIn Q (a i)
  have hsub (i : J) : C i ⊆ Q := connectedComponentIn_subset _ _
  have hcap (i : J) : p i ⊆ C i :=
    (hp i).isPreconnected.subset_connectedComponentIn (ha i) (hpQ i)
  have hcompact (i : J) : Qe (C i) :=
    bnk hQ (haQ i)
  obtain ⟨i⟩ := ‹Nonempty J›
  have dXy := (Topology.aamJ
    hQ.isClosed hD hDc p hp bwI a ha i).1
  have kL : _root_.connectedComponentIn (Q ∪ D) (a i) = Q ∪ D :=
    oL.isPreconnected.connectedComponentIn (Or.inl (haQ i))
  have hcover : Q = ⋃ j, C j := by
    apply Subset.antisymm
    · intro x hx
      have df3 : x ∈ (⋃ j, C j) ∪ D :=
        dXy.subset (kL.symm.subset (Or.inl hx))
      rcases df3 with hxC | hxD
      · exact hxC
      · obtain ⟨j, hxj⟩ := mem_iUnion.mp (bwI.subset ⟨hx, hxD⟩)
        exact mem_iUnion.mpr ⟨j, hcap j hxj⟩
    · exact iUnion_subset hsub
  have aap {j k : J} {x : X} (hxj : x ∈ C j) (hxk : x ∈ C k) : C j = C k :=
    (connectedComponentIn_eq hxj).trans (connectedComponentIn_eq hxk).symm
  refine ⟨a, C, (fun j => ⟨ha j, haQ j, rfl⟩), ?_, hcover, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hcompact j, hPL.connectedComponentIn hQ (haQ j),
      isConnected_connectedComponentIn_iff.mpr (haQ j), hsub j, hcap j⟩
  · intro j k
    by_cases heq : C j = C k
    · exact Or.inl heq
    · exact Or.inr (disjoint_left.mpr fun _ hxj hxk => heq (aap hxj hxk))
  · intro j
    obtain ⟨U, hU, hCU⟩ := b2Z (hsub j)
      (bNc (haQ j))
    exact b20 hQ.isClosed (hcompact j).isClosed hU hCU
  · intro j
    apply Subset.antisymm
    · rintro x ⟨hxC, hxD⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (bwI.subset ⟨hsub j hxC, hxD⟩)
      exact mem_iUnion₂.mpr ⟨k, aap (hcap k hxk) hxC, hxk⟩
    · intro x hx
      obtain ⟨k, heq, hxk⟩ := mem_iUnion₂.mp hx
      exact ⟨heq ▸ hcap k hxk, (bwI.symm.subset (mem_iUnion.mpr ⟨k, hxk⟩)).2⟩
  · intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcover.subset hx)
    exact ⟨j, (connectedComponentIn_eq hxj).symm⟩
theorem j3.aany
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X V3} {Q D : Set X}
    (hQ : Qe Q) (hPL : j3 e Q) (hD : IsClosed D)
    (hDc : IsConnected D) (oL : IsConnected (Q ∪ D))
    (p : Fin 3 → Set X) (hp : ∀ i, IsConnected (p i))
    (bwI : Q ∩ D = ⋃ i, p i) :
    ∃ (a : Fin 3 → X) (C : Fin 3 → Set X),
      (∀ i, a i ∈ p i ∧ a i ∈ Q ∧ C i = _root_.connectedComponentIn Q (a i)) ∧
      (∀ i, Qe (C i) ∧ j3 e (C i) ∧ IsConnected (C i) ∧
        C i ⊆ Q ∧ p i ⊆ C i) ∧
      Q = ⋃ i, C i ∧
      (∀ i j, C i = C j ∨ Disjoint (C i) (C j)) ∧
      (∀ i, frontier (C i) = C i ∩ frontier Q) ∧
      (∀ i, C i ∩ D = ⋃ j ∈ {j | C j = C i}, p j) ∧
      (∀ x ∈ Q, ∃ i, _root_.connectedComponentIn Q x = C i) ∧
      ((∀ i j, C i = C j) ∨
        (C 0 = C 1 ∧ C 0 ≠ C 2 ∧ C 1 ≠ C 2) ∨
        (C 0 = C 2 ∧ C 0 ≠ C 1 ∧ C 1 ≠ C 2) ∨
        (C 1 = C 2 ∧ C 0 ≠ C 1 ∧ C 0 ≠ C 2) ∨
        (C 0 ≠ C 1 ∧ C 0 ≠ C 2 ∧ C 1 ≠ C 2)) := by
  obtain ⟨a, C, ha, hC, hcover, hdis, cW, aph, aJ2⟩ :=
    hPL.aanx hQ hD hDc oL p hp bwI
  refine ⟨a, C, ha, hC, hcover, hdis, cW, aph, aJ2, ?_⟩
  exact aanz (fun i j => C i = C j)
    (fun _ => rfl) (fun {_ _} h => h.symm) (fun {_ _ _} h h' => h.trans h')
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem kbT
    {X ι κ : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X V3} {P : Set X}
    (hP : Qe P) (he : j3 e P)
    (B : κ → Set X) (hB : ∀ i, IsConnected (B i))
    (hBP : ∀ i, B i ⊆ frontier P) :
    Finite (ConnectedComponents P) ∧
      ∃ (D : ConnectedComponents P → Set X) (owner : κ → ConnectedComponents P),
        (∀ c, Qe (D c) ∧ j3 e (D c) ∧ IsConnected (D c) ∧
          D c ⊆ P ∧ frontier (D c) = D c ∩ frontier P) ∧
        Pairwise (fun c d => Disjoint (D c) (D d)) ∧ (⋃ c, D c) = P ∧
        (∀ i c, B i ⊆ D c ↔ owner i = c) ∧
        (∀ i c, owner i ≠ c → Disjoint (B i) (D c)) ∧
        (∀ x : P, D (ConnectedComponents.mk x) = connectedComponentIn P x) := by
  classical
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let : Qi P := he.locallyPathConnectedSpace
  choose a ha using (ConnectedComponents.surjective_coe :
    ∀ c : ConnectedComponents P, ∃ x : P, ConnectedComponents.mk x = c)
  let D : ConnectedComponents P → Set X := fun c => connectedComponentIn P (a c)
  have hmem (c : ConnectedComponents P) (x : P) :
      (x : X) ∈ D c ↔ ConnectedComponents.mk x = c := by
    change (x : X) ∈ connectedComponentIn P (a c) ↔ _
    rw [Topology.cU7 (a c).property x.property, ha]
  have hsub (c : ConnectedComponents P) : D c ⊆ P := connectedComponentIn_subset _ _
  have aiE (c : ConnectedComponents P) :
      Qe (D c) ∧ j3 e (D c) ∧ IsConnected (D c) ∧
        D c ⊆ P ∧ frontier (D c) = D c ∩ frontier P := by
    have hc := bnk hP (a c).property
    obtain ⟨U, hU, hDU⟩ := b2Z (hsub c)
      (bNc (a c).property)
    exact ⟨hc, he.connectedComponentIn hP (a c).property,
      isConnected_connectedComponentIn_iff.mpr (a c).property, hsub c,
      b20 hP.isClosed hc.isClosed hU hDU⟩
  have hdis : Pairwise fun c d => Disjoint (D c) (D d) := by
    intro c d hcd
    apply disjoint_left.mpr
    intro x hxc hxd
    exact hcd (((hmem c ⟨x, hsub c hxc⟩).mp hxc).symm.trans
      ((hmem d ⟨x, hsub c hxc⟩).mp hxd))
  have hcover : (⋃ c, D c) = P := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro x hx
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk (⟨x, hx⟩ : P),
      (hmem _ ⟨x, hx⟩).mpr rfl⟩
  choose b hb using fun i => (hB i).nonempty
  have hbP (i : κ) := hP.isClosed.frontier_subset (hBP i (hb i))
  let owner : κ → ConnectedComponents P := fun i => ConnectedComponents.mk ⟨b i, hbP i⟩
  have qLT (i : κ) : B i ⊆ D (owner i) := by
    have hbD : b i ∈ D (owner i) := (hmem _ ⟨b i, hbP i⟩).mpr rfl
    have oL := (hB i).isPreconnected.subset_connectedComponentIn (hb i)
      ((hBP i).trans hP.isClosed.frontier_subset)
    change B i ⊆ connectedComponentIn P (a (owner i))
    rwa [connectedComponentIn_eq hbD]
  refine ⟨inferInstance, D, owner, aiE, hdis, hcover, ?_, ?_, ?_⟩
  · intro i c
    constructor
    · intro h
      exact (hmem c ⟨b i, hbP i⟩).mp (h (hb i))
    · rintro rfl
      exact qLT i
  · intro i c hic
    exact (hdis hic).mono_left (qLT i)
  · intro x
    have hxD := (hmem (ConnectedComponents.mk x) x).mpr rfl
    exact connectedComponentIn_eq hxD
end PoincareMT.aY
end
section
set_option maxHeartbeats 1200000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
private theorem aamL
    {E X : Type*} [Qd E] [Qd X]
    {A : Set E} {c : E × ℝ → X}
    (hc : Topology.IsEmbedding (fun z : (A ×ˢ J : Set (E × ℝ)) => c z))
    {δ a b : ℝ} (hδ : δ ≤ 1)
    (ho : IsOpen (c '' (A ×ˢ Ioo (-δ) δ)))
    (hab : Ioo a b ⊆ Ioo (-δ) δ) : IsOpen (c '' (A ×ˢ Ioo a b)) := by
  let f : (A ×ˢ J : Set (E × ℝ)) → X := fun z => c z
  let V : Set (A ×ˢ J : Set (E × ℝ)) := {z | (z : E × ℝ).2 ∈ Ioo a b}
  have hV : IsOpen V := isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  have kL : Ioo (-δ) δ ⊆ J := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2]
  have himage : f '' V = c '' (A ×ˢ Ioo a b) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.property.1, hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ⟨hz.1, kL (hab hz.2)⟩⟩, hz.2, rfl⟩
  rw [← himage]
  apply hc.isInducing.df1 hV ho
  · rw [himage]
    exact image_mono (prod_mono subset_rfl hab)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, ⟨hz.1, kL hz.2⟩⟩, rfl⟩
theorem aamM
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite) (c : E × ℝ → X)
    (apZ : e5 e c (N.space ×ˢ J))
    (hc : Topology.IsEmbedding (fun z : (N.space ×ˢ J : Set (E × ℝ)) => c z))
    {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) (hδ : δ ≤ 1)
    (lU : MapsTo c (N.space ×ˢ Icc (-δ) δ) (interior R))
    (hopen : IsOpen (c '' (N.space ×ˢ Ioo (-δ) δ))) :
    ∃ d : Bool → E × ℝ → X,
      (∀ b x r, d b (x, r) = c (x, if b then ε + (δ - ε) * r else -(ε + (δ - ε) * r))) ∧
      let Q := R \ c '' (N.space ×ˢ Ioo (-ε) ε)
      ∀ b, e5 e (d b) (N.space ×ˢ I) ∧
        Topology.IsEmbedding (fun z : (N.space ×ˢ I : Set (E × ℝ)) => d b z) ∧
        MapsTo (d b) (N.space ×ˢ I) Q ∧
        (∀ x, d b (x, 0) = c (x, if b then ε else -ε)) ∧
        (∀ z ∈ N.space ×ˢ I,
          d b z ∈ c '' (N.space ×ˢ ({if b then ε else -ε} : Set ℝ)) ↔ z.2 = 0) ∧
        ∀ η : ℝ, 0 < η → η < 1 →
          IsOpen ((Subtype.val : Q → X) ⁻¹' (d b '' (N.space ×ˢ Ico 0 η))) := by
  classical
  let time : Bool → ℝ → ℝ := fun b r => if b then ε + (δ - ε) * r else -(ε + (δ - ε) * r)
  let shift : Bool → (E × ℝ →ᴬ[ℝ] E × ℝ) := fun b =>
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (if b then ContinuousAffineMap.const ℝ (E × ℝ) ε +
        (δ - ε) • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
      else -(ContinuousAffineMap.const ℝ (E × ℝ) ε +
        (δ - ε) • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap))
  have hshift (b : Bool) (z : E × ℝ) : shift b z = (z.1, time b z.2) := by
    cases b <;> rfl
  have oT : 0 < δ - ε := sub_pos.mpr hεδ
  have htime (b : Bool) {r : ℝ} (hr : r ∈ I) :
      time b r ∈ Icc (-δ) δ := by
    have hlo : ε ≤ ε + (δ - ε) * r := by nlinarith [hr.1]
    have hhi : ε + (δ - ε) * r ≤ δ := by nlinarith [hr.2]
    cases b <;> dsimp [time] <;> constructor <;> linarith
  have kL : N.space ×ˢ Icc (-δ) δ ⊆ N.space ×ˢ J := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    exact ⟨hx, by constructor <;> linarith [hr.1, hr.2]⟩
  have hmap (b : Bool) : MapsTo (shift b) (N.space ×ˢ I) (N.space ×ˢ J) := by
    intro z hz
    rw [hshift]
    exact kL ⟨hz.1, htime b hz.2⟩
  have hci : InjOn c (N.space ×ˢ J) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hc.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) heq)
  have aamN (b : Bool) : Function.Injective (shift b) := by
    intro x y hxy
    rw [hshift, hshift] at hxy
    have hfst := congrArg Prod.fst hxy
    have hsnd := congrArg Prod.snd hxy
    dsimp only at hfst hsnd
    apply Prod.ext hfst
    cases b <;> dsimp [time] at hsnd <;> nlinarith
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨KI, hKI, aXA, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨L, hL, hLs, _⟩ := N.bwJ KI hN hKI
  rw [aXA] at hLs
  let d : Bool → E × ℝ → X := fun b => c ∘ shift b
  let Q := R \ c '' (N.space ×ˢ Ioo (-ε) ε)
  refine ⟨d, ?_, ?_⟩
  · intro b x r
    exact congrArg c (hshift b (x, r))
  dsimp only
  intro b
  have dXx : e5 e (d b) (N.space ×ˢ I) := by
    have hf : fF (shift b) L.space :=
      ⟨L, hL, rfl, L.wY (shift b)⟩
    have h := apZ.afH L hL hf (hLs.symm ▸ hmap b)
    exact hLs ▸ h
  have hdi : InjOn (d b) (N.space ×ˢ I) := by
    intro x hx y hy hxy
    exact aamN b (hci (hmap b hx) (hmap b hy) hxy)
  have aamO : Topology.IsEmbedding (fun z : (N.space ×ˢ I : Set (E × ℝ)) => d b z) := by
    let : CompactSpace (N.space ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((N.adC hN).prod isCompact_Icc)
    exact (dXx.continuousOn.domRestrict.isClosedEmbedding
      (fun x y h => Subtype.ext (hdi x.property y.property h))).isEmbedding
  have fqc (z : E × ℝ) : d b z = c (z.1, time b z.2) := congrArg c (hshift b z)
  have hdQ : MapsTo (d b) (N.space ×ˢ I) Q := by
    intro z hz
    rw [fqc]
    refine ⟨interior_subset (lU ⟨hz.1, htime b hz.2⟩), ?_⟩
    rintro ⟨w, hw, heq⟩
    have hwJ : w ∈ N.space ×ˢ J := by
      exact ⟨hw.1, by constructor <;> linarith [hw.2.1, hw.2.2]⟩
    have hzJ : (z.1, time b z.2) ∈ N.space ×ˢ J :=
      kL ⟨hz.1, htime b hz.2⟩
    have hpair : w = (z.1, time b z.2) := hci hwJ hzJ heq
    have ht := congrArg Prod.snd hpair
    dsimp only at ht
    cases b <;> dsimp [time] at ht <;> nlinarith [hz.2.1, hw.2.1, hw.2.2]
  have gQM (x : E) : d b (x, 0) = c (x, if b then ε else -ε) := by
    rw [fqc]
    cases b <;> simp [time]
  have bV4 (z : E × ℝ) (hz : z ∈ N.space ×ˢ I) :
      d b z ∈ c '' (N.space ×ˢ ({if b then ε else -ε} : Set ℝ)) ↔ z.2 = 0 := by
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwt : w.2 = if b then ε else -ε := hw.2
      have hwJ : w ∈ N.space ×ˢ J := by
        refine ⟨hw.1, ?_⟩
        rw [hwt]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
      rw [fqc] at heq
      have hzJ : (z.1, time b z.2) ∈ N.space ×ˢ J :=
        kL ⟨hz.1, htime b hz.2⟩
      have hpair : w = (z.1, time b z.2) := hci hwJ hzJ heq
      have ht := congrArg Prod.snd hpair
      dsimp only at ht
      cases b <;> dsimp [time] at ht hwt <;> nlinarith
    · intro hzero
      refine ⟨(z.1, if b then ε else -ε), ⟨hz.1, rfl⟩, ?_⟩
      rw [fqc, hzero]
      cases b <;> simp [time]
  refine ⟨dXx, aamO, hdQ, gQM, bV4, ?_⟩
  intro η hη bbM
  let u := ε + (δ - ε) * η
  have huε : ε < u := by dsimp [u]; nlinarith
  have huδ : u < δ := by dsimp [u]; nlinarith
  let a := if b then -ε else -u
  let v := if b then u else ε
  have hav : Ioo a v ⊆ Ioo (-δ) δ := by
    intro r hr
    cases b <;> dsimp [a, v] at hr <;> constructor <;> linarith [hr.1, hr.2]
  have hV := aamL hc hδ hopen hav
  have heq : (Subtype.val : Q → X) ⁻¹' (d b '' (N.space ×ˢ Ico 0 η)) =
      (Subtype.val : Q → X) ⁻¹' (c '' (N.space ×ˢ Ioo a v)) := by
    ext x
    constructor
    · rintro ⟨z, hz, heq⟩
      refine ⟨(z.1, time b z.2), ⟨hz.1, ?_⟩, (fqc z).symm.trans heq⟩
      have hlo : ε ≤ ε + (δ - ε) * z.2 := by nlinarith [hz.2.1]
      have hhi : ε + (δ - ε) * z.2 < u := by dsimp [u]; nlinarith [hz.2.2]
      cases b <;> dsimp [time, a, v] <;> constructor <;> linarith
    · rintro ⟨z, hz, heq⟩
      have hnot : ¬(-ε < z.2 ∧ z.2 < ε) := by
        intro ht
        exact x.property.2 ⟨z, ⟨hz.1, ht⟩, heq⟩
      let r := ((if b then z.2 else -z.2) - ε) / (δ - ε)
      have hr : r ∈ Ico 0 η := by
        have hlo : ε ≤ if b then z.2 else -z.2 := by
          cases b
          · dsimp [a, v] at hz ⊢
            by_contra h
            exact hnot ⟨by linarith, hz.2.2⟩
          · dsimp [a, v] at hz ⊢
            by_contra h
            exact hnot ⟨hz.2.1, by linarith⟩
        have hhi : (if b then z.2 else -z.2) < u := by
          cases b <;> dsimp [a, v] at hz ⊢ <;> linarith [hz.2.1, hz.2.2]
        refine ⟨div_nonneg (sub_nonneg.mpr hlo) oT.le, ?_⟩
        apply (div_lt_iff₀ oT).mpr
        dsimp [u] at hhi
        linarith
      have htr : time b r = z.2 := by
        have c8v : δ - ε ≠ 0 := ne_of_gt oT
        cases b <;> dsimp [time, r] <;> field_simp <;> ring
      refine ⟨(z.1, r), ⟨hz.1, hr⟩, ?_⟩
      rw [fqc, htr]
      exact heq
  rw [heq]
  exact hV.preimage continuous_subtype_val
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aapv
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (T P M : SimplicialComplex ℝ E)
    (hT : T.faces.Finite) (hP : P.faces.Finite) (hM : M.faces.Finite)
    (hTP : T.space ⊆ P.space) (hTM : Disjoint T.space M.space)
    {O : Set E} (hO : IsOpen O) (hTO : T.space ⊆ O)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (R r : Bool → Set E)
    (hR : ∀ b, c8 (ℝ × ℝ) (R b) (r b))
    (hRP : ∀ b, R b ⊆ P.space) (hRO : ∀ b, R b ⊆ O)
    (hRM : ∀ b, R b ∩ M.space = r b)
    (mo : ∀ x ∈ R true, 0 ≤ A x) (abH : ∀ x ∈ R false, A x ≤ 0)
    (apm : ∀ b x, x ∈ R b → A x = 0 → x ∈ T.space) :
    ∃ (U : Set E) (F : Bool → E ≃ₜ E),
      IsOpen U ∧ T.space ⊆ U ∧ U ⊆ O ∧ Disjoint U M.space ∧
      (∀ b, (∀ x, x ∉ U → F b x = x) ∧
        EqOn (F b) id M.space ∧ EqOn (F b).symm id M.space ∧
        (∀ x, x ∉ O → F b x = x) ∧ EqOn (F b) id (r b) ∧
        c8 (ℝ × ℝ) (F b '' R b) (r b) ∧
        F b '' R b ⊆ O ∧ (F b '' R b) ∩ M.space = r b ∧
        ∀ x ∈ R b, if b then 0 < A (F b x) else A (F b x) < 0) ∧
      Disjoint (F true '' R true) (F false '' R false) := by
  let U : Set E := O \ M.space
  have hU : IsOpen U := hO.sdiff (M.adC hM).isClosed
  have hTU : T.space ⊆ U := fun x hx =>
    ⟨hTO hx, fun hxM => Set.disjoint_left.mp hTM hx hxM⟩
  have hUM : Disjoint U M.space := Set.disjoint_left.mpr (fun _ hx hxM => hx.2 hxM)
  have hrM (b : Bool) : r b ⊆ M.space := fun _ hx => ((hRM b).symm.subset hx).2
  have hrU (b : Bool) : Disjoint (r b) U :=
    Set.disjoint_left.mpr (fun _ hx hxU => hxU.2 (hrM b hx))
  obtain ⟨F, hF, hdisjoint⟩ := aapp T P hT hP hTP
    hU hTU A hA R r hR hRP hrU mo abH apm
  refine ⟨U, F, hU, hTU, fun _ hx => hx.1, hUM, ?_, hdisjoint⟩
  intro b
  obtain ⟨hfix, a2N, hball, hsign⟩ := hF b
  have kch (x : E) (hx : x ∈ M.space) : F b x = x :=
    hfix x (fun hxU => hxU.2 hx)
  have eYi (x : E) (hx : x ∉ O) : F b x = x :=
    hfix x (fun hxU => hx hxU.1)
  refine ⟨hfix, kch, ?_, eYi, a2N, hball, ?_, ?_, hsign⟩
  · intro x hx
    exact (F b).symm_apply_eq.mpr (kch x hx).symm
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have heq : F b (F b x) = F b x := eYi _ hn
    have hxfx : F b x = x := (F b).injective heq
    exact hn (hxfx.symm ▸ hRO b hx)
  · apply Subset.antisymm
    · rintro y ⟨⟨x, hx, hxy⟩, hyM⟩
      have hxy' : x = y := (F b).injective (hxy.trans (kch y hyM).symm)
      exact (hRM b).subset ⟨hxy' ▸ hx, hyM⟩
    · intro y hy
      exact ⟨⟨y, (hR b).1 hy, a2N hy⟩, hrM b hy⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qWd
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {M W Z L R : Set E} {p₀ p₁ q₀ q₁ : E}
    (hM : c8 (ℝ × ℝ) M ((W ∪ Z) ∪ (L ∪ R)))
    (hW : c8 ℝ W {p₀, p₁})
    (hZ : c8 ℝ Z {q₀, q₁})
    (hL : c8 ℝ L {p₀, q₀})
    (hR : c8 ℝ R {p₁, q₁})
    (hp : p₀ ≠ p₁) (hq : q₀ ≠ q₁) (h₀ : p₀ ≠ q₀) (h₁ : p₁ ≠ q₁)
    (hWZ : Disjoint W Z) (hLR : Disjoint L R)
    (hWL : W ∩ L = {p₀}) (hWR : W ∩ R = {p₁})
    (hZL : Z ∩ L = {q₀}) (hZR : Z ∩ R = {q₁}) :
    ∃ C : Square ≃ₜ M, C.f8 ∧
      (∀ x, (C x : E) ∈ W ↔ (x : ℝ × ℝ).2 = 0) ∧
      (∀ x, (C x : E) ∈ Z ↔ (x : ℝ × ℝ).2 = 1) ∧
      (∀ x, (C x : E) ∈ L ↔ (x : ℝ × ℝ).1 = 0) ∧
      (∀ x, (C x : E) ∈ R ↔ (x : ℝ × ℝ).1 = 1) := by
  classical
  obtain ⟨e₀, he₀, f7C, f7D⟩ := hW.aDH hp
  obtain ⟨e₁, he₁, f7E, f7F⟩ := hZ.aDH hq
  obtain ⟨d₀, hd₀, ezT, fud⟩ := hL.aDH h₀
  obtain ⟨d₁, hd₁, eeT, fue⟩ := hR.aDH h₁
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
      · have hn : (d₁ x : E) ∉ L := fun h => disjoint_left.mp hLR h (d₁ x).property
        simp only [A, hw, hz, if_false, hn, dite_false, (d₁ x).property,
          dite_true, d₁.symm_apply_apply]
  obtain ⟨H, hH, _, hHW, hHZ, hHL, hHR⟩ :=
    Homeomorph.iPC (show (0 : ℝ) < 1 by norm_num)
      e₀ e₁ d₀ d₁ he₀ he₁ hd₀ hd₁ A hA₀ hA₁ hAl hAr hLR
      (f7C.trans ezT.symm) (f7D.trans eeT.symm)
      (f7E.trans fud.symm) (f7F.trans fue.symm)
  let B : Set (ℝ × ℝ) := ((I ×ˢ {0}) ∪ (I ×ˢ {1})) ∪ (({0} ×ˢ I) ∪ ({1} ×ˢ I))
  have bPh : c8 (ℝ × ℝ) Square B := by
    have h := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (0 : ℝ) < 1 by norm_num))
    convert h using 1
    ext x
    simp only [B, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  obtain ⟨C, hC, hCH, _⟩ := bPh.exists_extension hM H hH
  have hw (t : I) : (C ⟨(t, 0), t.property, ⟨le_rfl, zero_le_one⟩⟩ : E) = e₀ t := by
    exact (congrArg Subtype.val (hCH ⟨(t, 0), Or.inl (Or.inl ⟨t.property, rfl⟩)⟩)).trans (hHW t)
  have hz (t : I) : (C ⟨(t, 1), t.property, ⟨zero_le_one, le_rfl⟩⟩ : E) = e₁ t := by
    exact (congrArg Subtype.val (hCH ⟨(t, 1), Or.inl (Or.inr ⟨t.property, rfl⟩)⟩)).trans (hHZ t)
  have hl (t : I) : (C ⟨(0, t), ⟨le_rfl, zero_le_one⟩, t.property⟩ : E) = d₀ t := by
    exact (congrArg Subtype.val (hCH ⟨(0, t), Or.inr (Or.inl ⟨rfl, t.property⟩)⟩)).trans (hHL t)
  have hr (t : I) : (C ⟨(1, t), ⟨zero_le_one, le_rfl⟩, t.property⟩ : E) = d₁ t := by
    exact (congrArg Subtype.val (hCH ⟨(1, t), Or.inr (Or.inr ⟨rfl, t.property⟩)⟩)).trans (hHR t)
  refine ⟨C, hC, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := e₀.surjective ⟨C x, hx⟩
      have he := C.injective (Subtype.ext ((hw t).trans (congrArg Subtype.val ht)))
      exact (congrArg (fun z : Square => (z : ℝ × ℝ).2) he).symm
    · intro hx
      have he : x = ⟨((x : ℝ × ℝ).1, 0), x.property.1, ⟨le_rfl, zero_le_one⟩⟩ :=
        Subtype.ext (Prod.ext rfl hx)
      rw [he]
      exact (hw ⟨_, x.property.1⟩).symm ▸ (e₀ ⟨_, x.property.1⟩).property
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := e₁.surjective ⟨C x, hx⟩
      have he := C.injective (Subtype.ext ((hz t).trans (congrArg Subtype.val ht)))
      exact (congrArg (fun z : Square => (z : ℝ × ℝ).2) he).symm
    · intro hx
      have he : x = ⟨((x : ℝ × ℝ).1, 1), x.property.1, ⟨zero_le_one, le_rfl⟩⟩ :=
        Subtype.ext (Prod.ext rfl hx)
      rw [he]
      exact (hz ⟨_, x.property.1⟩).symm ▸ (e₁ ⟨_, x.property.1⟩).property
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := d₀.surjective ⟨C x, hx⟩
      have he := C.injective (Subtype.ext ((hl t).trans (congrArg Subtype.val ht)))
      exact (congrArg (fun z : Square => (z : ℝ × ℝ).1) he).symm
    · intro hx
      have he : x = ⟨(0, (x : ℝ × ℝ).2), ⟨le_rfl, zero_le_one⟩, x.property.2⟩ :=
        Subtype.ext (Prod.ext hx rfl)
      rw [he]
      exact (hl ⟨_, x.property.2⟩).symm ▸ (d₀ ⟨_, x.property.2⟩).property
  · intro x
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := d₁.surjective ⟨C x, hx⟩
      have he := C.injective (Subtype.ext ((hr t).trans (congrArg Subtype.val ht)))
      exact (congrArg (fun z : Square => (z : ℝ × ℝ).1) he).symm
    · intro hx
      have he : x = ⟨(1, (x : ℝ × ℝ).2), ⟨zero_le_one, le_rfl⟩, x.property.2⟩ :=
        Subtype.ext (Prod.ext hx rfl)
      rw [he]
      exact (hr ⟨_, x.property.2⟩).symm ▸ (d₁ ⟨_, x.property.2⟩).property
end PoincareMT.aY
end
section
open Set Module unitInterval Topology
namespace Geometry.SimplicialComplex
theorem qMv
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (J P P₀ T : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite)
    (hP₀ : P₀.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    {Z : Set E} (hZ : IsClosed Z)
    (iJ : ∀ x : P.space, (x : E) ∈ Z →
      (Subtype.val ⁻¹' P₀.space : Set P.space) ∈ 𝓝 x)
    (height : E →ᵃ[ℝ] ℝ)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P₀.space T.vertices)
    (alO : ∀ t ∈ T.faces, t.card = 2 →
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K K₀ : SimplicialComplex ℝ E)
      (H : aCl J.space P₀.space ε) (A : SimplicialComplex ℝ E),
      K.faces.Finite ∧ K.space = P.space ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      K.n9 (H.map 1) ∧
      (∀ τ v, v ∈ K.vertices →
        (height v < 0 → height (H.map τ v) < 0) ∧
        (0 < height v → 0 < height (H.map τ v))) ∧
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ s ∈ A.faces, s.card ≤ 3) ∧
      (∀ s ∈ A.faces,
        convexHull ℝ (s : Set E) ⊆ P₀.space ∨
          ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
              (convexHull ℝ (t : Set E))) ∧
      Disjoint A.space T.vertices ∧
      (∀ t ∈ T.faces, t.card ≤ 2 →
        (A.space ∩ convexHull ℝ (t : Set E)).Finite) ∧
      {x | x ∈ A.space ∧ ∃ t ∈ T.faces, t.card ≤ 2 ∧
        x ∈ convexHull ℝ (t : Set E)}.Finite ∧
      (∀ τ, EqOn (H.map τ) id Z) ∧
      ∃ U : Set E, IsOpen U ∧ Z ⊆ U ∧ ∀ τ, EqOn (H.map τ) id U := by
  classical
  obtain ⟨R, K, K₀, hR, _, hKR, hKs, brl, aw5, kL,
      H, hH, _, hHZ, hHU, hsign, hpos⟩ :=
    J.aaop P P₀ hJ hP hP₀ hcv
      aGq hPJ cW hZ iJ (fun _ : Unit => T) (fun _ => hT) height hε
  have hK : K.faces.Finite := hR.subset hKR
  let B : Finset (AffineSubspace ℝ E) :=
    hP.toFinset.image (fun s : Finset E => affineSpan ℝ (s : Set E))
  have hB (V : AffineSubspace ℝ E) (hV : V ∈ B) : finrank ℝ V.direction ≤ 2 := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hV
    have hsP := hP.mem_toFinset.mp hs
    exact cUY (P.nonempty_of_mem_faces hsP) (hcard s hsP)
  have hcover (x : E) (hx : x ∈ K.space) : ∃ V ∈ B, x ∈ V := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hKs.subset hx)
    exact ⟨affineSpan ℝ (s : Set E), Finset.mem_image.mpr
      ⟨s, hP.mem_toFinset.mpr hs, rfl⟩, convexHull_subset_affineSpan (s := (s : Set E)) hxs⟩
  have ciH (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 :=
    K.cLB B hB hcover hs
  have hHK : K.n9 (H.map 1) := fun s hs => hH s (hKR hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hHK.afc hinj
  have hA : A.faces.Finite := hHK.apx hinj hK
  have hAs : A.space = H.map 1 '' P.space := by
    rw [hHK.akX, hKs]
  have c7n (s : Finset E) (hs : s ∈ A.faces) : s.card ≤ 3 := by
    rw [hHK.aq0 hinj] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact Finset.card_image_le.trans (ciH t ht)
  have agt (s : Finset E) (hs : s ∈ A.faces) :
      convexHull ℝ (s : Set E) ⊆ P₀.space ∨
        ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E)) := by
    rw [hHK.aq0 hinj] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    by_cases hu₀ : u ∈ K₀.faces
    · left
      have eRZ : u.image (H.map 1) = u := by
        calc
          u.image (H.map 1) = u.image id := by
            apply Finset.image_congr
            intro x hx
            exact H.a4Q 1 x (aw5.subset (K₀.subset_space hu₀ hx))
          _ = u := Finset.image_id
      change convexHull ℝ ((u.image (H.map 1)) : Set E) ⊆ P₀.space
      rw [eRZ]
      exact (K₀.convexHull_subset_space hu₀).trans aw5.subset
    · right
      intro t ht
      simpa only [Finset.coe_image] using hpos () u hu hu₀ t ht
  have auI (t : Finset E) (ht : t ∈ T.faces) (htc : t.card ≤ 2) :
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite := by
    by_cases he : t.card = 2
    · exact alO t ht he
    · have hone : t.card = 1 := by
        have := Finset.card_pos.mpr (T.nonempty_of_mem_faces ht)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      apply (Set.finite_singleton v).subset
      intro x hx
      simpa only [Finset.coe_singleton, convexHull_singleton] using hx.2
  obtain ⟨kO, hfinite⟩ :=
    A.qMu T hA hdim c7n aeu auI agt
  refine ⟨K, K₀, H, A, hK, hKs, ciH, brl, aw5, kL, hHK,
    (fun τ v hv => hsign τ v (hKR hv)),
    hA, hAs, c7n, agt, kO, hfinite, ?_, hHZ, hHU⟩
  let S : Set (Finset E) := {t | t ∈ T.faces ∧ t.card ≤ 2}
  have hS : S.Finite := hT.subset (fun _ ht => ht.1)
  apply (hS.biUnion (fun t ht => hfinite t ht.1 ht.2)).subset
  rintro x ⟨hx, t, ht, htc, hxt⟩
  exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨⟨ht, htc⟩, ⟨hx, hxt⟩⟩⟩
theorem aaoq
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (J P P₀ T : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite)
    (hP₀ : P₀.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    {Z : Set E} (hZ : IsClosed Z)
    (iJ : ∀ x : P.space, (x : E) ∈ Z →
      (Subtype.val ⁻¹' P₀.space : Set P.space) ∈ 𝓝 x)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P₀.space T.vertices)
    (alO : ∀ t ∈ T.faces, t.card = 2 →
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : aCl J.space P₀.space ε) (A : SimplicialComplex ℝ E),
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ s ∈ A.faces, s.card ≤ 3) ∧
      (∀ s ∈ A.faces,
        convexHull ℝ (s : Set E) ⊆ P₀.space ∨
          ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
              (convexHull ℝ (t : Set E))) ∧
      Disjoint A.space T.vertices ∧
      (∀ t ∈ T.faces, t.card ≤ 2 →
        (A.space ∩ convexHull ℝ (t : Set E)).Finite) ∧
      {x | x ∈ A.space ∧ ∃ t ∈ T.faces, t.card ≤ 2 ∧
        x ∈ convexHull ℝ (t : Set E)}.Finite ∧
      (∀ τ, EqOn (H.map τ) id Z) ∧
      ∃ U : Set E, IsOpen U ∧ Z ⊆ U ∧ ∀ τ, EqOn (H.map τ) id U := by
  obtain ⟨K, K₀, H, A, _, _, _, _, _, _, _, _, hA⟩ :=
    qMv hdim J P P₀ T
      hJ hP hP₀ hT hcv aGq hPJ cW hZ iJ 0 hcard aeu alO hε
  exact ⟨H, A, hA⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aaoj
    {X ι κ : Type*} [Qd X]
    {e : ι → Qc X V3} {d : κ → Qc X V3}
    {Q : Set X} (hQ : j3 e Q)
    (hcover : ∀ x, ∃ j, x ∈ (d j).source)
    (lV : ∀ i j, (d i).symm.trans (d j) ∈ jz V3)
    (apo : ∀ i j, (e i).symm.trans (d j) ∈ jz V3) :
    j3 d Q := by
  refine ⟨hcover,lV,hQ.closed,?_⟩
  intro x hx
  obtain ⟨ell,v,B,hv,hxB,hzero,hB,kF⟩ := hQ.halfspace x hx
  refine ⟨ell,v,B,hv,hxB,hzero,?_,kF⟩
  intro j
  exact OpenPartialHomeomorph.aaok e hQ.compatible hQ.cover
    (d j) B (fun i => apo i j) hB
theorem j3.gQJ
    {X ι : Type*} [Qd X]
    {e : ι → Qc X V3} {Q : Set X}
    (hQ : j3 e Q) (F : X ≃ₜ X)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) : j3 e (F '' Q) := by
  have h := hQ.df5 F.symm
  rw [←F.image_eq_preimage_symm] at h
  apply h.aaoj hQ.cover hQ.compatible
  intro i j
  convert hF i j using 1
  apply OpenPartialHomeomorph.ext
  · intro z; rfl
  · intro z; rfl
  · ext z
    simp [Homeomorph.transOpenPartialHomeomorph]
end PoincareMT.aY
end
section
open Set Geometry Filter Module
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
theorem kfm
    (P : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (hbound : ∀ a ∈ P.faces, a.card ≤ 3)
    {a : Finset V3} (ha : a ∈ P.faces) {w : V3}
    (hwa : w ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
    (A : V3 →ᵃ[ℝ] ℝ) (ara : A w = 0) (hne : ∃ v ∈ a, A v ≠ 0)
    (aj9 : ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q))) :
    ∃ u v : V3, u ≠ w ∧ v ≠ w ∧
      segment ℝ w u ∩ segment ℝ w v = {w} ∧
      ∀ᶠ x in 𝓝 w, x ∈ P.space ∩ {y | A y = 0} ↔
        x ∈ segment ℝ w u ∪ segment ℝ w v := by
  classical
  have hac := hbound a ha
  have hapos := Finset.card_pos.mpr (P.nonempty_of_mem_faces ha)
  have bTa : a.card ≠ 1 := by
    intro h
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    have hwv : w = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hwa
    obtain ⟨v', hv', aom⟩ := hne
    have hv'v := Finset.mem_singleton.mp hv'
    exact aom (hv'v.trans hwv.symm ▸ ara)
  have adi : ∃ u v : V3, u ≠ w ∧ v ≠ w ∧
      segment ℝ w u ∩ segment ℝ w v = {w} ∧
      ∀ᶠ x in 𝓝 w, x ∈ P.space ∩ {y | A y = 0} ↔
        x ∈ segment ℝ w u ∪ segment ℝ w v := by
    by_cases ha2 : a.card = 2
    · obtain ⟨d, q, hd, hdP, hwd, hopen⟩ := aj9
      obtain ⟨b, c, hbc, hset⟩ := ncard_eq_two.mp
        (P.gQ8 hP hbound ha ha2 hwa hd hdP hwd hopen)
      have hb : b ∈ P.faces ∧ b.card = 3 ∧ a ⊆ b := by
        change b ∈ {b | b ∈ P.faces ∧ b.card = 3 ∧ a ⊆ b}
        rw [hset]
        exact Or.inl rfl
      have hc : c ∈ P.faces ∧ c.card = 3 ∧ a ⊆ c := by
        change c ∈ {b | b ∈ P.faces ∧ b.card = 3 ∧ a ⊆ b}
        rw [hset]
        exact Or.inr rfl
      have aJ2 (z : Finset V3) (hz : z ∈ P.faces) (haz : a ⊆ z) : z ⊆ b ∨ z ⊆ c := by
        have nW := Finset.card_le_card haz
        have j4 := hbound z hz
        by_cases hz2 : z.card = 2
        · have he : a = z := Finset.eq_of_subset_of_card_le haz (by omega)
          exact Or.inl (he ▸ hb.2.2)
        · have hmem : z ∈ {b | b ∈ P.faces ∧ b.card = 3 ∧ a ⊆ b} := ⟨hz, by omega, haz⟩
          rw [hset] at hmem
          exact hmem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
            (fun h => Or.inr (h ▸ Finset.Subset.rfl))
      exact P.aaxM hP ha ha2 hb.1 hc.1 hb.2.1 hc.2.1
        hb.2.2 hc.2.2 hbc aJ2 A hwa ara hne
    · exact P.aax8 hP hbound
        (by simp) ha (by omega) A hwa ara hne
  exact adi
theorem aaoO
    (P J T G : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (hbound : ∀ a ∈ P.faces, a.card ≤ 3)
    (a5d : ∀ w ∈ P.space, w ∈ interior J.space →
      ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
        w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)))
    {t : Finset V3} (ht : t ∈ T.faces) (ht3 : t.card = 3)
    (hG : G.faces.Finite) (hGs : G.space = P.space ∩ convexHull ℝ (t : Set V3))
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    {Z : Set V3}
    (hpos : ∀ a ∈ P.faces, convexHull ℝ (a : Set V3) ⊆ Z ∨
      affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ ∨
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
        (convexHull ℝ (t : Set V3)))
    {w : V3} (hwG : w ∈ G.vertices) (hwJ : w ∈ interior J.space) (hwZ : w ∉ Z)
    (hwt : w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) :
    (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2 := by
  classical
  let V := affineSpan ℝ (t : Set V3)
  have ds6 : finrank ℝ V.direction = 2 := T.bzb ht ht3
  have hwV : w ∈ V := convexHull_subset_affineSpan _ (intrinsicInterior_subset hwt)
  have eBA : V ≠ ⊤ := by
    intro h
    rw [h, AffineSubspace.direction_top, finrank_top] at ds6
    norm_num at ds6
  obtain ⟨A, _, hAV⟩ := V.f5Z (by simp) ds6 ⟨w, hwV⟩
  have ara : A w = 0 := (hAV w).mpr hwV
  have hwP : w ∈ P.space := (hGs.subset (G.vertices_subset_space hwG)).1
  obtain ⟨a, ha, hwa⟩ := P.aYl hP hwP
  have hspan : affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ := by
    rcases hpos a ha with cW | hspan | hdisj
    · exact False.elim (hwZ (cW (intrinsicInterior_subset hwa)))
    · exact hspan
    · exact False.elim (disjoint_left.mp hdisj hwa (intrinsicInterior_subset hwt))
  have hne : ∃ v ∈ a, A v ≠ 0 := V.kcb
    eBA A hAV (subset_affineSpan ℝ _) hspan
  have adi := P.kfm hP hbound ha hwa
    A ara hne (a5d w hwP hwJ)
  obtain ⟨u, v, hu, hv, hinter, adi⟩ := adi
  have htarget : ∀ᶠ x in 𝓝 w, x ∈ convexHull ℝ (t : Set V3) ↔ A x = 0 := by
    filter_upwards [Set.fsL hwt] with x hx
    rw [affineSpan_convexHull] at hx
    exact hx.trans (hAV x).symm
  apply G.f7q hG hGc hwG hu hv hinter.subset
  filter_upwards [adi, htarget] with x hx hxt
  rw [hGs, mem_inter_iff, hxt]
  exact hx
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
theorem qUZ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ a ∈ K.faces, a.card ≤ 2) {p : E} (hp : p ∈ K.vertices)
    (hcount : (K.aaQ {p}).vertices.ncard = 2) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧
      segment ℝ p u ∩ segment ℝ p v ⊆ {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ K.space ↔ x ∈ segment ℝ p u ∪ segment ℝ p v := by
  obtain ⟨u, v, huv, hset⟩ := ncard_eq_two.mp hcount
  have hu : u ∈ (K.aaQ {p}).vertices := hset.symm ▸ Or.inl rfl
  have hv : v ∈ (K.aaQ {p}).vertices := hset.symm ▸ Or.inr rfl
  have hpu : p ≠ u := by simpa using hu.2.1
  have hpv : p ≠ v := by simpa using hv.2.1
  have huf : ({p, u} : Finset E) ∈ K.faces := by
    simpa only [Finset.union_singleton, Finset.pair_comm] using hu.2.2
  have hvf : ({p, v} : Finset E) ∈ K.faces := by
    simpa only [Finset.union_singleton, Finset.pair_comm] using hv.2.2
  have huK : segment ℝ p u ⊆ K.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space huf
  have hvK : segment ℝ p v ⊆ K.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using K.convexHull_subset_space hvf
  refine ⟨u, v, hpu.symm, hpv.symm, ?_, ?_⟩
  · have heq : ({p, u} : Set E) ∩ {p, v} = {p} := by
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      aesop
    have h := K.inter_subset_convexHull huf hvf
    simpa only [Finset.coe_pair, convexHull_pair, heq, convexHull_singleton] using h
  · obtain ⟨r, hr, ab8⟩ := K.b3e hK hp
    filter_upwards [Metric.ball_mem_nhds p hr] with x apn
    constructor
    · intro hx
      by_cases hxp : x = p
      · exact Or.inl (hxp.symm ▸ left_mem_segment ℝ p u)
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp (ab8 ⟨hx, apn⟩)
      have hle := hbound (insert p a) ha.2
      have hne : (insert p a).Nonempty := Finset.insert_nonempty _ _
      have hc : (insert p a).card = 2 := by
        have hpos := Finset.card_pos.mpr hne
        have hnot : (insert p a).card ≠ 1 := by
          intro hc
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
          have hpz : p = z := by simpa only [hz, Finset.mem_singleton] using
            (Finset.mem_insert_self p a)
          apply hxp
          have hh := convexHull_mono (Finset.subset_insert p a) hxa
          simpa only [hz, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff,
            ← hpz] using hh
        omega
      obtain ⟨w, hw, hwa⟩ := Finset.exists_eq_insert_iff.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self p a), by simp [hc]⟩
      have hwp : w ≠ p := by simpa using hw
      have cEo : ({p, w} : Finset E) ∈ K.faces := by
        simpa only [← hwa, Finset.pair_comm] using ha.2
      have iNY : w ∈ (K.aaQ {p}).vertices :=
        ⟨K.down_closed cEo (by simp) (Finset.singleton_nonempty w),
          by simpa using hwp.symm,
          by simpa only [Finset.union_singleton, Finset.pair_comm] using cEo⟩
      have aPP : x ∈ segment ℝ p w := by
        have hh := convexHull_mono (Finset.subset_insert p a) hxa
        simpa only [← hwa, Finset.coe_pair, convexHull_pair, segment_symm] using hh
      rcases hset.subset iNY with rfl | rfl
      · exact Or.inl aPP
      · exact Or.inr aPP
    · exact fun hx => hx.elim (fun h => huK h) (fun h => hvK h)
end Geometry.SimplicialComplex
namespace Set
open Geometry
theorem c8.kfp
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {d rim : Set E} (hd : c8 ℝ d rim) {p : E} (hp : p ∈ d \ rim) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧
      segment ℝ p u ∩ segment ℝ p v ⊆ {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ d ↔ x ∈ segment ℝ p u ∪ segment ℝ p v := by
  classical
  obtain ⟨_, C, _, _, _, e, he, fq⟩ := hd
  obtain ⟨f, ⟨K, hK, hKs, hfK⟩, hef⟩ := he.symm
  let z : ℝ := e ⟨p, hp.1⟩
  have hzC : z ∈ C := (e ⟨p, hp.1⟩).property
  have hzint : z ∈ interior C := by
    by_contra hn
    exact hp.2 ((fq ⟨p, hp.1⟩).mpr ⟨subset_closure hzC, hn⟩)
  have hfz : f z = p := by rw [← hef, e.symm_apply_apply]
  have hfi : InjOn f C := by
    intro x hx y hy hxy
    rw [← hef ⟨x, hx⟩, ← hef ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
  have hfs : f '' C = d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e.symm ⟨x, hx⟩).property
    · intro x hx
      exact ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property, by rw [← hef, e.symm_apply_apply]⟩
  obtain ⟨R, hR, hRK, hzR⟩ := K.e1E hK {z}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKs] using hzC)
  have hRs : R.space = C := hRK.aaN.trans hKs
  have hzv : z ∈ R.vertices := hzR (by simp)
  have hfR : R.n9 f := hRK.a50 hfK
  have dtK : InjOn f R.space := hRs ▸ hfi
  let M := hfR.afc dtK
  have hM : M.faces.Finite := hfR.apx dtK hR
  have hMs : M.space = d := by rw [hfR.akX dtK, hRs, hfs]
  have hpM : p ∈ M.vertices := by
    change {p} ∈ M.faces
    have hh := (hfR.aNm dtK (R.subset_space hzv)).mpr hzv
    simpa only [Finset.image_singleton, hfz] using hh
  have hbound : ∀ a ∈ M.faces, a.card ≤ 2 := by
    intro a ha
    rw [hfR.aq0 dtK] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hh := (R.indep hb).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    exact Finset.card_image_le.trans (by simpa using hh)
  have fCV : (R.aaQ {z}).vertices.ncard = 2 :=
    R.coY hR hzv (by simp)
      ⟨z, by simp, by simpa only [hRs] using hzint⟩
  have iPo : (M.aaQ {p}).vertices.ncard = 2 := by
    have hh := hfR.bYK dtK hzv
    simpa only [Finset.image_singleton, hfz] using hh.trans fCV
  obtain ⟨u, v, hu, hv, hinter, hlocal⟩ :=
    M.qUZ hM hbound hpM iPo
  exact ⟨u, v, hu, hv, hinter, by simpa only [hMs] using hlocal⟩
end Set
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
theorem aaL8
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (hcount : ((K.link 0).space ∩ {x | L x = 0}).ncard = 2) :
    ∃ u v : E, u ≠ 0 ∧ v ≠ 0 ∧
      segment ℝ 0 u ∩ segment ℝ 0 v ⊆ {0} ∧
      ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {y | L y = 0} ↔
        x ∈ segment ℝ 0 u ∪ segment ℝ 0 v := by
  obtain ⟨u, v, huv, hset⟩ := ncard_eq_two.mp hcount
  have hu : u ∈ (K.link 0).space ∩ {x | L x = 0} := hset.symm ▸ Or.inl rfl
  have hv : v ∈ (K.link 0).space ∩ {x | L x = 0} := hset.symm ▸ Or.inr rfl
  have hu0 : u ≠ 0 := fun h => K.fsN (h ▸ hu.1)
  have hv0 : v ≠ 0 := fun h => K.fsN (h ▸ hv.1)
  have aDQ (w : E) (hw : w ∈ (K.link 0).space) (hwL : L w = 0) :
      segment ℝ 0 w ⊆ K.space ∩ {x | L x = 0} := by
    obtain ⟨s, hs, hws⟩ := mem_space_iff.mp hw
    have hz : (0 : E) ∈ convexHull ℝ ((insert 0 s : Finset E) : Set E) :=
      subset_convexHull ℝ _ (Finset.mem_insert_self _ _)
    have hw' : w ∈ convexHull ℝ ((insert 0 s : Finset E) : Set E) :=
      convexHull_mono (Finset.subset_insert _ _) hws
    have hsub := (convex_convexHull ℝ ((insert 0 s : Finset E) : Set E)).segment_subset hz hw'
    have oW : Convex ℝ {x | L x = 0} := (convex_singleton (0 : ℝ)).linear_preimage L
    intro x hx
    exact ⟨K.convexHull_subset_space hs.2.2 (hsub hx),
      oW.segment_subset (map_zero L) hwL hx⟩
  refine ⟨u, v, hu0, hv0, ?_, ?_⟩
  · rintro x ⟨hxu, hxv⟩
    by_cases hx0 : x = 0
    · exact hx0
    · exact (huv (K.ciF hu.1 hv.1
        ((NormedSpace.iPm hxu hx0).symm.trans
          (NormedSpace.iPm hxv hx0)))).elim
  · obtain ⟨ε, hε, hball⟩ := K.b3e hK hzero
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with x apn
    constructor
    · rintro ⟨hxK, hxL⟩
      by_cases hx0 : x = 0
      · exact Or.inl (hx0.symm ▸ left_mem_segment ℝ 0 u)
      obtain ⟨w, hw, r, hr, hxr⟩ := dts (hball ⟨hxK, apn⟩) hx0
      have hwL : L w = 0 := by
        change L x = 0 at hxL
        rw [hxr, map_smul, smul_eq_mul] at hxL
        exact (mul_eq_zero.mp hxL).resolve_left hr.1.ne'
      have aPP : x ∈ segment ℝ 0 w := hxr.symm ▸
        (convex_segment (0 : E) w).smul_mem_of_zero_mem
          (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w) ⟨hr.1.le, hr.2⟩
      have hwm : w ∈ ({u, v} : Set E) := hset ▸ And.intro hw hwL
      rcases hwm with rfl | rfl
      · exact Or.inl aPP
      · exact Or.inr aPP
    · intro hx
      exact hx.elim (fun h => aDQ u hu.1 hu.2 h) (fun h => aDQ v hv.1 hv.2 h)
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
namespace AffineMap
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
theorem aaMC
    (A : E →ᵃ[ℝ] ℝ) (s : Finset E) {a : E}
    (hs : ∀ v ∈ s, A v = 0) (ha : A a ≠ 0) :
    convexHull ℝ ((insert a s : Finset E) : Set E) ∩ {x | A x = 0} =
      convexHull ℝ (s : Set E) := by
  classical
  have hapos (B : E →ᵃ[ℝ] ℝ) (hB : ∀ v ∈ s, B v = 0) (haB : 0 < B a)
      {x : E} (hx : x ∈ convexHull ℝ ((insert a s : Finset E) : Set E))
      (hxB : B x = 0) : x ∈ convexHull ℝ (s : Set E) := by
    have hn (v : E) (hv : v ∈ insert a s) : 0 ≤ B v := by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact haB.le
      · rw [hB v hv]
    have h := (insert a s).ciY B hn hx hxB
    apply convexHull_mono (s := ((insert a s : Finset E) : Set E) ∩ {v | B v = 0}) _ h
    rintro v ⟨hv, hvB⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact False.elim (haB.ne' hvB)
    · exact hv
  apply Subset.antisymm
  · rintro x ⟨hx, hxA⟩
    change A x = 0 at hxA
    rcases lt_or_gt_of_ne ha with han | hap
    · exact hapos (-A) (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hs)
        (neg_pos.mpr han) hx (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hxA)
    · exact hapos A hs hap hx hxA
  · intro x hx
    exact ⟨convexHull_mono (Finset.subset_insert a s) hx,
      convexHull_min hs ((convex_singleton (0 : ℝ)).affine_preimage A) hx⟩
end AffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem aaMD
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3) {s : Finset E}
    (hs : s ∈ K.faces) (hs2 : s.card = 2) {p : E}
    (hps : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {d rim : Set E} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space))
    (A : E →ᵃ[ℝ] ℝ) (hsA : ∀ v ∈ s, A v = 0)
    (hneg : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ a b : E, a ∉ s ∧ b ∉ s ∧ insert a s ∈ K.faces ∧ insert b s ∈ K.faces ∧
      A a < 0 ∧ 0 < A b ∧
      ∀ᶠ x in 𝓝 p, x ∈ K.space ↔
        x ∈ convexHull ℝ ((insert a s : Finset E) : Set E) ∪
          convexHull ℝ ((insert b s : Finset E) : Set E) := by
  obtain ⟨t, r, htr, hset⟩ := ncard_eq_two.mp
    (K.gQ8 hK hbound hs hs2 hps hd hdK hpd hopen)
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t :=
    hset.symm.subset (Or.inl rfl)
  have hr : r ∈ K.faces ∧ r.card = 3 ∧ s ⊆ r :=
    hset.symm.subset (Or.inr rfl)
  have aJ2 (z : Finset E) (hz : z ∈ K.faces) (hsz : s ⊆ z) : z ⊆ t ∨ z ⊆ r := by
    have hlo := Finset.card_le_card hsz
    have hhi := hbound z hz
    by_cases hz2 : z.card = 2
    · have he : s = z := Finset.eq_of_subset_of_card_le hsz (by omega)
      exact Or.inl (he ▸ ht.2.2)
    · have hm : z ∈ {z | z ∈ K.faces ∧ z.card = 3 ∧ s ⊆ z} := ⟨hz, by omega, hsz⟩
      rw [hset] at hm
      exact hm.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
        (fun h => Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨U, hU, hpU, hlocal⟩ := K.dXP
    hK hs ht.1 hr.1 aJ2 hps
  obtain ⟨a, has, hat⟩ := Finset.exists_eq_insert_iff.mpr ⟨ht.2.2, by omega⟩
  obtain ⟨b, hbs, hbr⟩ := Finset.exists_eq_insert_iff.mpr ⟨hr.2.2, by omega⟩
  have hstrict (B : E →ᵃ[ℝ] ℝ) (hBs : ∀ v ∈ s, B v = 0)
      (am1 : p ∈ closure (K.space ∩ {x | 0 < B x})) : 0 < B a ∨ 0 < B b := by
    obtain ⟨x, hxU, hxK, hxB⟩ := mem_closure_iff.mp am1 U hU hpU
    change 0 < B x at hxB
    by_contra! h
    have atw (v : E) (hv : B v ≤ 0) :
        convexHull ℝ ((insert v s : Finset E) : Set E) ⊆ {y | B y ≤ 0} := by
      apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage B)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hv
      · exact (hBs z hz).le
    have hx := (hlocal x hxU).mp hxK
    rw [← hat, ← hbr] at hx
    exact hxB.not_ge (hx.elim (fun hx => atw a h.1 hx) (fun hx => atw b h.2 hx))
  have mo := hstrict A hsA hpos
  have abH : A a < 0 ∨ A b < 0 := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      hstrict (-A) (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hsA)
        (by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using hneg)
  have bbJ : ∀ᶠ x in 𝓝 p, x ∈ K.space ↔
      x ∈ convexHull ℝ ((insert a s : Finset E) : Set E) ∪
        convexHull ℝ ((insert b s : Finset E) : Set E) := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    simpa only [hat, hbr] using hlocal x hx
  rcases abH with ha | hb
  · exact ⟨a, b, has, hbs, hat.symm ▸ ht.1, hbr.symm ▸ hr.1, ha,
      mo.resolve_left (not_lt_of_ge ha.le), bbJ⟩
  · refine ⟨b, a, hbs, has, hbr.symm ▸ hr.1, hat.symm ▸ ht.1, hb,
      mo.resolve_right (not_lt_of_ge hb.le), ?_⟩
    simpa only [union_comm] using bbJ
theorem aaME
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3) {s : Finset E}
    (hs : s ∈ K.faces) (hs2 : s.card = 2) {p : E}
    (hps : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {d rim : Set E} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space))
    (A : E →ᵃ[ℝ] ℝ) (hsA : ∀ v ∈ s, A v = 0)
    (hneg : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x}))
    (f : E ≃ₜ E) (hf : K.n9 f)
    (hfix : EqOn f id (convexHull ℝ (s : Set E)))
    (dUT : ∀ w ∈ K.vertices, 0 < A w → 0 < A (f w))
    (ft9 : ∀ w ∈ K.vertices, A w < 0 → A (f w) < 0) :
    ∀ᶠ x in 𝓝 p, x ∈ f '' K.space ∩ {y | A y = 0} ↔
      x ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨a, b, _, _, haK, hbK, haA, hbA, hlocal⟩ :=
    K.aaMD hK hbound hs hs2 hps hd hdK hpd hopen
      A hsA hneg hpos
  have adi (v : E) (hvK : insert v s ∈ K.faces) (hvA : A (f v) ≠ 0)
      {x : E} (hx : x ∈ convexHull ℝ ((insert v s : Finset E) : Set E))
      (hxA : A (f x) = 0) : f x ∈ convexHull ℝ (s : Set E) := by
    obtain ⟨F, hF⟩ := hf (insert v s) hvK
    let C := A.comp F.toAffineMap
    have hCv : C v ≠ 0 := by
      change A (F v) ≠ 0
      rw [← hF (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))]
      exact hvA
    have hCs (w : E) (hw : w ∈ s) : C w = 0 := by
      change A (F w) = 0
      rw [← hF (subset_convexHull ℝ _ (Finset.mem_insert_of_mem hw)),
        hfix (subset_convexHull ℝ _ hw)]
      exact hsA w hw
    have hxC : C x = 0 := by change A (F x) = 0; rw [← hF hx]; exact hxA
    have brx := (C.aaMC s hCs hCv).subset ⟨hx, hxC⟩
    rw [hfix brx]
    exact brx
  have bM6 : f p = p := hfix (intrinsicInterior_subset hps)
  have hc : Tendsto f.symm (𝓝 p) (𝓝 p) := by
    have kfq : f.symm p = p := f.injective ((f.apply_symm_apply p).trans bM6.symm)
    simpa only [kfq] using f.symm.continuous.tendsto p
  filter_upwards [hc.eventually hlocal] with x hx
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hyA⟩
    rw [f.symm_apply_apply] at hx
    rcases hx.mp hy with hya | hyb
    · exact adi a haK (ft9 a (K.ala haK (by simp)) haA).ne hya hyA
    · exact adi b hbK (dUT b (K.ala hbK (by simp)) hbA).ne' hyb hyA
  · intro brx
    refine ⟨⟨x, K.convexHull_subset_space hs brx, hfix brx⟩, ?_⟩
    exact convexHull_min hsA ((convex_singleton (0 : ℝ)).affine_preimage A) brx
theorem aaMk
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (hG : G.faces.Finite) (a1t : ∀ t ∈ G.faces, t.card ≤ 2)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2) {p : E}
    (hpG : p ∈ G.vertices)
    (hps : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {d rim : Set E} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space))
    (A : E →ᵃ[ℝ] ℝ) (hsA : ∀ v ∈ s, A v = 0)
    (hneg : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x}))
    (f : E ≃ₜ E) (hf : K.n9 f)
    (hfix : EqOn f id (convexHull ℝ (s : Set E)))
    (dUT : ∀ w ∈ K.vertices, 0 < A w → 0 < A (f w))
    (ft9 : ∀ w ∈ K.vertices, A w < 0 → A (f w) < 0)
    (clx : ∀ᶠ x in 𝓝 p,
      x ∈ G.space ↔ x ∈ f '' K.space ∩ {y | A y = 0}) :
    (G.lJ.pZ.neighborSet ⟨p, hpG⟩).ncard = 2 := by
  have adi := K.aaME hK hbound hs hs2 hps
    hd hdK hpd hopen A hsA hneg hpos f hf hfix dUT ft9
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
  have b7h : p ∈ segment ℝ a b := by
    simpa only [Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hps
  have hpne (w : E) (hw : w ∈ ({a, b} : Finset E)) : w ≠ p := by
    intro h
    have kZ : ({w} : Finset E) ⊂ {a, b} := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hw, ?_⟩
      intro heq
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_pair hab] at hc
      omega
    have cW := (K.indep hs).bGV kZ
      (show p ∈ convexHull ℝ (({w} : Finset E) : Set E) by simpa using h.symm)
    rw [← intrinsicClosure_sdiff_intrinsicInterior] at cW
    exact cW.2 hps
  have hbt : Wbtw ℝ a p b := mem_segment_iff_wbtw.mp b7h
  have hsplit : segment ℝ p a ∪ segment ℝ p b = segment ℝ a b := by
    rw [segment_symm ℝ p a, hbt.iMu]
  apply G.f7q hG a1t hpG
    (hpne a (by simp)) (hpne b (by simp))
    (by rw [segment_symm ℝ p a, hbt.mK2])
  filter_upwards [clx, adi] with x hx hsx
  rw [hsplit]
  exact hx.trans (by simpa only [Finset.coe_pair, convexHull_pair] using hsx)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.kcB
    {C : Set E} {e : C ≃ₜ C} (he : e.f8) (hC : IsClosed C)
    (hfix : ∀ x : C, (x : E) ∈ frontier C → e x = x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) :
    fF (e.aY7 hC hfix : E → E) J.space := by
  classical
  let G := e.aY7 hC hfix
  obtain ⟨f, ⟨K, hK, hKC, hfK⟩, hfe⟩ := he
  have hGf (x : E) (hx : x ∈ C) : G x = f x :=
    (e.bBo hC hfix hx).trans (hfe ⟨x, hx⟩)
  have aaxh : EqOn (G : E → E) id Cᶜ :=
    fun _ hx => e.b7E hC hfix hx
  have kdu : EqOn (G : E → E) id (closure Cᶜ) :=
    aaxh.closure G.continuous continuous_id
  let : Fintype K.faces := hK.fintype
  choose H hH using fun t : K.faces =>
    t.val.cLO (K.indep t.property)
  let ccW := Finset.univ.biUnion H
  let N := hJ.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRJ, _, hRH⟩ :=
    J.bNi hJ hN ccW
  refine ⟨R, hR, hRJ.aaN, ?_⟩
  intro s hs
  have hsne := R.nonempty_of_mem_faces hs
  let y := s.centroid ℝ id
  have hy : y ∈ convexHull ℝ (s : Set E) := s.centroid_mem_convexHull hsne
  have aRQ (t : K.faces) (A : E →ᵃ[ℝ] ℝ) (hA : A ∈ H t) :
      (∀ x ∈ convexHull ℝ (s : Set E), A x ≤ 0) ∨
      (∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ A x) :=
    hRH A (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hA⟩) s hs
  by_cases hyC : y ∈ C
  · have hyK : y ∈ K.space := hKC.symm ▸ hyC
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp hyK
    let t' : K.faces := ⟨t, ht⟩
    have hytH : ∀ A ∈ H t', A y ≤ 0 := by
      rwa [hH t'] at hyt
    have aor : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro x hx
      rw [hH t']
      intro A hA
      have kH := (aRQ t' A hA).imp
        (fun h v hv => h v (subset_convexHull ℝ _ hv))
        (fun h v hv => h v (subset_convexHull ℝ _ hv))
      exact s.fs8 hsne A kH (hytH A hA) x hx
    obtain ⟨a, ha⟩ := hfK t ht
    refine ⟨a, fun x hx => ?_⟩
    have hxC : x ∈ C := hKC ▸ K.convexHull_subset_space ht (aor hx)
    exact (hGf x hxC).trans (ha (aor hx))
  · have mo (t : K.faces) :
        ∃ A ∈ H t, 0 < A y ∧ ∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ A x := by
      have hnot : ¬∀ A ∈ H t, A y ≤ 0 := by
        intro hall
        apply hyC
        apply hKC.subset
        apply K.convexHull_subset_space t.property
        rw [hH t]
        exact hall
      push Not at hnot
      obtain ⟨A, hA, hAy⟩ := hnot
      rcases aRQ t A hA with hneg | hpos
      · exact False.elim ((not_le.mpr hAy) (hneg y hy))
      · exact ⟨A, hA, hAy, hpos⟩
    refine ⟨ContinuousAffineMap.id ℝ E, fun x hx => ?_⟩
    have acW : openSegment ℝ x y ⊆ Cᶜ := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩ hzC
      have hzK : a • x + b • y ∈ K.space := hKC.symm ▸ hzC
      obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hzK
      let t' : K.faces := ⟨t, ht⟩
      obtain ⟨A, hA, hAy, hAx⟩ := mo t'
      have atw : A (a • x + b • y) ≤ 0 := by
        rw [hH t'] at hzt
        exact hzt A hA
      have hpos : 0 < A (a • x + b • y) := by
        rw [Convex.combo_affine_apply hab]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hAx x hx))
          (mul_pos hb hAy)
      exact (not_le.mpr hpos) atw
    exact kdu (closure_mono acW
      (segment_subset_closure_openSegment (left_mem_segment ℝ x y)))
end Homeomorph
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aaIH
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] ℝ) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ,0 < t → u ≠ t • v) (hAu : A u = 0) (hAv : A v = 0) :
    ∃ (ell : E →L[ℝ] ℝ) (w : E),ell u < 0 ∧ ell v = 1 ∧ ell w = 1 ∧
      A w = 0 ∧ ∃ H : E ≃ₜ E,
        H.toOpenPartialHomeomorph ∈ jz E ∧ H 0 = 0 ∧
        (∀ x,A (H x) = A x) ∧
        (∀ t : ℝ,0 ≤ t → H (t • u) = (t * ell u) • w) ∧
        ∀ t : ℝ,0 ≤ t → H (t • v) = t • w := by
  obtain ⟨ell,dtG,b5D⟩ := ContinuousLinearMap.qTW hu hv hne
  let a : E := (ell u)⁻¹ • u - v
  have ha : ell a = 0 := by
    simp [a,b5D,inv_mul_cancel₀ dtG.ne]
  have hAa : A a = 0 := by simp [a,hAu,hAv]
  obtain ⟨H,apQ,hH,_,_⟩ := ell.mKg a 0 ha (map_zero _)
  refine ⟨ell,v,dtG,b5D,b5D,hAv,H,apQ,?_,?_,?_,?_⟩
  · simp [hH]
  · intro x
    simp [hH,hAa]
  · intro t ht
    have hs : ell (t • u) ≤ 0 := by
      simpa only [map_smul,smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ht dtG.le
    rw [hH,min_eq_left hs,smul_zero,sub_zero]
    simp only [map_smul,smul_eq_mul]
    change t • u - (t * ell u) • ((ell u)⁻¹ • u - v) = (t * ell u) • v
    rw [smul_sub,smul_smul,mul_assoc,mul_inv_cancel₀ dtG.ne,mul_one]
    abel
  · intro t ht
    have hs : 0 ≤ ell (t • v) := by simpa [b5D] using ht
    rw [hH,min_eq_right hs,zero_smul,sub_zero,smul_zero,sub_zero]
theorem aaII
    (A : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    {w : Fin 3 → ℝ} (hw : w ≠ 0) (hAw : A w = 0) :
    ∃ (psi : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (u v : Fin 3 → ℝ),
      A u = 0 ∧ psi u = 1 ∧ A v = 1 ∧ psi v = 0 ∧
      ∀ x,A x = 0 ∧ psi x = 0 ↔ ∃ t : ℝ,x = t • w := by
  let W : Submodule ℝ (Fin 3 → ℝ) := ℝ ∙ w
  have hW : Module.finrank ℝ W = 1 := finrank_span_singleton hw
  have hker : Module.finrank ℝ A.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hA
    have hd : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    omega
  have hWA : W ≤ A.ker := Submodule.span_le.mpr (singleton_subset_iff.mpr hAw)
  have hnot : ¬A.ker ≤ W := by
    intro h
    have hh := Submodule.finrank_mono h
    rw [hW,hker] at hh
    omega
  obtain ⟨u,huA,huW⟩ := Set.not_subset.mp hnot
  obtain ⟨phi,jw,aaIJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem huW inferInstance
  have aaIK : phi w = 0 := by
    have hh : phi w ∈ W.map phi := ⟨w,Submodule.mem_span_singleton_self w,rfl⟩
    rw [aaIJ] at hh
    exact hh
  let psi : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (phi u)⁻¹ • phi
  have hpu : psi u = 1 := by simp [psi,inv_mul_cancel₀ jw]
  have hpw : psi w = 0 := by simp [psi,aaIK]
  have aaIL : W ≤ A.ker ⊓ psi.ker := Submodule.span_le.mpr
    (singleton_subset_iff.mpr ⟨hAw,hpw⟩)
  have hlt : A.ker ⊓ psi.ker < A.ker := lt_of_le_of_ne inf_le_left (by
    intro heq
    have hh : u ∈ A.ker ⊓ psi.ker := heq.symm ▸ huA
    have hz : psi u = 0 := hh.2
    rw [hpu] at hz
    exact one_ne_zero hz)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have heq : W = A.ker ⊓ psi.ker := Submodule.eq_of_le_of_finrank_le aaIL (by
    rw [hker] at hdim
    rw [hW]
    omega)
  have hex : ∃ z,A z ≠ 0 := by
    by_contra! h
    apply hA
    apply LinearMap.ext
    intro z
    exact h z
  obtain ⟨z,hz⟩ := hex
  let normal : Fin 3 → ℝ := (A z)⁻¹ • z
  have hn : A normal = 1 := by simp [normal,inv_mul_cancel₀ hz]
  let v := normal - psi normal • u
  have hAu : A u = 0 := huA
  refine ⟨psi,u,v,hAu,hpu,?_,?_,?_⟩
  · simp [v,hn,hAu]
  · simp [v,hpu]
  · intro x
    change x ∈ A.ker ⊓ psi.ker ↔ _
    rw [←heq,Submodule.mem_span_singleton]
    exact exists_congr (fun t => eq_comm)
theorem qST
    {X ι : Type*} [Qd X]
    (e : ι → Qc X (Fin 3 → ℝ))
    (B : Qc X (Fin 3 → ℝ))
    (lV : ∀ i,(e i).symm.trans B ∈ jz (Fin 3 → ℝ))
    (A : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    {F L U : Set X} {x : X} (hxB : x ∈ B.source) (hBx : B x = 0)
    (cW : ∀ y ∈ B.source,y ∈ F ↔ A (B y) = 0)
    (hU : IsOpen U) (hxU : x ∈ U)
    {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ t : ℝ,0 < t → u ≠ t • v) (hAu : A u = 0) (hAv : A v = 0)
    (bAh : ∀ y ∈ U,y ∈ L ↔
      (∃ t : ℝ,0 ≤ t ∧ B y = t • u) ∨ ∃ t : ℝ,0 ≤ t ∧ B y = t • v) :
    ∃ (T : Qc X (Fin 3 → ℝ))
      (ell psi : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (a b : Fin 3 → ℝ),
      x ∈ T.source ∧ T.source ⊆ U ∧ T x = 0 ∧
      (∀ i,(e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      ell.contLinear a = 0 ∧ psi.contLinear a = 1 ∧
      ell.contLinear b = 1 ∧ psi.contLinear b = 0 ∧
      (∀ y ∈ T.source,y ∈ F ↔ ell (T y) = 0) ∧
      ∀ y ∈ T.source,y ∈ L ↔ ell (T y) = 0 ∧ psi (T y) = 0 := by
  obtain ⟨h,w,hhu,_,hhw,hAw,H,apQ,hH0,hHA,hHu,hHv⟩ :=
    aaIH A hu hv hne hAu hAv
  have hw : w ≠ 0 := by intro he; rw [he,map_zero] at hhw; exact zero_ne_one hhw
  obtain ⟨psi,a,b,hAa,hpa,hAb,hpb,w8⟩ := aaII A hA hw hAw
  let T := (B.restrOpen U hU).trans H.toOpenPartialHomeomorph
  have hTs : T.source = B.source ∩ U := by
    change (B.source ∩ U) ∩ B ⁻¹' univ = B.source ∩ U
    rw [preimage_univ,inter_univ]
  refine ⟨T,A.toContinuousLinearMap.toContinuousAffineMap,
    psi.toContinuousLinearMap.toContinuousAffineMap,a,b,hTs.symm.subset ⟨hxB,hxU⟩,
    fun y hy => (hTs.subset hy).2,?_,?_,hAa,hpa,hAb,hpb,?_,?_⟩
  · change H (B x) = 0
    rw [hBx,hH0]
  · intro i
    have hi := (e i).blG B (lV i) hU
    simpa only [T,←OpenPartialHomeomorph.trans_assoc] using
      (jz (Fin 3 → ℝ)).trans hi apQ
  · intro y hy
    change y ∈ F ↔ A (H (B y)) = 0
    rw [hHA]
    exact cW y (hTs.subset hy).1
  · intro y hy
    change y ∈ L ↔ A (H (B y)) = 0 ∧ psi (H (B y)) = 0
    rw [w8,bAh y (hTs.subset hy).2]
    constructor
    · rintro (⟨t,ht,hyt⟩ | ⟨t,ht,hyt⟩)
      · exact ⟨t * h u,by rw [hyt,hHu t ht]⟩
      · exact ⟨t,by rw [hyt,hHv t ht]⟩
    · rintro ⟨r,hr⟩
      by_cases hr0 : r ≤ 0
      · have ht : 0 ≤ r / h u := div_nonneg_of_nonpos hr0 hhu.le
        refine Or.inl ⟨r / h u,ht,H.injective ?_⟩
        rw [hHu _ ht,div_mul_cancel₀ _ hhu.ne]
        exact hr
      · have ht : 0 ≤ r := (lt_of_not_ge hr0).le
        exact Or.inr ⟨r,ht,H.injective (hr.trans (hHv r ht).symm)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
theorem aaHb
    {E F : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ F) (L : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (c : E × ℝ → F) (hc : fF c (L.space ×ˢ I))
    (hinj : InjOn c (L.space ×ˢ I)) (lU : MapsTo c (L.space ×ˢ I) K.space)
    (hopen : IsOpen ((Subtype.val : K.space → F) ⁻¹'
      (c '' (L.space ×ˢ Ico (0 : ℝ) 1)))) :
    ∃ (D : Set F) (H : K.space ≃ₜ D), H.f8 ∧ D ⊆ K.space ∧
      (∀ z ∈ L.space ×ˢ I,c z ∈ D ↔ (1/2 : ℝ) ≤ z.2) ∧
      ∃ G : C(I × K.space,K.space),
        (∀ x,G (0,x)=x) ∧ (∀ x,(G (1,x) : F)=H x) ∧
        (∀ (t : I) z (hz : z ∈ L.space ×ˢ I),
          (G (t,⟨c z,lU hz⟩) : F)=c (z.1,z.2+(t : ℝ)*(1-z.2)/2)) ∧
        (∀ (t : I) (x : K.space),
          (x : F) ∉ c '' (L.space ×ˢ Ico (0 : ℝ) 1) → G (t,x)=x) ∧
        ∀ (T : Set F) (B : Set E),
          (∀ z ∈ L.space ×ˢ I,c z ∈ T ↔ z.1 ∈ B) →
          ∀ (t : I) (x : K.space),(G (t,x) : F) ∈ T ↔ (x : F) ∈ T := by
  classical
  obtain ⟨D,H,hH,hDK,anh,auH,aSe⟩ :=
    keT K L hK hL c hc hinj lU hopen
  obtain ⟨J,hJ,hJs,hcover,aZf⟩ :=
    qTK K L hK hL c hc hinj lU hopen
  obtain ⟨C,hC,aMK⟩ := hc.akI hinj
  obtain ⟨r,hr,aDn⟩ := hC.symm
  have cAE (z : E × ℝ) (hz : z ∈ L.space ×ˢ I) : r (c z)=z := by
    have hh := aDn (C ⟨z,hz⟩)
    rw [C.symm_apply_apply,aMK] at hh
    exact hh.symm
  have ePj (x : F) (hx : x ∈ c '' (L.space ×ˢ I)) : c (r x)=x := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [cAE z hz]
  have hrmem (x : F) (hx : x ∈ c '' (L.space ×ˢ I)) : r x ∈ L.space ×ˢ I := by
    obtain ⟨z,hz,rfl⟩ := hx
    rwa [cAE z hz]
  let step (t : I) (z : E × ℝ) : E × ℝ := (z.1,z.2+(t : ℝ)*(1-z.2)/2)
  have hstep (t : I) {z : E × ℝ} (hz : z ∈ L.space ×ˢ I) : step t z ∈ L.space ×ˢ I := by
    refine ⟨hz.1,?_,?_⟩ <;> dsimp [step]
    · have hprod : 0 ≤ (t : ℝ)*(1-z.2) := mul_nonneg t.property.1 (sub_nonneg.mpr hz.2.2)
      linarith [hz.2.1]
    · have hprod : (t : ℝ)*(1-z.2) ≤ 1-z.2 :=
        mul_le_of_le_one_left (sub_nonneg.mpr hz.2.2) t.property.2
      linarith [hz.2.2]
  let A : Set (I × K.space) := {z | (z.2 : F) ∈ c '' (L.space ×ˢ I)}
  let B : Set (I × K.space) := {z | (z.2 : F) ∈ J.space}
  let g : I × K.space → F := fun z =>
    if (z.2 : F) ∈ c '' (L.space ×ˢ I) then c (step z.1 (r z.2)) else z.2
  have hgA (z : I × K.space) (hz : z ∈ A) : g z = c (step z.1 (r z.2)) :=
    if_pos hz
  have hgB (z : I × K.space) (hz : z ∈ B) : g z = z.2 := by
    by_cases hx : (z.2 : F) ∈ c '' (L.space ×ˢ I)
    · obtain ⟨w,hw,hweq⟩ := hx
      have hw1 : w.2=1 := (aZf w hw).mp (hweq.symm ▸ hz)
      have hzA : z ∈ A := by
        change (z.2 : F) ∈ c '' (L.space ×ˢ I)
        exact ⟨w,hw,hweq⟩
      rw [hgA z hzA,←hweq,cAE w hw]
      have hs : step z.1 w=w := by ext <;> simp [step,hw1]
      rw [hs]
    · exact if_neg hx
  have hgmem (z : I × K.space) : g z ∈ K.space := by
    by_cases hz : z ∈ A
    · rw [hgA z hz]
      exact lU (hstep z.1 (hrmem z.2 hz))
    · change (if (z.2 : F) ∈ c '' (L.space ×ˢ I) then _ else _) ∈ _
      change (z.2 : F) ∉ c '' (L.space ×ˢ I) at hz
      rw [if_neg hz]
      exact z.2.property
  have hAc : IsClosed A :=
    (((L.adC hL).prod isCompact_Icc).image_of_continuousOn
      hc.continuousOn).isClosed.preimage (continuous_subtype_val.comp continuous_snd)
  have hBc : IsClosed B := (J.adC hJ).isClosed.preimage
    (continuous_subtype_val.comp continuous_snd)
  have hAB : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro z
    exact hcover.symm.subset z.2.property
  have hgcA : Qh g A := by
    have hrc : Qh (fun z : I × K.space => r z.2) A :=
      hr.continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn (fun _ hz => hz)
    have hsc : Qh (fun z : I × K.space => step z.1 (r z.2)) A :=
      hrc.fst.prodMk (hrc.snd.add
        (((continuous_subtype_val.comp continuous_fst).continuousOn.mul
          (continuousOn_const.sub hrc.snd)).div_const 2))
    exact (hc.continuousOn.comp hsc (fun z hz => hstep z.1 (hrmem z.2 hz))).congr
      (fun z hz => hgA z hz)
  have hgcB : Qh g B :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr (fun z hz => hgB z hz)
  have hgc : Qf g := continuousOn_univ.mp (hAB ▸ hgcA.union_of_isClosed hgcB hAc hBc)
  let G : C(I × K.space,K.space) := ⟨fun z => ⟨g z,hgmem z⟩,hgc.subtype_mk _⟩
  have axV (t : I) (z : E × ℝ) (hz : z ∈ L.space ×ˢ I) :
      (G (t,⟨c z,lU hz⟩) : F)=c (step t z) := by
    change g (t,⟨c z,lU hz⟩)=_
    rw [hgA _ (mem_image_of_mem c hz),cAE z hz]
  have atp (t : I) (x : K.space)
      (hx : (x : F) ∉ c '' (L.space ×ˢ Ico (0 : ℝ) 1)) : G (t,x)=x := by
    apply Subtype.ext
    exact hgB _ (hJs.symm.subset ⟨x.property,hx⟩)
  refine ⟨D,H,hH,hDK,aSe,G,?_,?_,axV,atp,?_⟩
  · intro x
    apply Subtype.ext
    by_cases hx : (x : F) ∈ c '' (L.space ×ˢ I)
    · obtain ⟨z,hz,hzx⟩ := hx
      have hx' : x=⟨c z,lU hz⟩ := Subtype.ext hzx.symm
      rw [hx',axV 0 z hz]
      simp [step]
    · have hx' : (x : F) ∉ c '' (L.space ×ˢ Ico (0 : ℝ) 1) :=
        fun hh => hx ((image_mono (prod_mono_right Ico_subset_Icc_self)) hh)
      exact congrArg Subtype.val (atp 0 x hx')
  · intro x
    by_cases hx : (x : F) ∈ c '' (L.space ×ˢ I)
    · obtain ⟨z,hz,hzx⟩ := hx
      have hx' : x=⟨c z,lU hz⟩ := Subtype.ext hzx.symm
      rw [hx',axV 1 z hz,anh z hz]
      congr 1
      ext <;> simp [step] <;> ring
    · have hx' : (x : F) ∉ c '' (L.space ×ˢ Ico (0 : ℝ) 1) :=
        fun hh => hx ((image_mono (prod_mono_right Ico_subset_Icc_self)) hh)
      rw [atp 1 x hx',auH x hx']
  · intro T B hmark t x
    by_cases hx : (x : F) ∈ c '' (L.space ×ˢ I)
    · obtain ⟨z,hz,hzx⟩ := hx
      have hx' : x=⟨c z,lU hz⟩ := Subtype.ext hzx.symm
      rw [hx',axV t z hz,hmark _ (hstep t hz),hmark z hz]
    · have hx' : (x : F) ∉ c '' (L.space ×ˢ Ico (0 : ℝ) 1) :=
        fun hh => hx ((image_mono (prod_mono_right Ico_subset_Icc_self)) hh)
      rw [atp t x hx']
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qd X]
theorem aakM
    (B : OpenPartialHomeomorph X E)
    (T : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    {D rim : Set (ℝ × ℝ)} (hD : c8 (ℝ × ℝ) D rim)
    {U : Set X} (hU : IsOpen U)
    (hzero : ∀ z ∈ D, T (z, 0) ∈ B.target ∧ B.symm (T (z, 0)) ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      let S := D ×ˢ Icc (-r) r
      let bd := (rim ×ˢ Icc (-r) r) ∪ (D ×ˢ {-r, r})
      let j := B.symm ∘ T
      ∃ H : S ≃ₜ j '' S,
        MapsTo T S B.target ∧ (∀ x : S, (H x : X) = j x) ∧
        (∀ y : j '' S, (H.symm y : (ℝ × ℝ) × ℝ) = T.symm (B y)) ∧
        j '' S ⊆ U ∧ IsCompact (j '' S) ∧
        c8 ((ℝ × ℝ) × ℝ) S bd ∧
        c8 ((ℝ × ℝ) × ℝ) (T '' S) (T '' bd) ∧
        aPk ((ℝ × ℝ) × ℝ) (j '' S) (j '' bd) ∧
        ∀ x : S, (H x : X) ∈ j '' (D ×ˢ {(0 : ℝ)}) ↔ (x : (ℝ × ℝ) × ℝ).2 = 0 := by
  obtain ⟨r, hr, hT, hmap, _, hi, hc, yQ, agO⟩ :=
    B.aax2 T hD.isCompact hU hzero
  let S := D ×ˢ Icc (-r) r
  let bd := (rim ×ˢ Icc (-r) r) ∪ (D ×ˢ {-r, r})
  let j := B.symm ∘ T
  let P := T.toHomeomorph.toOpenPartialHomeomorph.trans B.symm
  have hSP : S ⊆ P.source := fun x hx => ⟨mem_univ _, hT hx⟩
  let H : S ≃ₜ j '' S := P.homeomorphOfImageSubsetSource hSP rfl
  have hH (x : S) : (H x : X) = j x := rfl
  have aNc (y : j '' S) : (H.symm y : (ℝ × ℝ) × ℝ) = T.symm (B y) := by
    have hv : j (H.symm y) = (y : X) :=
      (hH (H.symm y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
    have hz := yQ (H.symm y) (H.symm y).property
    change T.symm (B (j (H.symm y))) = (H.symm y : (ℝ × ℝ) × ℝ) at hz
    rw [hv] at hz
    exact hz.symm
  have hprod : c8 ((ℝ × ℝ) × ℝ) S bd :=
    hD.prod (aa2 (show -r < r by linarith))
  have lC := hprod.affine_image T.toContinuousAffineMap T.injective.injOn
  have hunit : aPk ((ℝ × ℝ) × ℝ) S bd := by
    obtain ⟨hb, C, hC, hcv, hne, G, _, hGb⟩ := hprod
    exact (mHc hC hcv hne).bnm hb G hGb
  have hmarked (x : S) : (H x : X) ∈ j '' bd ↔ (x : (ℝ × ℝ) × ℝ) ∈ bd := by
    rw [hH]
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyx : y = (x : (ℝ × ℝ) × ℝ) := hi (hprod.1 hy) x.property heq
      exact hyx ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  have himage : aPk ((ℝ × ℝ) × ℝ) (j '' S) (j '' bd) := by
    apply hunit.bnm (image_mono hprod.1) H.symm
    intro y
    have h := hmarked (H.symm y)
    rw [H.apply_symm_apply] at h
    exact h
  refine ⟨r, hr, H, hT, hH, aNc, image_subset_iff.mpr hmap, hc,
    hprod, lC, himage, ?_⟩
  intro x
  rw [hH]
  exact agO x x.property
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
omit [FiniteDimensional ℝ E] in
theorem qPX
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ N.vertices) → s ∈ N.faces)
    {p : E} (hp : p ∈ N.vertices) (f : E → V3)
    (hf : (K.jZ p).n9 f)
    (hfi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (hzero : ∀ x ∈ (K.jZ p).space, x ∈ N.space ↔ (f x) 0 = 0) :
    ∃ a : E → P2, (N.jZ p).n9 a ∧
      InjOn a (N.jZ p).space ∧
      a p ∈ interior (a '' (N.jZ p).space) := by
  let pi : V3 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.proj 1).prod (ContinuousLinearMap.proj 2)).toContinuousAffineMap
  let a : E → P2 := pi ∘ f
  let j : P2 → V3 := fun z => ![0, z.1, z.2]
  have hj : Qf j := by
    fun_prop
  have ab8 := K.f6a N hK hNK kL hp
  have mG0 : N.jZ p ≤ K.jZ p :=
    fun _ hs => ⟨hNK hs.1, hNK hs.2⟩
  have adH {x : E} (hx : x ∈ (N.jZ p).space) : j (a x) = f x := by
    have hx' := ab8.subset hx
    have h0 := (hzero x hx'.1).mp hx'.2
    funext i
    fin_cases i
    · exact h0.symm
    · rfl
    · rfl
  have hpre : j ⁻¹' (f '' (K.jZ p).space) = a '' (N.jZ p).space := by
    ext z
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hxN : x ∈ N.space := (hzero x hx).mpr (by rw [hfx]; rfl)
      refine ⟨x, ab8.symm.subset ⟨hx, hxN⟩, ?_⟩
      change pi (f x) = z
      rw [hfx]
      exact Prod.ext rfl rfl
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (ab8.subset hx).1, (adH hx).symm⟩
  have aJo : p ∈ (N.jZ p).space := by
    apply (N.jZ p).vertices_subset_space
    have a7e : {p} ∈ N.faces := hp
    exact ⟨a7e, by simpa using a7e⟩
  have hfN : (N.jZ p).n9 f := fun s hs => hf s (mG0 hs)
  refine ⟨a, hfN.postcomp pi, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hfi (ab8.subset hx).1 (ab8.subset hy).1
      ((adH hx).symm.trans ((congrArg j hxy).trans (adH hy)))
  · have hopen : IsOpen (j ⁻¹' interior (f '' (K.jZ p).space)) :=
      isOpen_interior.preimage hj
    have hsub : j ⁻¹' interior (f '' (K.jZ p).space) ⊆
        a '' (N.jZ p).space := fun z hz =>
      hpre.subset (interior_subset (s := f '' (K.jZ p).space) hz)
    apply interior_maximal hsub hopen
    change j (a p) ∈ interior (f '' (K.jZ p).space)
    rwa [adH aJo]
theorem aarW
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ N.vertices) → s ∈ N.faces)
    (ac6 : ∀ p : N.vertices, ∃ f : E → V3,
      (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
      f p ∈ interior (f '' (K.jZ p).space) ∧
      ∀ x ∈ (K.jZ p).space, x ∈ N.space ↔ (f x) 0 = 0) :
    (∀ s ∈ N.faces, ∃ t ∈ N.faces, s ⊆ t ∧ t.card = 3) ∧
    (∀ s ∈ N.faces, s.card = 2 → (N.aaQ s).vertices.ncard = 2) := by
  have hN : N.faces.Finite := hK.subset hNK
  have apm : ∀ p : E, {p} ∈ N.faces → ∃ a : E → P2,
      (N.ags {p}).n9 a ∧
      InjOn a (N.ags {p}).space ∧
      a p ∈ interior (a '' (N.ags {p}).space) := by
    intro p hp
    obtain ⟨f, hf, hfi, hint, hzero⟩ := ac6 ⟨p, hp⟩
    simpa only [bUL] using
      K.qPX N hK hNK kL hp f hf hfi hint hzero
  constructor
  · simpa using N.gRE hN apm
  · simpa using N.gRF hN apm
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
private theorem qP3
    (P : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ P.faces) (hsc : s.card = 3)
    {p : E} (hps : p ∈ s) {f : E → (Fin 3 → ℝ)}
    (hf : (P.jZ p).n9 f) (hinj : InjOn f (P.jZ p).space)
    (ell : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (v : Fin 3 → ℝ) (hv : ell.contLinear v = 1)
    (kF : ∀ x ∈ (P.jZ p).space, 0 ≤ ell (f x))
    (hzero : ∀ x ∈ s, ell (f x) = 0)
    (hne : (P.aaQ s).vertices.Nonempty) :
    (P.aaQ s).vertices.ncard = 1 := by
  classical
  let S := P.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  obtain ⟨q, hq⟩ := hne
  have hqs : q ∉ s := (P.cwm s hq).2
  have ht : insert q s ∈ P.faces := by
    simpa only [Finset.union_singleton] using hq.2.2
  have htS : insert q s ∈ S.faces := ⟨ht, by
    simpa only [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hps)] using ht⟩
  let J := hf.afc hinj
  have hsJ : s.image f ∈ J.faces :=
    (hf.aNm hinj (S.subset_space hsS)).mpr hsS
  have htJ : (insert q s).image f ∈ J.faces :=
    (hf.aNm hinj (S.subset_space htS)).mpr htS
  have dH3 : (s.image f).card = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS)), hsc]
    simp
  have mHb : ((insert q s).image f).card = Module.finrank ℝ (Fin 3 → ℝ) + 1 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space htS)),
      Finset.card_insert_of_notMem hqs, hsc]
    simp
  have f6D : J.space ⊆ {x | 0 ≤ ell x} := by
    rw [hf.akX hinj]
    rintro x ⟨y, hy, rfl⟩
    exact kF y hy
  have bCu : ∀ x ∈ convexHull ℝ (s.image f : Set (Fin 3 → ℝ)), ell x = 0 := by
    have am4 : EqOn ell.toAffineMap (AffineMap.const ℝ (Fin 3 → ℝ) 0)
        (s.image f : Set (Fin 3 → ℝ)) := by
      rintro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact hzero y hy
    exact fun x hx => AffineMap.eqOn_affineSpan am4 (convexHull_subset_affineSpan _ hx)
  have hc := J.kdy hsJ dH3 htJ
    (Finset.image_subset_image (Finset.subset_insert q s)) mHb ell v hv f6D bCu
  rw [hf.bYK hinj hsS] at hc
  have hSl : S.aaQ s = P.aaQ s := by
    change (P.jZ p).aaQ s = P.aaQ s
    rw [← P.bUL]
    exact P.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at hc
theorem qOd
    (K N P M : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hPK : P ≤ K) (hMK : M ≤ K) (hNP : N ≤ P) (hNM : N ≤ M)
    {s : Finset E} (hs : s ∈ N.faces) (hsc : s.card = 3)
    {p : E} (hps : p ∈ s) {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (hP : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0})
    (hM : (M.jZ p).space = (K.jZ p).space ∩ {x | f x 0 ≤ 0})
    (hN : (N.jZ p).space = (K.jZ p).space ∩ {x | f x 0 = 0})
    (hcover : ∀ t ∈ (K.jZ p).faces, t ∈ P.faces ∨ t ∈ M.faces) :
    (P.aaQ s).vertices.ncard = 1 ∧ (M.aaQ s).vertices.ncard = 1 := by
  classical
  have hsK := hPK (hNP hs)
  have bb5 : s ∈ (K.jZ p).faces :=
    ⟨hsK, by simpa only [Finset.insert_eq_of_mem hps] using hsK⟩
  have aax1 : s ∈ (N.jZ p).faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hzero (x : E) (hx : x ∈ s) : f x 0 = 0 :=
    (hN.subset ((N.jZ p).subset_space aax1 hx)).2
  let J := hf.afc hinj
  have hJ := hf.apx hinj (bnr hK p)
  have hsJ : s.image f ∈ J.faces :=
    (hf.aNm hinj ((K.jZ p).subset_space bb5)).mpr bb5
  have dH3 : (s.image f).card = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Finset.card_image_iff.mpr (hinj.mono ((K.jZ p).subset_space bb5)), hsc]
    simp
  have cEc : f p ∈ interior J.space := by
    rw [hf.akX hinj]
    exact hint
  have hcount := J.coY hJ hsJ dH3
    ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  rw [hf.bYK hinj bb5] at hcount
  have hSl : (K.jZ p).aaQ s = K.aaQ s := by
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rw [hSl] at hcount
  have qP4 : P.jZ p ≤ K.jZ p := fun _ ht => ⟨hPK ht.1, hPK ht.2⟩
  have qP5 : M.jZ p ≤ K.jZ p := fun _ ht => ⟨hMK ht.1, hMK ht.2⟩
  let ell : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 3) (R := ℝ) (φ := fun _ => ℝ)).toContinuousAffineMap
  have dDP (hne : (P.aaQ s).vertices.Nonempty) : (P.aaQ s).vertices.ncard = 1 := by
    apply qP3 P (hNP hs) hsc hps
      (fun t ht => hf t (qP4 ht))
      (hinj.mono (zV qP4)) ell (fun _ => 1) rfl
      (fun x hx => (hP.subset hx).2) hzero hne
  have ixX (hne : (M.aaQ s).vertices.Nonempty) : (M.aaQ s).vertices.ncard = 1 := by
    apply qP3 M (hNM hs) hsc hps
      (fun t ht => hf t (qP5 ht))
      (hinj.mono (zV qP5)) (-ell) (fun _ => -1) (by norm_num [ell])
      (fun x hx => neg_nonneg.mpr (hM.subset hx).2) (fun x hx => by
        change -(f x 0) = 0
        rw [hzero x hx, neg_zero]) hne
  have hunion : (K.aaQ s).vertices = (P.aaQ s).vertices ∪ (M.aaQ s).vertices := by
    ext x
    constructor
    · intro hx
      have ht : s ∪ {x} ∈ (K.jZ p).faces := ⟨hx.2.2, by
        simpa only [Finset.insert_eq_of_mem (Finset.mem_union_left _ hps)] using hx.2.2⟩
      rcases hcover _ ht with htP | htM
      · left
        exact ⟨P.down_closed htP Finset.subset_union_right (Finset.singleton_nonempty x), hx.2.1, htP⟩
      · right
        exact ⟨M.down_closed htM Finset.subset_union_right (Finset.singleton_nonempty x), hx.2.1, htM⟩
    · rintro (hx | hx)
      · exact ⟨hPK hx.1, hx.2.1, hPK hx.2.2⟩
      · exact ⟨hMK hx.1, hx.2.1, hMK hx.2.2⟩
  have bIh : (P.aaQ s).vertices.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    rw [hempty, empty_union] at hunion
    have dOj : (M.aaQ s).vertices.Nonempty := by
      rw [← hunion]
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hone := ixX dOj
    rw [← hunion] at hone
    omega
  have dOj : (M.aaQ s).vertices.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    rw [hempty, union_empty] at hunion
    have hone := dDP bIh
    rw [← hunion] at hone
    omega
  exact ⟨dDP bIh, ixX dOj⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem aaxl
    (K N P : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hPK : P ≤ K)
    {s : Finset E} (hs : s ∈ P.faces) (hsc : s.card = 3)
    {p : E} (hps : p ∈ s) (hpN : p ∈ N.vertices)
    {q : E} (hqs : q ∈ s) (hqN : q ∉ N.space)
    {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (hP : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0})
    (hN : (N.jZ p).space = (K.jZ p).space ∩ {x | f x 0 = 0}) :
    (P.aaQ s).vertices.ncard = 2 := by
  classical
  have cB1 : P.jZ p ≤ K.jZ p := fun _ ht => ⟨hPK ht.1, hPK ht.2⟩
  have iNX := zV cB1
  have hfP : (P.jZ p).n9 f := fun t ht => hf t (cB1 ht)
  have amM := hinj.mono iNX
  have bb5 : s ∈ (P.jZ p).faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have dl8 := (P.jZ p).subset_space bb5 hqs
  have aaxm : p ∈ (N.jZ p).space := by
    apply (N.jZ p).vertices_subset_space
    refine ⟨hpN, ?_⟩
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
    exact hpN
  have hpzero : f p 0 = 0 := (hN.subset aaxm).2
  have hqpos : 0 < f q 0 := by
    have ckg := (hP.subset dl8).2
    have a7I : f q 0 ≠ 0 := by
      intro he
      have aaxn := hN.symm.subset ⟨iNX dl8, he⟩
      exact hqN (zV (K := N.jZ p) (L := N) (fun _ ht => ht.1) aaxn)
    exact lt_of_le_of_ne ckg (Ne.symm a7I)
  have himage : f '' (P.jZ p).space =
      (f '' (K.jZ p).space) ∩ {y | 0 ≤ y 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem f (hP.subset hx).1, (hP.subset hx).2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hpos⟩
      exact ⟨x, hP.symm.subset ⟨hx, hpos⟩, rfl⟩
  have egq : f p ∈ closure (openSegment ℝ (f p) (f q)) :=
    segment_subset_closure_openSegment (left_mem_segment ℝ (f p) (f q))
  obtain ⟨y, aB5, cUZ⟩ := mem_closure_iff.mp egq
    (interior (f '' (K.jZ p).space)) isOpen_interior hint
  have hypos : 0 < y 0 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := cUZ
    change 0 < a * f p 0 + b * f q 0
    rw [hpzero, mul_zero, zero_add]
    exact mul_pos hb hqpos
  have aaxo : y ∈ interior (f '' (P.jZ p).space) := by
    apply interior_maximal (t := interior (f '' (K.jZ p).space) ∩ {y | 0 < y 0})
      ?_ (isOpen_interior.inter (isOpen_lt continuous_const (continuous_apply 0))) ⟨aB5, hypos⟩
    intro z hz
    exact himage.symm.subset ⟨interior_subset hz.1, (show 0 < z 0 from hz.2).le⟩
  have gPe : y ∈ convexHull ℝ (s.image f : Set (Fin 3 → ℝ)) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩))
      (subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨q, hqs, rfl⟩))
      (openSegment_subset_segment ℝ _ _ cUZ)
  let J := hfP.afc amM
  have hJ := hfP.apx amM (bnr (hK.subset hPK) p)
  have hsJ : s.image f ∈ J.faces :=
    (hfP.aNm amM ((P.jZ p).subset_space bb5)).mpr bb5
  have dH3 : (s.image f).card = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Finset.card_image_iff.mpr (amM.mono ((P.jZ p).subset_space bb5)), hsc]
    simp
  have hyJ : y ∈ interior J.space := by
    rw [hfP.akX amM]
    exact aaxo
  have hcount := J.coY hJ hsJ dH3 ⟨y, gPe, hyJ⟩
  rw [hfP.bYK amM bb5] at hcount
  have hSl : (P.jZ p).aaQ s = P.aaQ s := by
    rw [← P.bUL]
    exact P.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at hcount
theorem aaxp
    (K N P : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hPK : P ≤ K) (hNP : N ≤ P)
    (kL : ∀ a ∈ P.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces)
    {s : Finset E} (hs : s ∈ P.faces) (hsc : s.card = 3) (hsN : s ∉ N.faces)
    {p : E} (hps : p ∈ s) (hpN : p ∈ N.vertices)
    {f : E → (Fin 3 → ℝ)}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space))
    (hP : (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0})
    (hN : (N.jZ p).space = (K.jZ p).space ∩ {x | f x 0 = 0}) :
    (P.aaQ s).vertices.ncard = 2 := by
  obtain ⟨q, hqs, hqN⟩ := gRA hNP kL hs hsN
  exact K.aaxl N P hK hPK
    hs hsc hps hpN hqs hqN hf hinj hint hP hN
end Geometry.SimplicialComplex
end
section
open Set
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
omit [Qg E] in
theorem aaxq
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : E} (hps : p ∈ s) {d rim : Set E}
    (hd : c8 (Fin 2 → ℝ) d rim) (hdK : d ⊆ K.space)
    (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space)) :
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hopen
  have hpK : p ∈ K.space := K.subset_space hs hps
  have hpU : p ∈ U := (Set.ext_iff.mp hUeq ⟨p, hpK⟩).mpr hpd
  obtain ⟨x, hxs, hxU⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      hU ⟨p, subset_convexHull ℝ _ hps, hpU⟩
  have hxK : x ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hxs)
  have hxd : x ∈ d \ rim := (Set.ext_iff.mp hUeq ⟨x, hxK⟩).mp hxU
  exact K.gQ8 hK hbound hs hs2 hxs hd hdK hxd hopen
theorem aaxr
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {p : E} (hp : p ∈ K.vertices) {d rim : Set E}
    (hd : c8 (Fin 2 → ℝ) d rim) (hdK : d ⊆ K.space)
    (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space)) :
    ∃ (n : ℕ) (Q : Polygon E (n + 3)), Function.Injective Q ∧
      Q.vH ∧ Q.boundary ℝ = (K.link p).space := by
  classical
  let L := K.link p
  have hL : L.faces.Finite := bGT hK p
  have hconn : IsConnected L.space :=
    K.qPR (by simp) hK hp hd hdK hpd hopen
  have hdegree (v : L.vertices) :
      (L.lJ.pZ.neighborSet v).ncard = 2 := by
    rw [K.qPS]
    have hpv : p ≠ (v : E) := fun h => v.property.2.1 (Finset.mem_singleton.mpr h)
    exact K.aaxq hK hbound
      v.property.2.2 (Finset.card_pair hpv) (Finset.mem_insert_self _ _) hd hdK hpd hopen
  have hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 2 ∧ s ⊆ t := by
    intro s hs
    have hscard : s.card ≤ 2 := by
      have h := hbound (insert p s) hs.2.2
      rw [Finset.card_insert_of_notMem hs.2.1] at h
      omega
    by_cases hs2 : s.card = 2
    · exact ⟨s, hs, hs2, Finset.Subset.rfl⟩
    · have hs1 : s.card = 1 := by
        have := Finset.card_pos.mpr (L.nonempty_of_mem_faces hs)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs1
      let vL : L.vertices := ⟨v, hs⟩
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hdegree vL]; norm_num)
      have iNY := (L.mGW vL w).mp hw
      have hvw : v ≠ w.val := fun h => hw.1 (Subtype.ext h)
      refine ⟨{v, w.val}, ?_, Finset.card_pair hvw, ?_⟩
      · simpa only [Finset.singleton_union] using iNY.2.2
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  exact L.iNZ hL hpure
    (L.bns hL hconn) hdegree
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Qd X]
theorem aayd
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = 3)
    {p : E} (hps : p ∈ s) (ah0 : (g p : X) ∉ frontier R)
    (B : Qc X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    (K.aaQ s).vertices.ncard = 2 := by
  classical
  have hp : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hpS : p ∈ S.space := S.subset_space hsS hps
  obtain ⟨hinj, V, hV, hpV, hcase⟩ :=
    kdA K hK H g hg hp B hsource wD
  have hint : a p ∈ interior (a '' S.space) := by
    rcases hcase with lU | ⟨ell, v, hv, amm, kF, cW⟩
    · exact interior_maximal lU hV hpV
    · have hnonneg : 0 ≤ ell (a p) := kF (mem_image_of_mem a hpS)
      have hne : ell (a p) ≠ 0 := fun h => ah0 ((cW p hpS).mpr h)
      have hpos : 0 < ell (a p) := lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact interior_maximal
        (fun z hz => amm ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
        (hV.inter (isOpen_lt continuous_const ell.continuous)) ⟨hpV, hpos⟩
  let J := n8.afc hinj
  have hJ : J.faces.Finite := n8.apx hinj
    (hK.subset (fun _ ht => ht.1))
  have hsJ : s.image a ∈ J.faces :=
    (n8.aNm hinj (S.subset_space hsS)).mpr hsS
  have dtr : (s.image a).card = Module.finrank ℝ V3 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS)), hscard]
    simp
  have cEc : a p ∈ interior J.space := by
    rw [n8.akX hinj]
    exact hint
  have ace := J.coY hJ hsJ dtr
    ⟨a p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  rw [n8.bYK hinj hsS] at ace
  have hSl : S.aaQ s = K.aaQ s := by
    change (K.jZ p).aaQ s = K.aaQ s
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at ace
theorem aaye
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = 3)
    (cQN : ∀ q ∈ s, (g q : X) ∈ frontier R)
    {p : E} (hps : p ∈ s) (B : Qc X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (aEF : ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4) :
    (K.aaQ s).vertices.ncard = 1 := by
  classical
  have hp : p ∈ K.vertices := K.down_closed hs
    (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  let a : E → V3 := fun z => B (g z)
  let S := K.jZ p
  have hsS : s ∈ S.faces := ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  have hpS : p ∈ S.space := S.subset_space hsS hps
  rcases wD with hinterior | ⟨ell, v, hv, kF⟩
  · exact False.elim ((cQN p hps).2
      (interior_maximal hinterior B.open_source (hsource hpS)))
  have hinj := (K.gRz
    hK H g hg hp B hsource).1
  let J := n8.afc hinj
  have hsJ : s.image a ∈ J.faces :=
    (n8.aNm hinj (S.subset_space hsS)).mpr hsS
  have dtr : (s.image a).card = Module.finrank ℝ V3 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space hsS)), hscard]
    simp
  obtain ⟨t, ht, hst, htcard⟩ := aEF
  have hpt : p ∈ t := hst hps
  have htS : t ∈ S.faces := ⟨ht, by simpa only [Finset.insert_eq_of_mem hpt] using ht⟩
  have htJ : t.image a ∈ J.faces :=
    (n8.aNm hinj (S.subset_space htS)).mpr htS
  have mHi : (t.image a).card = Module.finrank ℝ V3 + 1 := by
    rw [Finset.card_image_iff.mpr (hinj.mono (S.subset_space htS)), htcard]
    simp
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have cW := B.aN7 ell hell kF
  have f6D : J.space ⊆ {z | 0 ≤ ell z} := by
    rw [n8.akX hinj]
    rintro z ⟨q, hq, rfl⟩
    exact (kF (g q) (hsource hq)).mp (g q).property
  have hzero : ∀ z ∈ convexHull ℝ (s.image a : Set V3), ell z = 0 := by
    have crn : EqOn ell.toAffineMap (AffineMap.const ℝ V3 0) (s.image a : Set V3) := by
      rintro z hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact (cW.apply_mem_iff (hsource (S.subset_space hsS hq))).mpr (cQN q hq)
    intro z hz
    exact AffineMap.eqOn_affineSpan crn (convexHull_subset_affineSpan _ hz)
  have ace := J.kdy hsJ dtr htJ
    (Finset.image_subset_image hst) mHi ell v hv f6D hzero
  rw [n8.bYK hinj hsS] at ace
  have hSl : S.aaQ s = K.aaQ s := by
    change (K.jZ p).aaQ s = K.aaQ s
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hSl] at ace
theorem iNW
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ s ∈ K.faces, s.card = 3 →
      (s ∈ A.faces → (K.aaQ s).vertices.ncard = 1) ∧
      (s ∉ A.faces → (K.aaQ s).vertices.ncard = 2) := by
  intro s hs hscard
  constructor
  · intro hsA
    obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, n8, wD⟩ := ac6 p hp
    apply aaye K hK H g hg hs hscard
      (fun q hq => (fq q (K.subset_space hs hq)).mpr (A.subset_space hsA hq))
      hps B hsource n8 wD (hpure s hs)
  · intro hsA
    obtain ⟨p, hps, hpA⟩ :=
      SimplicialComplex.gRA hAK kL hs hsA
    have hp : p ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    obtain ⟨B, hsource, n8, wD⟩ := ac6 p hp
    exact aayd K hK H g hg hs hscard hps
      (fun h => hpA ((fq p (K.subset_space hs hps)).mp h)) B hsource n8 wD
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aavQ
    {E F : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set F} {ε : ℝ} (hε : 0 < ε)
    (Q : (K.space ×ˢ Icc (-ε) ε : Set (E × ℝ)) ≃ₜ C) (hQ : Q.f8)
    (cW : ∀ x : C, (x : F) ∈ frontier C →
      (Q.symm x : E × ℝ).2 = -ε ∨ (Q.symm x : E × ℝ).2 = ε) :
    ∃ H : C ≃ₜ C, H.f8 ∧
      (∀ x : C, (x : F) ∈ frontier C → H x = x) ∧
      (∀ z : (K.space ×ˢ Icc (-ε) ε : Set (E × ℝ)),
        (Q.symm (H (Q z)) : E × ℝ).1 = (z : E × ℝ).1 ∧
        (Q.symm (H (Q z)) : E × ℝ).2 =
          if (z : E × ℝ).2 ≤ 0 then (3*(z : E × ℝ).2+ε)/2
          else ((z : E × ℝ).2+ε)/2) ∧
      ∀ x : C, (Q.symm (H x) : E × ℝ).2 ≤ ε/2 ↔ (Q.symm x : E × ℝ).2 ≤ 0 := by
  obtain ⟨T,hT,hTv,bwA,aIi,_,aX6⟩ := aaux hε
  let P := (Homeomorph.Set.prod K.space (Icc (-ε) ε)).trans
    (((Homeomorph.refl K.space).prodCongr T).trans
      (Homeomorph.Set.prod K.space (Icc (-ε) ε)).symm)
  have hid : (Homeomorph.refl K.space).f8 :=
    ⟨id,⟨K,hK,rfl,K.wY (ContinuousAffineMap.id ℝ E)⟩,fun _ => rfl⟩
  have hP : P.f8 := hid.prod hT
  let H := Q.symm.trans (P.trans Q)
  have hval (z : (K.space ×ˢ Icc (-ε) ε : Set (E × ℝ))) :
      Q.symm (H (Q z)) = P z := by
    change Q.symm (Q (P (Q.symm (Q z)))) = P z
    rw [Q.symm_apply_apply,Q.symm_apply_apply]
  refine ⟨H,hQ.symm.trans (hP.trans hQ),?_,?_,?_⟩
  · intro x hx
    have hp : P (Q.symm x) = Q.symm x := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      change (T ⟨(Q.symm x : E × ℝ).2,(Q.symm x).property.2⟩ : ℝ) = (Q.symm x : E × ℝ).2
      rcases cW x hx with h | h
      · have hz : (⟨(Q.symm x : E × ℝ).2,(Q.symm x).property.2⟩ : Icc (-ε) ε) =
            ⟨-ε,by constructor <;> linarith⟩ := Subtype.ext h
        rw [hz,bwA,h]
      · have hz : (⟨(Q.symm x : E × ℝ).2,(Q.symm x).property.2⟩ : Icc (-ε) ε) =
            ⟨ε,by constructor <;> linarith⟩ := Subtype.ext h
        rw [hz,aIi,h]
    change Q (P (Q.symm x)) = x
    rw [hp,Q.apply_symm_apply]
  · intro z
    rw [hval]
    exact ⟨rfl,hTv ⟨(z : E × ℝ).2,z.property.2⟩⟩
  · intro x
    have h := hval (Q.symm x)
    rw [Q.apply_symm_apply] at h
    rw [h]
    exact aX6 ⟨(Q.symm x : E × ℝ).2,(Q.symm x).property.2⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem aaTe
    {E : Type*} [Qa E] [Qb ℝ E]
    {C : Set E} (hC : Convex ℝ C) {y w x : E} {r t : ℝ}
    (hw : ball w r ⊆ interior C) (hx : x ∈ C) (hxy : x ∈ ball y r)
    (ht : t ∈ Ioo (0 : ℝ) 1) : x + t • (w - y) ∈ interior C := by
  have iJ : w + (x - y) ∈ ball w r := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left] using hxy
  have ahG := hC.openSegment_self_interior_subset_interior hx (hw iJ)
  have hpoint : x + t • (w - y) = AffineMap.lineMap x (w + (x-y)) t := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [hpoint]
  exact ahG (by rw [openSegment_eq_image_lineMap]; exact mem_image_of_mem _ ht)
theorem aaSZ
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {C U : Set E} (hC : Convex ℝ C) (hU : IsOpen U) {y w : E}
    (hy : y ∈ C) (hyU : y ∈ U) (hw : w ∈ interior C)
    (A : E →ᵃ[ℝ] ℝ) (hAw : A w = A y) :
    ∃ H : E ≃ₜ E,
      (∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF (H : E → E) K.space) ∧
      (∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
        fF (H.symm : E → E) K.space) ∧
      EqOn H id Uᶜ ∧ (∀ x, A (H x) = A x) ∧
      (∀ x ∈ C, H x ∈ interior C ∨ H x = x) ∧ H y ∈ interior C := by
  classical
  obtain ⟨r,hr,hrC⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  let V := U ∩ ball y r
  have hV : IsOpen V := hU.inter isOpen_ball
  have hyV : y ∈ V := ⟨hyU,mem_ball_self hr⟩
  obtain ⟨L,hL,hyL,hLV⟩ :=
    SimplicialComplex.a3s isCompact_singleton
      hV (singleton_subset_iff.mpr hyV)
  have hf : fF (fun _ : E => (1 : ℝ)) L.space :=
    ⟨L,hL,rfl,L.wY (ContinuousAffineMap.const ℝ E 1)⟩
  have hzero : ∀ x ∈ L.space ∩ (⊥ : SimplicialComplex ℝ E).space, (1 : ℝ) = 0 := by
    simp [SimplicialComplex.space_bot]
  obtain ⟨g,hgn,hgf,_,hgV,ε,hε,F,_,_,hF,K,hK,_,_,hg,hgK,_,hPL⟩ :=
    hf.qXA
      (fun _ _ => zero_le_one) (w-y) ⊥ Set.finite_empty hzero hV hLV isCompact_empty
  obtain ⟨M,hM⟩ := (K.adC hK).exists_bound_of_continuousOn hg.continuousOn
  have fHJ (x : E) : g x ≤ |M| + 1 := by
    by_cases hx : x ∈ K.space
    · exact (le_abs_self _).trans ((hM x hx).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))
    · rw [hgK x hx]
      positivity
  let τ := min ε (1 / (|M| + 1)) / 2
  have hτ : 0 < τ := half_pos (lt_min hε (by positivity))
  have hτε : τ ≤ ε := by dsimp [τ]; linarith [min_le_left ε (1/(|M|+1))]
  have fEt : τ * (|M| + 1) ≤ 1 / 2 := by
    have hmin : min ε (1/(|M|+1)) ≤ 1/(|M|+1) := min_le_right _ _
    have hprod := (le_div_iff₀ (by positivity : (0 : ℝ) < |M|+1)).mp hmin
    dsimp [τ]
    nlinarith
  let t : Icc (-ε) ε := ⟨τ,by constructor <;> linarith⟩
  let H := F t
  have oA (x : E) : H x = x + (τ * g x) • (w-y) := hF t x
  have ju (x : E) : A (H x) = A x := by
    rw [oA,add_comm]
    change A ((τ*g x) • (w-y) +ᵥ x) = A x
    rw [A.map_vadd,map_smul]
    have hdir : A.linear (w-y) = 0 := by
      simpa only [vsub_eq_sub,hAw,sub_self] using A.linearMap_vsub w y
    rw [hdir,smul_zero,zero_vadd]
  have lU (x : E) (hx : x ∈ C) (hpos : 0 < g x) : H x ∈ interior C := by
    have hxV : x ∈ V := by
      by_contra hnot
      exact hpos.ne' (hgV x hnot)
    rw [oA]
    apply aaTe hC hrC hx hxV.2
    refine ⟨mul_pos hτ hpos,?_⟩
    have hmul := mul_le_mul_of_nonneg_left (fHJ x) hτ.le
    linarith
  have eCs := hPL t
  refine ⟨H,eCs,H.mMC eCs,
    ?_,ju,?_,?_⟩
  · intro x hx
    rw [oA,hgV x (fun h => hx h.1),mul_zero,zero_smul,add_zero]
    rfl
  · intro x hx
    rcases (hgn x).eq_or_lt with hz | hp
    · right
      rw [oA,← hz,mul_zero,zero_smul,add_zero]
    · exact Or.inl (lU x hx hp)
  · apply lU y hy
    rw [hgf (interior_subset (hyL (mem_singleton y)))]
    exact zero_lt_one
end PoincareMT.aY
end
section
open Set Geometry
namespace aH4
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F]
theorem ab90 {u : E → F} {t : E → ℝ}
    {S : Set E} (hu : fF u S)
    (ht : fF t S) (r : ℝ) :
    fF (fun x => (u x, height r (t x))) S :=
  hu.prod_mk (rtN ht r)
end aH4
end
section
open Set
namespace aH4
variable {E X : Type*} [Qd E] [Zero E]
  [Qd X] [T2Space X]
theorem rtS {B : Set E} (hB : Qe B)
    {delta r : ℝ} (hr : 0 < r) (oT : 2 * r < delta)
    (c : E × ℝ → X) (hc : ContinuousOn c (B ×ˢ Icc (-delta) delta))
    (hi : Topology.IsEmbedding
      (fun z : (B ×ˢ Icc (-delta) delta : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (B ×ˢ Ioo (-delta) delta))) :
    ∃ D : C(unitInterval × X, X),
      (∀ y : X, D (0, y) = y) ∧
      (∀ (s : unitInterval) (z : E × ℝ), z ∈ B ×ˢ Icc (-delta) delta →
        D (s, c z) = c (z.1, move r s z.2)) ∧
      (∀ (s : unitInterval) (y : X),
        y ∉ c '' (B ×ˢ Ioo (-(2 * r)) (2 * r)) → D (s, y) = y) ∧
      (∀ (s : unitInterval) (x : E), x ∈ B → D (s, c (x, 0)) = c (x, 0)) ∧
      (∀ (s : unitInterval) (z : E × ℝ),
        z ∈ B ×ˢ ({-delta, delta} : Set ℝ) → D (s, c z) = c z) ∧
      ∀ z : E × ℝ, z ∈ B ×ˢ Icc (-r) r → D (1, c z) = c (z.1, 0) := by
  have hdelta : 0 < delta := by linarith
  let P : Set (E × ℝ) := B ×ˢ Icc (-delta) delta
  let A : Set X := c '' P
  have hA : Qe A := (hB.prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨k, hk, hleft, _, a29⟩ := hi.dth
  have hkA : Qf (fun y : A => k y) := hk.domRestrict
  let q : unitInterval × A → P := fun z =>
    ⟨((k z.2).1, move r z.1 (k z.2).2),
      ⟨(a29 z.2.property).1,
        gYr hr.le z.1.property (a29 z.2.property).2⟩⟩
  have hq : Qf q := by
    have jOS : Qf (fun z : unitInterval × A => k z.2) :=
      hkA.comp continuous_snd
    have ht : Qf (fun z : unitInterval × A =>
        move r z.1 (k z.2).2) :=
      (kqq r).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk jOS.snd)
    exact (jOS.fst.prodMk ht).subtype_mk _
  let G : C(unitInterval × A, X) := ⟨fun z => c (q z), hc.domRestrict.comp hq⟩
  let H : C(unitInterval × X, X) := ⟨Prod.snd, continuous_snd⟩
  have i1p {t : ℝ} (ht : t ∈ ({-delta, delta} : Set ℝ)) :
      t ∈ Icc (-delta) delta := by
    rcases ht with ht | ht
    · rw [ht]
      exact ⟨le_rfl, by linarith⟩
    · rw [ht]
      exact ⟨by linarith, le_rfl⟩
  have rtT (s : unitInterval) {t : ℝ}
      (ht : t ∈ ({-delta, delta} : Set ℝ)) : move r s t = t := by
    apply rtU hr.le
    rcases ht with ht | ht
    · rw [ht, abs_neg, abs_of_pos hdelta]
      exact oT.le
    · rw [ht, abs_of_pos hdelta]
      exact oT.le
  have cW : ∀ (s : unitInterval) (y : A), (y : X) ∈ frontier A →
      G (s, y) = H (s, y) := by
    intro s y hy
    obtain ⟨z, hz, hzy⟩ := rtQ hB hc ho hy
    have hzP : z ∈ P := ⟨hz.1, i1p hz.2⟩
    change c ((k y).1, move r s (k y).2) = (y : X)
    rw [← hzy, hleft z hzP, rtT s hz.2]
  obtain ⟨D, hinner, o9⟩ :=
    ContinuousMap.e4J hA.isClosed G H cW
  have hvalue (s : unitInterval) (z : E × ℝ) (hz : z ∈ P) :
      D (s, c z) = c (z.1, move r s z.2) := by
    have h := hinner s ⟨c z, ⟨z, hz, rfl⟩⟩
    change D (s, c z) = c ((k (c z)).1, move r s (k (c z)).2) at h
    simpa only [hleft z hz] using h
  have hzero (y : X) : D (0, y) = y := by
    by_cases hy : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hvalue 0 z hz]
      change c (z.1, move r 0 z.2) = c z
      rw [etT]
    · exact o9 0 y (fun h => hy (interior_subset h))
  have nT (s : unitInterval) (y : X)
      (hy : y ∉ c '' (B ×ˢ Ioo (-(2 * r)) (2 * r))) : D (s, y) = y := by
    by_cases hyA : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hyA
      have ht : 2 * r ≤ |z.2| := by
        by_contra ht
        have ht' : |z.2| < 2 * r := lt_of_not_ge ht
        exact hy ⟨z, ⟨hz.1, abs_lt.mp ht'⟩, rfl⟩
      rw [hvalue s z hz, rtU hr.le ht]
    · exact o9 s y (fun h => hyA (interior_subset h))
  refine ⟨D, hzero, hvalue, nT, ?_, ?_, ?_⟩
  · intro s x hx
    have hz : (x, (0 : ℝ)) ∈ P := ⟨hx, by constructor <;> linarith⟩
    rw [hvalue s (x, 0) hz]
    change c (x, move r s 0) = c (x, 0)
    rw [acai hr.le (show (0 : ℝ) ∈ Icc (-r) r by
      constructor <;> linarith), mul_zero]
  · intro s z hz
    rw [hvalue s z ⟨hz.1, i1p hz.2⟩, rtT s hz.2]
  · intro z hz
    have hzP : z ∈ P := ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    rw [hvalue 1 z hzP]
    change c (z.1, move r 1 z.2) = c (z.1, 0)
    rw [nbE, gdF hr.le hz.2]
end aH4
end
section
open Set Geometry
namespace aH4
variable {E X Y : Type*} [Qa E] [Qb ℝ E]
  [Qd X] [T2Space X] [Qd Y] [T1Space Y]
open Classical in
theorem acaf (L : SimplicialComplex ℝ E)
    (hL : L.faces.Finite) {delta r : ℝ} (hr : 0 < r) (oT : 2 * r < delta)
    (c : E × ℝ → X) (hc : ContinuousOn c (L.space ×ˢ Icc (-delta) delta))
    (hi : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-delta) delta : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (L.space ×ˢ Ioo (-delta) delta)))
    (q : C(X, Y)) (a b : Y) (hab : a ≠ b)
    (zW : ∀ x ∈ L.space, q (c (x, 0)) ∈ ({a, b} : Set Y)) :
    ∃ w : C(unitInterval × X, ℝ),
      (∀ y : X, w (0, y) = 0) ∧
      (∀ (s : unitInterval) (z : E × ℝ), z ∈ L.space ×ˢ Icc (-delta) delta →
        w (s, c z) = (s : ℝ) * (if q (c (z.1, 0)) = a then 1 else -1) *
          displacement r z.2) ∧
      (∀ (s : unitInterval) (y : X),
        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (s, y) = 0) ∧
      (∀ (s : unitInterval) (x : E), x ∈ L.space → w (s, c (x, 0)) = 0) ∧
      (∀ (s : unitInterval) (z : E × ℝ),
        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (s, c z) = 0) ∧
      (∀ (s : unitInterval) (y : X), |w (s, y)| ≤ r) ∧
      ∀ z : E × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
        (q (c (z.1, 0)) = a → w (1, c z) = z.2) ∧
        (q (c (z.1, 0)) = b → w (1, c z) = -z.2) := by
  have hdelta : 0 < delta := by linarith
  let P : Set (E × ℝ) := L.space ×ˢ Icc (-delta) delta
  let A : Set X := c '' P
  let sigma : E → ℝ := fun x => if q (c (x, 0)) = a then 1 else -1
  have hbase (x : E) (hx : x ∈ L.space) : (x, (0 : ℝ)) ∈ P :=
    ⟨hx, by constructor <;> linarith⟩
  have b7N : Qh (fun x : E => c (x, 0)) L.space :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn hbase
  have agN : Qh (fun x : E => q (c (x, 0))) L.space :=
    q.continuous.comp_continuousOn b7N
  have oO : Qh sigma L.space :=
    (L.ab1k hL agN
      ((finite_singleton b).insert a) zW
      (fun y => if y = a then (1 : ℝ) else -1)).continuousOn
  have acag (x : E) : |sigma x| = 1 := by
    dsimp only [sigma]
    split <;> norm_num
  have hA : Qe A :=
    ((L.adC hL).prod isCompact_Icc).image_of_continuousOn hc
  obtain ⟨k, hk, hleft, _, a29⟩ := hi.dth
  have hkA : Qf (fun y : A => k y) := hk.domRestrict
  let base : A → L.space := fun y => ⟨(k y).1, (a29 y.property).1⟩
  have acah : Qf base := hkA.fst.subtype_mk _
  have hsign : Qf (fun z : unitInterval × A => sigma (k z.2).1) :=
    (oO.domRestrict.comp acah).comp continuous_snd
  have htime : Qf (fun z : unitInterval × A =>
      displacement r (k z.2).2) :=
    (rtO r).comp (hkA.comp continuous_snd).snd
  let G : C(unitInterval × A, ℝ) :=
    ⟨fun z => (z.1 : ℝ) * sigma (k z.2).1 * displacement r (k z.2).2,
      ((continuous_subtype_val.comp continuous_fst).mul hsign).mul htime⟩
  let H : C(unitInterval × X, ℝ) := ⟨fun _ => 0, continuous_const⟩
  have i1p {t : ℝ} (ht : t ∈ ({-delta, delta} : Set ℝ)) :
      t ∈ Icc (-delta) delta := by
    rcases ht with ht | ht
    · rw [ht]
      exact ⟨le_rfl, by linarith⟩
    · rw [ht]
      exact ⟨by linarith, le_rfl⟩
  have rtP {t : ℝ} (ht : t ∈ ({-delta, delta} : Set ℝ)) :
      displacement r t = 0 := by
    apply nbF hr.le
    rcases ht with ht | ht
    · rw [ht, abs_neg, abs_of_pos hdelta]
      exact oT.le
    · rw [ht, abs_of_pos hdelta]
      exact oT.le
  have cW : ∀ (s : unitInterval) (y : A), (y : X) ∈ frontier A →
      G (s, y) = H (s, y) := by
    intro s y hy
    obtain ⟨z, hz, hzy⟩ := rtQ
      (L.adC hL) hc ho hy
    have hzP : z ∈ P := ⟨hz.1, i1p hz.2⟩
    change (s : ℝ) * sigma (k y).1 * displacement r (k y).2 = 0
    rw [← hzy, hleft z hzP, rtP hz.2, mul_zero]
  obtain ⟨w, hinner, o9⟩ :=
    ContinuousMap.e4J hA.isClosed G H cW
  have hvalue (s : unitInterval) (z : E × ℝ) (hz : z ∈ P) :
      w (s, c z) = (s : ℝ) * sigma z.1 * displacement r z.2 := by
    have h := hinner s ⟨c z, ⟨z, hz, rfl⟩⟩
    change w (s, c z) = (s : ℝ) * sigma (k (c z)).1 *
      displacement r (k (c z)).2 at h
    simpa only [hleft z hz] using h
  have hzero (y : X) : w (0, y) = 0 := by
    by_cases hy : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hvalue 0 z hz]
      change (0 : ℝ) * sigma z.1 * displacement r z.2 = 0
      rw [zero_mul, zero_mul]
    · exact o9 0 y (fun h => hy (interior_subset h))
  have nT (s : unitInterval) (y : X)
      (hy : y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r))) : w (s, y) = 0 := by
    by_cases hyA : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hyA
      have ht : 2 * r ≤ |z.2| := by
        by_contra ht
        have ht' : |z.2| < 2 * r := lt_of_not_ge ht
        exact hy ⟨z, ⟨hz.1, abs_lt.mp ht'⟩, rfl⟩
      rw [hvalue s z hz, nbF hr.le ht, mul_zero]
    · exact o9 s y (fun h => hyA (interior_subset h))
  refine ⟨w, hzero, hvalue, nT, ?_, ?_, ?_, ?_⟩
  · intro s x hx
    rw [hvalue s (x, 0) (hbase x hx)]
    have hv : displacement r 0 = 0 := by
      rw [displacement, gdF hr.le (show (0 : ℝ) ∈ Icc (-r) r by
        constructor <;> linarith), sub_self]
    rw [hv, mul_zero]
  · intro s z hz
    rw [hvalue s z ⟨hz.1, i1p hz.2⟩, rtP hz.2, mul_zero]
  · intro s y
    by_cases hy : y ∈ A
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hvalue s z hz]
      simpa only [abs_mul, acag, mul_one] using
        (rtR hr.le s.property z.2)
    · rw [o9 s y (fun h => hy (interior_subset h))]
      change |(0 : ℝ)| ≤ r
      simpa only [abs_zero] using hr.le
  · intro z hz
    have hzP : z ∈ P := ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have hw : w (1, c z) = sigma z.1 * z.2 := by
      rw [hvalue 1 z hzP]
      change (1 : ℝ) * sigma z.1 * displacement r z.2 = sigma z.1 * z.2
      rw [one_mul, displacement, gdF hr.le hz.2, sub_zero]
    constructor
    · intro ha
      rw [hw]
      simp only [sigma, if_pos ha, one_mul]
    · intro hb
      have hne : q (c (z.1, 0)) ≠ a := by
        rw [hb]
        exact Ne.symm hab
      rw [hw]
      simp only [sigma, if_neg hne, neg_one_mul]
end aH4
end
section
open Set
namespace Geometry
variable {E V X ι : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qd X] {e : ι → Qc X V}
theorem e5.eBY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (G : Qc X V)
    (lV : ∀ i, (e i).symm.trans G ∈ jz V)
    (x : K.space) (hxG : f x ∈ G.source) :
    ∃ (N : SimplicialComplex ℝ E) (W : Set K.space),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧
      Subtype.val '' W ⊆ N.space ∧ MapsTo f N.space G.source ∧
      fF (G ∘ f) N.space := by
  obtain ⟨i, J, U, _, _, hU, hxU, hUJ, hfi, aae⟩ := hf.coordinates x
  let O : Set K.space := U ∩ (fun y => f y) ⁻¹' G.source
  have hO : IsOpen O := hU.inter (G.open_source.preimage hf.continuousOn.domRestrict)
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.a7f hK x hO ⟨hxU, hxG⟩
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hUJ ⟨⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1,
      rfl⟩
  have hNG : MapsTo f N.space G.source := by
    intro y hy
    exact (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
  have apo := ((aTW V _).mp (lV i)).1
  have akj := apo.afH (aae.restrict N hN hNJ) (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ G.source
    refine ⟨(e i).map_source (hfi (hNJ hy)), ?_⟩
    rw [(e i).left_inv (hfi (hNJ hy))]
    exact hNG hy)
  refine ⟨N, W, hN, hNK, hW, hxW, hWN, hNG, akj.congr ?_⟩
  intro y hy
  change G ((e i).symm (e i (f y))) = G (f y)
  rw [(e i).left_inv (hfi (hNJ hy))]
end Geometry
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X Y ι κ : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qd X] [Qd Y] {R : Set X} {T : Set Y}
theorem gXQ
    (e : ι → Qc X V3)
    (d : κ → Qc Y V3)
    (he : j3 e R) (hd : j3 d T) (f : C(R, T))
    (biy : ∀ x : R,
      ∃ (K : SimplicialComplex ℝ E) (q : E → R) (z : K.space),
        K.faces.Finite ∧ Qh q K.space ∧
        Topology.IsEmbedding (fun u : K.space => q u) ∧ q z = x ∧
        range (fun u : K.space => q u) ∈ 𝓝 x ∧
        e5 e (fun u => (q u : X)) K.space ∧
        e5 d (fun u => (f (q u) : Y)) K.space) :
    aa8 e d f := by
  classical
  refine ⟨he, hd, isOpen_univ, ?_⟩
  intro x _
  obtain ⟨K, q, z, hK, _, hQ, hqz, hrange, akv, gcW⟩ := biy x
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
open Set Module
namespace PoincareMT.aY
theorem achu
    {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (L : Submodule ℤ (κ → ℝ)) (L' : Submodule ℤ (κ' → ℝ))
    (A : (κ → ℝ) ≃L[ℝ] (κ' → ℝ))
    (hA : L.map (A.toLinearEquiv.restrictScalars ℤ).toLinearMap = L') :
    ∃ q : ((κ → ℝ) ⧸ L.toAddSubgroup) ≃ₜ ((κ' → ℝ) ⧸ L'.toAddSubgroup),
      ∀ x : κ → ℝ, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x) := by
  let e := Submodule.Quotient.equiv L L' (A.toLinearEquiv.restrictScalars ℤ) hA
  refine ⟨{ toEquiv := e.toEquiv, continuous_toFun := ?_, continuous_invFun := ?_ },
    fun _ => rfl⟩
  · apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    change Qf (fun x : κ → ℝ =>
      (QuotientAddGroup.mk (A x) : (κ' → ℝ) ⧸ L'.toAddSubgroup))
    exact QuotientAddGroup.continuous_mk.comp A.continuous
  · apply QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    change Qf (fun x : κ' → ℝ =>
      (QuotientAddGroup.mk (A.symm x) : (κ → ℝ) ⧸ L.toAddSubgroup))
    exact QuotientAddGroup.continuous_mk.comp A.symm.continuous
theorem rqb
    {κ κ' : Type*} [Fintype κ] [Fintype κ'] (σ : κ ≃ κ')
    (L : Submodule ℤ (κ → ℝ)) (L' : Submodule ℤ (κ' → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] :
    ∃ A : (κ → ℝ) ≃L[ℝ] (κ' → ℝ),
      L.map (A.toLinearEquiv.restrictScalars ℤ).toLinearMap = L' ∧
      ∃ q : ((κ → ℝ) ⧸ L.toAddSubgroup) ≃ₜ ((κ' → ℝ) ⧸ L'.toAddSubgroup),
        ∀ x : κ → ℝ, q (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x) := by
  let b := (IsZLattice.basis L).ofZLatticeBasis ℝ
  let b' := (IsZLattice.basis L').ofZLatticeBasis ℝ
  let A := (b.equiv b' σ).toContinuousLinearEquiv
  have hA : L.map (A.toLinearEquiv.restrictScalars ℤ).toLinearMap = L' := by
    rw [← (IsZLattice.basis L).ofZLatticeBasis_span ℝ]
    change (Submodule.span ℤ (range b)).map
      ((b.equiv b' σ).restrictScalars ℤ).toLinearMap = L'
    rw [ZSpan.map, Basis.map_equiv]
    simp only [Basis.coe_reindex, Equiv.symm_symm]
    rw [σ.surjective.range_comp]
    exact (IsZLattice.basis L').ofZLatticeBasis_span ℝ
  exact ⟨A, hA, achu L L' A hA⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X Y X' Y' α β : Type*}
  [Qd X] [Qd Y]
  [Qd X'] [Qd Y']
theorem aa8.df5
    {e : α → Qc X (Fin 3 → ℝ)}
    {d : β → Qc Y (Fin 3 → ℝ)} {R : Set X} {T : Set Y}
    {f : C(R, T)} (hf : aa8 e d f)
    (h : X' ≃ₜ X) (k : Y' ≃ₜ Y)
    (f' : C(h ⁻¹' R, k ⁻¹' T))
    (hmap : ∀ x, k (f' x) = f ⟨h x, x.property⟩) :
    aa8 (fun i => h.transOpenPartialHomeomorph (e i))
      (fun j => k.transOpenPartialHomeomorph (d j)) f' := by
  let q : (h ⁻¹' R) ≃ₜ R := h.subtype (fun _ => Iff.rfl)
  refine ⟨hf.bh2.df5 h,
    hf.ciT.df5 k, isOpen_univ, ?_⟩
  intro x _
  obtain ⟨i, j, K, V, F, hK, hV, hxV, _, hVe, hVK, hKt, hKU, hF, aae⟩ :=
    hf.coordinates (q x) (mem_univ _)
  refine ⟨i, j, K, q ⁻¹' V, F, hK, hV.preimage q.continuous, hxV,
    subset_univ _, ?_, ?_, hKt, ?_, hF, ?_⟩
  · intro y hy
    exact hVe hy
  · rintro z ⟨y, hy, rfl⟩
    exact hVK ⟨q y, hy, rfl⟩
  · intro z hz
    obtain ⟨y, _, hy⟩ := hKU hz
    refine ⟨q.symm y, mem_univ _, ?_⟩
    change h.symm y.val = h.symm ((e i).symm z)
    rw [hy]
  · intro y hy hyK
    obtain ⟨hyj, hFy⟩ := aae (q y) hy hyK
    change k (f' y) ∈ (d j).source ∧ F (e i (h y)) = d j (k (f' y))
    rw [hmap]
    exact ⟨hyj, hFy⟩
theorem aa8.achs
    {e : α → Qc X (Fin 3 → ℝ)}
    {d : β → Qc Y (Fin 3 → ℝ)}
    {R : Set X} {T : Set Y} {R' : Set X'} {T' : Set Y'}
    {f : C(R, T)} (hf : aa8 e d f)
    (h : X' ≃ₜ X) (k : Y' ≃ₜ Y)
    (hR : R' = h ⁻¹' R) (hT : T' = k ⁻¹' T)
    (f' : C(R', T'))
    (hmap : ∀ x, k (f' x) = f ⟨h x, hR ▸ x.property⟩) :
    aa8 (fun i => h.transOpenPartialHomeomorph (e i))
      (fun j => k.transOpenPartialHomeomorph (d j)) f' := by
  subst R'
  subst T'
  exact hf.df5 h k f' hmap
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
variable {ι κ α β : Type*} [Fintype ι]
  (L : Submodule ℤ (κ → ℝ))
theorem acGH : PathConnectedSpace (abh ι κ L) := by
  let : PathConnectedSpace (closedBall (0 : ι → ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : ι → ℝ) 1).isPathConnected
        ⟨0, by simp⟩)
  let : PathConnectedSpace ((κ → ℝ) ⧸ L.toAddSubgroup) :=
    (QuotientAddGroup.mk'_surjective L.toAddSubgroup).pathConnectedSpace
      QuotientAddGroup.continuous_mk
  infer_instance
theorem ab6j
    (e : α → Qc (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qc (lY ι κ L) (Fin 3 → ℝ))
    (phi psi : C(abh ι κ L, abh ι κ L))
    (F : (ContinuousMap.id (abh ι κ L)).HomotopyRel phi
      (agD ι κ L))
    (G : phi.HomotopyRel psi (agD ι κ L))
    (aad : aa8 e d (acD ι κ L psi))
    (hcover : IsCoveringMap psi) :
    ∃ g : abh ι κ L ≃ₜ abh ι κ L,
      (∀ x, g x = psi x) ∧
      bbz e d (bjS ι κ L g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ (agD ι κ L)) ∧
      Nonempty ((ContinuousMap.id (abh ι κ L)).HomotopyRel
        ⟨g, g.continuous⟩ (agD ι κ L)) := by
  let : PathConnectedSpace (abh ι κ L) := acGH L
  let H := F.trans G
  let g := hcover.rE2 H
  have hg : (⟨g, g.continuous⟩ : C(abh ι κ L, abh ι κ L)) = psi := by
    apply ContinuousMap.ext
    intro x
    rfl
  have hPL : aa8 e d
      ⟨bjS ι κ L g,
        (bjS ι κ L g).continuous⟩ := by
    change aa8 e d (acD ι κ L ⟨g, g.continuous⟩)
    rwa [hg]
  refine ⟨g, fun _ => rfl, hPL.m8G, ?_, ?_⟩
  · rw [hg]
    exact ⟨G⟩
  · rw [hg]
    exact ⟨H⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
theorem rpv {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = 1) :
    ({a : closedBall (0 : ι → ℝ) 1 | ‖(a : ι → ℝ)‖ = 1} :
      Set (closedBall (0 : ι → ℝ) 1)).Finite := by
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hι
  let : Unique ι := u
  let E := IsometryEquiv.funUnique ι ℝ
  have hE0 : E 0 = 0 := rfl
  have hpre : E ⁻¹' sphere (0 : ℝ) 1 = sphere (0 : ι → ℝ) 1 := by
    simpa only [hE0] using E.isometry.preimage_sphere 0 1
  have aaW : (sphere (0 : ι → ℝ) 1).Finite := by
    rw [← hpre, Real.sphere_eq_pair 0 (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Finite.preimage E.injective.injOn ((finite_singleton _).insert _)
  have lW : {a : closedBall (0 : ι → ℝ) 1 | ‖(a : ι → ℝ)‖ = 1} =
      (Subtype.val : closedBall (0 : ι → ℝ) 1 → (ι → ℝ)) ⁻¹' sphere 0 1 := by
    ext a
    simp only [mem_ofPred_eq, mem_preimage, mem_sphere_zero_iff_norm]
  rw [lW]
  exact Set.Finite.preimage Subtype.val_injective.injOn aaW
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E F G X ι : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
  [Qd X]
theorem e5.na4
    {e : ι → Qc X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {f : E → X} (P : SimplicialComplex ℝ E) (hP : P.faces.Finite)
    (hf : e5 e f P.space)
    (hinj : IsLocallyInjective (fun x : P.space => f x))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    {q : G → E} (hq : Qh q K.space)
    (hqP : MapsTo q K.space P.space)
    (hfq : e5 e (f ∘ q) K.space) :
    fF q K.space := by
  apply K.duf hK
  intro x
  let qP : K.space → P.space := fun y => ⟨q y, hqP y.property⟩
  have hqPc : Qf qP := hq.domRestrict.subtype_mk _
  obtain ⟨U, hU, hqxU, hfU⟩ := hinj (qP x)
  obtain ⟨P₀, W, hP₀, aGq, hW, hqxW, hWP₀, rt9⟩ :=
    P.a7f hP (qP x) hU hqxU
  have hfP₀ : InjOn f P₀.space := by
    intro y hy z hz heq
    exact congrArg Subtype.val (hfU
      (rt9 (show (⟨y, aGq hy⟩ : P.space) ∈ Subtype.val ⁻¹' P₀.space from hy))
      (rt9 (show (⟨z, aGq hz⟩ : P.space) ∈ Subtype.val ⁻¹' P₀.space from hz))
      heq)
  obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNW⟩ :=
    K.a7f hK x (hW.preimage hqPc) hqxW
  have hqN : MapsTo q N.space P₀.space := by
    intro y hy
    exact hWP₀ ⟨qP ⟨y, hNK hy⟩,
      hNW (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy), rfl⟩
  have hlift := (hf.restrict_finite P₀ hP₀ aGq).a4T
    lV hfP₀ N hN (hq.mono hNK) hqN (hfq.restrict_finite N hN hNK)
  obtain ⟨L, hL, hLN, hqL⟩ := hlift
  exact ⟨L, V, hL, hV, hxV, fun y hy => hLN.symm.subset (hVN hy), hqL⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E V M ι σ : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qd M] [Finite σ]
  {e : ι → Qc M V}
theorem dJD
    (ejG : ∀ x : M, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : σ → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    {f : E → M} (hf : Qh f K.space)
    (hPL : ∀ i, e5 e f (J i).space)
    (hcover : K.space ⊆ ⋃ i, (J i).space) :
    e5 e f K.space := by
  classical
  refine ⟨hf, ?_⟩
  intro x
  obtain ⟨j, hxj⟩ := ejG (f x)
  let O : Set K.space := (fun y => f y) ⁻¹' (e j).source
  have hO : IsOpen O := (e j).open_source.preimage hf.domRestrict
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.a7f hK x hO hxj
  have hNj : MapsTo f N.space (e j).source := by
    intro y hy
    exact hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)
  have aiE (i : σ) : ∃ C : SimplicialComplex ℝ E,
      C.faces.Finite ∧ C.space = N.space ∩ (J i).space ∧
      C.n9 ((e j) ∘ f) := by
    obtain ⟨L, hL, bQL⟩ := N.a2f (J i) hN (hJ i)
    have hLN : L.space ⊆ N.space := fun y hy => (bQL.subset hy).1
    have hLJ : L.space ⊆ (J i).space := fun y hy => (bQL.subset hy).2
    have hfL := (hPL i).restrict_finite L hL hLJ
    have aae := hfL.dIF lV L hL j
      (fun y hy => hNj (hLN hy))
    obtain ⟨C, hC, hCL, hFC⟩ := aae
    exact ⟨C, hC, hCL.trans bQL, hFC⟩
  choose C hC kZ5 hFC using aiE
  have aca9 : N.space ⊆ ⋃ i, (C i).space := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hNK hy))
    exact mem_iUnion.mpr ⟨i, (kZ5 i).symm.subset ⟨hy, hi⟩⟩
  exact ⟨j, N, W, hN, hNK, hW, hxW, hWN, hNj,
    kqx N hN C hC hFC aca9⟩
end Geometry
end
section
open Set
namespace PoincareMT.aY.dO.Annuli
theorem kfa
    {E F : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    {D U W : Set E} {B V Z : Set F} {a b : E} {c d : F}
    (hD : c8 (ℝ × ℝ) D (U ∪ W))
    (hB : c8 (ℝ × ℝ) B (V ∪ Z))
    (hU : c8 ℝ U {a, b}) (hW : c8 ℝ W {a, b})
    (hV : c8 ℝ V {c, d})
    (hUW : U ∩ W = {a, b}) (hVZ : V ∩ Z = {c, d})
    (r : W ≃ₜ Z) (hr : r.f8)
    (hra : (r ⟨a, hW.1 (by simp)⟩ : F) = c)
    (hrb : (r ⟨b, hW.1 (by simp)⟩ : F) = d) :
    ∃ H : D ≃ₜ B, H.f8 ∧
      (∀ x : W, (H ⟨x, hD.1 (Or.inr x.property)⟩ : F) = r x) ∧
      (∀ x : D, (x : E) ∈ U ↔ (H x : F) ∈ V) ∧
      ∀ x : D, (x : E) ∈ W ↔ (H x : F) ∈ Z := by
  have rP (x : W) : (x : E) ∈ ({a, b} : Set E) ↔
      (r x : F) ∈ ({c, d} : Set F) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (hx | hx)
      · exact Or.inl ((congrArg (fun z : W ↦ (r z : F)) (Subtype.ext hx)).trans hra)
      · exact Or.inr ((congrArg (fun z : W ↦ (r z : F)) (Subtype.ext hx)).trans hrb)
    · rintro (hx | hx)
      · exact Or.inl (congrArg Subtype.val (r.injective (Subtype.ext (hx.trans hra.symm))))
      · exact Or.inr (congrArg Subtype.val (r.injective (Subtype.ext (hx.trans hrb.symm))))
  obtain ⟨H, hH, hHr, hHU, hHW⟩ :=
    hD.c42 hB hU hV hUW hVZ r hr rP
  exact ⟨H, hH, fun x ↦ congrArg Subtype.val (hHr x), hHU, hHW⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem bJ0 (L : SimplicialComplex ℝ E)
    (hL : L.faces.Finite) {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ (E × ℝ),
      K.faces.Finite ∧ K.space = L.space ×ˢ Icc a b := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 hab
  obtain ⟨K, hK, hKs, _⟩ := L.bwJ J hL hJ
  exact ⟨K, hK, hKs.trans (congrArg (fun t => L.space ×ˢ t) hJI)⟩
end Geometry.SimplicialComplex
end
