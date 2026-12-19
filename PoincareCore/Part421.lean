/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part418
import PoincareCore.Part419
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
local notation:max "Qd" => NormedAddCommGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {V : aew.{u}}
  (G : ab9 V (acV ⊤))
private local instance : Qb G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : ChartedSpace E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem xQu
    (P : alX.{u}) (F : ℕ → kW.{u})
    (R : ∀ i, aG8 (V.flow i) (F i))
    {kappa C : ℝ} (aaS : 0 < kappa)
    (hnc : cCy G.limit kappa) :
    letI : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
    let K : oz 3 G.limit.rS.carrier :=
      (exB P.m04 G.limit kappa aaS hnc).certificate.solution
    ∀ _N : d94 K 0 C,
      ∀ᶠ k in atTop,
        let f := bll G F R k
        let g := M13.ado
          ((F (G.subsequence k)).metric
            ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
          (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
        let D := M13.aol
          ((F (G.subsequence k)).connection
            ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
          (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
        ∃ fnL : aBD g D C,
          fnL.carrier = f.target ∧ f G.limit.base ∈ fnL.carrier := by
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  dsimp only
  intro N
  obtain ⟨_a, _ha, _hsec, b1Q⟩ :=
    pOy G P F R aaS hnc N
  filter_upwards [b1Q,
    xQa G P F R aaS hnc N]
    with k hs hd
  let f := bll G F R k
  let g : RiemannianMetric 3
      ((F (G.subsequence k)).slice
        ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k))).carrier :=
    M13.ado ((F (G.subsequence k)).metric
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
      (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  let D : aO g := M13.aol
    ((F (G.subsequence k)).connection
      ((V.base (G.subsequence k)).1 + 0 / V.scale (G.subsequence k)))
    (V.scale (G.subsequence k)) (V.aez (G.subsequence k))
  have hsource : f.source = univ :=
    (ddH _ _ _ _ _ _).trans hs.1
  have hf : Continuous f :=
    continuousOn_univ.mp (hsource ▸ f.contMDiffOn_toFun.continuousOn)
  have himage : f '' univ = f.target := by
    simpa only [hsource] using f.toPartialEquiv.image_source_eq_target
  let fnL : aBD g D C := {
    an2 := N.an2
    basepoint := f G.limit.base
    carrier := f.target
    arX := hs.2.1
    compact := himage ▸ N.compact.image hf
    topology := by
      rcases N.topology with hK | hK
      · exact Or.inl ⟨pOx f hsource
          (Classical.choice hK) G.limit.base hs.2.1⟩
      · exact Or.inr ⟨pOx f hsource
          (Classical.choice hK) G.limit.base hs.2.1⟩
    bPk := fun x hx u v huv => (hs.2.2.2 x hx u v huv).1
    a6h := fun x hx u v huv => (hs.2.2.2 x hx u v huv).2
    bIJ := hd.2.2.1
    bvH := hd.2.2.2
  }
  exact ⟨fnL, rfl, f.map_source (hsource.symm ▸ mem_univ G.limit.base)⟩
end PoincareMT.je
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aiV.aaC7
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : e5 e p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
        (beB : dO.aeD 8 1 ⊆ P.inside)
    {S : Set (lY ι κ L)} (s : oG e S)
    {A U C : Set P2} {f : P2 → lY ι κ L}
    {u0 u1 c d : P2} (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {u0,u1}) (hC : c8 ℝ C {u0,u1})
    (hUC : U ∩ C = {u0,u1}) (hu : u0 ≠ u1)
    (hf : e5 e f A) (hfi : InjOn f A)
    (hS : f '' A ∩ S = f '' C)
    (hF : f '' A ∩ frontier (closure (p7 ι κ L \ D)) = f '' U)
    (hPS : p '' P.boundary ℝ ⊆ S)
    (hc : c ∈ P.boundary ℝ) (hd : d ∈ P.boundary ℝ) (hcd : c ≠ d)
    (h0 : f u0 = p c) (h1 : f u1 = p d)
    (hinter : f '' U ∩ p '' P.boundary ℝ = {f u0,f u1}) :
    let E := closure (p7 ι κ L \ D)
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ j : (Fin 2 → ℝ) → lY ι κ L,
        e5 e j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
        j '' closedBall 0 1 ⊆ frontier E ∧
        (j '' sphere 0 1 = f '' U ∪ p '' V ∨
         j '' sphere 0 1 = f '' U ∪ p '' W) ∧
        Disjoint (j '' (closedBall 0 1 \ sphere 0 1)) (p '' P.boundary ℝ) ∧
        ∀ (m : ℕ) (Q : Polygon P2 (m+3)), Q.vH →
          Function.Injective Q →
          (∀ x ∈ Q.boundary ℝ,-1 < depth 8 x ∧ depth 8 x < 1) →
          dO.aeD 8 1 ⊆ Q.inside →
          Disjoint (j '' sphere 0 1) (p '' Q.boundary ℝ) →
          Disjoint (j '' closedBall 0 1) (p '' Q.boundary ℝ) := by
  classical
  intro E
  let X := lY ι κ L
  have heE : j3 e E := b.dX2 he hdim hi
  let : ConnectedSpace (frontier E) :=
    isConnected_iff_connectedSpace.mp (b.keB he hdim hi)
  obtain ⟨V,W,hV,hW,hVW,e1d,O,hO,hK,hsc,kZ,lW,hdis,bfI⟩ :=
    b.aaFO he hdim hi p hp.continuousOn hpi
      cW kL hint rP P hP hPi ahb beB s hA hU hC hUC hu
      hf.continuousOn hfi hS hF hPS hc hd hcd h0 h1 hinter
  have hUA : U ⊆ A := subset_union_left.trans hA.1
  have f69 : P.boundary ℝ ⊆ Ann := fun z hz =>
    arO.mpr ⟨(ahb z hz).1.le,(ahb z hz).2.le⟩
  have finish (Z : Set P2) (hZ : c8 ℝ Z {c,d})
      (hZP : Z ⊆ P.boundary ℝ)
      (ftC : (Subtype.val : frontier E → X) '' frontier O = f '' U ∪ p '' Z) :
      ∃ j : (Fin 2 → ℝ) → X,
        e5 e j (closedBall 0 1) ∧ InjOn j (closedBall 0 1) ∧
        j '' closedBall 0 1 ⊆ frontier E ∧
        j '' sphere 0 1 = f '' U ∪ p '' Z ∧
        Disjoint (j '' (closedBall 0 1 \ sphere 0 1)) (p '' P.boundary ℝ) ∧
        ∀ (m : ℕ) (Q : Polygon P2 (m+3)), Q.vH →
          Function.Injective Q →
          (∀ x ∈ Q.boundary ℝ,-1 < depth 8 x ∧ depth 8 x < 1) →
          dO.aeD 8 1 ⊆ Q.inside →
          Disjoint (j '' sphere 0 1) (p '' Q.boundary ℝ) →
          Disjoint (j '' closedBall 0 1) (p '' Q.boundary ℝ) := by
    have hInt : f '' U ∩ p '' Z = {f u0,f u1} := by
      apply Subset.antisymm
      · exact (inter_subset_inter_right _ (image_mono hZP)).trans hinter.subset
      · intro x hx
        rcases mem_insert_iff.mp hx with rfl | hx
        · exact ⟨mem_image_of_mem f (hU.1 (by simp)),
            ⟨c,hZ.1 (by simp),h0.symm⟩⟩
        · rw [mem_singleton_iff] at hx
          subst x
          exact ⟨mem_image_of_mem f (hU.1 (by simp)),
            ⟨d,hZ.1 (by simp),h1.symm⟩⟩
    obtain ⟨H,j,hj,hji,hjH,himage,hjr⟩ :=
      heE.aaFP hU hZ hu hcd
        (by
          obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hU
          exact hKs ▸ hf.restrict_finite K hK (hKs.subset.trans hUA))
        (by
          obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hZ
          exact hKs ▸ hp.restrict_finite K hK (hKs.subset.trans (hZP.trans f69)))
        (hfi.mono hUA)
        (hpi.mono (hZP.trans f69)) h0 h1 hInt hO hK hsc kZ ftC
    have bbm : j '' closedBall 0 1 ⊆ frontier E := by
      rw [himage]
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    have bgg : j '' sphere 0 1 = f '' U ∪ p '' Z := by
      apply Subset.antisymm
      · rintro _ ⟨z,hz,rfl⟩
        exact (hjr ⟨z,sphere_subset_closedBall hz⟩).mpr hz
      · intro x hx
        have hxK : x ∈ (Subtype.val : frontier E → X) '' closure O :=
          image_mono frontier_subset_closure (ftC.symm.subset hx)
        rw [←himage] at hxK
        obtain ⟨z,hz,rfl⟩ := hxK
        exact ⟨z,(hjr ⟨z,hz⟩).mp hx,rfl⟩
    refine ⟨j,?_,?_,bbm,bgg,?_,?_⟩
    · exact hj
    · intro x hx y hy hh
      exact congrArg Subtype.val (hji.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hh)
    · apply disjoint_left.mpr
      rintro x ⟨z,hz,rfl⟩ aj8
      have hzk := himage.subset (mem_image_of_mem j hz.1)
      obtain ⟨y,hy,a0u⟩ := hzk
      have hyn : y ∉ frontier O := by
        intro hyr
        have brL := ftC.subset (mem_image_of_mem Subtype.val hyr)
        rw [a0u] at brL
        exact hz.2 ((hjr ⟨z,hz.1⟩).mp brL)
      have hyO : y ∈ O := by
        have hh : y ∈ closure O \ frontier O := ⟨hy,hyn⟩
        rwa [closure_sdiff_frontier,hO.interior_eq] at hh
      exact disjoint_left.mp hdis ⟨y,hyO,a0u⟩ aj8
    · intro m Q hQ hQi gSc mJj hQr
      let jF : C(closedBall (0 : Fin 2 → ℝ) 1,frontier E) :=
        ⟨fun z => ⟨j z,bbm (mem_image_of_mem j z.property)⟩,
          hj.continuousOn.domRestrict.subtype_mk _⟩
      have hjiF : Function.Injective jF := fun x y hh =>
        hji.injective (congrArg Subtype.val hh)
      have hjFO : range jF ⊆ closure O := by
        rintro _ ⟨z,rfl⟩
        obtain ⟨y,hy,hyz⟩ := himage.subset (mem_image_of_mem j z.property)
        exact (Subtype.ext hyz : y = jF z) ▸ hy
      have aaFS : ¬p '' Q.boundary ℝ ⊆ Subtype.val '' closure O := by
        intro hsub
        apply bfI jF hjiF hjFO m Q hQ hQi gSc mJj
        intro x hx
        obtain ⟨z,hz,hzx⟩ := himage.symm.subset (hsub hx)
        exact ⟨jF ⟨z,hz⟩,mem_range_self _,hzx⟩
      have qSQ : Q.boundary ℝ ⊆ Ann := fun z hz =>
        arO.mpr ⟨(gSc z hz).1.le,(gSc z hz).2.le⟩
      have hT : p '' Ann = E ∩ D :=
        (f67 p hp.continuousOn cW kL hint rP).trans
          (he.e1l b.ball.isCompact.isClosed b.a0c
            b.ball.aJn).symm
      have hTF : p '' Ann ⊆ frontier E := by
        obtain ⟨_,_,_,kS,_,_,f68⟩ := b.bQQ he hdim hi
        intro x hx
        rw [f68,←kS]
        exact Or.inl (hT.subset hx)
      rw [himage]
      apply aaFT hO
        ((Q.cvZ hQ hQi).isPreconnected.image p (hp.continuousOn.mono qSQ))
        ((image_mono qSQ).trans hTF) ?_ aaFS
      rw [ftC,←bgg]
      exact hQr
  refine ⟨V,W,hV,hW,hVW,e1d,?_⟩
  rcases lW with lW | lW
  · obtain ⟨j,hj,hji,mJk,hjr,hdisj,aSe⟩ :=
      finish V hV (fun z hz => hVW.subset (Or.inl hz)) lW
    exact ⟨j,hj,hji,mJk,Or.inl hjr,hdisj,aSe⟩
  · obtain ⟨j,hj,hji,mJk,hjr,hdisj,aSe⟩ :=
      finish W hW (fun z hz => hVW.subset (Or.inr hz)) lW
    exact ⟨j,hj,hji,mJk,Or.inr hjr,hdisj,aSe⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Rim" => sphere (0 : Fin 2 → ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem oG.aaDd
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {R S E D : Set X}
    (s : oG e S) (he : j3 e R) (heE : j3 e E) (hR : Qc R)
    (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (hE : IsClosed E) (hER : E ⊆ R)
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (hDQ : D ⊆ Q.source)
    (hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (hCQ : S ∩ frontier E ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ frontier E))
    (hpres : asa G.space)
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (mD : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : Qa V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (hmin : ∀ d : Set X × Qa X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : Qa V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2} (p : P2 → X)
    (hp : e5 e p K.space) (hpi : InjOn p K.space) (hps : p '' K.space = S ∩ E)
    (dH9 : ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B)
    {C Z q : Set P2}
    (hC : c8 ℝ C (C ∩ B)) (hCK : C ⊆ K.space)
    (g : P2 → X) (hg : e5 e g Z) (hgi : InjOn g Z)
    (hZ : c8 ℝ Z q) (hgZ : g '' Z ⊆ S ∩ frontier E)
    (hgq : g '' q = p '' (C ∩ B))
    (hinter : p '' C ∩ g '' Z = p '' (C ∩ B))
    (hno : ¬ ∃ A U : Set P2, c8 P2 A (U ∪ C) ∧
      c8 ℝ U (U ∩ C) ∧ A ⊆ K.space ∧ A ∩ B = U)
    (aaDe : Qc E)
    {W : Set X} (heW : j3 e W) (mIN : j3 e (E ∩ W))
    (hWS : frontier W = S)
    {d r : Set P2} (hd : c8 P2 d r)
    (f : P2 → X) (hf : e5 e f d) (hfi : InjOn f d)
    (hfEW : f '' d ⊆ E ∩ W) (hfS : f '' d ∩ S = f '' r)
    (e1e : f '' r = p '' C ∪ g '' Z) : False := by
  have g6Z : ∀ x ∈ frontier E ∩ frontier W,
      ∃ T : Qa X V3,
        x ∈ T.source ∧ T x = 0 ∧
        (∀ i,(e i).symm.trans T ∈ jz V3) ∧
        (∀ y ∈ T.source,y ∈ frontier E ↔ T y 0 = 0) ∧
        ∀ y ∈ T.source,y ∈ frontier W ↔ T y 1 = 0 := by
    intro x hx
    have ftA : x ∈ S ∩ frontier E := ⟨hWS ▸ hx.2,hx.1⟩
    obtain ⟨T,hxT,_,_,hT0,hT,_,hTS,hTE⟩ :=
      mD (Q x) (hGs.symm.subset (mem_image_of_mem Q ftA)) univ isOpen_univ (mem_univ _)
    obtain ⟨H,hxH,hH0,hH,hHS,hHE⟩ :=
      ftB Q hQ T hT (hCQ ftA) hxT hT0 hTS hTE
    exact ⟨H,hxH,hH0,hH,hHE,hWS.symm ▸ hHS⟩
  have hfW : f '' d ∩ frontier W = f '' r := by rwa [hWS]
  obtain ⟨k,hk,hki,hkE,_,H,hH0,hH1,dso⟩ :=
    aaDg aaDe heE heW mIN g6Z
      hd f hf hfi hfEW hfW
  rw [hWS] at dso
  exact s.aaDh he heE hR hSR hn hE hER
    Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin K hK p hp hpi hps dH9
    hC hCK g hg hgi hZ hgZ hgq hinter hno hd f k hfi e1e hk hki hkE
    H hH0 hH1 dso
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem oG.aasa
    {X E ι : Type*} [MetricSpace X]
    [Qd E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R S O₀ : Set X}
    (s : oG e S) (hR : Qc R) (hRc : IsConnected R)
    (he : j3 e R) (hSR : S ⊆ interior R)
    (W₀ : (S × unitInterval) ≃ₜ closure O₀) (mGN : IsOpen O₀)
    (aYm : closure O₀ ⊆ interior R)
    (hO₀ : ∀ z, (W₀ z : X) ∈ O₀ ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS₀ : ∀ z, (W₀ z : X) ∈ S ↔ (z.2 : ℝ) = 1 / 2)
    (aQz : S ⊆ closure O₀)
    (hQ₀ : Qc (R \ O₀)) (aVX : j3 e (R \ O₀))
    (D₀ : Bool → Set X) (sD₀ : ∀ i, oG e (D₀ i))
    (mGP : Pairwise fun i j => Disjoint (D₀ i) (D₀ j))
    (mGQ : ∀ i, D₀ i ⊆ closure O₀)
    (mGR : frontier (R \ O₀) = frontier R ∪ ⋃ i, D₀ i)
    (f : X → E) (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (hno : ank e f (R \ O₀))
    (p : V2 × ℝ → X) (hp : e5 e p (Disk ×ˢ Icc (-1 : ℝ) 1))
    (hpi : InjOn p (Disk ×ˢ Icc (-1 : ℝ) 1))
    (hpR : MapsTo p (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (hpS : ∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, p z ∈ S ↔ z.1 ∈ Rim) :
    ∃ (K B : Set X) (P : uY e (R ∩ (interior K)ᶜ) (fun z => p (z,0)))
      (k q : Bool → Set V3) (b : Bool)
      (t : ∀ a, oG e ((s.map '' k a) ∪ P.adB a))
      (U : Set X) (W : U ≃ₜ (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      Qc K ∧ j3 e K ∧ K ⊆ O₀ ∩ interior R ∧
      P.map = p ∧ MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R ∩ Bᶜ) ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S ↔ z.1 ∈ Rim) ∧
      IsOpen ((Subtype.val : S → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))) ∧
      (∀ a, c8 (ℝ × ℝ) (k a) (q a) ∧ k a ⊆ Sphere ∧
        c8 (ℝ × ℝ) (Sphere \ (k a \ q a)) (q a) ∧
        s.map '' q a = P.aw0 a ∧ (s.map '' k a) ∩ P.wR = s.map '' q a) ∧
      Disjoint (s.map '' k true) (s.map '' k false) ∧
      ((s.map '' k true) ∪ (s.map '' k false)) ∪ (P.map '' (Rim ×ˢ J)) = S ∧
      (∀ a, EqOn (t a).map s.map (k a) ∧
        (t a).map '' (Sphere \ (k a \ q a)) = P.adB a) ∧
      ank e f (R ∩ (interior K)ᶜ) ∧
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X)) ∧
      Qc U ∧ j3 e U ∧ U ⊆ K ∪ P.wR ∧
      ((s.map '' k b) ∪ P.adB b) ⊆ frontier U ∧
      (∀ x : U, (x : X) ∈ ((s.map '' k b) ∪ P.adB b) ↔
        (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      ank e f (R ∩ (interior U)ᶜ) := by
  have dXG : S ⊆ O₀ := by
    intro x hx
    let z := W₀.symm ⟨x,aQz hx⟩
    have hz : (W₀ z : X) = x := congrArg Subtype.val (W₀.apply_symm_apply _)
    have ht := (hS₀ z).mp (hz.symm ▸ hx)
    exact hz ▸ (hO₀ z).mpr (by rw [ht]; norm_num)
  let T := Icc (-1 : ℝ) 1
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let j : V2 × T → X := fun z => p (z.1,z.2)
  have hj : Continuous (fun z : Disk × T => j (z.1,z.2)) :=
    hp.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property,z.2.property⟩)
  have hjS (z : V2) (hz : z ∈ Disk) (t : T) : j (z,t) ∈ S ↔ z ∈ Rim :=
    hpS (z,t) ⟨hz,t.property⟩
  have himage (A : Set V2) :
      j '' (A ×ˢ (univ : Set T)) = p '' (A ×ˢ T) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,t⟩,⟨hz,_⟩,rfl⟩
      exact ⟨(z,t),⟨hz,t.property⟩,rfl⟩
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      exact ⟨(z,⟨t,ht⟩),⟨hz,mem_univ _⟩,rfl⟩
  obtain ⟨a,N,C,K,B,hN,hC,hCi,hCK,hCS,hCB,hK,aRw,hKO,hB,hBS,cW,kS,
      c,ε,positive,hc,hci,hε,au7,hNc,hzero,cQ,bHx,bQc,hKi,F,hF,hFi,hNF⟩ :=
    s.qMn hR he hSR mGN dXG j hj hjS
  have bcj : K ∩ (p '' (Disk ×ˢ T)) = p '' (Rim ×ˢ T) := by
    simpa only [himage] using kS
  obtain ⟨P,dHX,ck9,hopen,j8,b25,aa9,hD,bjI,bbm,iMk⟩ :=
    qLR hR he hK aRw
      (fun x hx => (hKO hx).2) hBS cW p hp hpi hpR hpS bcj
  have eZ9 (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ Icc (-1 : ℝ) 1) :
      P.map z ∈ S ↔ z.1 ∈ Rim := by rw [dHX]; exact hpS z hz
  have hKc : IsConnected K := by
    rw [bQc]
    have hI : IsConnected (if positive then Icc (-ε) 0 else Icc 0 ε) := by
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
        exact isConnected_Icc (by linarith)
    apply (hNc.prod hI).image _
    apply hc.continuousOn.mono (prod_mono subset_rfl ?_)
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
      exact Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨sB⟩ := hB
  let Bs : Bool → Set X := fun b => if b then S else B
  let sBs : ∀ b, oG e (Bs b) := fun b => by
    cases b
    · exact sB
    · exact s
  have e0x : ank e f (R ∩ (interior K)ᶜ) :=
    hno.qOS s hR he W₀ aYm
      hO₀ hS₀ aQz hQ₀ aVX D₀ sD₀ mGP mGQ mGR
      F hF hFi hNF (N.adC hN) hNc c hc hci hε
      (by linarith) cQ bHx hzero positive hKi
      aRw (fun x hx => (hKO hx).2) Bs sBs cW L g hg hgi hreal
  have aUp (b : Bool) : Bs b = C '' (N.space ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)}) := by
    cases b
    · exact hCB
    · exact hCS
  obtain ⟨owner,b,k,q,t,U,W,σ,ayR,hk,hdis,hcover,ht,hσ,aBp,hU,c4z,hUsub,
      hcap,hmark,dge⟩ :=
    P.qLO hR hRc he aRw hKc
      (fun x hx => (hKO hx).2) Bs sBs hBS cW
      (fun z hz => (ck9 hz).1) aa9 bjI bbm hopen
      N hN C hC hCi (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hCK aUp
      f L g hf hg hgi hreal e0x
  have aawC : owner = true := by
    symm
    apply (ayR true).mp
    rintro x ⟨z,hz,rfl⟩
    exact (eZ9 z ⟨sphere_subset_closedBall hz.1,
      by linarith [hz.2.1],by linarith [hz.2.2]⟩).mpr hz.1
  subst owner
  exact ⟨K,B,P,k,q,b,t,U,W,σ,hK,aRw,hKO,dHX,ck9,eZ9,
    (iMk (1 / 2) (by norm_num) (by norm_num)).2,hk,hdis,hcover,ht,e0x,
    hσ,aBp,hU,c4z,hUsub,hcap,hmark,dge⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem oG.aawu
    {X E A ι : Type*} [MetricSpace X]
    [Qd E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Qd A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {e : ι → Qa X V3} {R S O₀ V : Set X} {d r : Set A}
    (s : oG e S) (hR : Qc R) (hRc : IsConnected R)
    (he : j3 e R) (hSR : S ⊆ interior R)
    (W₀ : (S × unitInterval) ≃ₜ closure O₀) (mGN : IsOpen O₀)
    (aYm : closure O₀ ⊆ interior R)
    (hO₀ : ∀ z, (W₀ z : X) ∈ O₀ ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS₀ : ∀ z, (W₀ z : X) ∈ S ↔ (z.2 : ℝ) = 1 / 2)
    (aQz : S ⊆ closure O₀)
    (hQ₀ : Qc (R \ O₀)) (aVX : j3 e (R \ O₀))
    (D₀ : Bool → Set X) (sD₀ : ∀ i, oG e (D₀ i))
    (mGP : Pairwise fun i j => Disjoint (D₀ i) (D₀ j))
    (mGQ : ∀ i, D₀ i ⊆ closure O₀)
    (mGR : frontier (R \ O₀) = frontier R ∪ ⋃ i, D₀ i)
    (f : X → E) (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (hno : ank e f (R \ O₀))
    (hd : c8 (ℝ × ℝ) d r) (j : A → X)
    (hj : e5 e j d) (hji : InjOn j d)
    (hjR : MapsTo j d (interior R)) (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ r)
    (hV : IsOpen V) (hjV : j '' d ⊆ V) :
    ∃ (K B : Set X) (j₀ : V2 → X) (P : uY e (R ∩ (interior K)ᶜ) j₀)
      (k q : Bool → Set V3) (b : Bool)
      (t : ∀ a, oG e ((s.map '' k a) ∪ P.adB a))
      (U : Set X) (W : U ≃ₜ (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      Qc K ∧ j3 e K ∧ K ⊆ O₀ ∩ interior R ∧
      j₀ '' Disk = j '' d ∧ j₀ '' Rim = j '' r ∧
      MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (V ∩ interior R ∩ Bᶜ) ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, P.map z ∈ S ↔ z.1 ∈ Rim) ∧
      IsOpen ((Subtype.val : S → X) ⁻¹' (P.map '' (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))) ∧
      (∀ a, c8 (ℝ × ℝ) (k a) (q a) ∧ k a ⊆ Sphere ∧
        c8 (ℝ × ℝ) (Sphere \ (k a \ q a)) (q a) ∧
        s.map '' q a = P.aw0 a ∧ (s.map '' k a) ∩ P.wR = s.map '' q a) ∧
      Disjoint (s.map '' k true) (s.map '' k false) ∧
      ((s.map '' k true) ∪ (s.map '' k false)) ∪ (P.map '' (Rim ×ˢ J)) = S ∧
      (∀ a, EqOn (t a).map s.map (k a) ∧
        (t a).map '' (Sphere \ (k a \ q a)) = P.adB a) ∧
      ank e f (R ∩ (interior K)ᶜ) ∧
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X)) ∧
      Qc U ∧ j3 e U ∧ U ⊆ K ∪ P.wR ∧
      ((s.map '' k b) ∪ P.adB b) ⊆ frontier U ∧
      (∀ x : U, (x : X) ∈ ((s.map '' k b) ∪ P.adB b) ↔
        (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      ank e f (R ∩ (interior U)ᶜ) := by
  have dXG : S ⊆ O₀ := by
    intro x hx
    let z := W₀.symm ⟨x,aQz hx⟩
    have hz : (W₀ z : X) = x := congrArg Subtype.val (W₀.apply_symm_apply _)
    have ht := (hS₀ z).mp (hz.symm ▸ hx)
    exact hz ▸ (hO₀ z).mpr (by rw [ht]; norm_num)
  obtain ⟨a,N,C,K,B,H,j₀,P,hN,hC,hCi,hCK,hCS,hCB,hK,hKc,aRw,hKO,
      hB,hBS,cW,_,_,hjd,hjr,ck9,eZ9,hopen,_,_,aa9,_,bjI,bbm,iMk,
      c,ε,positive,hc,hci,hε,au7,hNc,hzero,cQ,bHx,_,hKi,F,hF,hFi,hNF⟩ :=
    s.aan7 hR he hSR mGN dXG
      hd j hj hji hjR kZ hV hjV
  obtain ⟨sB⟩ := hB
  let Bs : Bool → Set X := fun b => if b then S else B
  let sBs : ∀ b, oG e (Bs b) := fun b => by
    cases b
    · exact sB
    · exact s
  have e0x : ank e f (R ∩ (interior K)ᶜ) :=
    hno.qOS s hR he W₀ aYm
      hO₀ hS₀ aQz hQ₀ aVX D₀ sD₀ mGP mGQ mGR
      F hF hFi hNF (N.adC hN) hNc c hc hci hε
      (by linarith) cQ bHx hzero positive hKi
      aRw (fun x hx => (hKO hx).2) Bs sBs cW L g hg hgi hreal
  have aUp (b : Bool) : Bs b = C '' (N.space ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)}) := by
    cases b
    · exact hCB
    · exact hCS
  obtain ⟨owner,b,k,q,t,U,W,σ,ayR,hk,hdis,hcover,ht,hσ,aBp,hU,c4z,hUsub,
      hcap,hmark,dge⟩ :=
    P.qLO hR hRc he aRw hKc
      (fun x hx => (hKO hx).2) Bs sBs hBS cW
      (fun z hz => (ck9 hz).1.2) aa9 bjI bbm hopen
      N hN C hC hCi (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hCK aUp
      f L g hf hg hgi hreal e0x
  have aawC : owner = true := by
    symm
    apply (ayR true).mp
    rintro x ⟨z,hz,rfl⟩
    exact (eZ9 z ⟨sphere_subset_closedBall hz.1,
      by linarith [hz.2.1],by linarith [hz.2.2]⟩).mpr hz.1
  subst owner
  exact ⟨K,B,j₀,P,k,q,b,t,U,W,σ,hK,aRw,hKO,hjd,hjr,ck9,eZ9,
    (iMk (1 / 2) (by norm_num) (by norm_num)).2,hk,hdis,hcover,ht,e0x,
    hσ,aBp,hU,c4z,hUsub,hcap,hmark,dge⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem qX5
    {E X ι : Type*} [Qd E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Finite ι] [DecidableEq ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 (Fin 3 → ℝ) B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional) :
    ∃ owner : ∀ f, (D f).Arc → ι,
      (∀ f j, (D f).arc j ⊆ rim (owner f j)) ∧
      IsConnected (⋃ z : avy D B, (D z.1.1).carrier z.1.2) ∧
      (∀ i, cut i ⊆ R → cut i ∩
        (⋃ z : avy D B, (D z.1.1).carrier z.1.2) = rim i) ∧
      ∀ z : avy D B,
        owner z.1.1 ((D z.1.1).cap z.1.2 false) ≠ owner z.1.1 ((D z.1.1).cap z.1.2 true) ∧
        ∀ i, cut i ⊆ R ↔
          owner z.1.1 ((D z.1.1).cap z.1.2 false) = i ∨
          owner z.1.1 ((D z.1.1).cap z.1.2 true) = i := by
  classical
  let := K.bwK hK 3
  let M (z : avy D B) := (D z.1.1).carrier z.1.2
  let U := ⋃ z : avy D B, M z
  let Cap := {i // cut i ⊆ R}
  have htwo : Nat.card Cap = 2 := aaUe K hK g hgi ht ht4 D
    cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
  obtain ⟨owner,ayR,_,_,dIy⟩ := mMK K g hgi
    ht ht4 D cut rim j8 hsub lW hdis aar
  have iPY (f : ax2 K t) (j : (D f).Arc) :
      (D f).arc j ⊆ cut (owner f j) := (ayR f j).trans (j8 _).1
  have dHY (x : E) (hx : x ∈ convexHull ℝ (t : Set E)) :
      x ∈ (⋃ i, cut i) ↔ g x ∈ S :=
    c40 K g hgi ht (iUnion_subset hsub) aar hx
  have hcover := mMR hgi ht ht4 D
    hB.isCompact.isClosed hcomp hR dHY l7
  have hinc : B ∩ (⋃ i, cut i) = ⋃ i : Cap, cut i := by
    ext x
    constructor
    · rintro ⟨hxB,hxc⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxc
      exact mem_iUnion.mpr ⟨⟨i,oL i ⟨x,hxB,hi⟩⟩,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨hB.1 (i.2 hi),mem_iUnion.mpr ⟨i,hi⟩⟩
  rw [hinc] at hcover
  have hU : IsClosed U := isClosed_iUnion_of_finite fun z =>
    ((D z.1.1).e1Q z.1.2).isCompact.isClosed
  have iP8 (i : Cap) : cut i ∩ U ⊆ rim i := by
    rintro x ⟨hxi,hxU⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hxU
    have hx := (dIy z.1.1 z.1.2 i).subset ⟨hz,hxi⟩
    rcases hx with hx | hx
    · split_ifs at hx with he
      · exact he ▸ ayR _ _ hx
      · exact hx.elim
    · split_ifs at hx with he
      · exact he ▸ ayR _ _ hx
      · exact hx.elim
  have kL := qX1 K ht ht4 hB
    (fun i : Cap => cut i) (fun i => rim i) (fun i => j8 i) (fun i => i.2)
    (fun i j hij => hdis (fun he => hij (Subtype.ext he))) hU hcover.subset iP8
  have hconn : IsConnected U := aaUu htwo hB
    (fun i : Cap => cut i) (fun i => rim i) (fun i => j8 i)
    (fun i j hij => hdis (fun he => hij (Subtype.ext he))) hU
    (fun i => (inter_comm _ _).trans (kL i)) ((union_comm _ _).trans hcover.symm)
  have hpair (z w : avy D B) (hne : z ≠ w) (nZ : (M z ∩ M w).Nonempty) :
      ∃ b c, (D z.1.1).side z.1.2 b = (D w.1.1).side w.1.2 c := by
    have n8 : z.1.1 ≠ w.1.1 := by
      rcases z with ⟨⟨f,k⟩,hk⟩
      rcases w with ⟨⟨u,l⟩,hl⟩
      intro hfu
      dsimp only at hfu
      subst u
      have hkl : k ≠ l := fun he => hne (Subtype.ext (by subst l; rfl))
      obtain ⟨x,hx,hx'⟩ := nZ
      exact disjoint_left.mp (kgh K g hgi ht ht4 D
        cut rim j8 hsub lW hdis aar hB hR oL f hk hl hkl) hx hx'
    obtain ⟨b,c,_,_,hc⟩ := mMM K g hgi ht ht4 D
      cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
      z.1.1 w.1.1 n8 z.1.2 w.1.2 z.2 w.2 nZ
    exact ⟨b,c,hc⟩
  have hsupp := aaUq hK D cut owner iPY dIy
    hconn.isPreconnected hpair
  have ae0 (z : avy D B) (i : ι) : cut i ⊆ R ↔
      owner z.1.1 ((D z.1.1).cap z.1.2 false) = i ∨
      owner z.1.1 ((D z.1.1).cap z.1.2 true) = i := by
    rw [←(D z.1.1).mMU cut (owner z.1.1) (iPY z.1.1)
      (dIy z.1.1)]
    constructor
    · intro hi
      obtain ⟨x,hxr⟩ := (mMh (j8 i)).nonempty
      have hx := (kL ⟨i,hi⟩).symm.subset hxr
      obtain ⟨w,hw⟩ := mem_iUnion.mp hx.2
      exact (hsupp w z i).mp ⟨x,hw,hx.1⟩
    · rintro ⟨x,hxz,hxi⟩
      exact oL i ⟨x,z.2 hxz,hxi⟩
  refine ⟨owner,ayR,hconn,fun i hi => kL ⟨i,hi⟩,?_⟩
  intro z
  refine ⟨?_,ae0 z⟩
  intro heq
  have af9 (i : Cap) : owner z.1.1 ((D z.1.1).cap z.1.2 false) = i := by
    rcases (ae0 z i).mp i.2 with hi | hi
    · exact hi
    · exact heq.trans hi
  let : Subsingleton Cap := ⟨fun i j => Subtype.ext ((af9 i).symm.trans (af9 j))⟩
  let := Fintype.ofFinite Cap
  have hc : Fintype.card Cap ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  rw [Nat.card_eq_fintype_card] at htwo
  omega
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaUE
    {E ι : Type*} [Qd E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (M W Z : ι → Set E) (L : ι → Bool → Set E) (p q : ι → Bool → E)
    (A B : Set E) (ahG : ∀ i b, L i b = segment ℝ (p i b) (q i b))
    (hpq : ∀ i b, p i b ≠ q i b)
    (hAL : ∀ i b, A ∩ L i b = {p i b}) (hBL : ∀ i b, B ∩ L i b = {q i b})
    (hWsub : ∀ i, W i ⊆ M i) (eNI : ∀ i, Z i ⊆ M i)
    (G : ∀ i, Square ≃ₜ M i) (hG : ∀ i, (G i).f8)
    (hGW : ∀ i z, (G i z : E) ∈ W i ↔ (z : ℝ × ℝ).2 = 0)
    (hGZ : ∀ i z, (G i z : E) ∈ Z i ↔ (z : ℝ × ℝ).2 = 1)
    (kH : ∀ i b t, (G i (ag3 b t) : E) = AffineMap.lineMap (p i b) (q i b) (t : ℝ))
    (kS : ∀ i k, i ≠ k → (M i ∩ M k).Nonempty →
      ∃ b c, L i b = L k c ∧ M i ∩ M k = L i b) :
    ∃ H : ((⋃ i, W i) ×ˢ I : Set (E × ℝ)) ≃ₜ (⋃ i, M i), H.f8 ∧
      (∀ (x : E) (hx : x ∈ ⋃ i, W i),
        (H ⟨(x,0),hx,le_rfl,zero_le_one⟩ : E) = x) ∧
      (∀ i z, (H z : E) ∈ M i ↔ (z : E × ℝ).1 ∈ W i) ∧
      (∀ z, (H z : E) ∈ (⋃ i, W i) ↔ (z : E × ℝ).2 = 0) ∧
      (∀ z, (H z : E) ∈ (⋃ i, Z i) ↔ (z : E × ℝ).2 = 1) ∧
      ∀ (i : ι) (u t : I),
        (H ⟨((G i ⟨(u,0),u.property,le_rfl,zero_le_one⟩ : E),t),
          mem_iUnion.mpr ⟨i,(hGW i _).mpr rfl⟩,t.property⟩ : E) =
          G i ⟨(u,t),u.property,t.property⟩ := by
  classical
  let Edge := {s : Set E // ∃ i b, s = L i b}
  let ends (i : ι) (b : Bool) : Edge := ⟨L i b,i,b,rfl⟩
  choose ri rb hr using fun k : Edge => k.2
  let P (k : Edge) := p (ri k) (rb k)
  let Q (k : Edge) := q (ri k) (rb k)
  have hP (i : ι) (b : Bool) : P (ends i b) = p i b := by
    have hs : L (ri (ends i b)) (rb (ends i b)) = L i b := (hr _).symm
    have hp := hAL (ri (ends i b)) (rb (ends i b))
    rw [hs] at hp
    exact singleton_injective (hp.symm.trans (hAL i b))
  have hQ (i : ι) (b : Bool) : Q (ends i b) = q i b := by
    have hs : L (ri (ends i b)) (rb (ends i b)) = L i b := (hr _).symm
    have hq := hBL (ri (ends i b)) (rb (ends i b))
    rw [hs] at hq
    exact singleton_injective (hq.symm.trans (hBL i b))
  choose e _ heval using fun k : Edge => qYb
    (hpq (ri k) (rb k)) ((hr k).trans (ahG (ri k) (rb k)))
  have hmatch (i : ι) (b : Bool) (t : I) : (G i (ag3 b t) : E) = e (ends i b) t := by
    rw [kH,heval]
    change AffineMap.lineMap (p i b) (q i b) (t : ℝ) = AffineMap.lineMap (P (ends i b)) (Q (ends i b)) (t : ℝ)
    rw [hP,hQ]
  apply aaUF M W Z (fun k : Edge => k.1) ends G hG e hmatch
    hWsub eNI hGW hGZ
  intro i k hik nZ
  obtain ⟨b,c,kH,hinter⟩ := kS i k hik nZ
  exact ⟨b,c,Subtype.ext kH,hinter⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3r
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {base phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (cWZ : base.HomotopyRel phi B0)
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : a ∈ Ioo (p / 4) (p / 3))
    (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (hinj : ∀ x : frontier (rG phi ⁻¹' AddCircle.nV p a b),
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion _) x))
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (cL9 : ∀ i, ¬ Nonempty (oG e (lower.components i)))
    (c51 : ∀ i, ¬ Nonempty (oG e (upper.components i)))
    (b8c : ∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x))
    (b8d : ∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
    (hmin : ∀ m, dKf e d base m →
      lower.count + upper.count ≤ m)
    (complementary side : Bool)
    {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) (c : E × ℝ → X0)
    {r : ℝ} (hr : 0 < r)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r))) :
    let l := if complementary then b else a
    let u := if complementary then a + p else b
    let R := rG phi ⁻¹' AddCircle.nV p l u
    let S := rG phi ⁻¹' {((if side then u else l : ℝ) : C0)}
    c '' (K ×ˢ ({0} : Set ℝ)) = S →
    (∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2) →
    (∀ z ∈ K ×ˢ Icc (-r) 0, rG phi (c z) =
      ((if side then u - z.2 else l + z.2 : ℝ) : C0)) →
    ∀ x ∈ R, ¬ frontier (connectedComponentIn R x) ⊆ S := by
  intro l u R S hzero kH zW x hx af9
  let : Fact (0 < p) := ⟨by norm_num⟩
  let Q := afz.trans ahg
  let : T2Space X0 := Q.isEmbedding.t2Space
  let : CompactSpace X0 := Q.symm.compactSpace
  let : PreconnectedSpace X0 := preconnectedSpace_iff_univ.mpr (by
    simpa only [image_univ, Q.symm.surjective.range_eq] using
      isPreconnected_univ.image Q.symm Q.symm.continuous.continuousOn)
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hcomp := ejM p (rG phi)
    ha0 hab hbp cW
  have heR : j3 e R := by
    cases complementary
    · exact he
    · simpa only [R, l, u, ↓reduceIte, hcomp] using he.compl_interior.1
  have bex : frontier R = rG phi ⁻¹' {(a : C0), (b : C0)} := by
    cases complementary
    · exact cW
    · simpa only [R, l, u, ↓reduceIte, hcomp] using he.compl_interior.2.trans cW
  have hSF : S ⊆ frontier R := by
    rw [bex]
    intro y hy
    change rG phi y = _ at hy
    cases complementary <;> cases side <;>
      simp only [l, u, Bool.false_eq_true, ↓reduceIte, AddCircle.coe_add_period] at hy <;>
      simp [hy]
  let P := connectedComponentIn R x
  have aFO : P ⊆ R := connectedComponentIn_subset R x
  have bIh : P.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have iNa : P ≠ univ := by
    intro hPu
    have hall : ∀ y, y ∈ R := fun y => aFO (hPu.symm ▸ mem_univ y)
    cases complementary
    · obtain ⟨y, hy⟩ := d0o phi F (0 : C0)
      have hmem := hall y
      change rG phi y ∈ AddCircle.nV p a b at hmem
      rw [hy] at hmem
      exact AddCircle.ko2 p ha0 hbp hmem
    · obtain ⟨y, hy⟩ := d0o phi F (((a + b) / 2 : ℝ) : C0)
      have hmem := hall y
      change rG phi y ∈ AddCircle.nV p b (a + p) at hmem
      rw [hy, ← AddCircle.iZz p ha0 hab hbp] at hmem
      apply hmem
      rw [AddCircle.m95 p ha0 hbp]
      exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have bpA : (frontier P).Nonempty := nonempty_frontier_iff.mpr ⟨bIh, iNa⟩
  obtain ⟨hPc, heP, hKc, _, hic, rrc, _, i0B, hnec, kL⟩ :=
    heR.ab3t heR.closed.isCompact hx hSF hK c hr hi
      hzero kH hopen
  have hKne : ({z | z ∈ K ∧ c (z, 0) ∈ P} : Set E).Nonempty :=
    hnec.mpr (bpA.mono fun y hy => ⟨af9 hy, hPc.isClosed.frontier_subset hy⟩)
  have rrd : ∀ z ∈ {z | z ∈ K ∧ c (z, 0) ∈ P} ×ˢ Icc (-r) 0,
      rG phi (c z) =
        ((if side then u - z.2 else l + z.2 : ℝ) : C0) :=
    fun z hz => zW z ⟨hz.1.1, hz.2⟩
  have aRe : ∃ m, dKf e d base m ∧
      m < lower.count + upper.count := by
    cases complementary
    · exact ab3o hI hd jw cWZ F
        ha hb he cW hinj lower upper cL9 c51 b8c b8d hPc aFO
        hKc hKne c hr side hic (kL af9) i0B rrc rrd
    · exact ab3p
        hI hd jw cWZ F ha hb he cW hinj lower upper cL9 c51 b8c b8d
        hPc aFO hKc hKne c hr side hic (kL af9) i0B rrc rrd
  obtain ⟨m, hm, hlt⟩ := aRe
  exact (Nat.not_lt_of_ge (hmin m hm)) hlt
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
structure cxi {α : Type*}
    (e : α → Qa X V3) (phi : C(H, H)) (a b : ℝ) : Prop where
  domains : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
    j3 e (wQ phi uv.1 uv.2)
  frontiers : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
    frontier (wQ phi uv.1 uv.2) =
      (wQ phi uv.1 uv.2 ∩ frontier R) ∪
        (v7 phi (uv.1 : C) ∪ v7 phi (uv.2 : C))
  corners : ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
    ∀ theta ∈ ({uv.1, uv.2} : Set ℝ),
      ∀ x ∈ v7 phi (theta : C) ∩ frontier R,
        ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w z : V3)
            (G : Qa X V3),
          psi.contLinear w = 1 ∧ psi.contLinear z = 0 ∧ lambda.contLinear z = 1 ∧
          x ∈ G.source ∧ psi (G x) = 0 ∧
          (∀ i, (e i).symm.trans G ∈ jz V3) ∧
          (∀ y ∈ G.source, y ∈ wQ phi uv.1 uv.2 ↔ 0 ≤ psi (G y)) ∧
          (∀ y ∈ G.source, y ∈ wQ phi uv.1 uv.2 ∩ frontier R ↔
            psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
          ∀ y ∈ G.source, y ∈ v7 phi (theta : C) ↔
            psi (G y) = 0 ∧ lambda (G y) ≤ 0
  eEm : ∀ theta ∈ ({a, b} : Set ℝ),
    ∀ x : v7 phi (theta : C), Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi (theta : C), X)) x)
theorem abXX
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (eta : C(H, H)) (K : Set X), Qc K ∧ K ⊆ interior R ∧
        (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ K →
          eta x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
        Nonempty (phi.HomotopyRel eta B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel eta B) ∧
        eta ⁻¹' B = phi ⁻¹' B ∧ cxi e eta a b := by
  obtain ⟨a, ha, b, hb, eta, K, hK, hKR, nT, jh, buz, bh8, hB, hinj, aJO⟩ :=
    abXY e d hd phi jw F0
  refine ⟨a, ha, b, hb, eta, K, hK, hKR, nT, jh, buz, bh8, hB, ?_⟩
  exact {
    domains := fun uv huv => (aJO uv huv).2.choose
    frontiers := fun uv huv => (aJO uv huv).2.choose_spec.1
    corners := fun uv huv theta lX => ((aJO uv huv).2.choose_spec.2 theta lX).2
    eEm := hinj }
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def af0.acvn
    {X ι : Type*} [Qb X] {N R W : Set X}
    {e : ι → Qa X V3}
    {d : ι × N → Qa N V3}
    (hsource : ∀ k, MapsTo (Subtype.val : N → X) (d k).source (e k.1).source)
    (hval : ∀ k, (d k : N → V3) = (e k.1) ∘ Subtype.val)
    (cW : frontier ((Subtype.val : N → X) ⁻¹' R) =
      (Subtype.val : N → X) ⁻¹' frontier R)
    {S T C D : Set P2} {f₀ f₁ : P2 → N} {g₀ g₁ : P2 → X}
    (h₀ : EqOn ((Subtype.val : N → X) ∘ f₀) g₀ S)
    (h₁ : EqOn ((Subtype.val : N → X) ∘ f₁) g₁ T)
    (U : af0 d ((Subtype.val : N → X) ⁻¹' R)
      ((Subtype.val : N → X) ⁻¹' W) S T C D f₀ f₁) :
    af0 e R W S T C D g₀ g₁ := by
  have hmem {A : Set P2} {f : P2 → N} {g : P2 → X}
      (hf : EqOn ((Subtype.val : N → X) ∘ f) g A) (z : N) :
      (z : X) ∈ g '' A ↔ z ∈ f '' A := by
    constructor
    · rintro ⟨x, hx, hh⟩
      exact ⟨x, hx, Subtype.ext ((hf hx).trans hh)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hf hx).symm⟩
  refine {
    first := U.first
    second := U.second
    map := Subtype.val ∘ U.map
    cVp := U.cVp
    cVq := U.cVq
    dgz := U.dgz
    dgA := U.dgA
    ciU := U.ciU
    cEi := U.cEi
    pl := rAV hsource hval U.pl
    embedding := IsEmbedding.subtypeVal.comp U.embedding
    cwC := U.cwC
    dX4 := U.dX4
    cwD := fun p hp => (h₀ (U.ciU hp)).symm.trans
      (congrArg Subtype.val (U.cwD p hp))
    cEj := fun p hp => (h₁ (U.cEi hp)).symm.trans
      (congrArg Subtype.val (U.cEj p hp))
    d0w := ?_
    d0x := ?_
    b3j := U.b3j
    ciV := U.ciV
    cVr := fun z hz => (hmem h₀ (U.map z)).trans (U.cVr z hz)
    cVs := fun z hz => (hmem h₁ (U.map z)).trans (U.cVs z hz)
    brS := ?_ }
  · rw [← U.d0w]
    ext x
    constructor
    · rintro ⟨hx, z, hz, heq⟩
      exact ⟨hx, z, hz, Subtype.ext (heq.trans (h₀ hx).symm)⟩
    · rintro ⟨hx, z, hz, heq⟩
      exact ⟨hx, z, hz, (congrArg Subtype.val heq).trans (h₀ hx)⟩
  · rw [← U.d0x]
    ext x
    constructor
    · rintro ⟨hx, z, hz, heq⟩
      exact ⟨hx, z, hz, Subtype.ext (heq.trans (h₁ hx).symm)⟩
    · rintro ⟨hx, z, hz, heq⟩
      exact ⟨hx, z, hz, (congrArg Subtype.val heq).trans (h₁ hx)⟩
  · intro z hz
    have hh := U.brS z hz
    rw [cW] at hh
    exact hh
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
open PoincareMT.aY
namespace Geometry.aaU
variable {U M ι : Type*} [Qd U] [NormedSpace ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C R : Set M}
  {F : Bool → Set M}
theorem bVl.acyI
    {s t : Stage e S f r C} (A : bVl t R F)
    (step : Step s t) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    Nonempty (bVl s R F) := by
  obtain ⟨B⟩ := A.acyD step he hF hopen hdis
  exact B.acyJ he hF hopen hdis
theorem bVl.aci3
    {s t : Stage e S f r C} (A : bVl t R F)
    (hreach : Reaches s t) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    Nonempty (bVl s R F) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨A⟩
  | head hstep _ ih =>
    obtain ⟨step⟩ := hstep
    obtain ⟨B⟩ := ih
    exact B.acyI step he hF hopen hdis
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def af0.nfJ
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f g : P2 → X}
    (U : af0 e R W S T C D f g) :
    af0 e R W S T C D f g := by
  let hs : source ≃ₜ source := {
    toFun := fun p ↦ ⟨b8h p, cp9 p.property⟩
    invFun := fun p ↦ ⟨b8h p, cp9 p.property⟩
    left_inv := fun p ↦ Subtype.ext (gY4 p)
    right_inv := fun p ↦ Subtype.ext (gY4 p)
    continuous_toFun := (b8h.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (b8h.continuous.comp continuous_subtype_val).subtype_mk _ }
  let ht : iG ≃ₜ iG := {
    toFun := fun p ↦ ⟨cW6 p, dik p.property⟩
    invFun := fun p ↦ ⟨cW6 p, dik p.property⟩
    left_inv := fun p ↦ Subtype.ext (ksw p)
    right_inv := fun p ↦ Subtype.ext (ksw p)
    continuous_toFun := (cW6.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (cW6.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine {
    first := U.first ∘ b8h
    second := U.second ∘ b8h
    map := U.map ∘ cW6
    cVp := U.cVp.comp krG cp9
    cVq := U.cVq.comp krG cp9
    dgz := U.dgz.comp hs.isEmbedding
    dgA := U.dgA.comp hs.isEmbedding
    ciU := U.ciU.comp cp9
    cEi := U.cEi.comp cp9
    pl := rA4 U.pl
    embedding := U.embedding.comp ht.isEmbedding
    cwC := U.cwC.comp dik
    dX4 := U.dX4.comp dik
    cwD := fun p hp ↦ U.cwD _ (cp9 hp)
    cEj := fun p hp ↦ U.cEj _ (cp9 hp)
    d0w := ?_
    d0x := ?_
    b3j := ?_
    ciV := ?_
    cVr := fun z hz ↦ U.cVr _ (dik hz)
    cVs := fun z hz ↦ U.cVs _ (dik hz)
    brS := ?_ }
  · rw [image_comp, nfK, image_comp, krH]
    exact U.d0w
  · rw [image_comp, nfK, image_comp, krH]
    exact U.d0x
  · rw [image_comp, i2h]
    exact U.b3j
  · rw [image_comp, i2h]
    exact U.ciV
  · intro z hz
    change U.map (cW6 z) ∈ frontier R ↔ _
    rw [U.brS _ (dik hz), nfL]
    dsimp only
    constructor <;> rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem rBk
    {E : Type*} [Qb E] {c : P2 → E} {Q H : Set E}
    (hc : ContinuousOn c source) (hQ : IsClosed Q) (hH : IsClosed H)
    (hdis : Disjoint Q H)
    (cW : ∀ p ∈ source, c p ∈ Q ∪ H ↔ p.1 = 0 ∨ p.1 = 1)
    (h0 : c (0, 0) ∈ Q) (h1 : c (1, 0) ∈ Q) :
    (∀ p ∈ source, c p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) ∧
    Disjoint (c '' source) H := by
  have j6 (t : ℝ) (ht : t = 0 ∨ t = 1) (hcenter : c (t, 0) ∈ Q) :
      ∀ y ∈ Icc (-1 : ℝ) 1, c (t, y) ∈ Q := by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    let g : Icc (-1 : ℝ) 1 → E := fun y ↦ c (t, y)
    have hg : Continuous g := hc.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun y ↦ ⟨htI, y.property⟩)
    let : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hconn : IsPreconnected (g '' univ) := isPreconnected_univ.image g hg.continuousOn
    have hcover : g '' univ ⊆ Q ∪ H := by
      rintro _ ⟨y, _, rfl⟩
      exact (cW (t, y) ⟨htI, y.property⟩).mpr ht
    intro y hy
    rcases hcover ⟨⟨y, hy⟩, mem_univ _, rfl⟩ with hq | hh
    · exact hq
    · obtain ⟨z, _, hzQ, hzH⟩ := isPreconnected_closed_iff.mp hconn Q H hQ hH hcover
        ⟨c (t, 0), ⟨⟨0, by norm_num⟩, mem_univ _, rfl⟩, hcenter⟩
        ⟨c (t, y), ⟨⟨y, hy⟩, mem_univ _, rfl⟩, hh⟩
      exact (disjoint_left.mp hdis hzQ hzH).elim
  have rP (p : P2) (hp : p ∈ source) (ht : p.1 = 0 ∨ p.1 = 1) : c p ∈ Q := by
    rcases ht with ht | ht
    · simpa only [← ht, Prod.eta] using j6 0 (Or.inl rfl) h0 p.2 hp.2
    · simpa only [← ht, Prod.eta] using j6 1 (Or.inr rfl) h1 p.2 hp.2
  refine ⟨fun p hp ↦ ⟨fun h ↦ (cW p hp).mp (Or.inl h), rP p hp⟩, ?_⟩
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, hp, rfl⟩ hh
  exact disjoint_left.mp hdis (rP p hp ((cW p hp).mp (Or.inr hh))) hh
theorem af0.acwn
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D Q₀ H₀ Q₁ H₁ : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hQ₀ : IsClosed Q₀) (hH₀ : IsClosed H₀) (hd₀ : Disjoint Q₀ H₀)
    (hQ₁ : IsClosed Q₁) (hH₁ : IsClosed H₁) (hd₁ : Disjoint Q₁ H₁)
    (hp₀ : ∀ x ∈ S, f₀ x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀)
    (hp₁ : ∀ x ∈ T, f₁ x ∈ frontier R ↔ x ∈ Q₁ ∪ H₁)
    (hC : Disjoint C H₀) (hD : Disjoint D H₁) :
    (∀ p ∈ source, U.first p ∈ Q₀ ↔ p.1 = 0 ∨ p.1 = 1) ∧
    Disjoint (U.first '' source) H₀ ∧
    (∀ p ∈ source, U.second p ∈ Q₁ ↔ p.1 = 0 ∨ p.1 = 1) ∧
    Disjoint (U.second '' source) H₁ := by
  have fO (p : P2) (hp : p ∈ source) :
      U.first p ∈ Q₀ ∪ H₀ ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [← hp₀ _ (U.ciU hp), U.cwD p hp,
      U.brS _ (brU false hp)]
    rfl
  have kJ (p : P2) (hp : p ∈ source) :
      U.second p ∈ Q₁ ∪ H₁ ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [← hp₁ _ (U.cEi hp), U.cEj p hp,
      U.brS _ (brU true hp)]
    rfl
  have rBl (t : ℝ) (ht : t = 0 ∨ t = 1) : U.first (t, 0) ∈ Q₀ := by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    have hc : U.first (t, 0) ∈ C := U.b3j.subset ⟨(t, 0), ⟨htI, rfl⟩, rfl⟩
    exact ((fO (t, 0) ⟨htI, by norm_num⟩).mpr ht).resolve_right
      (fun hh ↦ disjoint_left.mp hC hc hh)
  have rBm (t : ℝ) (ht : t = 0 ∨ t = 1) : U.second (t, 0) ∈ Q₁ := by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    have hc : U.second (t, 0) ∈ D := U.ciV.subset ⟨(t, 0), ⟨htI, rfl⟩, rfl⟩
    exact ((kJ (t, 0) ⟨htI, by norm_num⟩).mpr ht).resolve_right
      (fun hh ↦ disjoint_left.mp hD hc hh)
  obtain ⟨hf, hfh⟩ := rBk U.cVp.continuousOn hQ₀ hH₀ hd₀
    fO (rBl 0 (Or.inl rfl)) (rBl 1 (Or.inr rfl))
  obtain ⟨hs, hsh⟩ := rBk U.cVq.continuousOn hQ₁ hH₁ hd₁
    kJ (rBm 0 (Or.inl rfl)) (rBm 1 (Or.inr rfl))
  exact ⟨hf, hfh, hs, hsh⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => (P2 × ℝ)
structure kr0
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (f₀ f₁ : P2 → X)
    (S₀ S₁ C₀ C₁ : Set P2) (R : Set X) (L d : ℝ) where
  depth_pos : 0 < d
  a7g : 4 * d < L
  kr4 : Set P2
  kr5 : Set P2
  ciW : azb L d kr4
  cVu : azb L d kr5
  iG : C3 → X
  iG_PL : e5 e iG (aeU L d)
  iG_interior : MapsTo iG (aeU L d) (interior R)
  iG_fibers : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
    iG z = iG w ↔ z.1 = w.1 ∧
      (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))
  neV : kr4 ⊆ interior S₀
  neW : kr5 ⊆ interior S₁
  neU : (fun p : m9 L d => (ciW.chart p : P2)) ''
    {p | depth L p = 0} = C₀
  keO : (fun p : m9 L d => (cVu.chart p : P2)) ''
    {p | depth L p = 0} = C₁
  keQ : ∀ z ∈ aeU L d, iG z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1
  keP : ∀ z ∈ aeU L d, iG z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1
  keR : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
    (p : m9 L d), (p : P2) =
      aen L (by linarith [depth_pos,a7g]) ((s : AddCircle (4 * L)),u) →
      f₀ (ciW.chart p) = iG ((u,-u),s)
  keS : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d)
    (p : m9 L d), (p : P2) =
      aen L (by linarith [depth_pos,a7g]) ((s : AddCircle (4 * L)),u) →
      f₁ (cVu.chart p) = iG ((u,u),s)
theorem cW4.acqj
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f₀ f₁ : P2 → X}
    {S₀ S₁ C₀ C₁ : Set P2} {R : Set X}
    (D : cW4 e f₀ f₁ S₀ S₁ C₀ C₁ R)
    {i : D.decomposition.Index} {L d : ℝ}
    (T : cWa (e := e) (R := R) D.decomposition i L d)
    (hi : D.decomposition.pieces i = C₀)
    (hmi : D.decomposition.pieces (D.decomposition.mate i) = D.shift '' C₁)
    (gea : ∀ z ∈ T.iG '' aeU L d, z ∈ f₀ '' S₀ ↔ z ∈ f₀ '' D.first.space)
    (geb : ∀ z ∈ T.iG '' aeU L d, z ∈ f₁ '' S₁ ↔ z ∈ f₁ '' D.second.space) :
    Nonempty (kr0 e f₀ f₁ S₀ S₁ C₀ C₁ R L d) := by
  classical
  obtain ⟨A,B,τ,hτ,hτR,abD,hsub,hmid,oL,p8⟩ :=
    D.acqv T hi hmi gea geb
  by_cases hzero : T.label 0 = 0
  · have hone : T.label 1 = 1 := by
      have hh := T.label.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
      rw [hzero] at hh
      exact Fin.eq_one_of_ne_zero _ hh
    obtain ⟨hPL,_,hF⟩ := acqJ e
      (by linarith [T.depth_pos,T.a7g]) T.depth_pos τ hτ abD
    refine ⟨{
      depth_pos := T.depth_pos, a7g := T.a7g
      kr4 := A 0, kr5 := A 1, ciW := B 0, cVu := B 1
      iG := τ ∘ cM7, iG_PL := hPL
      iG_interior := fun z hz => hτR ((gZe L d z).mpr hz)
      iG_fibers := hF
      neV := by simpa [hzero] using hsub 0
      neW := by simpa only [hone,show (1 : Fin 2) ≠ 0 by decide,if_false] using hsub 1
      neU := by simpa [hzero] using hmid 0
      keO := by simpa only [hone,show (1 : Fin 2) ≠ 0 by decide,if_false] using hmid 1
      keQ := ?_, keP := ?_, keR := ?_, keS := ?_ }⟩
    · intro z hz
      have hh := oL 0 (cM7 z) ((gZe L d z).mpr hz)
      simp only [hzero,ite_true,i2B] at hh
      change τ (cM7 z) ∈ f₀ '' S₀ ↔ _
      exact hh.trans neg_eq_iff_eq_neg
    · intro z hz
      have hh := oL 1 (cM7 z) ((gZe L d z).mpr hz)
      simp only [hone,show (1 : Fin 2) ≠ 0 by decide,if_false,i2B,neg_inj] at hh
      exact hh
    · intro s hs u p hp
      have hh := p8 0 s hs u p hp
      simpa [hzero,a05,i2B] using hh
    · intro s hs u p hp
      have hh := p8 1 s hs u p hp
      simpa only [hone,show (1 : Fin 2) ≠ 0 by decide,if_false,a05,
        Function.comp_apply,i2B] using hh
  · have hzero' : T.label 0 = 1 := Fin.eq_one_of_ne_zero _ hzero
    have hone : T.label 1 = 0 := by
      have hh := T.label.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
      rw [hzero'] at hh
      by_contra h
      exact hh (Fin.eq_one_of_ne_zero _ h)
    refine ⟨{
      depth_pos := T.depth_pos, a7g := T.a7g
      kr4 := A 1, kr5 := A 0, ciW := B 1, cVu := B 0
      iG := τ, iG_PL := hτ, iG_interior := hτR, iG_fibers := abD
      neV := by simpa [hone] using hsub 1
      neW := by simpa only [hzero,if_false] using hsub 0
      neU := by simpa [hone] using hmid 1
      keO := by simpa only [hzero,if_false] using hmid 0
      keQ := ?_, keP := ?_, keR := ?_, keS := ?_ }⟩
    · intro z hz
      simpa [hone] using oL 1 z hz
    · intro z hz
      simpa [hzero] using oL 0 z hz
    · intro s hs u p hp
      simpa [hone,a05]
        using p8 1 s hs u p hp
    · intro s hs u p hp
      simpa [hzero,a05] using p8 0 s hs u p hp
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem mKH
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W : Set X}
    (he : j3 e R)
    (K₀ K₁ : SimplicialComplex ℝ P2) (hK₀ : K₀.faces.Finite) (hK₁ : K₁.faces.Finite)
    (f₀ f₁ : P2 → X) (hf₀ : e5 e f₀ K₀.space)
    (hf₁ : e5 e f₁ K₁.space)
    (bZb : InjOn f₀ K₀.space) (hf₁i : InjOn f₁ K₁.space)
    (hR₀ : MapsTo f₀ K₀.space R) (hR₁ : MapsTo f₁ K₁.space R)
    (Q₀ Q₁ : Set P2) (hQ₀ : Q₀ ⊆ K₀.space) (hQ₁ : Q₁ ⊆ K₁.space)
    (kfE : ∀ x ∈ K₀.space, f₀ x ∈ frontier R ↔ x ∈ Q₀)
    (iUm : ∀ x ∈ K₁.space, f₁ x ∈ frontier R ↔ x ∈ Q₁)
    (fq : ∀ x ∈ K₀.space, f₀ x ∈ f₁ '' K₁.space → f₀ x ∈ frontier R →
      ∃ B : aes e (f₀ '' K₀.space) (f₁ '' K₁.space) (f₀ x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔
          0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔
          (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ K₀.space, f₀ x ∈ f₁ '' K₁.space → f₀ x ∈ interior R →
      Nonempty (aes e (f₀ '' K₀.space) (f₁ '' K₁.space) (f₀ x) false))
    (C D : Set P2) (hC : C ⊆ K₀.space) (hD : D ⊆ K₁.space)
    (hball : c8 ℝ C (C ∩ Q₀)) (himage : f₀ '' C = f₁ '' D)
    (hrest : IsClosed ((K₀.space ∩ f₀ ⁻¹' (f₁ '' K₁.space)) \ C))
    (hW : IsOpen W) (hCW : f₀ '' C ⊆ W) :
    Nonempty (af0 e R W K₀.space K₁.space C D f₀ f₁) := by
  obtain ⟨a,L,f,hdis,hL,hLs,hf,a4Y,beD,hin,cW,aEM,⟨old⟩⟩ :=
    acpd he.compatible K₀ K₁ hK₀ hK₁ f₀ f₁ hf₀ hf₁
      bZb hf₁i hR₀ hR₁ Q₀ Q₁ hQ₀ hQ₁ kfE iUm fq hinterior
  obtain ⟨c,τ,hc,hc₀,hc₁,hτ,hτi,hτR,hτW,hval,hpre,aKi,b1p,a4U⟩ :=
    acpe he a
      (K₀.adC hK₀) (K₁.adC hK₁) hdis
      hf₀.continuousOn hf₁.continuousOn bZb hf₁i (hLs ▸ hf) a4Y beD
      hQ₁ hC hD hball himage hrest (hLs ▸ aEM) (hLs ▸ old)
      (hLs ▸ hin) (hLs ▸ cW) hW hCW
  exact acpf a hdis a4Y beD c τ hc hc₀ hc₁
    hτ hτi hτR hτW hval hpre aKi b1p a4U
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aht
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
open aef
def bbB (r : ℝ) : Set P2 := Icc (-r) r ×ˢ Icc (-r) r
def aS6 (r : ℝ) : Set C3 := bbB r ×ˢ Icc 0 1
def akT (r : ℝ) : Set C3 := interior (bbB r) ×ˢ Icc 0 1
def arn (r : ℝ) : Set C3 := frontier (bbB r) ×ˢ Icc 0 1
def ends (r : ℝ) : Set C3 := bbB r ×ˢ ({0,1} : Set ℝ)
theorem rxT {r : ℝ} : ends r ⊆ aS6 r := by
  intro z hz
  refine ⟨hz.1,?_⟩
  rcases hz.2 with h | h
  · rw [show z.2 = 0 from h]
    norm_num
  · rw [show z.2 = 1 from h]
    norm_num
theorem bHl {r : ℝ} (hr : r ≤ 1) : aS6 r ⊆ iG := by
  intro z hz
  exact ⟨⟨⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩,
    ⟨by linarith [hz.1.2.1],by linarith [hz.1.2.2]⟩⟩,hz.2⟩
theorem i2a (r : ℝ) : IsClosed (bbB r) :=
  isClosed_Icc.prod isClosed_Icc
theorem d0B (r : ℝ) : akT r ⊆ aS6 r :=
  prod_mono interior_subset Subset.rfl
theorem b3Q (r : ℝ) : arn r ⊆ aS6 r :=
  prod_mono (i2a r).frontier_subset Subset.rfl
theorem i19 (r : ℝ) : Qc (aS6 r) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
theorem aclq (r : ℝ) : Qc (arn r) :=
  ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_frontier
    (i2a r).frontier_subset).prod isCompact_Icc
theorem ejZ (r : ℝ) : aS6 r \ akT r = arn r := by
  rw [arn,frontier,(i2a r).closure_eq]
  ext z
  simp only [aS6,akT,mem_sdiff,mem_prod]
  tauto
theorem krn (r : ℝ) : aS6 r \ arn r = akT r := by
  rw [← ejZ]
  exact sdiff_sdiff_cancel_left (d0B r)
theorem aclz {r : ℝ} (hr : 0 < r) :
    frontier (aS6 r) = arn r ∪ ends r := by
  rw [aS6,frontier_prod_eq,(i2a r).closure_eq,
    isClosed_Icc.closure_eq,frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)]
  exact union_comm _ _
theorem rxR {r : ℝ} (hr : 0 < r) :
    c8 C3 (aS6 r) (arn r ∪ ends r) := by
  have hI := aa2 (show -r < r by linarith)
  have h := (hI.prod hI).prod (aa2 (by norm_num : (0 : ℝ) < 1))
  have cW : frontier (aS6 r) = _ := h.aGR rfl
  rw [aclz hr] at cW
  exact cW.symm ▸ h
end PoincareMT.aY.dO.Annuli.aht
end
