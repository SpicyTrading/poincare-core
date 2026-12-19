/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import PoincareCore.Part194
import PoincareCore.Part195
import PoincareCore.Part188
import PoincareCore.Part196
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => Continuous
local notation:max "Qg" => SimpleGraph
local notation:max "Qh" => ContinuousOn
local notation:max "Qj" => AddCircle
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private theorem qza
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (R ∘ f) := by
  apply Poincare.Geometry.Manifold.bj0
    (R.contMDiff.comp hf.contMDiff) (R.injective.comp hf.isEmbedding.injective)
  intro p
  rw [mfderiv_comp p (R.contMDiff.mdifferentiable (by simp) _)
    (hf.contMDiff.mdifferentiable (by simp) p)]
  exact (R.mfderivToContinuousLinearEquiv (by simp) (f p)).injective.comp
    (ccE hf p)
theorem zSR
    {f : S2 -> E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (c : Real) {ε : Real} (hε : 0 < ε)
    {τ : Real} (hτ : 0 < τ)
    (T : Qa (S1 × Real) S2)
    (hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source)
    (hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (γ : S1 -> Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (a6w : ∀ p t, t ∈ Ioo (-ε) ε ->
      f (T (p, t)) = (c - t) • v + (γ p : E3))
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (a8f :
      ((fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1) ∩
        range f = f '' range (fun p : S1 => T (p, 0)))
    (e : Qa E2 S2)
    (aMX : closedBall 0 1 ⊆ e.source)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (bEB : range (fun p : S1 => T (p, 0)) = e '' sphere (0 : E2) 1)
    (gOr : ∀ p : S1, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ e '' ball 0 1) :
    ∃ δ : Real, 0 < δ ∧ ∀ s : Real, s < δ -> ∀ hs : 0 < s,
    ∃ d : Qa E2 S2,
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ d d.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      closedBall 0 1 ⊆ d.source ∧
      d '' closedBall 0 1 = e '' closedBall 0 1 ∧
      d '' ball 0 1 = e '' ball 0 1 ∧
      range (fun p : S1 => T (p, 0)) = d '' sphere (0 : E2) 1 ∧
      (∀ p : S1, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ d '' ball 0 1) ∧
      ∃ q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞,
        ∃ g : E2 -> E3,
          ContDiff Real ∞ g ∧ Injective g ∧
          (∀ x, Injective (fderiv Real g x)) ∧
          (∀ p : S1, g p = f (d p) ∧ g p = c • v + (γ (q p) : E3)) ∧
          (∀ x, ‖x‖ < 1 -> c < inner Real v (g x)) ∧
          (∀ x, |inner Real v (g x) - c| < τ) ∧
          (∃ η : Real, 0 < η ∧ η < 1 ∧
            ∀ p : S1, ∀ ρ : Real, |ρ - 1| < η ->
              ρ • (p : E2) ∈ d.source ∧
              d (ρ • (p : E2)) = T (q p, (-s) * ((1 - ρ ^ 2) / (2 * ρ))) ∧
              g (ρ • (p : E2)) = f (d (ρ • (p : E2)))) ∧
          Disjoint (g '' ball 0 1) (f '' (d '' ball 0 1)ᶜ) ∧
          g '' closedBall (0 : E2) 1 =
            agE hv c s hs.ne' A ''
              ((fun p : S2 => aKu v p • (p : E3)) ''
                {p : S2 | 0 ≤ inner Real v (p : E3)}) ∧
          ∃ f' : S2 -> E3,
            _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f' ∧
            (∀ x ∈ closedBall 0 1, f' (d x) = g x) ∧
            (∀ y ∉ d '' ball 0 1, f' y = f y) ∧
            range f' = g '' closedBall 0 1 ∪ f '' (d '' ball 0 1)ᶜ := by
  let R := arS hv
  let F : S2 -> E3 := R ∘ f
  have hF : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F :=
    qza hf R
  have zTH (p : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) :
      F (T (p, t)) = (-c + t) • v + (γ p : E3) := by
    change arS hv (f (T (p, t))) = _
    rw [a6w p t ht, emV]
    congr 2
    ring
  have zTI : (fun x : Hemisphere.Plane v => (-c) • v + (A x : E3)) '' closedBall 0 1 =
      R '' ((fun x : Hemisphere.Plane v => c • v + (A x : E3)) '' closedBall 0 1) := by
    rw [image_image]
    apply image_congr
    intro x _
    exact (emV hv c (A x)).symm
  have zTJ :
      ((fun x : Hemisphere.Plane v => (-c) • v + (A x : E3)) '' closedBall 0 1) ∩
        range F = F '' range (fun p : S1 => T (p, 0)) := by
    change _ ∩ range (R ∘ f) = (R ∘ f) '' _
    have zTK : Injective (R : E3 -> E3) := R.injective
    rw [zTI, range_comp, ← image_inter zTK, a8f, image_comp]
  obtain ⟨δ, hδ, cQ⟩ :=
    qy0
      hF hv (-c) hε hτ T hT hTi hsource γ hγ zTH A fq zTJ
      e aMX he hei bEB gOr
  refine ⟨δ, hδ, ?_⟩
  intro s hsδ hs
  obtain ⟨d, hd, hdi, hds, hdc, hdb, cy7, j8y,
    q, k, hk, hki, hkd, hkb, zTL, zTM, ⟨η, hη, hη1, zTN⟩,
    zTO, eAd, f₀, hf₀, zTP, zTQ, zTR⟩ :=
    cQ (-s) (by linarith) (neg_neg_of_pos hs)
  let g : E2 -> E3 := R ∘ k
  let f' : S2 -> E3 := R ∘ f₀
  have hRR (x : E3) : R (R x) = x := cF9 hv x
  have cCG (x : E2) : Injective (fderiv Real g x) := by
    have hRd : Injective (fderiv Real R (k x)) := by
      have h := (R.mfderivToContinuousLinearEquiv (by simp) (k x)).injective
      change Injective (mfderiv (𝓡 3) (𝓡 3) R (k x)) at h
      simpa only [mfderiv_eq_fderiv, TangentSpace] using h
    rw [show g = R ∘ k from rfl, fderiv_comp x
      (R.contDiff.differentiable (by simp) (k x)) (hk.differentiable (by simp) x)]
    exact hRd.comp (hkd x)
  have hgf (x : E2) (hx : k x = F (d x)) : g x = f (d x) := by
    change R (k x) = f (d x)
    rw [hx]
    exact hRR _
  have ms4 : Disjoint (g '' ball 0 1) (f '' (d '' ball 0 1)ᶜ) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ ⟨p, hp, a5m⟩
    apply disjoint_left.mp zTO (mem_image_of_mem k hx)
    refine ⟨p, hp, ?_⟩
    have h := congrArg R a5m
    change F p = R (R (k x)) at h
    exact h.trans (hRR _)
  have cDv : g '' closedBall (0 : E2) 1 =
      agE hv c s hs.ne' A ''
        ((fun p : S2 => aKu v p • (p : E3)) ''
          {p : S2 | 0 ≤ inner Real v (p : E3)}) := by
    change (R ∘ k) '' closedBall 0 1 = _
    rw [image_comp, eAd]
    convert! fC4 hv (-c) (-s)
      (neg_neg_of_pos hs).ne A _ using 1
    simp only [neg_neg]
  refine ⟨d, hd, hdi, hds, hdc, hdb, cy7, j8y, q, g,
    R.contDiff.comp hk, R.injective.comp hki, cCG, ?_, ?_, ?_, ?_, ms4,
    cDv, f', qza hf₀ R, ?_, ?_, ?_⟩
  · intro p
    refine ⟨hgf p (hkb p).1, ?_⟩
    change arS hv (k p) = _
    rw [(hkb p).2, emV, neg_neg]
  · intro x hx
    change c < inner Real v (arS hv (k x))
    rw [aWU]
    linarith [zTL x hx]
  · intro x
    change |inner Real v (arS hv (k x)) - c| < τ
    rw [aWU, show -inner Real v (k x) - c =
      -(inner Real v (k x) - -c) by ring, abs_neg]
    exact zTM x
  · refine ⟨η, hη, hη1, ?_⟩
    intro p ρ hρ
    obtain ⟨hx, aSG, aCY⟩ := zTN p ρ hρ
    exact ⟨hx, aSG, hgf _ aCY⟩
  · intro x hx
    exact congrArg R (zTP x hx)
  · intro y hy
    change R (f₀ y) = f y
    rw [zTQ y hy]
    exact hRR _
  · change range (R ∘ f₀) = _
    rw [range_comp, zTR, image_union, ← image_comp, ← image_comp]
    congr 1
    apply image_congr
    intro x _
    exact hRR (f x)
end Poincare.Manifold.kG
end
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem abmP
    {E X ι κ : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc X]
    {e : ι → Qa X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Qf F) (H : C ≃ₜ K.space)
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
    (B : (M arc).vertices → Qa X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (C0 : Set V3) (theta : (K.m6 {(v : E)}).space ≃ₜ C0)
    (hC : Qe C0) (hcv : Convex ℝ C0) (hzero : (0 : V3) ∈ interior C0)
    (ace : ∀ z : (K.m6 {(v : E)}).space,
      (z : E) ∈ ((K.m6 {(v : E)}).link v).space ↔
        (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ i : Fin 2, ∀ z : (K.m6 {(v : E)}).space,
      ((theta z : V3) i.castSucc = 0 ↔ B v (g z) i.castSucc = 0) ∧
      (0 ≤ (theta z : V3) i.castSucc ↔ 0 ≤ B v (g z) i.castSucc))
    (signs : Fin 2 → Bool) :
    ∃ z ∈ ((M reg).m6 {(v : E)}).space,
      z ∈ ((K.m6 {(v : E)}).link v).space ∧
      (∀ j, z ∉ (K.m6 (s j)).space) ∧
      z ∉ (M fr).space ∧ (∀ i, z ∉ (M (sheet i)).space) ∧
      ∀ i : Fin 2, if signs i then 0 < B v (g z) i.castSucc
        else B v (g z) i.castSucc < 0 := by
  classical
  let V := K.m6 {(v : E)}
  let J := fun j => (K.m6 (s j)).space
  have hJV (j : Bool) : J j ⊆ V.space :=
    zV (K.a04 (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJ (j : Bool) : Qe (J j) :=
    (K.m6 (s j)).adC (K.cwl (s j))
  have hm (j : Bool) : ∃ z : V.space, (z : E) ∈ J j ∧
      (theta z : V3) ∈ frontier C0 ∧ (theta z : V3) ∈ cpI signs := by
    obtain ⟨z, hzJ, bps, cV9⟩ := aboS
      hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB (s j) (hs j) (hcard j) v (hvs j) signs
    let zv : V.space := ⟨z, hJV j hzJ⟩
    refine ⟨zv, hzJ, (ace zv).mp bps, ?_⟩
    intro i
    have hi := cV9 i
    cases gaN : signs i <;> simp only [gaN, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hi ((hmarks i zv).2.mp h))
    · refine lt_of_le_of_ne ((hmarks i zv).2.mpr hi.le) ?_
      intro hz
      exact hi.ne' ((hmarks i zv).1.mp hz.symm)
  obtain ⟨z, avH, cV9, hzJ⟩ :=
    mUP theta hC hcv hzero
      J hJ hJV hdisj signs hm
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have c5v : (v : E) ∈ (K.jZ v).space := by
    apply (K.jZ v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have b54 : MapsTo (fun x => (g x : X)) V.space (B v).source := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨u, hu, htu⟩ := K.bHa hvK ht
    exact (hB v).1 ((K.jZ v).convexHull_subset_space hu (htu hxt))
  have cUE : (v : E) ∉ (M fr).vertices := fun h => bc5
    ((hfr v (K.vertices_subset_space hvK)).mp ((M fr).vertices_subset_space h))
  have bSu : V.space ∩ (M fr).space = ∅ := by
    rw [K.aQO (M fr) (hMK fr) {(v : E)}]
    exact (M fr).bh1
      (Finset.singleton_nonempty (v : E)) cUE
  have aNL : IsConnected V.space := by
    apply isConnected_iff_connectedSpace.mpr
    exact theta.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp
      (hcv.isConnected ⟨0, interior_subset hzero⟩))
  have hconn := aNL.isPreconnected.image (fun x => (g x : X))
    (abw.continuousOn.mono hVK)
  have kO : Disjoint (frontier (interior R)) ((fun x => (g x : X)) '' V.space) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨w, hw, rfl⟩
    exact (bSu.subset ⟨hw, (hfr w (hVK hw)).mpr (frontier_interior_subset hx)⟩).elim
  have hvA : (g v : X) ∈ A := (afn v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hvR : (g v : X) ∈ interior R := by
    by_contra hn
    exact bc5 ⟨subset_closure (hAR hvA), hn⟩
  have hvV : (v : E) ∈ V.space := by
    rw [show V = K.aaB.jZ v from
      K.bNp hvK]
    apply (K.aaB.jZ v).vertices_subset_space
    change {(v : E)} ∈ K.aaB.faces ∧
      insert (v : E) {(v : E)} ∈ K.aaB.faces
    have mYn : {(v : E)} ∈ K.aaB.faces :=
      K.azA.c4S hvK
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using mYn
  have hzR : (g z : X) ∈ interior R :=
    hconn.aTT isOpen_interior kO
      ⟨g v, mem_image_of_mem _ hvV, hvR⟩ (mem_image_of_mem _ z.property)
  have hzD : (z : E) ∈ ((M reg).m6 {(v : E)}).space := by
    rw [← K.aQO (M reg) (hMK reg) {(v : E)}]
    exact ⟨z.property, (hreg z (hVK z.property)).mpr (interior_subset hzR)⟩
  have hstrict (i : Fin 2) :
      if signs i then 0 < B v (g z) i.castSucc else B v (g z) i.castSucc < 0 := by
    have hi := cV9 i
    cases gaN : signs i <;> simp only [gaN, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hi ((hmarks i z).2.mpr h))
    · refine lt_of_le_of_ne ((hmarks i z).2.mp hi.le) ?_
      intro hz
      exact hi.ne' ((hmarks i z).1.mpr hz.symm)
  refine ⟨z, hzD, (ace z).mpr avH, hzJ, ?_, ?_, hstrict⟩
  · intro hz
    exact (bSu.subset ⟨z.property, hz⟩).elim
  · intro i hz
    have heq := ((hB v).2.2.2 i (g z) (b54 z.property)).mp
      ((aer i z (hVK z.property)).mp hz)
    have hi := hstrict i
    cases gaN : signs i <;> simp only [gaN, Bool.false_eq_true, ↓reduceIte, heq.2] at hi <;>
      exact lt_irrefl 0 hi
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem kjA
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (α β : ℝ) (ab0 : Bool → Bool → Set E) (face : Fin 2 → Bool → Set E)
    (axis target : Set E)
    (aQT : ∀ i sign, ↥(afy i sign ×ˢ Icc α β) ≃ₜ face i sign)
    (map : ∀ eps delta, ↥(ahI eps delta ×ˢ Icc α β) ≃ₜ ab0 eps delta)
    (hmap : ∀ eps delta, (map eps delta).f8)
    (aDG : ∀ eps delta,
      ab0 eps delta ∩ ab0 eps (!delta) = face 1 eps ∧
      ab0 eps delta ∩ ab0 (!eps) delta = face 0 delta ∧
      ab0 eps delta ∩ ab0 (!eps) (!delta) = axis)
    (aboC : ∀ eps delta, face 0 delta ∩ face 1 eps = axis)
    (dqK : (⋃ eps, ⋃ delta, ab0 eps delta) = target)
    (aYq : ∀ eps delta (x : ↥(afy 0 delta ×ˢ Icc α β)),
      (map eps delta ⟨x, (bgr eps delta).1 (Or.inr (Or.inl x.property.1)),
        x.property.2⟩ : E) = aQT 0 delta x)
    (aWN : ∀ eps delta (x : ↥(afy 1 eps ×ˢ Icc α β)),
      (map eps delta ⟨x, (bgr eps delta).1 (Or.inr (Or.inr x.property.1)),
        x.property.2⟩ : E) = aQT 1 eps x)
    (z : Icc α β → E)
    (mJ : ∀ eps delta (t : Icc α β),
      (map eps delta ⟨((0, 0), t), (bgr eps delta).1
        (Or.inr (Or.inl (left_mem_segment ℝ _ _))), t.property⟩ : E) = z t) :
    ∃ H : ↥(oN ×ˢ Icc α β) ≃ₜ target, H.f8 ∧
      (∀ eps delta (x : ↥(ahI eps delta ×ˢ Icc α β)),
        (H ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property.1⟩⟩,
          x.property.2⟩ : E) = map eps delta x) ∧
      ∀ eps delta (x : ↥(oN ×ˢ Icc α β)),
        (x : P2 × ℝ).1 ∈ ahI eps delta ↔ (H x : E) ∈ ab0 eps delta := by
  classical
  have dhp (eps delta : Bool) : afy 0 delta ×ˢ Icc α β ⊆
      ahI eps delta ×ˢ Icc α β :=
    fun _ hx => ⟨(bgr eps delta).1 (Or.inr (Or.inl hx.1)), hx.2⟩
  have dZs (eps delta : Bool) : afy 1 eps ×ˢ Icc α β ⊆
      ahI eps delta ×ˢ Icc α β :=
    fun _ hx => ⟨(bgr eps delta).1 (Or.inr (Or.inr hx.1)), hx.2⟩
  have e3u (eps delta : Bool) : face 0 delta ⊆ ab0 eps delta := by
    rw [← (aDG eps delta).2.1]
    exact inter_subset_left
  have e3v (eps delta : Bool) : face 1 eps ⊆ ab0 eps delta := by
    rw [← (aDG eps delta).1]
    exact inter_subset_left
  have hR0 (eps delta : Bool) (x : ↥(ahI eps delta ×ˢ Icc α β)) :
      (x : P2 × ℝ).1 ∈ afy 0 delta ↔ (map eps delta x : E) ∈ face 0 delta := by
    have h := (map eps delta).aH0 (aQT 0 delta)
      (dhp eps delta) (e3u eps delta) (fun y => Subtype.ext (aYq eps delta y)) x
    simpa only [mem_prod, x.property.2, and_true] using h
  have hR1 (eps delta : Bool) (x : ↥(ahI eps delta ×ˢ Icc α β)) :
      (x : P2 × ℝ).1 ∈ afy 1 eps ↔ (map eps delta x : E) ∈ face 1 eps := by
    have h := (map eps delta).aH0 (aQT 1 eps)
      (dZs eps delta) (e3v eps delta) (fun y => Subtype.ext (aWN eps delta y)) x
    simpa only [mem_prod, x.property.2, and_true] using h
  have hA (eps delta : Bool) (x : ↥(ahI eps delta ×ˢ Icc α β)) :
      (x : P2 × ℝ).1 = (0, 0) ↔ (map eps delta x : E) ∈ axis := by
    rw [← mem_singleton_iff, ← gVF eps delta, ← aboC eps delta]
    exact (hR0 eps delta x).and (hR1 eps delta x)
  have adq (u w : Bool × Bool) (x : ↥(ahI u.1 u.2 ×ˢ Icc α β)) :
      (x : P2 × ℝ) ∈ ahI w.1 w.2 ×ˢ Icc α β ↔
        (map u.1 u.2 x : E) ∈ ab0 w.1 w.2 := by
    rcases u with ⟨eps, delta⟩
    rcases w with ⟨bNC, aNH⟩
    dsimp only at x ⊢
    by_cases oQ : eps = bNC
    · subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        exact iff_of_true x.property (map eps delta x).property
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hs : (x : P2 × ℝ).1 ∈ ahI eps (!delta) ↔
            (x : P2 × ℝ).1 ∈ afy 1 eps := by
          rw [← eiB eps delta]
          simp only [mem_inter_iff, x.property.1, true_and]
        have ht : (map eps delta x : E) ∈ ab0 eps (!delta) ↔
            (map eps delta x : E) ∈ face 1 eps := by
          rw [← (aDG eps delta).1]
          simp only [mem_inter_iff, (map eps delta x).property, true_and]
        simpa only [mem_prod, x.property.2, and_true] using hs.trans ((hR1 eps delta x).trans ht.symm)
    · have hn : bNC = !eps := Bool.eq_not_of_ne (Ne.symm oQ)
      subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        have hs : (x : P2 × ℝ).1 ∈ ahI (!eps) delta ↔
            (x : P2 × ℝ).1 ∈ afy 0 delta := by
          rw [← eiC eps delta]
          simp only [mem_inter_iff, x.property.1, true_and]
        have ht : (map eps delta x : E) ∈ ab0 (!eps) delta ↔
            (map eps delta x : E) ∈ face 0 delta := by
          rw [← (aDG eps delta).2.1]
          simp only [mem_inter_iff, (map eps delta x).property, true_and]
        simpa only [mem_prod, x.property.2, and_true] using hs.trans ((hR0 eps delta x).trans ht.symm)
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hs : (x : P2 × ℝ).1 ∈ ahI (!eps) (!delta) ↔
            (x : P2 × ℝ).1 = (0, 0) := by
          rw [← mem_singleton_iff, ← e3w eps delta]
          simp only [mem_inter_iff, x.property.1, true_and]
        have ht : (map eps delta x : E) ∈ ab0 (!eps) (!delta) ↔
            (map eps delta x : E) ∈ axis := by
          rw [← (aDG eps delta).2.2]
          simp only [mem_inter_iff, (map eps delta x).property, true_and]
        simpa only [mem_prod, x.property.2, and_true] using hs.trans ((hA eps delta x).trans ht.symm)
  have eDo (eps delta : Bool) (x : P2 × ℝ)
      (hx : x ∈ ahI eps delta ×ˢ Icc α β) (hz : x.1 = (0, 0)) :
      (map eps delta ⟨x, hx⟩ : E) = z ⟨x.2, hx.2⟩ := by
    have heq : (⟨x, hx⟩ : ↥(ahI eps delta ×ˢ Icc α β)) =
        ⟨((0, 0), x.2), (bgr eps delta).1
          (Or.inr (Or.inl (left_mem_segment ℝ _ _))), hx.2⟩ := Subtype.ext (Prod.ext hz rfl)
    rw [heq]
    exact mJ eps delta ⟨x.2, hx.2⟩
  have hagree (u w : Bool × Bool) (x : P2 × ℝ)
      (hx : x ∈ ahI u.1 u.2 ×ˢ Icc α β)
      (hy : x ∈ ahI w.1 w.2 ×ˢ Icc α β) :
      (map u.1 u.2 ⟨x, hx⟩ : E) = map w.1 w.2 ⟨x, hy⟩ := by
    rcases u with ⟨eps, delta⟩
    rcases w with ⟨bNC, aNH⟩
    by_cases oQ : eps = bNC
    · subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        rfl
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hr := (eiB eps delta).subset ⟨hx.1, hy.1⟩
        exact (aWN eps delta ⟨x, hr, hx.2⟩).trans (aWN eps (!delta) ⟨x, hr, hx.2⟩).symm
    · have hn : bNC = !eps := Bool.eq_not_of_ne (Ne.symm oQ)
      subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        have hr := (eiC eps delta).subset ⟨hx.1, hy.1⟩
        exact (aYq eps delta ⟨x, hr, hx.2⟩).trans (aYq (!eps) delta ⟨x, hr, hx.2⟩).symm
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hz := (e3w eps delta).subset ⟨hx.1, hy.1⟩
        exact (eDo eps delta x hx hz).trans (eDo (!eps) (!delta) x hy hz).symm
  obtain ⟨G, hG, cDx⟩ := Homeomorph.cwF
    (fun u : Bool × Bool => ahI u.1 u.2 ×ˢ Icc α β)
    (fun u : Bool × Bool => ab0 u.1 u.2)
    (fun u => map u.1 u.2) (fun u => hmap u.1 u.2) adq hagree
  have axH : (⋃ u : Bool × Bool, ahI u.1 u.2 ×ˢ Icc α β) =
      oN ×ˢ Icc α β := by
    ext x
    simp only [oN, mem_iUnion, mem_prod, Prod.exists]
    exact ⟨fun ⟨eps, delta, hx, ht⟩ => ⟨⟨eps, delta, hx⟩, ht⟩,
      fun ⟨⟨eps, delta, hx⟩, ht⟩ => ⟨eps, delta, hx, ht⟩⟩
  have bGD : (⋃ u : Bool × Bool, ab0 u.1 u.2) = target := by
    calc
      (⋃ u : Bool × Bool, ab0 u.1 u.2) = ⋃ eps, ⋃ delta, ab0 eps delta := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = target := dqK
  let H := (Homeomorph.setCongr axH.symm).trans (G.trans (Homeomorph.setCongr bGD))
  have hH : H.f8 := hG.setCongr axH bGD
  have br1 (eps delta : Bool) (x : ↥(ahI eps delta ×ˢ Icc α β)) :
      (H ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property.1⟩⟩, x.property.2⟩ : E) =
        map eps delta x := cDx (eps, delta) x
  refine ⟨H, hH, br1, ?_⟩
  intro eps delta x
  have aboD : ahI eps delta ×ˢ Icc α β ⊆ oN ×ˢ Icc α β :=
    fun _ hx => ⟨mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx.1⟩⟩, hx.2⟩
  have aboE : ab0 eps delta ⊆ target :=
    fun _ hx => dqK.subset (mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩)
  have h := H.aH0 (map eps delta) aboD aboE
    (fun y => Subtype.ext (br1 eps delta y)) x
  simpa only [mem_prod, x.property.2, and_true] using h
end PoincareMT.aY.dO
end
section
open Set unitInterval
namespace Geometry.aCl
theorem mHj {E X : Type*}
    [Qb E] [Qd ℝ E]
    [Qc X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : aCl J.space P ε)
    (Q : Qa E X) (hJQ : J.space ⊆ Q.source)
    (hPQ : P ⊆ Q.source) :
    ∃ G : I → X ≃ₜ X,
      Qf (fun p : I × X => G p.1 p.2) ∧
      Qf (fun p : I × X => (G p.1).symm p.2) ∧
      (∀ y, G 0 y = y) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (Q '' P)) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H.map t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' J.space)ᶜ) := by
  have hfix (t : I) : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  obtain ⟨G, hG, apS, hGQ, anQ, iUz, iUA⟩ :=
    Q.abhk H.map (J.adC hJ) hJQ
      hfix H.continuous_map H.continuous_symm
  refine ⟨G, hG, apS, ?_, hGQ, anQ, ?_, iUz, iUA⟩
  · intro y
    by_cases hy : y ∈ Q.target
    · rw [hGQ 0 hy]
      change Q (H.map 0 (Q.symm y)) = y
      rw [H.zero, Q.right_inv hy]
    · apply anQ 0
      rintro ⟨x, hx, rfl⟩
      exact hy (Q.map_source (hJQ hx))
  · intro t y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hGQ t (Q.map_source (hPQ hx))]
    change Q (H.map t (Q.symm (Q x))) = Q x
    rw [Q.left_inv (hPQ hx), H.a4Q t x hx]
end Geometry.aCl
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dID
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D1" => closedBall (0 : V1) 1
private theorem mOy :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = cpy := by
  obtain ⟨J, hJ, hJQ⟩ := a2d (ι := Fin 2)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hII, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨K, hK, hKs, _⟩ := J.bwJ I hJ hI
  exact ⟨K, hK, by simpa only [hJQ, hII, cpy] using hKs⟩
variable {L : Submodule ℤ V2} {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  (T : dID L e)
theorem mOz
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (h : Qa (V1 × V2) V3)
    (hsource : D1 ×ˢ (univ : Set V2) ⊆ h.source)
    (N : Set (V1 × V2))
    (fq : frontier (D1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 1) (Fin 2) L e h) :
    e5 e T.bbu (aWM (-1 : ℝ) 1) := by
  obtain ⟨K, hK, hKs⟩ := mOy
  have kH : e5 e T.bbu K.space := by
    have hlift : fF dYF K.space :=
      (K.wY dYF.toContinuousAffineMap).afb hK
    apply (T.afd.afH K hK hlift
      (fun _ hx ↦ f78 (hKs.subset hx))).congr
    intro x hx
    exact (T.dIC (hKs.subset hx)).symm
  have hcap (b : Bool) : ∃ J : SimplicialComplex ℝ E,
      J.faces.Finite ∧ J.space = bUZ b ∧ e5 e T.bbu J.space := by
    obtain ⟨J, hJ, hJs⟩ := fuF (bcR b)
    refine ⟨J, hJ, hJs, ?_⟩
    have hlift : fF dtX J.space :=
      (J.wY dtX.toContinuousAffineMap).afb hJ
    have hb (x : E) (hx : x ∈ J.space) :
        dtX x ∈ D1 ×ˢ closedBall (0 : V2) 2 := by
      have hs := hJs.subset hx
      exact mOv ⟨hs.1, (show x.2 = bcR b from hs.2) ▸ mOw b⟩
    have hbound (x : E) (hx : x ∈ J.space) : dtX x ∈ h.source ∩ N := by
      refine ⟨hsource ⟨(hb x hx).1, mem_univ _⟩, fq ?_⟩
      rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
      exact ⟨mOx b (hJs.subset hx), mem_univ _⟩
    have oA (x : E) (hx : x ∈ J.space) :
        (e retained.index).symm (h (dtX x)) = T.bbu x := by
      rw [T.dtW b (hJs.subset hx), ← retained.formula _ (hb x hx)]
      exact (e retained.index).left_inv (retained.contains _ (hb x hx))
    have hmap : MapsTo (h ∘ dtX) J.space (e retained.index).target := by
      intro x hx
      change h (dtX x) ∈ (e retained.index).target
      rw [← retained.formula _ (hb x hx)]
      exact (e retained.index).mapsTo (retained.contains _ (hb x hx))
    exact (cwN J hJ
      (hPL.afH hlift hbound) retained.index hmap).congr oA
  obtain ⟨K0, hK0, aGr, hzero⟩ := hcap false
  obtain ⟨K1, hK1, cVK, hone⟩ := hcap true
  obtain ⟨J, hJ, hJs⟩ := K0.a8k K1 hK0 hK1
  have adJ : e5 e T.bbu J.space := by
    rw [hJs]
    exact e5.cL6 he.compatible K0 K1 hK0 hK1 hzero hone
  have hall := e5.cL6 he.compatible J K hJ hK adJ kH
  simpa only [hJs, aGr, cVK, hKs, ← f77] using hall
theorem kg5 [DiscreteTopology L]
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (h : Qa (V1 × V2) V3)
    (hsource : D1 ×ˢ (univ : Set V2) ⊆ h.source)
    (N : Set (V1 × V2))
    (fq : frontier (D1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 1) (Fin 2) L e h) :
    Nonempty (oG e
      (T.surface ∪ aCn (Fin 1) (Fin 2) L (3 / 2))) := by
  obtain ⟨K, hK, hKs⟩ := fuG (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨b, hb⟩ := kg8 (by norm_num : (-1 : ℝ) < 1)
  have hmap : e5 e T.bbu K.space := by
    rw [hKs]
    exact T.mOz he h hsource N fq hPL retained
  have hi : InjOn T.bbu K.space := hKs.symm ▸ T.mOt retained
  have hex := eBz K hmap hi hKs.symm.subset b.symm hb.symm
  rwa [T.mOu] at hex
end PoincareMT.aY.dID
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dYE
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
private theorem mOy :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = cpy := by
  obtain ⟨J, hJ, hJQ⟩ := a2d (ι := Fin 2)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hII, _⟩, _⟩, _⟩ :=
    aa2 (by norm_num : -(3 / 2 : ℝ) < 3 / 2)
  obtain ⟨K, hK, hKs, _⟩ := J.bwJ I hJ hI
  exact ⟨K, hK, by simpa only [hJQ, hII, cpy] using hKs⟩
variable {L : Submodule ℤ V1} {α : Type*}
  {e : α → Qa (lY (Fin 2) (Fin 1) L) V3}
  (T : dYE L e)
theorem mOz
    (he : j3 e (p7 (Fin 2) (Fin 1) L))
    (h : Qa (V2 × V1) V3)
    (hsource : D ×ˢ (univ : Set V1) ⊆ h.source)
    (N : Set (V2 × V1))
    (fq : frontier (D ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 2) (Fin 1) L e h) :
    e5 e T.bbu (aWM (-(3 / 2 : ℝ)) (3 / 2)) := by
  obtain ⟨K, hK, hKs⟩ := mOy
  have kH : e5 e T.bbu K.space := by
    have hlift : fF ehg K.space :=
      (K.wY ehg.toContinuousAffineMap).afb hK
    have hbound (x : E) (hx : x ∈ K.space) :
        ehg x ∈ h.source ∩ N := by
      have hs := hKs.subset hx
      refine ⟨hsource ⟨sphere_subset_closedBall hs.1, mem_univ _⟩, fq ?_⟩
      rw [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
      exact ⟨hs.1, mem_univ _⟩
    have oA (x : E) (hx : x ∈ K.space) :
        (e retained.index).symm (h (ehg x)) = T.bbu x := by
      have hs := hKs.subset hx
      have hb := kg7 ⟨sphere_subset_closedBall hs.1, hs.2⟩
      rw [T.dIC hs, ← retained.formula _ hb]
      exact (e retained.index).left_inv (retained.contains _ hb)
    have hmap : MapsTo (h ∘ ehg) K.space (e retained.index).target := by
      intro x hx
      have hs := hKs.subset hx
      have hb := kg7 ⟨sphere_subset_closedBall hs.1, hs.2⟩
      change h (ehg x) ∈ (e retained.index).target
      rw [← retained.formula _ hb]
      exact (e retained.index).mapsTo (retained.contains _ hb)
    exact (cwN K hK
      (hPL.afH hlift hbound) retained.index hmap).congr oA
  have hcap (b : Bool) : ∃ J : SimplicialComplex ℝ E,
      J.faces.Finite ∧ J.space = bUZ b ∧ e5 e T.bbu J.space := by
    obtain ⟨J, hJ, hJs⟩ := fuF (bcR b)
    refine ⟨J, hJ, hJs, ?_⟩
    have hfst : fF (Prod.fst : E → V2) J.space :=
      (J.wY
        (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap).afb hJ
    apply ((T.afd b).afH J hJ hfst
      (fun _ hx ↦ (hJs.subset hx).1)).congr
    intro x hx
    exact (T.dtW b (hJs.subset hx)).symm
  obtain ⟨K0, hK0, aGr, hzero⟩ := hcap false
  obtain ⟨K1, hK1, cVK, hone⟩ := hcap true
  obtain ⟨J, hJ, hJs⟩ := K0.a8k K1 hK0 hK1
  have adJ : e5 e T.bbu J.space := by
    rw [hJs]
    exact e5.cL6 he.compatible K0 K1 hK0 hK1 hzero hone
  have hall := e5.cL6 he.compatible J K hJ hK adJ kH
  simpa only [hJs, aGr, cVK, hKs, ← f77] using hall
theorem kg5 [DiscreteTopology L]
    (he : j3 e (p7 (Fin 2) (Fin 1) L))
    (h : Qa (V2 × V1) V3)
    (hsource : D ×ˢ (univ : Set V1) ⊆ h.source)
    (N : Set (V2 × V1))
    (fq : frontier (D ×ˢ (univ : Set V1)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (retained : aQR (Fin 2) (Fin 1) L e h) :
    Nonempty (oG e
      ((⋃ b, T.surface b) ∪ aCn (Fin 2) (Fin 1) L (3 / 2))) := by
  obtain ⟨K, hK, hKs⟩ := fuG
    (by norm_num : -(3 / 2 : ℝ) < 3 / 2)
  obtain ⟨b, hb⟩ := kg8
    (by norm_num : -(3 / 2 : ℝ) < 3 / 2)
  have hmap : e5 e T.bbu K.space := by
    rw [hKs]
    exact T.mOz he h hsource N fq hPL retained
  have hi : InjOn T.bbu K.space := hKs.symm ▸ T.mOt retained
  have hex := eBz K hmap hi hKs.symm.subset b.symm hb.symm
  rwa [T.mOu] at hex
end PoincareMT.aY.dYE
end
section
open Set Metric amA unitInterval
namespace Polygon
theorem acTp {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hPW : P.boundary ℝ ⊆ W) :
    ∃ c : C(P.boundary ℝ × I, ℝ × ℝ), Topology.IsEmbedding c ∧
      (∀ a : P.boundary ℝ, c (a, 0) = a) ∧
      (∀ z, c z ∈ W) ∧
      (∀ (a : P.boundary ℝ) (t : I), 0 < (t : ℝ) → c (a, t) ∉ closure P.inside) ∧
      (∀ (a : P.boundary ℝ) (t : I), c (a, t) ∈ P.boundary ℝ ↔ t = 0) ∧
      Qe (closure P.inside ∪ range c) ∧
      closure P.inside ∪ range c ⊆ closure P.inside ∪ W ∧
      closure P.inside ⊆ interior (closure P.inside ∪ range c) ∧
      frontier (closure P.inside ∪ range c) ⊆ range (fun a : P.boundary ℝ => c (a, 1)) := by
  classical
  let : CompactSpace (P.boundary ℝ) := isCompact_iff_compactSpace.mp P.bJ6
  obtain ⟨U, hU, _, H, hH⟩ := P.acSI hP hinj
  let d : C(P.boundary ℝ × Ico (0 : ℝ) 1, ℝ × ℝ) :=
    ⟨fun z => ((H z : Set.compl P.inside) : ℝ × ℝ),
      continuous_subtype_val.comp (continuous_subtype_val.comp H.continuous)⟩
  have hd (a : P.boundary ℝ) : d (aeM a) = a :=
    congrArg (fun x : Set.compl P.inside => (x : ℝ × ℝ)) (hH a)
  have hdi : Function.Injective d := by
    intro z w h
    apply H.injective
    exact Subtype.ext (Subtype.ext h)
  let t0 : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  have hbase : (univ : Set (P.boundary ℝ)) ×ˢ {t0} ⊆ d ⁻¹' W := by
    rintro ⟨a, t⟩ ⟨_, ht⟩
    obtain rfl := mem_singleton_iff.mp ht
    change d (aeM a) ∈ W
    rw [hd]
    exact hPW a.property
  obtain ⟨A, V, _, hV, hA, h0V, hAV⟩ := generalized_tube_lemma
    (isCompact_univ : Qe (univ : Set (P.boundary ℝ))) isCompact_singleton
    (hW.preimage d.continuous) hbase
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV t0 (h0V (mem_singleton t0))
  let ε := min r 1 / 2
  have hε : 0 < ε := half_pos (lt_min hr zero_lt_one)
  have hεr : ε < r := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_left r 1)
  have hε1 : ε < 1 := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_right r 1)
  let scale : I → Ico (0 : ℝ) 1 := fun t =>
    ⟨ε * (t : ℝ), mul_nonneg hε.le t.property.1,
      (mul_le_of_le_one_right hε.le t.property.2).trans_lt hε1⟩
  have jg : Continuous scale := by fun_prop
  have cmb : scale 0 = t0 := Subtype.ext (mul_zero ε)
  have jDi (t : I) : scale t ∈ V := by
    apply hrV
    change dist (ε * (t : ℝ)) 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hε.le t.property.1)]
    exact (mul_le_of_le_one_right hε.le t.property.2).trans_lt hεr
  let c : C(P.boundary ℝ × I, ℝ × ℝ) := d.comp
    ⟨fun z => (z.1, scale z.2), continuous_fst.prodMk (jg.comp continuous_snd)⟩
  have b7N (a : P.boundary ℝ) : c (a, 0) = a := by
    change d (a, scale 0) = a
    rw [cmb]
    exact hd a
  have hci : Function.Injective c := by
    intro z w h
    have heq : (z.1, scale z.2) = (w.1, scale w.2) := hdi h
    have heq1 := congrArg Prod.fst heq
    refine Prod.ext heq1 ?_
    apply Subtype.ext
    exact (mul_left_cancel₀ hε.ne') (congrArg (fun z => (z.2 : ℝ)) heq)
  have fq (a : P.boundary ℝ) (t : I) : c (a, t) ∈ P.boundary ℝ ↔ t = 0 := by
    constructor
    · intro hb
      have heq : c (a, t) = c (⟨c (a, t), hb⟩, 0) :=
        (b7N ⟨c (a, t), hb⟩).symm
      exact congrArg Prod.snd (hci heq)
    · rintro rfl
      rw [b7N]
      exact a.property
  have hcW (z) : c z ∈ W := hAV ⟨hA (mem_univ z.1), jDi z.2⟩
  have dTn (a : P.boundary ℝ) (t : I) (ht : 0 < (t : ℝ)) :
      c (a, t) ∉ closure P.inside := by
    intro hc
    have hnot : c (a, t) ∉ P.inside := (H (a, scale t)).val.property
    have hb : c (a, t) ∈ frontier P.inside := ⟨hc, by
      rwa [(P.aP6 hP hinj).interior_eq]⟩
    rw [P.aDc hP hinj] at hb
    have hz := (fq a t).mp hb
    rw [hz] at ht
    exact (lt_irrefl (0 : ℝ)) ht
  let rE : Set (P.boundary ℝ × Ico (0 : ℝ) 1) := {z | (z.2 : ℝ) < ε}
  let V : Set (Set.compl P.inside) := Subtype.val '' (H '' rE)
  have hVopen : IsOpen V := hU.isOpenMap_subtype_val _
    (H.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const))
  let O : Set (ℝ × ℝ) := P.inside ∪ (Subtype.val : Set.compl P.inside → ℝ × ℝ) '' V
  have bvf : IsOpen O := (P.aP6 hP hinj).acSw hVopen
  have sW (a : P.boundary ℝ) (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < ε) :
      d (a, t) ∈ O := Or.inr ⟨(H (a, t)).val,
        ⟨H (a, t), ⟨(a, t), ht, rfl⟩, rfl⟩, rfl⟩
  have hBO : closure P.inside ⊆ O := by
    intro x hx
    by_cases hi : x ∈ P.inside
    · exact Or.inl hi
    · have hb : x ∈ P.boundary ℝ := by
        rw [← P.aDc hP hinj, frontier, (P.aP6 hP hinj).interior_eq]
        exact ⟨hx, hi⟩
      have h := sW ⟨x, hb⟩ t0 hε
      rwa [show d (⟨x, hb⟩, t0) = x from hd ⟨x, hb⟩] at h
  have hOE : O ⊆ closure P.inside ∪ range c := by
    rintro x (hx | ⟨v, ⟨u, ⟨⟨a, t⟩, ht, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inl (subset_closure hx)
    · let s : I := ⟨(t : ℝ) / ε, div_nonneg t.property.1 hε.le,
        (div_le_one hε).mpr ht.le⟩
      have hst : scale s = t := by
        apply Subtype.ext
        exact mul_div_cancel₀ (t : ℝ) hε.ne'
      refine Or.inr ⟨(a, s), ?_⟩
      change d (a, scale s) = d (a, t)
      rw [hst]
  have hcO (a : P.boundary ℝ) (t : I) (ht : (t : ℝ) < 1) : c (a, t) ∈ O := by
    apply sW
    change ε * (t : ℝ) < ε
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht hε
  have hEc : Qe (closure P.inside ∪ range c) :=
    (P.iNp hP hinj).union (isCompact_range c.continuous)
  have hOi : O ⊆ interior (closure P.inside ∪ range c) := interior_maximal hOE bvf
  refine ⟨c, (c.continuous.isClosedEmbedding hci).isEmbedding, b7N, hcW,
    dTn, fq, hEc, union_subset_union_right _ (by rintro x ⟨z, rfl⟩; exact hcW z),
    hBO.trans hOi, ?_⟩
  intro x hx
  rcases hEc.isClosed.frontier_subset hx with hxB | ⟨⟨a, t⟩, rfl⟩
  · exact False.elim (hx.2 (hOi (hBO hxB)))
  · by_cases ht : t = 1
    · exact ⟨a, by rw [ht]⟩
    · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2
        (fun h => ht (Subtype.ext h))
      exact False.elim (hx.2 (hOi (hcO a t ht')))
end Polygon
end
section
open Set Geometry
namespace Geometry
variable {E F X Y ι κ : Type*}
  [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
  [Qc X] [Qc Y]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ac0s (Q : ι → Qa E X)
    (A : Qa F X)
    (hA : ∀ i, k7 ((Q i).trans A.symm)
      ((Q i).trans A.symm).source) :
    aCq Q (aNo F) A.symm A.target := by
  apply rIK Q A.symm A.target A.open_target A.continuousOn_invFun
  intro i
  exact hA i
omit [FiniteDimensional ℝ F] in
theorem kvU (Q : ι → Qa E X)
    (R : κ → Qa F Y) (H : X ≃ₜ Y)
    (hH : ∀ i j, k7
      ((Q i).trans (H.toOpenPartialHomeomorph.trans (R j).symm))
      ((Q i).trans (H.toOpenPartialHomeomorph.trans (R j).symm)).source) :
    aCq Q R H univ := by
  refine ⟨isOpen_univ, H.continuous.continuousOn, ?_⟩
  intro i j
  exact (hH i j).mono
    (eE6 (Q i) (R j) H univ isOpen_univ H.continuous.continuousOn)
    (fun _ hx => ⟨hx.1.1, mem_univ _, hx.2⟩)
end Geometry
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem ac0t :
    aCq (aNo ℝ) (bBB p) ((↑) : ℝ → Qj p) univ := by
  refine ⟨isOpen_univ, (AddCircle.continuous_mk' p).continuousOn, ?_⟩
  intro i a
  let D := cFs (aNo ℝ i) (bBB p a)
    ((↑) : ℝ → Qj p) univ
  have hD : IsOpen D := eE6 _ _ _ _ isOpen_univ
    (AddCircle.continuous_mk' p).continuousOn
  change k7 (toIcoMod (Fact.out : 0 < p) a) D
  exact gcM (Fact.out : 0 < p) a hD (fun _ hx => hx.2)
theorem rIx (d : ℝ) :
    aCq (bBB p) (aNo ℝ)
      (br6 p d).symm (br6 p d).target :=
  ac0s (bBB p) (br6 p d)
    (fun a => (aTW ℝ _).mp
      (i3I p d a) |>.1)
theorem acZn
    (H : (AddCircle p × ℝ) ≃ₜ (AddCircle p × ℝ))
    (hH : ∀ a b : ℝ,
      let A := (openPartialHomeomorphCoe p a).prod (OpenPartialHomeomorph.refl ℝ)
      let B := (openPartialHomeomorphCoe p b).prod (OpenPartialHomeomorph.refl ℝ)
      A.trans (H.toOpenPartialHomeomorph.trans B.symm) ∈ jz (ℝ × ℝ)) :
    aCq (aAJ (bBB p) (aNo ℝ))
      (aAJ (bBB p) (aNo ℝ)) H univ ∧
    aCq (aAJ (bBB p) (aNo ℝ))
      (aAJ (bBB p) (aNo ℝ)) H.symm univ := by
  let Q := aAJ (bBB p) (aNo ℝ)
  constructor
  · apply kvU Q Q H
    intro i j
    exact (aTW (ℝ × ℝ) _).mp (hH i.1 j.1) |>.1
  · apply kvU Q Q H.symm
    intro i j
    have h := (aTW (ℝ × ℝ) _).mp (hH j.1 i.1) |>.2
    exact h.mono ((Q i).trans (H.symm.toOpenPartialHomeomorph.trans (Q j).symm)).open_source
      (fun _ hz => ⟨⟨hz.1, mem_univ _⟩, hz.2.2⟩)
end AddCircle
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem gQ6
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R D U : Set X}
    (hR : Qe R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X),
      L.faces.Finite ∧ e5 e c (L.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
      MapsTo c (L.space ×ˢ I) R ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z : (L.space ×ˢ I : Set ((s → ℝ × V3) × ℝ)),
        c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ MapsTo c (L.space ×ˢ Icc 0 δ) U ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε))) := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hL, C, _, _, hA, _, hBs, _, _, hHF,
    _, hg, abw, hHB, hC, hC0, hCb⟩ := aaqD hR he hDR b
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := hL.fintype
  let E := s → ℝ × V3
  let L := A 0
  have hNK : (K.ai9 L).space ⊆ K.space :=
    (SimplicialComplex.zV (K.bJ4 L)).trans
      K.azA.aaN.subset
  have cW (z : K.space) : (H.symm z : X) ∈ frontier R ↔ (z : E) ∈ L.space := by
    constructor
    · intro hz
      apply hBs.symm.subset
      have hval := hHF (H.symm z)
      rw [H.apply_symm_apply] at hval
      exact ⟨H.symm z, hz, hval.symm⟩
    · intro hz
      rw [← hg z, ← hHB ⟨z, hz⟩]
      exact (HB ⟨z, hz⟩).property
  let UK : Set K.space := (fun z : K.space => (H.symm z : X)) ⁻¹' U
  have hUK : IsOpen UK := hU.preimage (continuous_subtype_val.comp H.symm.continuous)
  have hLUK : (Subtype.val : K.space → E) ⁻¹' L.space ⊆ UK :=
    fun z hz => hBU ((cW z).mpr hz)
  obtain ⟨f, aeh, hf, δ, hδ, aqC, aG1, hopen⟩ :=
    SimplicialComplex.aaqF (hA 0).1 C hC0 hUK hLUK
  obtain ⟨cE, hcE, azf⟩ := hC
  let c : E × ℝ → X := fun z => (g (cE z) : X)
  have hcF (z : L.space × I) : c ((z.1 : E), (z.2 : ℝ)) = (H.symm (f z) : X) := by
    change (g (cE ((z.1 : E), (z.2 : ℝ))) : X) = _
    rw [← azf ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property⟩⟩, ← aeh z]
    exact hg (f z)
  have apZ : e5 e c (L.space ×ˢ I) := by
    obtain ⟨J, hJ, hJs, hJa⟩ := hcE
    have hcJ : fF cE J.space := ⟨J, hJ, rfl, hJa⟩
    have hmap : MapsTo cE J.space K.space := by
      intro z hz
      rw [← azf ⟨z, hJs.subset hz⟩]
      exact hNK (C ⟨z, hJs.subset hz⟩).property
    have h := abw.afH J hJ hcJ hmap
    exact hJs ▸ h
  have hemb : Topology.IsEmbedding (fun z : L.space × I => c ((z.1 : E), (z.2 : ℝ))) := by
    have h := Topology.IsEmbedding.subtypeVal.comp (H.symm.isEmbedding.comp hf)
    convert h using 1
    funext z
    exact hcF z
  have f5Y : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z) :=
    hemb.comp (Homeomorph.Set.prod L.space I).isEmbedding
  refine ⟨s, L, HB, c, hL, apZ, f5Y, (fun z _ => (g (cE z)).property), ?_, ?_,
    δ, hδ, aqC, ?_, ?_⟩
  · intro x
    change (g (cE ((x : E), 0)) : X) = _
    rw [← azf ⟨((x : E), 0), ⟨x.property, le_rfl, zero_le_one⟩⟩, hC0 x x.property]
    exact (hHB x).symm
  · intro z
    have h := hcF ((Homeomorph.Set.prod L.space I) z)
    change c z = _ at h
    rw [h, cW, aeh]
    exact hCb z
  · intro z hz
    have ht : z.2 ∈ I := ⟨hz.2.1, by linarith [hz.2.2]⟩
    rw [hcF (⟨z.1, hz.1⟩, ⟨z.2, ht⟩)]
    exact aG1 ⟨z.1, hz.1⟩ ⟨z.2, ht⟩ hz.2.2
  · intro ε hε hεδ
    have heq : H ⁻¹' (f '' {z : L.space × I | (z.2 : ℝ) < ε}) =
        (Subtype.val : R → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε)) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        refine ⟨((z.1 : E), (z.2 : ℝ)), ⟨z.1.property, z.2.property.1, hz⟩, ?_⟩
        rw [hcF z, hzy, H.symm_apply_apply]
      · rintro ⟨z, hz, hzy⟩
        have ht : z.2 ∈ I := ⟨hz.2.1, by linarith [hz.2.2]⟩
        let w : L.space × I := (⟨z.1, hz.1⟩, ⟨z.2, ht⟩)
        have hval : (H.symm (f w) : X) = y := (hcF w).symm.trans hzy
        have hsub : H.symm (f w) = y := Subtype.ext hval
        refine ⟨w, hz.2.2, ?_⟩
        exact H.symm.injective (hsub.trans (H.symm_apply_apply y).symm)
    rw [← heq]
    exact (hopen ε hε hεδ).preimage H.continuous
end PoincareMT.aY
end
section
noncomputable section
open CategoryTheory HomologicalComplex
open scoped Simplicial BigOperators
universe u
namespace PoincareMT.aY.eB3
open PoincareMT.Proofs.M02.Topology PoincareMT.Proofs.M59
set_option backward.isDefEq.respectTransparency false in
theorem aaAV
    {J : Type u} [PartialOrder J] [Fintype J]
    {X : Type u} [Qc X] [CompactSpace X]
    (p : C(X, (aJm J).space)) (hp : IsCoveringMap p) (n : ℕ) :
    Module.Finite (ZMod 2)
      (SSet.homology (C := ModuleCat.{u} (ZMod 2)) (TopCat.toSSet.obj (TopCat.of X))
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n) := by
  let A := co8 p (nerve J) (cVi J)
  let coeff := ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))
  let hdegree (k : ℕ) : Finite (A _⦋k⦌) := by
    let := qQ9 J k
    exact qRa p (nerve J) (cVi J) hp k
  let fjW (k : ℕ) : Module.Finite (ZMod 2) ((A.chainComplex coeff).X k) :=
    aaAe A coeff k
  let := ChainComplex.kd5 (C := A.chainComplex coeff) n
  obtain ⟨e⟩ := aaAf
    (dH7 p (nerve J) (cVi J))
    (qRb p hp)
  exact Module.Finite.equiv (asIso (homologyMap e.hom n)).toLinearEquiv
theorem iN9
    {E : Type u} [Qb E] [Qd ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) (n : ℕ) :
    Module.Finite (ZMod 2)
      (SSet.homology (C := ModuleCat.{u} (ZMod 2)) (TopCat.toSSet.obj (TopCat.of K.space))
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n) := by
  classical
  let := hK.fintype
  let c (s : K.faces) := ∑ v ∈ s.val, (s.val.card : ℝ)⁻¹ • v
  have hc (s : K.faces) : ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s := by
    have hs : 0 < (s.val.card : ℝ) := by
      exact_mod_cast (K.nonempty_of_mem_faces s.property).card_pos
    refine ⟨fun _ => (s.val.card : ℝ)⁻¹, fun _ _ => inv_pos.mpr hs, ?_, rfl⟩
    simp [ne_of_gt hs]
  let e : (aJm K.faces).space ≃ₜ K.space :=
    (f4k K Subtype.val (fun s => s.property)
      (fun _ _ => Iff.rfl) c hc).trans
        (Homeomorph.setCongr (K.qRc c hc))
  let : CompactSpace (aJm K.faces).space :=
    isCompact_iff_compactSpace.mp j8W
  let : CompactSpace K.space := e.compactSpace
  exact aaAV
    ⟨e.symm, e.symm.continuous⟩
    (isLocalHomeomorph_iff_isCoveringMap.mp e.symm.isLocalHomeomorph) n
end PoincareMT.aY.eB3
end
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Prod.snd : V → ℝ) ⁻¹' ({0} : Set ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaol {S : Set V}
    (hfinite : (S ∩ Z).Finite) {a b : ℝ → V}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (ha0 : (a 0).2 = 0) (hb0 : (b 0).2 = 0)
    (hab : (a 0).1 ≤ (b 0).1)
    (kS : segment ℝ (a 0) (b 0) ∩ S = {a 0, b 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, |c| < ε →
      (a c).2 = 0 → (b c).2 = 0 →
      (a c).1 ≤ (a 0).1 → (b 0).1 ≤ (b c).1 →
      segment ℝ (a c) (b c) ∩ S = {a 0, b 0} := by
  let C : Set ℝ := Prod.fst '' (S ∩ Z)
  have hC : C.Finite := hfinite.image Prod.fst
  have hmem (x : ℝ) : x ∈ C ↔ (x, 0) ∈ S := by
    constructor
    · rintro ⟨y, ⟨hyS, hy0⟩, hyx⟩
      have hy : y = (x, 0) := Prod.ext hyx hy0
      exact hy ▸ hyS
    · intro hx
      exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  have hreal : Icc (a 0).1 (b 0).1 ∩ C = {(a 0).1, (b 0).1} := by
    ext x
    constructor
    · rintro ⟨hx, hxC⟩
      have hp : (x, 0) ∈ segment ℝ (a 0) (b 0) ∩ S := by
        rw [Polygon.ef3 ha0 hb0 hab]
        exact ⟨⟨hx, rfl⟩, (hmem x).mp hxC⟩
      rcases kS.subset hp with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
    · rintro (rfl | rfl)
      · have hp := kS.symm.subset (show a 0 ∈ ({a 0, b 0} : Set V) by simp)
        refine ⟨⟨le_rfl, hab⟩, (hmem _).mpr ?_⟩
        exact (Prod.ext rfl ha0 : a 0 = ((a 0).1, 0)) ▸ hp.2
      · have hp := kS.symm.subset (show b 0 ∈ ({a 0, b 0} : Set V) by simp)
        refine ⟨⟨hab, le_rfl⟩, (hmem _).mpr ?_⟩
        exact (Prod.ext rfl hb0 : b 0 = ((b 0).1, 0)) ▸ hp.2
  obtain ⟨ε, hε, adr⟩ :=
    aaom hC ha.fst hb.fst hreal
  refine ⟨ε, hε, ?_⟩
  intro c hc hac hbc hleft hright
  have heq := adr c hc hleft hright
  rw [Polygon.ef3 hac hbc (hleft.trans (hab.trans hright))]
  ext z
  constructor
  · rintro ⟨⟨hz, hz0⟩, hzS⟩
    have hzC : z.1 ∈ C := ⟨z, ⟨hzS, hz0⟩, rfl⟩
    rcases heq.subset ⟨hz, hzC⟩ with h | h
    · exact Or.inl (Prod.ext h (hz0.trans ha0.symm))
    · exact Or.inr (Prod.ext h (hz0.trans hb0.symm))
  · rintro (rfl | rfl)
    · have h := heq.symm.subset (show (a 0).1 ∈ ({(a 0).1, (b 0).1} : Set ℝ) by simp)
      exact ⟨⟨h.1, ha0⟩, (kS.symm.subset (by simp)).2⟩
    · have h := heq.symm.subset (show (b 0).1 ∈ ({(a 0).1, (b 0).1} : Set ℝ) by simp)
      exact ⟨⟨h.1, hb0⟩, (kS.symm.subset (by simp)).2⟩
theorem aaon
    {r : ℝ} (hr : 0 < r) (f : V → V)
    (hf : fF f (Icc (-r) r ×ˢ I))
    (hi : InjOn f (Icc (-r) r ×ˢ I))
    (hup : ∀ z ∈ Icc (-r) r ×ˢ I, 0 ≤ (f z).2)
    (rP : ∀ c ∈ Icc (-r) r, (f (c, 0)).2 = 0 ∧ (f (c, 1)).2 = 0)
    {S : Set V} (hS : ∀ z ∈ Icc (-r) r ×ˢ I, f z ∈ S ↔ z.1 = 0)
    (hfinite : (S ∩ Z).Finite)
    (kS : segment ℝ (f (0, 0)) (f (0, 1)) ∩ S = {f (0, 0), f (0, 1)})
    {n : ℕ} (P : Polygon V (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hPu : ∀ i, 0 ≤ (P i).2)
    (fq : P.boundary ℝ = ((fun t : ℝ => f (0, t)) '' I) ∪
      segment ℝ (f (0, 0)) (f (0, 1)))
    (horder : (f (0, 0)).1 < (f (0, 1)).1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, c ∈ Ioo (-r) r ∧ |c| < ε ∧ c ≠ 0 ∧
      (f (c, 0)).1 < (f (0, 0)).1 ∧ (f (0, 1)).1 < (f (c, 1)).1 ∧
      let w := segment ℝ (f (c, 0)) (f (c, 1))
      let W := (fun t : ℝ => f (c, t)) '' I
      c8 ℝ w {f (c, 0), f (c, 1)} ∧
      c8 ℝ W {f (c, 0), f (c, 1)} ∧
      w ∩ S = {f (0, 0), f (0, 1)} ∧
      W ∩ Z = {f (c, 0), f (c, 1)} ∧ Disjoint W S ∧
      ∃ axis : w ≃ₜ W, axis.f8 ∧
        ∀ x : w, (x : V) ∈ ({f (c, 0), f (c, 1)} : Set V) → (axis x : V) = x := by
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨(neg_lt_zero.mpr hr).le, hr.le⟩
  have htrace (t : ℝ) (ht : t ∈ I) : ContinuousAt (fun c => f (c, t)) 0 := by
    apply ContinuousOn.continuousAt
      (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun c hc => ⟨hc, ht⟩))
    exact Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  obtain ⟨δ, hδ, adr⟩ := aaol hfinite
    (htrace 0 (by simp)) (htrace 1 (by simp))
    (rP 0 hzero).1 (rP 0 hzero).2 horder.le kS
  obtain ⟨c, hc, bAO, hc0, hleft, _, hright, _, _, hW, df6, kO⟩ :=
    aaoo hr f hf hi hup rP hS
      P hP hPi hPu fq horder (lt_min hε hδ)
  have hcc : c ∈ Icc (-r) r := Ioo_subset_Icc_self hc
  have hab : f (c, 0) ≠ f (c, 1) := by
    intro heq
    have h := congrArg Prod.fst heq
    linarith
  let L : ℝ →ᴬ[ℝ] V := ContinuousAffineMap.lineMap (f (c, 0)) (f (c, 1))
  have hw : c8 ℝ (segment ℝ (f (c, 0)) (f (c, 1)))
      {f (c, 0), f (c, 1)} := by
    have h := bNe zero_lt_one L
      (AffineMap.lineMap_injective ℝ hab).injOn
    change c8 ℝ
      (AffineMap.lineMap (f (c, 0)) (f (c, 1)) '' I)
      {AffineMap.lineMap (f (c, 0)) (f (c, 1)) 0,
        AffineMap.lineMap (f (c, 0)) (f (c, 1)) 1} at h
    simpa only [← segment_eq_image_lineMap, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using h
  obtain ⟨axis, mJ, ha, hb⟩ := hw.e0f hW hab hab
  refine ⟨c, hc, bAO.trans_le (min_le_left _ _), hc0, hleft, hright, hw, hW,
    adr c (bAO.trans_le (min_le_right _ _)) (rP c hcc).1 (rP c hcc).2
      hleft.le hright.le, df6, kO, axis, mJ, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact ((ha x).mpr hx).trans hx.symm
  · exact ((hb x).mpr hx).trans hx.symm
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aaox
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qa X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (T : P3 ≃ᴬ[ℝ] V3)
    {D q w W : Set P2} {a b : P2}
    (hD : c8 P2 D q)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a ∈ q) (hb : b ∈ q)
    (hwD : w ⊆ D) (hWD : W ⊆ D)
    (kZ : w \ {a, b} ⊆ D \ q)
    (iMl : W \ {a, b} ⊆ D \ q)
    (axis : w ≃ₜ W) (mJ : axis.f8)
    (mDQ : ∀ x : w, (x : P2) ∈ ({a, b} : Set P2) →
      (axis x : P2) = x)
    {U : Set X} (hU : IsOpen U)
    (hzero : ∀ z ∈ D,
      T (z, 0) ∈ B.target ∧ B.symm (T (z, 0)) ∈ U)
    {Sigma : Set X} {u v : X}
    (kO : Disjoint W ((fun z : P2 => B.symm (T (z, 0))) ⁻¹' Sigma))
    (kS :
      ((fun z : P2 => B.symm (T (z, 0))) '' w) ∩ Sigma =
        {u, v})
    (huv : u ≠ v) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qe C ∧ C ⊆ U ∧
      (∃ r : ℝ, 0 < r ∧ C = (B.symm ∘ T) '' (D ×ˢ Icc (-r) r) ∧
        T '' (D ×ˢ Icc (-r) r) ⊆ B.target) ∧
      (∀ y ∉ C, F y = y) ∧ (∀ y ∉ U, F y = y) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F '' ((fun z : P2 => B.symm (T (z, 0))) '' w) =
        (fun z : P2 => B.symm (T (z, 0))) '' W ∧
      Disjoint ((fun z : P2 => B.symm (T (z, 0))) '' W) Sigma ∧
      (((fun z : P2 => B.symm (T (z, 0))) '' w) ∩
          (F.symm '' Sigma)).ncard =
        (((fun z : P2 => B.symm (T (z, 0))) '' w) ∩ Sigma).ncard - 2 := by
  let j : P2 → X := fun z => B.symm (T (z, 0))
  obtain ⟨H, hH, hmap, fc7, hiff, qMM⟩ :=
    aaoX hD hw hW hab ha hb kZ
      iMl axis mJ mDQ kO
  obtain ⟨r, hr, hTS, hcompact, hCU, F, avB, hFC, hFU, akw, auc⟩ :=
    aakL e he B hB T hD H hH fc7 hU
      (by simpa only [j] using hzero)
  have bhU : F '' (j '' w) = j '' W := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hxD : x ∈ D := hwD hx
      let xd : D := ⟨x, hxD⟩
      have hval := avB xd
      have hxdw : (xd : P2) ∈ w := by simpa only [xd] using hx
      have hWxd : (H xd : P2) ∈ W := (hiff xd).mp hxdw
      exact ⟨H xd, hWxd, by simpa only [j] using hval.symm⟩
    · rintro ⟨x, hxW, rfl⟩
      have hxD : x ∈ D := hWD hxW
      let xd : D := ⟨x, hxD⟩
      let x₀ : D := H.symm xd
      have hx₀w : (x₀ : P2) ∈ w := by
        apply (hiff x₀).mpr
        simpa only [x₀, xd, H.apply_symm_apply]
      have hval := avB x₀
      refine ⟨j (x₀ : P2), ⟨x₀, hx₀w, rfl⟩, ?_⟩
      simpa only [j, x₀, xd, H.apply_symm_apply] using hval
  have qMN : Disjoint (j '' W) Sigma := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    exact disjoint_left.mp kO hx hy
  have hfinite : (j '' w ∩ Sigma).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have hfix : EqOn F id (j '' w \ j '' w) := by
    intro x hx
    exact (hx.2 hx.1).elim
  have u6 : F '' (j '' w) = (j '' w \ j '' w) ∪ (j '' W) := by
    rw [bhU]
    simp
  have bcj :
      (j '' w \ j '' w) ∩ Sigma =
        (j '' w ∩ Sigma) \ ({u, v} : Set X) := by
    rw [Set.sdiff_self, empty_inter, kS]
    simp
  have hu : u ∈ j '' w ∩ Sigma := by
    rw [kS]
    simp
  have hv : v ∈ j '' w ∩ Sigma := by
    rw [kS]
    simp
  have bqZ := qMB F u6 hfix qMN
    bcj hfinite hu hv huv
  refine ⟨F, (B.symm ∘ T) '' (D ×ˢ Icc (-r) r), hcompact, hCU, ⟨r, hr, rfl, hTS⟩, hFC, hFU,
    akw, auc, bhU, qMN, ?_⟩
  simpa only [j] using bqZ
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem mID
    {X : Type*} [Qc X] {Q S : Set X}
    (hQ : aPk V3 Q S) : Qe Q := by
  obtain ⟨_,H,_⟩ := hQ
  let : CompactSpace (closedBall (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_iff_compactSpace.mpr H.symm.compactSpace
theorem aaCz
    {X Y κ : Type*} [Qc X] [T2Space X]
    [Qc Y] [T2Space Y] [Finite κ]
    (Q : κ → Set X) (C : κ → Set Y) (hQ : ∀ i, Qe (Q i))
    (bYP : Pairwise fun i j => Disjoint (Q i) (Q j))
    (dG0 : Pairwise fun i j => Disjoint (C i) (C j))
    (e : ∀ i, Q i ≃ₜ C i) :
    ∃ H : (⋃ i, Q i) ≃ₜ (⋃ i, C i),
      ∀ i (x : Q i), (H ⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩ : Y) = e i x := by
  classical
  let F : (⋃ i, Q i) → (⋃ i, C i) := fun x =>
    let i := (mem_iUnion.mp x.property).choose
    let y := e i ⟨x,(mem_iUnion.mp x.property).choose_spec⟩
    ⟨y,mem_iUnion.mpr ⟨i,y.property⟩⟩
  have hF (i : κ) (x : Q i) :
      (F ⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩ : Y) = e i x := by
    let hx : (x : X) ∈ ⋃ i, Q i := mem_iUnion.mpr ⟨i,x.property⟩
    have hi : (mem_iUnion.mp hx).choose = i := by
      by_contra hn
      exact disjoint_left.mp (bYP hn) (mem_iUnion.mp hx).choose_spec x.property
    change (e (mem_iUnion.mp hx).choose ⟨x,(mem_iUnion.mp hx).choose_spec⟩ : Y) = e i x
    have aap (k : κ) (hki : k = i) (hxk : (x : X) ∈ Q k) :
        (e k ⟨x,hxk⟩ : Y) = e i x := by
      subst k
      rfl
    exact aap _ hi _
  let P : κ → Set (⋃ i, Q i) := fun i => (Subtype.val : (⋃ i, Q i) → X) ⁻¹' Q i
  have aaCA : ⋃ i, P i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hcont : Qf F := by
    apply (locallyFinite_of_finite P).continuous aaCA
      (fun i => (hQ i).isClosed.preimage continuous_subtype_val)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qf (fun x : P i =>
        (⟨e i ⟨x.val.val,x.property⟩,
          mem_iUnion.mpr ⟨i,(e i ⟨x.val.val,x.property⟩).property⟩⟩ : (⋃ j, C j))) := by
      fun_prop
    convert hc using 1
    funext x
    exact Subtype.ext (hF i ⟨x.val.val,x.property⟩)
  have hinj : Function.Injective F := by
    intro x y hxy
    obtain ⟨i,hxi⟩ := mem_iUnion.mp x.property
    obtain ⟨j,hyj⟩ := mem_iUnion.mp y.property
    have heq := congrArg Subtype.val hxy
    rw [hF i ⟨x,hxi⟩,hF j ⟨y,hyj⟩] at heq
    have hij : i = j := by
      by_contra hn
      exact disjoint_left.mp (dG0 hn) (e i ⟨x,hxi⟩).property
        (heq.symm ▸ (e j ⟨y,hyj⟩).property)
    subst j
    exact Subtype.ext (congrArg (fun z : Q i => (z : X))
      ((e i).injective (Subtype.ext heq)))
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨i,hyi⟩ := mem_iUnion.mp y.property
    refine ⟨⟨(e i).symm ⟨y,hyi⟩,mem_iUnion.mpr ⟨i,((e i).symm ⟨y,hyi⟩).property⟩⟩,?_⟩
    apply Subtype.ext
    rw [hF]
    exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y,hyi⟩)
  let : CompactSpace (⋃ i, Q i) := isCompact_iff_compactSpace.mp (isCompact_iUnion hQ)
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hinj,hsurj⟩) hcont,hF⟩
theorem aaBC
    {X Y κ : Type*} [Qc X] [T2Space X]
    [Qc Y] [T2Space Y] [Finite κ]
    {A : Set X} {A' : Set Y} (Q S : κ → Set X) (C T : κ → Set Y)
    (hA : IsClosed A) (hA' : IsClosed A')
    (hQ : ∀ i, aPk V3 (Q i) (S i))
    (hC : ∀ i, aPk V3 (C i) (T i))
    (bYP : Pairwise fun i j => Disjoint (Q i) (Q j))
    (dG0 : Pairwise fun i j => Disjoint (C i) (C j))
    (hSQ : ∀ i, A ∩ Q i = S i) (hTC : ∀ i, A' ∩ C i = T i)
    (H : A ≃ₜ A') (hmark : ∀ i (x : A), (x : X) ∈ S i ↔ (H x : Y) ∈ T i) :
    ∃ G : (A ∪ ⋃ i, Q i : Set X) ≃ₜ (A' ∪ ⋃ i, C i : Set Y),
      (∀ x : A, (G ⟨x,Or.inl x.property⟩ : Y) = H x) ∧
      (∀ y : A', (G.symm ⟨y,Or.inl y.property⟩ : X) = H.symm y) ∧
      ∀ i (x : (A ∪ ⋃ i, Q i : Set X)), (x : X) ∈ Q i ↔ (G x : Y) ∈ C i := by
  classical
  have hSA (i : κ) : S i ⊆ A := (hSQ i).symm.subset.trans inter_subset_left
  have hTA (i : κ) : T i ⊆ A' := (hTC i).symm.subset.trans inter_subset_left
  let HB : ∀ i, S i ≃ₜ T i := fun i => H.aqz (hSA i) (hTA i) (hmark i)
  choose F hF bUO using fun i => (hQ i).exists_extension (hC i) (HB i)
  obtain ⟨K,hK⟩ := aaCz Q C
    (fun i => mID (hQ i)) bYP dG0 F
  have adq (x : A) : (x : X) ∈ ⋃ i, Q i ↔ (H x : Y) ∈ ⋃ i, C i := by
    simp only [mem_iUnion]
    apply exists_congr
    intro i
    calc
      _ ↔ (x : X) ∈ S i := by rw [← hSQ i]; exact (and_iff_right x.property).symm
      _ ↔ (H x : Y) ∈ T i := hmark i x
      _ ↔ (H x : Y) ∈ C i := by rw [← hTC i]; exact and_iff_right (H x).property
  have hagree (x : X) (hxA : x ∈ A) (hxQ : x ∈ ⋃ i, Q i) :
      (H ⟨x,hxA⟩ : Y) = K ⟨x,hxQ⟩ := by
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hxQ
    rw [hK i ⟨x,hxi⟩]
    exact (congrArg Subtype.val (hF i ⟨x,(hSQ i).subset ⟨hxA,hxi⟩⟩)).symm
  obtain ⟨G,hGA,hGK⟩ := aaCB hA
    (isCompact_iUnion (fun i => mID (hQ i))).isClosed hA'
    (isCompact_iUnion (fun i => mID (hC i))).isClosed
    H K adq hagree
  have qRE (i : κ) (x : Q i) :
      (G ⟨x,Or.inr (mem_iUnion.mpr ⟨i,x.property⟩)⟩ : Y) = F i x :=
    (hGK ⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩).trans (hK i x)
  refine ⟨G,hGA,?_,?_⟩
  · intro y
    have hg : G ⟨H.symm y,Or.inl (H.symm y).property⟩ = ⟨y,Or.inl y.property⟩ := by
      apply Subtype.ext
      rw [hGA]
      exact congrArg Subtype.val (H.apply_symm_apply y)
    exact congrArg Subtype.val (G.injective ((G.apply_symm_apply _).trans hg.symm))
  · intro i x
    constructor
    · intro hx
      rw [qRE i ⟨x,hx⟩]
      exact (F i ⟨x,hx⟩).property
    · intro hx
      let y := (F i).symm ⟨G x,hx⟩
      have heq : G ⟨y,Or.inr (mem_iUnion.mpr ⟨i,y.property⟩)⟩ = G x := by
        apply Subtype.ext
        rw [qRE]
        exact congrArg Subtype.val ((F i).apply_symm_apply ⟨G x,hx⟩)
      exact (congrArg Subtype.val (G.injective heq)) ▸ y.property
end PoincareMT.aY
end
section
set_option maxHeartbeats 1200000
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E X : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [Qc X]
theorem aar0
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : Qh g K.space)
    {W Rp Rn S : Set X}
    (hpc : IsClosed ((Subtype.val : W → X) ⁻¹' Rp))
    (hnc : IsClosed ((Subtype.val : W → X) ⁻¹' Rn))
    (hu : Rp ∪ Rn = W) (hi : Rp ∩ Rn = S)
    (hmem : ∀ z ∈ K.space, g z ∈ S ↔ z ∈ N.space)
    (ab8 : ∀ p : N.vertices, MapsTo g (K.jZ p).space W) :
    ∃ T P M : SimplicialComplex ℝ E,
      T ≤ K ∧ N ≤ T ∧ P ≤ T ∧ M ≤ T ∧ N ≤ P ∧ N ≤ M ∧
      T.faces.Finite ∧ P.faces.Finite ∧ M.faces.Finite ∧
      T.faces = ⋃ p : N.vertices, (K.jZ p).faces ∧
      T.space = ⋃ p : N.vertices, (K.jZ p).space ∧
      MapsTo g T.space W ∧
      P.space = T.space ∩ g ⁻¹' Rp ∧ M.space = T.space ∩ g ⁻¹' Rn ∧
      P.space ∪ M.space = T.space ∧ P.space ∩ M.space = N.space ∧
      (∀ a ∈ T.faces, a ∈ P.faces ∨ a ∈ M.faces) ∧
      P.faces ∩ M.faces = N.faces := by
  classical
  let C (p : N.vertices) := K.jZ p
  have hCK (p : N.vertices) : C p ≤ K := fun _ ha => ha.1
  have mD : ∀ i j : N.vertices, ∀ a ∈ (C i).faces, ∀ b ∈ (C j).faces,
      convexHull ℝ (a : Set E) ∩ convexHull ℝ (b : Set E) ⊆
        convexHull ℝ ((a : Set E) ∩ b) :=
    fun i j _ ha _ hb => K.inter_subset_convexHull (hCK i ha) (hCK j hb)
  let T := c4y C mD
  have hCT (p : N.vertices) : C p ≤ T := kcO C mD p
  have hTK : T ≤ K := by
    intro a ha
    obtain ⟨p, hp⟩ := mem_iUnion.mp ha
    exact hCK p hp
  have hNT : N ≤ T := by
    intro a ha
    obtain ⟨p, hp⟩ := N.nonempty_of_mem_faces ha
    let pN : N.vertices := ⟨p, N.ala ha hp⟩
    apply hCT pN
    refine ⟨hNK ha, ?_⟩
    change insert p a ∈ K.faces
    simpa only [Finset.insert_eq_of_mem hp] using hNK ha
  have hT : T.faces.Finite := hK.subset hTK
  have hTs : T.space = ⋃ p : N.vertices, (K.jZ p).space :=
    eBK C mD
  have hTW : MapsTo g T.space W := by
    intro z hz
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hTs.subset hz)
    exact ab8 p hp
  let f : T.space → W := fun z => ⟨g z, hTW z.property⟩
  have hf : Qf f :=
    (hgc.mono (zV hTK)).domRestrict.subtype_mk _
  let : CompactSpace T.space := isCompact_iff_compactSpace.mp (T.adC hT)
  have hclosed (Q : Set X) (hQ : IsClosed ((Subtype.val : W → X) ⁻¹' Q)) :
      IsClosed (T.space ∩ g ⁻¹' Q) := by
    have heq : T.space ∩ g ⁻¹' Q =
        (Subtype.val : T.space → E) '' (f ⁻¹' ((Subtype.val : W → X) ⁻¹' Q)) := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
    rw [heq]
    exact ((hQ.preimage hf).isCompact.image continuous_subtype_val).isClosed
  have hpu : (T.space ∩ g ⁻¹' Rp) ∪ (T.space ∩ g ⁻¹' Rn) = T.space := by
    ext z
    constructor
    · exact fun hz => hz.elim And.left And.left
    · intro hz
      exact (hu.symm.subset (hTW hz)).elim (fun hp => Or.inl ⟨hz, hp⟩)
        (fun hn => Or.inr ⟨hz, hn⟩)
  have hpi : (T.space ∩ g ⁻¹' Rp) ∩ (T.space ∩ g ⁻¹' Rn) = N.space := by
    ext z
    constructor
    · intro hz
      exact (hmem z (zV hTK hz.1.1)).mp (hi.subset ⟨hz.1.2, hz.2.2⟩)
    · intro hz
      have hzT := zV hNT hz
      have hzS := (hmem z (zV hTK hzT)).mpr hz
      have hzn := hi.symm.subset hzS
      exact ⟨⟨hzT, hzn.1⟩, hzT, hzn.2⟩
  obtain ⟨P, M, hPT, hMT, hNP, hNM, hP, hM, hPs, hMs, q7, hinter⟩ :=
    T.aar1 N hT hNT (hclosed Rp hpc) (hclosed Rn hnc) hpu hpi
  exact ⟨T, P, M, hTK, hNT, hPT, hMT, hNP, hNM, hT, hP, hM, rfl, hTs, hTW,
    hPs, hMs, by rw [hPs, hMs]; exact hpu,
    by rw [hPs, hMs]; exact hpi, q7, hinter⟩
end Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aarT
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R S : Set X}
    (s : oG e S) (hR : Qe R) (he : j3 e R)
    (hSR : S ⊆ interior R) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (K L N T P M : SimplicialComplex ℝ (t → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (t → ℝ × V3) → R)
      (W Rpos aZd : Set X)
      (B : N.vertices → Qa X V3),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ T.faces.Finite ∧ P.faces.Finite ∧ M.faces.Finite ∧
      L ≤ K ∧ T ≤ K ∧ N ≤ T ∧
      P ≤ T ∧ M ≤ T ∧ N ≤ P ∧ N ≤ M ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces) ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ P.vertices) → a ∈ P.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ M.vertices) → a ∈ M.faces) ∧
      (∀ Q ∈ ({T, P, M} : Set (SimplicialComplex ℝ (t → ℝ × V3))),
        ∀ a ∈ Q.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      K.space = F '' R ∧ L.space = F '' frontier R ∧ N.space = F '' S ∧
      (∀ x : R, (H x : t → ℝ × V3) = F x) ∧
      Qh g K.space ∧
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
      ∀ p : N.vertices,
        MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
        (B p).source ⊆ W ∧
        (∀ i, (e i).symm.trans (B p) ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B p (g z)) ∧
        InjOn (fun z => B p (g z)) (K.jZ p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (B p).source ∧
          O ⊆ (fun z => (g z : X)) '' (K.jZ p).space) ∧
        B p (g p) ∈ interior ((fun z => B p (g z)) '' (K.jZ p).space) ∧
        ∀ z ∈ (K.jZ p).space,
          (z ∈ N.space ↔ (B p (g z)) 0 = 0) ∧
          ((g z : X) ∈ Rpos ↔ 0 ≤ (B p (g z)) 0) ∧
          ((g z : X) ∈ aZd ↔ (B p (g z)) 0 ≤ 0) := by
  classical
  obtain ⟨t, F, K, L, N, H, g, W, Rp, Rn, B, hFc, hF, hK, hLK, hNK,
    hLf, hNf, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hpc, hnc, ac6, _⟩ :=
    s.aarB hR he hSR
  have awv : InjOn F R := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))))
  have hFg (z : t → ℝ × V3) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩]
    exact (hHF (H.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  have hmem (z : t → ℝ × V3) (hz : z ∈ K.space) :
      (g z : X) ∈ S ↔ z ∈ N.space := by
    rw [hNs]
    constructor
    · exact fun h => ⟨g z, h, hFg z hz⟩
    · rintro ⟨y, hy, hyz⟩
      exact awv (interior_subset (hSR hy)) (g z).property
        (hyz.trans (hFg z hz).symm) ▸ hy
  obtain ⟨T, P, M, hTK, hNT, hPT, hMT, hNP, hNM, hT, hP, hM,
    hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter⟩ :=
    K.aar0 N hK hNK (fun z => (g z : X))
      (continuous_subtype_val.comp_continuousOn hgc) hpc hnc hu hi hmem
      (fun p z hz => (ac6 p).2.1 ((ac6 p).1 hz))
  have iM5 : ∀ a ∈ T.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces :=
    fun a ha => hNf a (hTK ha)
  have hPf := T.qOj N P M hNP iM5 q7 hinter
  have hMf := T.qOj N M P hNM iM5
    (fun a ha => (q7 a ha).symm) ((inter_comm M.faces P.faces).trans hinter)
  refine ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B,
    hFc, hF, hK, hT, hP, hM, hLK, hTK, hNT, hPT, hMT, hNP, hNM, hLf, hNf, hPf, hMf,
    ?_, hKs, hLs, hNs, hHF, hgc, hg, abw, hW, hSW, hu, hi,
    hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter, ac6⟩
  intro Q hQ a ha hv
  rcases hQ with rfl | rfl | hQ
  · exact iM5 a ha hv
  · exact iM5 a (hPT ha) hv
  · have hQM : Q = M := hQ
    subst Q
    exact iM5 a (hMT ha) hv
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Square" => alF.base 1
local notation "SquareRim" => alF.bgk 1
theorem oG.aaqx
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) {n : ℕ} (R : Polygon V3 (n + 3))
    (hR : R.vH) (hRi : Function.Injective R)
    {d : Set V3} (hd : c8 P2 d (R.boundary ℝ)) (hdS : d ⊆ Sphere) :
    ∃ (p : V3) (A q : Set V3) (F : A ≃ₜ Square),
      p ∈ d \ R.boundary ℝ ∧ p ∉ A ∧ c8 P2 A q ∧ A ⊆ Sphere ∧
      R.boundary ℝ ⊆ A \ q ∧
      IsOpen ((Subtype.val : Sphere → V3) ⁻¹' (A \ q)) ∧ F.f8 ∧
      (∀ x : A, (x : V3) ∈ q ↔ (F x : P2) ∈ SquareRim) ∧
      ∃ (f : V3 → P2) (g : P2 → V3),
        fF f A ∧ fF g Square ∧
        InjOn f A ∧ InjOn g Square ∧
        LeftInvOn g f A ∧ LeftInvOn f g Square ∧
        f '' A = Square ∧ f '' q = SquareRim ∧
        (∀ x : A, (F x : P2) = f x) ∧
        ∃ (m : ℕ) (P : Polygon P2 (m + 3)),
          Function.Injective P ∧ P.vH ∧
          P.boundary ℝ = f '' R.boundary ℝ ∧
          (∀ x ∈ A, f x ∈ P.boundary ℝ ↔ x ∈ R.boundary ℝ) ∧
          P.boundary ℝ ⊆ interior Square ∧
          ∃ U : Set X, IsOpen U ∧ s.map '' R.boundary ℝ ⊆ U ∧
            S ∩ U = s.map '' (A \ q) ∧
            ∃ B : ↥(S ∩ U) ≃ₜ ↥(interior Square),
              ∀ x, (B x : P2) = f (s.parametrization.symm ⟨x, x.property.1⟩) := by
  classical
  obtain ⟨p, hp⟩ := hd.sdiff_nonempty
  obtain ⟨K, hK, hKs⟩ := a2d (ι := Fin 3)
  have aaW : Sphere = frontier (closedBall (0 : V3) 1) := by
    rw [frontier_closedBall _ one_ne_zero]
  have hRS : R.boundary ℝ ⊆ Sphere := hd.1.trans hdS
  obtain ⟨A, q, hA, hAS, hRA, hpA, hopen⟩ :=
    K.egh hK
      (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hKs.trans aaW) (F := P2) (by simp [Module.finrank_prod])
      ⟨p, aaW.subset (hdS hp.1)⟩ R.bJ6 (hRS.trans aaW.subset) hp.2
  rw [← aaW] at hAS hopen
  have bPh := alF.b22 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨F, hF, hFq⟩ := hA.buh bPh
  have auc := hF.symm
  obtain ⟨f, hf, hFf⟩ := hF
  obtain ⟨g, hg, hGg⟩ := auc
  have hgf : LeftInvOn g f A := by
    intro x hx
    rw [← hFf ⟨x, hx⟩, ← hGg, F.symm_apply_apply]
  have hfg : LeftInvOn f g Square := by
    intro x hx
    rw [← hGg ⟨x, hx⟩, ← hFf, F.apply_symm_apply]
  have hfi : InjOn f A := hgf.injOn
  have hgi : InjOn g Square := hfg.injOn
  have hfA : f '' A = Square := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hFf ⟨x, hx⟩]
      exact (F ⟨x, hx⟩).property
    · intro hy
      exact ⟨F.symm ⟨y, hy⟩, (F.symm ⟨y, hy⟩).property,
        (hFf _).symm.trans (congrArg Subtype.val (F.apply_symm_apply _))⟩
  have hfq : f '' q = SquareRim := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hFf ⟨x, hA.1 hx⟩]
      exact (hFq _).mp hx
    · intro hy
      let x := F.symm ⟨y, bPh.1 hy⟩
      have hxq : (x : V3) ∈ q := (hFq x).mpr (by simpa [x] using hy)
      exact ⟨x, hxq, (hFf x).symm.trans (congrArg Subtype.val (F.apply_symm_apply _))⟩
  have kde : R.boundary ℝ ⊆ A := hRA.trans sdiff_subset
  obtain ⟨m, P, hPi, hP, hPb⟩ :=
    R.brO hR hRi hf kde (hfi.mono kde)
  have baD (x : V3) (hx : x ∈ A) : f x ∈ P.boundary ℝ ↔ x ∈ R.boundary ℝ := by
    rw [hPb]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact hfi (kde hy) hx hyx ▸ hy
    · exact fun hy => mem_image_of_mem f hy
  have aaum : interior Square = Square \ SquareRim :=
    bPh.aYn rfl
  have bzV (x : A) : (x : V3) ∈ A \ q ↔ (F x : P2) ∈ interior Square := by
    rw [aaum]
    simp only [mem_sdiff, x.property, (F x).property, true_and]
    exact not_congr (hFq x)
  have bLk : P.boundary ℝ ⊆ interior Square := by
    rw [hPb]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hFf ⟨x, kde hx⟩]
    exact (bzV _).mp (hRA hx)
  let V : Set Sphere := (Subtype.val : Sphere → V3) ⁻¹' (A \ q)
  have hVS : IsOpen (s.parametrization '' V) := s.parametrization.isOpenMap _ hopen
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hVS
  have gmI (x : Sphere) : (s.parametrization x : X) ∈ U ↔ (x : V3) ∈ A \ q := by
    change s.parametrization x ∈ (Subtype.val : S → X) ⁻¹' U ↔ _
    rw [hUeq]
    exact s.parametrization.injective.mem_set_image
  have hrU : s.map '' R.boundary ℝ ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [s.map_eq ⟨x, hRS hx⟩]
    exact (gmI _).mpr (hRA hx)
  have hSU : S ∩ U = s.map '' (A \ q) := by
    ext y
    constructor
    · rintro ⟨hyS, hyU⟩
      obtain ⟨x, hx⟩ := s.parametrization.surjective ⟨y, hyS⟩
      refine ⟨x, (gmI x).mp ?_, (s.map_eq x).trans (congrArg Subtype.val hx)⟩
      simpa only [hx] using hyU
    · rintro ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hAS hx.1⟩]
      exact ⟨(s.parametrization ⟨x, hAS hx.1⟩).property, (gmI _).mpr hx⟩
  have aar (x : Sphere) : (x : V3) ∈ A \ q ↔ (s.parametrization x : X) ∈ S ∩ U := by
    simp only [mem_inter_iff, (s.parametrization x).property, true_and]
    exact (gmI x).symm
  let physical := s.parametrization.aqz (sdiff_subset.trans hAS)
    inter_subset_left aar
  let planar := F.aqz sdiff_subset interior_subset bzV
  let B := physical.symm.trans planar
  refine ⟨p, A, q, F, hp, hpA, hA, hAS, hRA, hopen, ⟨f, hf, hFf⟩, hFq,
    f, g, hf, hg, hfi, hgi, hgf, hfg, hfA, hfq, hFf,
    m, P, hPi, hP, hPb, baD, bLk, U, hU, hrU, hSU, B, ?_⟩
  intro x
  exact hFf _
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.qOB
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (d : Bool → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d true ∪ d false = Sphere) (hinter : d true ∩ d false = r)
    {M D O : Set X} (hSM : S ⊆ M) (hcap : D ∩ M = s.map '' r)
    (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ (p : Bool → V3) (U : Set X),
      IsOpen U ∧ D ⊆ U ∧ U ⊆ O ∧
      s.map (p true) ≠ s.map (p false) ∧
      ∀ b, p b ∈ d b \ r ∧ s.map (p b) ∈ S ∧
        s.map (p b) ∉ D ∧ s.map (p b) ∉ U := by
  classical
  choose p hp using fun b => (hd b).bnp.nonempty
  have hdS (b : Bool) : d b ⊆ Sphere := by
    cases b
    · exact subset_union_right.trans oL.subset
    · exact subset_union_left.trans oL.subset
  have hrS : r ⊆ Sphere := (hd true).1.trans (hdS true)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hpS (b : Bool) : s.map (p b) ∈ S := by
    rw [s.map_eq ⟨p b,hdS b (hp b).1⟩]
    exact (s.parametrization ⟨p b,hdS b (hp b).1⟩).property
  have hpD (b : Bool) : s.map (p b) ∉ D := by
    intro hx
    obtain ⟨y,hy,heq⟩ := hcap.subset ⟨hx,hSM (hpS b)⟩
    have a0u := hsi (hrS hy) (hdS b (hp b).1) heq
    exact (hp b).2 (a0u ▸ hy)
  have hpne : s.map (p true) ≠ s.map (p false) := by
    intro h
    have heq := hsi (hdS true (hp true).1) (hdS false (hp false).1) h
    exact (hp true).2 (hinter.subset ⟨(hp true).1,heq.symm ▸ (hp false).1⟩)
  let U := O \ ({s.map (p true)} ∪ {s.map (p false)})
  refine ⟨p,U,hO.sdiff (isClosed_singleton.union isClosed_singleton),?_,
    sdiff_subset,hpne,?_⟩
  · intro x hx
    refine ⟨hDO hx,?_⟩
    rintro (heq | heq)
    · exact hpD true (mem_singleton_iff.mp heq ▸ hx)
    · exact hpD false (mem_singleton_iff.mp heq ▸ hx)
  · intro b
    refine ⟨hp b,hpS b,hpD b,?_⟩
    intro h
    cases b
    · exact h.2 (Or.inr rfl)
    · exact h.2 (Or.inl rfl)
private theorem aate
    (d : Bool → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d true ∪ d false = Sphere) (hinter : d true ∩ d false = r)
    (p : Bool → V3) (hp : ∀ b, p b ∈ d b \ r)
    {k q : Set V3} (hk : c8 P2 k q)
    (hkS : k ⊆ Sphere) (hkr : Disjoint k r) :
    ¬ (p true ∈ k ∧ p false ∈ k) := by
  rintro ⟨hpt,hpf⟩
  have hconn := isPreconnected_closed_iff.mp hk.isConnected.isPreconnected
  obtain ⟨x,hxk,hxd⟩ := hconn (d true) (d false)
    (hd true).isCompact.isClosed (hd false).isCompact.isClosed
    (hkS.trans oL.symm.subset) ⟨p true,hpt,(hp true).1⟩
    ⟨p false,hpf,(hp false).1⟩
  exact Set.disjoint_left.mp hkr hxk (hinter.subset hxd)
theorem aatf
    {X : Type*} (f : V3 → X)
    (d : Bool → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d true ∪ d false = Sphere) (hinter : d true ∩ d false = r)
    (p : Bool → V3) (hp : ∀ b, p b ∈ d b \ r)
    {U : Set X} (abY : ∀ b, f (p b) ∉ U)
    (k q : Bool → Set V3) (hk : ∀ b, c8 P2 (k b) (q b))
    (hkS : ∀ b, k b ⊆ Sphere) (hkr : ∀ b, Disjoint (k b) r)
    {rE : Set V3} (hcover : (k true ∪ k false) ∪ rE = Sphere)
    (bGH : ∀ b, q b ⊆ rE) (eBO : f '' rE ⊆ U) :
    ∀ b, ∃ i : Bool, p i ∈ k b \ q b ∧ f (p i) ∉ U := by
  have hdS (b : Bool) : d b ⊆ Sphere := by
    cases b
    · exact subset_union_right.trans oL.subset
    · exact subset_union_left.trans oL.subset
  have csP (b : Bool) : p b ∉ rE :=
    fun hx => abY b (eBO ⟨p b,hx,rfl⟩)
  have hpk (b : Bool) : p b ∈ k true ∪ k false := by
    have h := hcover.symm.subset (hdS b (hp b).1)
    exact h.resolve_right (csP b)
  have b0i (b : Bool) : ¬ (p true ∈ k b ∧ p false ∈ k b) :=
    aate d hd oL hinter p hp
      (hk b) (hkS b) (hkr b)
  have hsome (b : Bool) : ∃ i : Bool, p i ∈ k b := by
    cases b
    · rcases hpk true with ht | ht
      · exact ⟨false,(hpk false).resolve_left (fun hf => b0i true ⟨ht,hf⟩)⟩
      · exact ⟨true,ht⟩
    · rcases hpk true with ht | ht
      · exact ⟨true,ht⟩
      · exact ⟨false,(hpk false).resolve_right (fun hf => b0i false ⟨ht,hf⟩)⟩
  intro b
  obtain ⟨i,hi⟩ := hsome b
  exact ⟨i,⟨hi,fun hq => csP i (bGH b hq)⟩,abY i⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem mFS
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hcover : ∀ x ∈ Q.source, ∃ i, x ∈ (e i).source)
    {d b r c q : Set V3}
    (hd : c8 (ℝ × ℝ) d r)
    (hb : c8 (ℝ × ℝ) b r)
    (hc : c8 (ℝ × ℝ) c q)
    (hunion : d ∪ b = Sphere) (hinter : d ∩ b = r)
    (hcQ : c ⊆ Q.target) (hcap : (Q.symm '' c) ∩ S = Q.symm '' q)
    (er : r ≃ₜ q) (her : er.f8)
    (eBQ : ∀ x : r, s.map x = Q.symm (er x)) :
    ∃ t : oG e ((s.map '' d) ∪ (Q.symm '' c)),
      EqOn t.map s.map d ∧ t.map '' b = Q.symm '' c := by
  classical
  obtain ⟨H, hH, hHr, bfl⟩ := hb.exists_extension hc er her
  obtain ⟨f, hf, hHf⟩ := hH
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨D, hD, hDs, _⟩, _⟩, _⟩ := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ := hb
  have hdS : d ⊆ Sphere := subset_union_left.trans hunion.subset
  have hbS : b ⊆ Sphere := subset_union_right.trans hunion.subset
  have bX9 (x : V3) (hx : x ∈ b) : f x ∈ c := by
    rw [← hHf ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have gRp : e5 e (Q.symm ∘ f) B.space :=
    f6s e Q hcover hQ B hB
      (hBs.symm ▸ hf) (fun x hx => hcQ (bX9 x (hBs.subset hx)))
  have hagree (x : V3) (hxd : x ∈ d) (hxb : x ∈ b) : s.map x = Q.symm (f x) := by
    have hxr : x ∈ r := hinter.subset ⟨hxd, hxb⟩
    have hval := congrArg (fun y : c => (y : V3)) (hHr ⟨x, hxr⟩)
    exact (eBQ ⟨x, hxr⟩).trans (congrArg Q.symm (hval.symm.trans (hHf ⟨x, hxb⟩)))
  obtain ⟨k, hk, hkd, hkb⟩ := dO.bJ8 he D B hD hB
    (s.afd.restrict_finite D hD (hDs.subset.trans hdS)) gRp
    (fun x hx hy => hagree x (hDs.subset hx) (hBs.subset hy))
  have by6 : EqOn k s.map d := hDs ▸ hkd
  have dgm : EqOn k (Q.symm ∘ f) b := hBs ▸ hkb
  have hkS : e5 e k Sphere := by
    simpa only [hDs, hBs, hunion] using hk
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x, hx⟩, s.map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hfi : InjOn f b := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hHf ⟨x, hx⟩).trans (hxy.trans (hHf ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have aPp (x : V3) (hx : x ∈ d) (y : V3) (hy : y ∈ b)
      (hxy : s.map x = Q.symm (f y)) : x = y := by
    have hxS : s.map x ∈ S := by
      rw [s.map_eq ⟨x, hdS hx⟩]
      exact (s.parametrization ⟨x, hdS hx⟩).property
    have hyq : f y ∈ q := by
      obtain ⟨z, hz, hzy⟩ := hcap.subset ⟨⟨f y, bX9 y hy, rfl⟩, hxy ▸ hxS⟩
      exact Q.symm.injOn (hcQ (hc.1 hz)) (hcQ (bX9 y hy)) hzy ▸ hz
    have hyr : y ∈ r := (bfl ⟨y, hy⟩).mpr (by rwa [hHf])
    have hyd : y ∈ d := (hinter.symm.subset hyr).1
    exact hsi (hdS hx) (hbS hy) (hxy.trans (hagree y hyd hy).symm)
  have hki : InjOn k Sphere := by
    intro x hx y hy hxy
    rcases hunion.symm.subset hx with hxd | hxb
    · rcases hunion.symm.subset hy with hyd | hyb
      · exact hsi hx hy ((by6 hxd).symm.trans (hxy.trans (by6 hyd)))
      · exact aPp x hxd y hyb ((by6 hxd).symm.trans (hxy.trans (dgm hyb)))
    · rcases hunion.symm.subset hy with hyd | hyb
      · exact (aPp y hyd x hxb ((by6 hyd).symm.trans (hxy.symm.trans (dgm hxb)))).symm
      · apply hfi hxb hyb
        apply Q.symm.injOn (hcQ (bX9 x hxb)) (hcQ (bX9 y hyb))
        exact (dgm hxb).symm.trans (hxy.trans (dgm hyb))
  have hfb : f '' b = c := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact bX9 x hx
    · intro y hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hHf x).symm.trans (congrArg Subtype.val hx)⟩
  have aMM : k '' b = Q.symm '' c := by
    rw [image_congr dgm, image_comp, hfb]
  have oL : k '' Sphere = (s.map '' d) ∪ (Q.symm '' c) := by
    rw [← hunion, image_union, image_congr by6, aMM]
  let fS : Sphere → X := fun x => k x
  have hfc : Qf fS := hkS.continuousOn.domRestrict
  have hfsi : Function.Injective fS := fun x y h =>
    Subtype.ext (hki x.property y.property h)
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let u := hfc.isClosedEmbedding hfsi |>.isEmbedding.toHomeomorph
  have hrange : range fS = (s.map '' d) ∪ (Q.symm '' c) := by
    rw [← oL]
    exact (image_eq_range k Sphere).symm
  let t : oG e ((s.map '' d) ∪ (Q.symm '' c)) := {
    parametrization := u.trans (Homeomorph.setCongr hrange)
    map := k
    map_eq := fun _ => rfl
    afd := hkS }
  exact ⟨t, by6, aMM⟩
theorem oG.aatR
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hcover : ∀ x ∈ Q.source, ∃ i, x ∈ (e i).source)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    {n : ℕ} (L : Polygon V3 (n + 3))
    (hL : L.vH) (hLi : Function.Injective L)
    (hLP : L.boundary ℝ ⊆ P.space)
    (B : Qa V3 P3) {w : V3}
    (hw : w ∈ B.source) (hBw : B w = 0)
    (hBS : ∀ x ∈ B.source, x ∈ P.space ↔ (B x).2 = 0)
    (hBL : ∀ x ∈ L.boundary ℝ ∩ B.source, (B x).1.1 = 0)
    {c : Set V3} (hc : c8 (ℝ × ℝ) c (L.boundary ℝ))
    (hcQ : c ⊆ Q.target)
    (hcap : (Q.symm '' c) ∩ S = Q.symm '' L.boundary ℝ) :
    ∃ (g : V3 → V3) (m : ℕ) (R : Polygon V3 (m + 3)) (d₀ d₁ : Set V3),
      fF g P.space ∧ InjOn g P.space ∧
      Function.Injective R ∧ R.vH ∧
      R.boundary ℝ = g '' L.boundary ℝ ∧
      c8 (ℝ × ℝ) d₀ (R.boundary ℝ) ∧
      c8 (ℝ × ℝ) d₁ (R.boundary ℝ) ∧
      d₀ ∪ d₁ = Sphere ∧ d₀ ∩ d₁ = R.boundary ℝ ∧
      (s.map '' d₀) ∪ (s.map '' d₁) = S ∧
      (s.map '' d₀) ∩ (s.map '' d₁) = Q.symm '' L.boundary ℝ ∧
      ∃ (s₀ : oG e ((s.map '' d₀) ∪ (Q.symm '' c)))
        (s₁ : oG e ((s.map '' d₁) ∪ (Q.symm '' c))),
        EqOn s₀.map s.map d₀ ∧ EqOn s₁.map s.map d₁ ∧
        s₀.map '' d₁ = Q.symm '' c ∧ s₁.map '' d₀ = Q.symm '' c ∧
        ((s.map '' d₀) ∪ (Q.symm '' c)) ∩
          ((s.map '' d₁) ∪ (Q.symm '' c)) = Q.symm '' c := by
  classical
  obtain ⟨g, m, R, d₀, d₁, hg, hgi, _, hRi, hR, hRb, hd₀, hd₁,
      hunion, hinter, _, _, _, aar, e0J, hright⟩ :=
    s.qOF Q hQ J P hJ hJQ hP hPs L hL hLi hLP B hw hBw hBS hBL
  have hgL : fF g (L.boundary ℝ) := by
    rw [← L.a69 hL]
    exact hg.restrict (L.aSn hL) (L.bew hL)
      ((L.a69 hL).subset.trans hLP)
  obtain ⟨E, hE, aZA⟩ := hgL.akI (hgi.mono hLP)
  let er : L.boundary ℝ ≃ₜ R.boundary ℝ := E.trans (Homeomorph.setCongr hRb.symm)
  have her : er.f8 := hE.setCongr rfl hRb.symm
  have eBQ (x : R.boundary ℝ) : s.map x = Q.symm (er.symm x) := by
    have hval : g (er.symm x) = x := by
      have b0b : (er (er.symm x) : V3) = g (er.symm x) := aZA (er.symm x)
      exact b0b.symm.trans (congrArg Subtype.val (er.apply_symm_apply x))
    rw [← hval]
    exact hright _ (er.symm x).property
  obtain ⟨s₀, hs₀, kc5⟩ := mFS s he Q hQ hcover
    hd₀ hd₁ hc hunion hinter hcQ hcap er.symm her.symm eBQ
  obtain ⟨s₁, hs₁, kc6⟩ := mFS s he Q hQ hcover
    hd₁ hd₀ hc (by rwa [union_comm]) (by rwa [inter_comm]) hcQ hcap er.symm her.symm eBQ
  refine ⟨g, m, R, d₀, d₁, hg, hgi, hRi, hR, hRb, hd₀, hd₁,
    hunion, hinter, aar, e0J, s₀, s₁, hs₀, hs₁, kc5, kc6, ?_⟩
  ext x
  constructor
  · rintro ⟨hx₀ | hxc, hx₁ | hxc⟩
    · exact (image_mono hc.1) (e0J.subset ⟨hx₀, hx₁⟩)
    · exact hxc
    · exact hxc
    · exact hxc
  · exact fun hx => ⟨Or.inr hx, Or.inr hx⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
private theorem mGV {r : ℝ} (hr : 0 < r) :
    c8 P2 (closedBall (0 : P2) r) (sphere (0 : P2) r) := by
  have h := alF.b22 hr
  have heq : alF.base r = closedBall (0 : P2) r := by
    ext x
    simp only [alF.base, mem_prod, mem_Icc, mem_closedBall,
      dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  have hb := h.aGR rfl
  rw [heq, frontier_closedBall _ (ne_of_gt hr)] at hb
  rwa [heq, ← hb] at h
private theorem aaw7 (a : ℝ) :
    ∃ K : SimplicialComplex ℝ P2, K.faces.Finite ∧
      K.space = {x : P2 | ‖x‖ ∈ Icc a 1} := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    mGV (by norm_num : (0 : ℝ) < 1)
  let A : Fin 4 → P2 →ᵃ[ℝ] ℝ :=
    ![(ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.toAffineMap,
      -(ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap.toAffineMap,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap.toAffineMap,
      -(ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap.toAffineMap]
  choose J hJ hJs using fun i => K.fs5 hK (A i) a 1
  obtain ⟨L, hL, hLs, _⟩ := SimplicialComplex.bcW J hJ
  refine ⟨L, hL, hLs.trans ?_⟩
  ext x
  have hn : ‖x‖ = max |x.1| |x.2| := rfl
  have hbound (i : Fin 4) : A i x ≤ ‖x‖ := by
    fin_cases i <;> change _ ≤ max |x.1| |x.2|
    · exact (le_abs_self _).trans (le_max_left _ _)
    · exact (neg_le_abs _).trans (le_max_left _ _)
    · exact (le_abs_self _).trans (le_max_right _ _)
    · exact (neg_le_abs _).trans (le_max_right _ _)
  have hmax : ∃ i, A i x = ‖x‖ := by
    rcases le_total |x.2| |x.1| with h | h
    · rw [hn, max_eq_left h]
      rcases le_total 0 x.1 with h0 | h0
      · exact ⟨0, (abs_of_nonneg h0).symm⟩
      · exact ⟨1, (abs_of_nonpos h0).symm⟩
    · rw [hn, max_eq_right h]
      rcases le_total 0 x.2 with h0 | h0
      · exact ⟨2, (abs_of_nonneg h0).symm⟩
      · exact ⟨3, (abs_of_nonpos h0).symm⟩
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rw [hJs i, hKs] at hi
    exact ⟨hi.2.1.trans (hbound i), by simpa using hi.1⟩
  · intro hx
    obtain ⟨i, hi⟩ := hmax
    refine ⟨i, ?_⟩
    rw [hJs i, hKs]
    refine ⟨by simpa using hx.2, ?_⟩
    change A i x ∈ Icc a 1
    rwa [hi]
theorem aaw8
    {d r U : Set V3} (hd : c8 P2 d r)
    (hU : IsOpen U) (hrU : r ⊆ U) :
    ∃ (a : ℝ) (f : P2 → V3) (k q b : Set V3),
      0 < a ∧ a < 1 ∧
      fF f (closedBall (0 : P2) 1) ∧
      InjOn f (closedBall (0 : P2) 1) ∧
      f '' closedBall (0 : P2) 1 = d ∧ f '' sphere (0 : P2) 1 = r ∧
      k = f '' closedBall (0 : P2) a ∧ q = f '' sphere (0 : P2) a ∧
      b = f '' {x : P2 | ‖x‖ ∈ Icc a 1} ∧
      c8 P2 k q ∧ k ∪ b = d ∧ k ∩ b = q ∧
      Disjoint k r ∧ r ⊆ b ∧ b ⊆ U ∧
      ∃ H : {x : P2 | ‖x‖ ∈ Icc a 1} ≃ₜ b,
        H.f8 ∧ (∀ x, (H x : V3) = f x) := by
  classical
  obtain ⟨e, he, her⟩ := hd.buh (mGV (by norm_num : (0 : ℝ) < 1))
  obtain ⟨f, hf, hef⟩ := he.symm
  have hfi : InjOn f (closedBall (0 : P2) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.symm.injective
      (Subtype.ext ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  have hfd : f '' closedBall (0 : P2) 1 = d := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e.symm ⟨x, hx⟩).property
    · intro hy
      refine ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.symm_apply_apply]
  have hfr : f '' sphere (0 : P2) 1 = r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, sphere_subset_closedBall hx⟩]
      exact (her _).mpr (by simpa using hx)
    · intro hy
      refine ⟨e ⟨y, hd.1 hy⟩, (her _).mp hy, ?_⟩
      rw [← hef, e.symm_apply_apply]
  let C := closedBall (0 : P2) 1
  let v : C → V3 := fun x => f x
  have hvc : Qf v := hf.continuousOn.domRestrict
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let bad : Set C := v ⁻¹' Uᶜ
  have hbad : Qe bad := (hU.isClosed_compl.preimage hvc).isCompact
  have hlt (x : C) (hx : x ∈ bad) : ‖(x : P2)‖ < 1 := by
    have hle : ‖(x : P2)‖ ≤ 1 := by
      simpa only [C, mem_closedBall, dist_zero_right] using x.property
    apply lt_of_le_of_ne hle
    intro heq
    apply hx
    exact hrU (hfr.subset ⟨x, by simpa using heq, rfl⟩)
  have hex : ∃ c : ℝ, c < 1 ∧ ∀ x ∈ bad, ‖(x : P2)‖ ≤ c :=
    hbad.exists_forall_le' (α := OrderDual ℝ)
      (continuous_norm.comp continuous_subtype_val).continuousOn hlt
  obtain ⟨c, hc, hcb⟩ := hex
  obtain ⟨a, hca, ha⟩ := exists_between (max_lt (show c < 1 from hc) zero_lt_one)
  have ha0 : 0 < a := (le_max_right c 0).trans_lt hca
  have hac : c < a := (le_max_left c 0).trans_lt hca
  let k := f '' closedBall (0 : P2) a
  let q := f '' sphere (0 : P2) a
  let b := f '' {x : P2 | ‖x‖ ∈ Icc a 1}
  have b1k : closedBall (0 : P2) a ⊆ C := closedBall_subset_closedBall ha.le
  have cax : {x : P2 | ‖x‖ ∈ Icc a 1} ⊆ C := fun x hx => by
    simpa [C] using hx.2
  have hkb : k ∪ b = d := by
    rw [← hfd, ← image_union]
    congr 1
    ext x
    simp only [mem_union, mem_closedBall, dist_zero_right, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro (hx | hx)
      · exact hx.trans ha.le
      · exact hx.2
    · intro hx
      exact (le_total ‖x‖ a).imp id (fun h => ⟨h, hx⟩)
  have f6z : k ∩ b = q := by
    rw [← image_inter_on (fun x hx y hy hxy => hfi (cax hx) (b1k hy) hxy)]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_closedBall, mem_sphere, dist_zero_right,
      mem_ofPred_eq, mem_Icc]
    constructor
    · intro hx
      exact le_antisymm hx.1 hx.2.1
    · intro hx
      exact ⟨hx.le, hx.ge, hx ▸ ha.le⟩
  have hkr : Disjoint k r := by
    rw [← hfr, disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    have heq := hfi (sphere_subset_closedBall hz) (b1k hx) hzx
    subst z
    have hn : ‖x‖ = 1 := by simpa using hz
    have hn' : ‖x‖ ≤ a := by simpa using hx
    linarith
  have hrb : r ⊆ b := by
    rw [← hfr]
    apply image_mono
    intro x hx
    have hn : ‖x‖ = 1 := by simpa using hx
    exact ⟨hn ▸ ha.le, hn.le⟩
  have hbU : b ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have hb : (⟨x, cax hx⟩ : C) ∈ bad := hnot
    have hh : ‖x‖ ≤ c := hcb _ hb
    exact (not_le_of_gt hac) (hx.1.trans hh)
  obtain ⟨J, hJ, hJs⟩ := aaw7 a
  have aaw9 : fF f {x : P2 | ‖x‖ ∈ Icc a 1} := by
    rw [← hJs]
    exact hf.restrict J hJ (hJs.subset.trans cax)
  obtain ⟨H, hH, aYL⟩ := aaw9.akI (hfi.mono cax)
  exact ⟨a, f, k, q, b, ha0, ha, hf, hfi, hfd, hfr, rfl, rfl, rfl,
    (mGV ha0).aqT hf b1k hfi, hkb, f6z, hkr, hrb, hbU,
    H, hH, aYL⟩
theorem oG.qPL
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ i, c8 P2 (d i) r)
    (oL : d 0 ∪ d 1 = sphere (0 : V3) 1) (hinter : d 0 ∩ d 1 = r)
    {O : Set X} (hO : IsOpen O) (hrO : s.map '' r ⊆ O) :
    ∃ (a : Fin 2 → ℝ) (f : Fin 2 → P2 → V3)
      (k q b : Fin 2 → Set V3),
      (∀ i, 0 < a i ∧ a i < 1 ∧
        fF (f i) (closedBall (0 : P2) 1) ∧
        InjOn (f i) (closedBall (0 : P2) 1) ∧
        f i '' closedBall (0 : P2) 1 = d i ∧
        f i '' sphere (0 : P2) 1 = r ∧
        k i = f i '' closedBall (0 : P2) (a i) ∧
        q i = f i '' sphere (0 : P2) (a i) ∧
        b i = f i '' {x : P2 | ‖x‖ ∈ Icc (a i) 1} ∧
        c8 P2 (k i) (q i) ∧
        k i ∪ b i = d i ∧ k i ∩ b i = q i ∧
        Disjoint (k i) r ∧ r ⊆ b i ∧
        s.map '' b i ⊆ O ∧
        e5 e s.map (k i) ∧
        e5 e s.map (b i) ∧
        e5 e (s.map ∘ f i) (closedBall (0 : P2) 1) ∧
        ∃ H : {x : P2 | ‖x‖ ∈ Icc (a i) 1} ≃ₜ b i,
          H.f8 ∧ (∀ x, (H x : V3) = f i x)) ∧
      Disjoint (k 0) (k 1) ∧ b 0 ∩ b 1 = r ∧
      Disjoint (s.map '' k 0) (s.map '' k 1) ∧
      (s.map '' b 0) ∩ (s.map '' b 1) = s.map '' r ∧
      (s.map '' k 0) ∪ (s.map '' b 0) ∪
        ((s.map '' k 1) ∪ (s.map '' b 1)) = S := by
  classical
  have hdS (i : Fin 2) : d i ⊆ sphere (0 : V3) 1 := by
    fin_cases i
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hrS : r ⊆ sphere (0 : V3) 1 := (hd 0).1.trans (hdS 0)
  have hopen : IsOpen ((fun x : sphere (0 : V3) 1 => s.map x) ⁻¹' O) :=
    hO.preimage s.afd.continuousOn.domRestrict
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hopen
  have hrU : r ⊆ U := by
    intro x hx
    exact (Set.ext_iff.mp hUeq ⟨x, hrS hx⟩).mpr (hrO ⟨x, hx, rfl⟩)
  choose a f k q b ha ha1 hf hfi hfd hfr hk hq hb hkp hkb f6z hkr hrb hbU H hH aYL
    using fun i => aaw8 (hd i) hU hrU
  have hkd (i : Fin 2) : k i ⊆ d i := subset_union_left.trans (hkb i).subset
  have hbd (i : Fin 2) : b i ⊆ d i := subset_union_right.trans (hkb i).subset
  have hks (i : Fin 2) := (hkd i).trans (hdS i)
  have hbs (i : Fin 2) := (hbd i).trans (hdS i)
  have hsi : InjOn s.map (sphere (0 : V3) 1) := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x, hx⟩, s.map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hdis : Disjoint (k 0) (k 1) := by
    rw [disjoint_left]
    intro x hx hy
    exact (disjoint_left.mp (hkr 0)) hx (hinter.subset ⟨hkd 0 hx, hkd 1 hy⟩)
  have hbi : b 0 ∩ b 1 = r := by
    apply Subset.antisymm
    · exact fun x hx => hinter.subset ⟨hbd 0 hx.1, hbd 1 hx.2⟩
    · exact fun x hx => ⟨hrb 0 hx, hrb 1 hx⟩
  refine ⟨a, f, k, q, b, ?_, hdis, hbi, ?_, ?_, ?_⟩
  · intro i
    have bhZ : e5 e s.map (k i) := by
      obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hkp i
      rw [← hKs]
      exact s.afd.restrict_finite K hK (hKs.subset.trans (hks i))
    have coX : e5 e s.map (b i) := by
      obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := (hH i).symm
      rw [← hKs]
      exact s.afd.restrict_finite K hK (hKs.subset.trans (hbs i))
    have hcomp : e5 e (s.map ∘ f i) (closedBall (0 : P2) 1) := by
      obtain ⟨K, hK, hKs, hKa⟩ := hf i
      rw [← hKs]
      exact s.afd.afH K hK
        ⟨K, hK, rfl, hKa⟩ (fun x hx => hdS i ((hfd i).subset ⟨x, hKs.subset hx, rfl⟩))
    refine ⟨ha i, ha1 i, hf i, hfi i, hfd i, hfr i, hk i, hq i, hb i,
      hkp i, hkb i, f6z i, hkr i, hrb i, ?_, bhZ, coX, hcomp, H i, hH i, aYL i⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (Set.ext_iff.mp hUeq ⟨x, hbs i hx⟩).mp (hbU i hx)
  · rw [disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    have bcz := hsi (hks 1 hz) (hks 0 hx) hzx
    exact disjoint_left.mp hdis hx (bcz ▸ hz)
  · rw [← image_inter_on (fun x hx y hy hxy => hsi (hbs 1 hx) (hbs 0 hy) hxy), hbi]
  · rw [← image_union, ← image_union, hkb 0, hkb 1, ← image_union, oL]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := s.parametrization.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (s.map_eq x).trans (congrArg Subtype.val hx)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem mLU
    {X E F M ι : Type*} [Qc X] [T2Space X]
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
    [Qb M] [Qd ℝ M]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {C R : Set E} (hCK : C ⊆ K.space) (hRK : R ⊆ K.space)
    {d q : Set F} (hd : c8 M d q)
    {p : F → X} (hp : e5 e p d) (hpi : InjOn p d)
    (o7 : p '' d = g '' C) (lW : p '' q = g '' R) :
    c8 M C R := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let H := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : K.space ≃ₜ (g '' K.space) :=
    H.trans (Homeomorph.setCongr (image_eq_range g K.space).symm)
  have hpK (x : F) (hx : x ∈ d) : p x ∈ g '' K.space :=
    image_mono hCK (o7.subset ⟨x,hx,rfl⟩)
  let f : F → E := fun x => if hx : x ∈ d then pr.symm ⟨p x,hpK x hx⟩ else 0
  have aeh (x : d) : f x = (pr.symm ⟨p x,hpK x x.property⟩ : E) := by
    simp only [f,dif_pos x.property]
  have hfK : MapsTo f d K.space := by
    intro x hx
    rw [aeh ⟨x,hx⟩]
    exact (pr.symm ⟨p x,hpK x hx⟩).property
  have hvalue (x : F) (hx : x ∈ d) : g (f x) = p x := by
    rw [aeh ⟨x,hx⟩]
    exact congrArg Subtype.val (pr.apply_symm_apply ⟨p x,hpK x hx⟩)
  have hfc : Qh f d := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := continuous_subtype_val.comp (pr.symm.continuous.comp
      (hp.continuousOn.domRestrict.subtype_mk (fun x => hpK x x.property)))
    convert hc using 1
    funext x
    exact aeh x
  have hcopy := hd
  obtain ⟨_,_,_,_,_,_,⟨_,⟨A,hA,hAd,_⟩,_⟩,_⟩ := hcopy
  have hf : fF f d := by
    rw [←hAd]
    exact hg.a4T he hgi A hA
      (hfc.mono hAd.subset) (fun x hx => hfK (hAd.subset hx))
      ((hAd.symm ▸ hp).congr (fun x hx => (hvalue x (hAd.subset hx)).symm))
  have hfi : InjOn f d := by
    intro x hx y hy hxy
    apply hpi hx hy
    rw [←hvalue x hx,←hvalue y hy,hxy]
  have himage {a : Set F} {b : Set E} (had : a ⊆ d) (hbK : b ⊆ K.space)
      (hab : p '' a = g '' b) : f '' a = b := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hyx⟩ := hab.subset ⟨x,hx,rfl⟩
      have heq := hgi (hfK (had hx)) (hbK hy) ((hvalue x (had hx)).trans hyx.symm)
      exact heq.symm ▸ hy
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := hab.symm.subset ⟨y,hy,rfl⟩
      exact ⟨x,hx,hgi (hfK (had hx)) (hbK hy) ((hvalue x (had hx)).trans hxy)⟩
  simpa only [himage subset_rfl hCK o7,himage hd.1 hRK lW] using hd.image hf hfi
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaUR
    {E X A ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc X] [T2Space X]
    [Qc A] [LocallyPathConnectedSpace A]
    {e : ι → Qa X V3} {U : Set E} {B M S O K : Set X}
    (hU : Qe U) (s : oG e S)
    (f : U → X) (hf : Qf f) {D : Set U}
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hOM : O ⊆ M) (hSO : S ⊆ O)
    (hcenter : ∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (y₀ : X) (hcover : connectedComponentIn (M \ S) y₀ ⊆ B)
    (hfinite : ∀ a, (f ⁻¹' {(W (a,⟨1/2,by norm_num,by norm_num⟩) : X)}).Finite)
    (x₀ : U) (hx₀ : f x₀ ∈ S)
    (Γ : C(connectedComponentIn (f ⁻¹' S) x₀ × unitInterval,U))
    (bsF : ∀ q, Γ (q,0) = q)
    (az2 : ∀ q (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (q,t) ∈ D ∧ f (Γ (q,t)) ∈ connectedComponentIn (M \ S) y₀)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S)
    (p : E → E)
    (hp : fF p
      ((Subtype.val : U → E) '' connectedComponentIn (f ⁻¹' S) x₀))
    (anH : ∀ q : connectedComponentIn (f ⁻¹' S) x₀, p (q : U) = F (f q)) :
    ∃ Q : sphere (0 : V3) 1 ≃ₜ
        ((Subtype.val : U → E) '' connectedComponentIn (f ⁻¹' S) x₀),
      Q.f8 ∧ Q.symm.f8 ∧ ∀ z, p (Q z) = F (s.parametrization z) := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let : SimplyConnectedSpace S := s.dHU.1
  let : LocallyPathConnectedSpace S := s.dHU.2
  obtain ⟨P,hP⟩ := aaUS f hf s.isCompact.isClosed
    H hH W hO hOK hOM hSO hcenter y₀ hcover hfinite x₀ hx₀ Γ bsF az2
  let T := (Subtype.val : U → E) '' connectedComponentIn (f ⁻¹' S) x₀
  let flat : connectedComponentIn (f ⁻¹' S) x₀ ≃ₜ T :=
    Topology.IsEmbedding.subtypeVal.homeomorphImage _
  have hflat (q : connectedComponentIn (f ⁻¹' S) x₀) : (flat q : E) = (q : U) := rfl
  have aaUT (q : T) : ((flat.symm q : U) : E) = q :=
    (hflat (flat.symm q)).symm.trans (congrArg Subtype.val (flat.apply_symm_apply q))
  let J : T ≃ₜ S := flat.symm.trans P
  let : ConnectedSpace T := J.symm.surjective.connectedSpace J.symm.continuous
  have hT : IsConnected T := isConnected_iff_connectedSpace.mpr inferInstance
  have hJ (q : T) : (J q : X) = f (flat.symm q) := hP _
  have hpJ (q : T) : p q = F (J q) := by
    rw [hJ,← anH, aaUT]
  obtain ⟨_,_,Q,hQ,bs3,dOR⟩ := aaUU
    s F hF hFi hT J J.isLocalHomeomorph p hp hpJ
  refine ⟨Q,hQ,bs3,?_⟩
  intro z
  rw [hpJ,dOR]
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaSI
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qa X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    {R S O : Set X} (hR : IsClosed R) (hreg : closure (interior R) = R)
    (hO : IsOpen O) {y : X} (hyB : y ∈ B.source) (hBy : B y = 0)
    (hyO : y ∈ O)
    (cW : ∀ x ∈ B.source, x ∈ frontier R ↔ B x 0 = 0)
    (hS : ∀ x ∈ B.source, x ∈ S ↔ B x 1 = 0) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ x, H x ∈ S ↔ x ∈ S) ∧
      (∀ x ∈ R, H x ∈ interior R ∨ H x = x) ∧ H y ∈ interior R := by
  have hyF : y ∈ frontier R := (cW y hyB).mpr (by rw [hBy]; rfl)
  obtain ⟨r,hr,hrT⟩ := Metric.isOpen_iff.mp B.open_target 0
    (hBy ▸ B.map_source hyB)
  let D := (B.symm.restrOpen (ball 0 r) isOpen_ball).symm
  have bkJ : D.source ⊆ B.source := inter_subset_left
  have mMD : D.target = ball 0 r := inter_eq_right.mpr hrT
  have hyD : y ∈ D.source := ⟨hyB,by change B y ∈ ball 0 r; rw [hBy]; exact mem_ball_self hr⟩
  have hD (i : ι) : (e i).symm.trans D ∈ jz V3 := by
    apply (amL _).mpr
    exact (hB i).1.mono ((e i).symm.trans D).open_source
      (fun _ hx => ⟨hx.1,bkJ hx.2⟩)
  let ell : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let A : V3 →ᵃ[ℝ] ℝ := (ContinuousLinearMap.proj (1 : Fin 3)).toLinearMap.toAffineMap
  have bbm (x : X) (hx : x ∈ D.source) : x ∈ frontier R ↔ ell (D x) = 0 :=
    cW x (bkJ hx)
  have adH (z : V3) (hz : z ∈ D.target) : D.symm z ∈ S ↔ A z = 0 := by
    have hp := hS (D.symm z) (bkJ (D.map_target hz))
    change (D.symm z ∈ S ↔ (D (D.symm z)) 1 = 0) at hp
    rw [D.right_inv hz] at hp
    exact hp
  have hAy : A (D y) = 0 := by change B y 1 = 0; rw [hBy]; rfl
  have kH := dXw hR hreg hyF D hyD ell
    (mMD ▸ convex_ball 0 r) bbm
  rcases kH with hp | hn
  · have hconv : Convex ℝ (ell ⁻¹' Ici 0) := (convex_Ici (0 : ℝ)).linear_preimage ell.toLinearMap
    have hw : (Pi.single 0 1 : V3) ∈ interior (ell ⁻¹' Ici 0) := by
      apply (interior_maximal (fun x hx => le_of_lt hx)
        (isOpen_lt continuous_const ell.continuous))
      change 0 < (Pi.single 0 (1 : ℝ) : V3) 0
      simp
    apply mMw e he D hD hO D.open_target Subset.rfl
      hconv (fun z hz => by simpa only [mem_preimage,mem_Ici,D.right_inv hz] using hp (D.symm z) (D.map_target hz))
      A adH hyD (D.map_source hyD) (hR.frontier_subset hyF) hyO hw
    rw [hAy]
    simp [A]
  · have hconv : Convex ℝ (ell ⁻¹' Iic 0) := (convex_Iic (0 : ℝ)).linear_preimage ell.toLinearMap
    have hw : (Pi.single 0 (-1) : V3) ∈ interior (ell ⁻¹' Iic 0) := by
      apply (interior_maximal (fun x hx => le_of_lt hx)
        (isOpen_lt ell.continuous continuous_const))
      change (Pi.single 0 (-1 : ℝ) : V3) 0 < 0
      simp
    apply mMw e he D hD hO D.open_target Subset.rfl
      hconv (fun z hz => by simpa only [mem_preimage,mem_Iic,D.right_inv hz] using hn (D.symm z) (D.map_target hz))
      A adH hyD (D.map_source hyD) (hR.frontier_subset hyF) hyO hw
    rw [hAy]
    simp [A]
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
local notation "V3" => (Fin 3 → ℝ)
variable {E F X ι : Type*}
  [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
  [Qc X] {e : ι → Qa X V3} {S : Set X}
theorem ab9K
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (HB : L.space ≃ₜ S) (HC : K.space ≃ₜ S)
    (c : E × ℝ → X) (d : F × ℝ → X)
    (hc : e5 e c (L.space ×ˢ Icc (0 : ℝ) 1))
    (hd : e5 e d (K.space ×ˢ Icc (0 : ℝ) 1))
    (hc0 : ∀ x : L.space, c ((x : E), 0) = HB x)
    (hd0 : ∀ y : K.space, d ((y : F), 0) = HC y) :
    ∃ Q : E → F, fF Q L.space ∧
      ∀ x : L.space, Q x = (HC.symm (HB x) : F) := by
  classical
  let Q : E → F := fun x => if hx : x ∈ L.space then HC.symm (HB ⟨x, hx⟩) else 0
  have bwP (x : L.space) : Q x = (HC.symm (HB x) : F) := by
    simp only [Q, dif_pos x.property]
  have dOW : Qh Q L.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HC.symm.continuous.comp HB.continuous)
    convert h using 1
    funext x
    exact bwP x
  have b5A : MapsTo Q L.space K.space := by
    intro x hx
    rw [bwP ⟨x, hx⟩]
    exact (HC.symm (HB ⟨x, hx⟩)).property
  have b7N : e5 e (fun z => c (z, 0)) L.space :=
    e5.ehO L hL hc ⟨le_rfl, zero_le_one⟩
  have gQM : e5 e (fun z => d (z, 0)) K.space :=
    e5.ehO K hK hd ⟨le_rfl, zero_le_one⟩
  have f84 : InjOn (fun z => d (z, 0)) K.space := by
    intro x hx y hy hxy
    have hval : (HC ⟨x, hx⟩ : X) = HC ⟨y, hy⟩ :=
      (hd0 ⟨x, hx⟩).symm.trans (hxy.trans (hd0 ⟨y, hy⟩))
    exact congrArg Subtype.val (HC.injective (Subtype.ext hval))
  have cpG : e5 e ((fun z => d (z, 0)) ∘ Q) L.space :=
    b7N.congr (by
      intro x hx
      change c (x, 0) = d (Q x, 0)
      rw [bwP ⟨x, hx⟩, hd0, HC.apply_symm_apply]
      exact hc0 ⟨x, hx⟩)
  exact ⟨Q, gQM.a4T lV f84 L hL
    dOW b5A cpG, bwP⟩
end Geometry
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "B" => closedBall (0 : V3) 1
local notation "B0" => closedBall (0 : V3) (7 / 8)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "J" => Icc (0 : ℝ) (1 / 8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
theorem rtB
    (h : (Q ×ˢ J : Set (V3 × ℝ)) ≃ₜ T) (hh : h.f8)
    (hnorm : ∀ z : (Q ×ˢ J : Set (V3 × ℝ)),
      ‖(h z : V3)‖ = 1 - (z : V3 × ℝ).2) :
    ∃ (b : Q ≃ₜ Q0) (A : B0 ≃ₜ B), b.f8 ∧ A.f8 ∧
      (∀ z : Q, (b z : V3) =
        (h ⟨((z : V3), 1 / 8), ⟨z.property, by norm_num⟩⟩ : V3)) ∧
      (∀ z : Q, (A ⟨b z, sphere_subset_closedBall (b z).property⟩ : V3) = z) ∧
      ∀ x : B0, (A x : V3) ∈ Q ↔ (x : V3) ∈ Q0 := by
  obtain ⟨b, hb, atC⟩ := ab9H h hh hnorm
  have hB0 : c8 V3 B0 Q0 :=
    rpV (by norm_num : (0 : ℝ) < 7 / 8)
  have hB : c8 V3 B Q := arl
  obtain ⟨A, hA, hAb, bso⟩ := hB0.exists_extension hB b.symm hb.symm
  refine ⟨b, A, hb, hA, atC, ?_, fun x => (bso x).symm⟩
  intro z
  have hv := congrArg Subtype.val (hAb (b z))
  simpa only [b.symm_apply_apply] using hv
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qc X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X}
theorem nbx
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    {t : ℝ} (ht : t ∈ I) :
    ∃ H : L.space ≃ₜ (c '' (L.space ×ˢ {t}) : Set X),
      ∀ z : L.space, (H z : X) = c ((z : E), t) := by
  let d : E → X := fun z => c (z, t)
  have hd : e5 e d L.space :=
    e5.ehO L hL hc ht
  have f84 : InjOn d L.space := by
    intro x hx y hy hxy
    have aqI : (⟨(x, t), ⟨hx, ht⟩⟩ : (L.space ×ˢ I : Set (E × ℝ))) =
        ⟨(y, t), ⟨hy, ht⟩⟩ := hi.injective hxy
    exact congrArg (fun z : (L.space ×ˢ I : Set (E × ℝ)) => z.1.1) aqI
  let : CompactSpace L.space := isCompact_iff_compactSpace.mp
    (L.adC hL)
  have ab9V : Qf (fun z : L.space => d z) :=
    continuousOn_iff_continuous_domRestrict.mp hd.continuousOn
  let H : L.space ≃ₜ d '' L.space := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn d L.space f84) (ab9V.subtype_mk _)
  have himage : d '' L.space = c '' (L.space ×ˢ {t}) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, t), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
      have hv' : v = t := mem_singleton_iff.mp hv
      subst v
      exact ⟨z, hz, rfl⟩
  exact ⟨H.trans (Homeomorph.setCongr himage), fun _ => rfl⟩
theorem oG.ab9W
    (s : oG e (frontier R))
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier R) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x)
    (lU : MapsTo c (L.space ×ˢ I) R)
    (kZ : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier R ↔ (z : E × ℝ).2 = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Nonempty (oG e (c '' (L.space ×ˢ {t}))) ∧
      c '' (L.space ×ˢ {t}) ⊆ interior R := by
  have htI : t ∈ I := ⟨ht.le, ht1⟩
  obtain ⟨q, hq, abR⟩ := s.ab9N
    lV L hL HB c hc hi hbase
  obtain ⟨H, anh⟩ := nbx L hL c hc hi htI
  obtain ⟨K, hK, hKQ⟩ := a2d (ι := Fin 3)
  have aMB : MapsTo q K.space L.space := by
    intro x hx
    rw [abR ⟨x, hKQ.subset hx⟩]
    exact (HB.symm (s.parametrization ⟨x, hKQ.subset hx⟩)).property
  have nbD : e5 e ((fun z => c (z, t)) ∘ q) Q3 := by
    have sO := e5.ehO L hL hc htI
    have h := sO.afH K hK (hKQ.symm ▸ hq) aMB
    exact hKQ ▸ h
  refine ⟨⟨{
    parametrization := (s.parametrization.trans HB.symm).trans H
    map := (fun z => c (z, t)) ∘ q
    map_eq := ?_
    afd := nbD
  }⟩, ?_⟩
  · intro x
    change c (q x, t) = (H (HB.symm (s.parametrization x)) : X)
    rw [abR x, anh]
  · rintro x ⟨z, hz, rfl⟩
    have hzt : z.2 = t := mem_singleton_iff.mp hz.2
    have hzI : z ∈ L.space ×ˢ I := by
      refine ⟨hz.1, ?_⟩
      rw [hzt]
      exact htI
    apply (mem_interior_iff_notMem_frontier (lU hzI)).mpr
    intro cW
    have hzero := (kZ ⟨z, hzI⟩).mp cW
    exact ht.ne' (hzt.symm.trans hzero)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem ab1O
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qe R) (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C) (u : (s → ℝ × V3) → V2),
      Qe C ∧ R ⊆ interior C ∧ Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' R ∧
      (A 1).space = F '' frontier R ∧ (A 2).space = F '' (j '' D) ∧
      (A 3).space = F '' (j '' Q) ∧
      (A 2).space ∩ (A 1).space = (A 3).space ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Qh g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      K.n9 u ∧ (∀ z : D, u (F (j z)) = (z : V2)) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, C, K0, H0, hC, gX9, _, hK0, hFc, hF, hH0, r8⟩ :=
    OpenPartialHomeomorph.dgH
      e he.compatible he.cover hR isOpen_univ (subset_univ _)
  have hRC : R ⊆ C := gX9.trans interior_subset
  have awv : InjOn F C := by
    intro x hx y hy hxy
    have h : H0 ⟨x, hx⟩ = H0 ⟨y, hy⟩ := Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H0.injective h)
  have aGr : K0.space = F '' C := by
    ext z
    constructor
    · intro hz
      exact ⟨H0.symm ⟨z, hz⟩, (H0.symm ⟨z, hz⟩).property,
        (hH0 (H0.symm ⟨z, hz⟩)).symm.trans
          (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hH0 ⟨x, hx⟩]
      exact (H0 ⟨x, hx⟩).property
  obtain ⟨P0, B0, _, hP0, _, hB0, bgh, bQJ, _, _⟩ :=
    OpenPartialHomeomorph.egO
      e he.cover hFc hF hR (awv.mono hRC) he.halfspace
  obtain ⟨P, T, _, u0, hP, hT, hPs, hTs, _, _, hu0, hu0j, hPT⟩ :=
    ab1Q he hj hemb hDR kZ F hF (awv.mono hRC)
  have lp5 : P.space ⊆ K0.space := by
    rw [hPs, aGr]
    exact image_mono (image_subset_iff.mpr (fun _ hz => hRC (hDR hz)))
  obtain ⟨u, hu, huu0, _, _⟩ :=
    hu0.ds8 K0 hK0 lp5 isOpen_univ (subset_univ _)
  have huj (z : D) : u (F (j z)) = (z : V2) := by
    have hzP : F (j z) ∈ P.space := by
      rw [hPs]
      exact ⟨j z, ⟨z, z.property, rfl⟩, rfl⟩
    exact (huu0 hzP).trans (hu0j z)
  obtain ⟨K1, hK1, cVK, ab1S⟩ := hu
  let J : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3) := ![P0, B0, P, T]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hP0
    · exact hB0
    · exact hP
    · exact hT
  have hJK1 : ∀ i, (J i).space ⊆ K1.space := by
    intro i
    rw [cVK, aGr]
    fin_cases i
    · change P0.space ⊆ F '' C
      rw [bgh]
      exact image_mono hRC
    · change B0.space ⊆ F '' C
      rw [bQJ]
      exact image_mono (he.closed.frontier_subset.trans hRC)
    · change P.space ⊆ F '' C
      rw [hPs]
      exact image_mono (image_subset_iff.mpr (fun _ hz => hRC (hDR hz)))
    · change T.space ⊆ F '' C
      rw [hTs]
      exact image_mono (image_subset_iff.mpr
        (fun _ hz => hRC (hDR (sphere_subset_closedBall hz))))
  obtain ⟨K, A, hK, jtC, hA⟩ :=
    K1.b27 hK1 J hJ hJK1
  have asp : K.space = K0.space := jtC.aaN.trans cVK
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.symm)
  have hHF (x : C) : (H x : s → ℝ × V3) = F x := hH0 x
  have hA0 : (A 0).space = F '' R := (hA 0).2.1.trans bgh
  have hA1 : (A 1).space = F '' frontier R := (hA 1).2.1.trans bQJ
  have hA2 : (A 2).space = F '' (j '' D) := (hA 2).2.1.trans hPs
  have hA3 : (A 3).space = F '' (j '' Q) := (hA 3).2.1.trans hTs
  have hAint : (A 2).space ∩ (A 1).space = (A 3).space := by
    rw [hA2, hA1, hA3, ← hPs, ← hTs]
    exact hPT
  let x0 : C := ⟨j 0, hRC (hDR (mem_closedBall_self zero_le_one))⟩
  obtain ⟨g, hgc, hg, abw⟩ :=
    c4w e K hK H F (Subset.refl C) x0 hHF r8
  refine ⟨s, F, C, K, A, H, g, u, hC, gX9, hFc, hF, hK, ?_,
    asp.trans aGr, hA0, hA1, hA2, hA3, hAint, hHF, hgc, hg, abw,
    jtC.a50 ab1S, huj, r8⟩
  exact fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem ab1r
    {X ι : Type*} [Qc X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    ∃ (H : D → Qa X C3)
      (q : D → Qa (D × ℝ) R) (a : D → D → SignTypeˣ),
      (∀ z,
        j z ∈ (H z).source ∧ (H z).target = interior (alF.box 1) ∧
        H z (j z) = 0 ∧
        (∀ i,
          k7 ((e i).symm.trans (H z)) ((e i).symm.trans (H z)).source ∧
          k7 ((H z).symm.trans (e i)) ((H z).symm.trans (e i)).source) ∧
        (((H z).source ⊆ interior R ∧
          ∀ x ∈ (H z).source, x ∈ j '' D ↔ (H z x).2 = 0) ∨
         ((∀ x ∈ (H z).source, x ∈ R ↔ 0 ≤ (H z x).1.1) ∧
          ∀ x ∈ (H z).source, x ∈ j '' D ↔ 0 ≤ (H z x).1.1 ∧ (H z x).2 = 0)) ∧
        (z, (0 : ℝ)) ∈ (q z).source ∧
        (q z).target ⊆ (Subtype.val : R → X) ⁻¹' (H z).source ∧
        (∀ s, (s, (0 : ℝ)) ∈ (q z).source → (q z (s, 0) : X) = j s) ∧
        (∀ w ∈ (q z).source, (H z (q z w : X)).2 = w.2) ∧
        ∀ w ∈ (q z).source, (q z w : X) ∈ j '' D ↔ w.2 = 0) ∧
      (∀ z, Qh (a z) {s | (s, (0 : ℝ)) ∈ (q z).source}) ∧
      ∀ i k z, (z, (0 : ℝ)) ∈ (q i).source → (z, (0 : ℝ)) ∈ (q k).source →
        amA.bwU ((q i).trans (q k).symm) z
          ((a k z : SignType) * (a i z : SignType)) := by
  choose H gX8 gDY hHz gdc fiY using
    fun z : D => mYr he hj hemb hDR kZ z
  choose q c7e hqH ajO kpK ere using fun z : D =>
    ab1y hemb hDR (H z) (fiY z) z (gX8 z)
  let : Nonempty D := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : V2) 1).locallyPathConnectedSpace
  let : ContractibleSpace D := (convex_closedBall (0 : V2) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  let b : D → R := fun z => ⟨j z, hDR z.property⟩
  let S : Set R := (Subtype.val : R → X) ⁻¹' (j '' D)
  have hzero (i z : D) (hz : (z, (0 : ℝ)) ∈ (q i).source) : q i (z, 0) = b z :=
    Subtype.ext (ajO i z hz)
  obtain ⟨a, hac, ha⟩ := amA.ab1z
    q b S hzero ere (fun z => ⟨z, c7e z⟩)
  refine ⟨H, q, a, ?_, hac, ha⟩
  intro z
  exact ⟨gX8 z, gDY z, hHz z, gdc z, fiY z,
    c7e z, hqH z, ajO z, kpK z, ere z⟩
end PoincareMT.aY
end
section
set_option maxHeartbeats 800000
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open dO dO.Annuli
open Classical in
theorem ab7A
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (K L : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ (E × ℝ))
    (hK : K.faces.Finite) (hLK : L ≤ K)
    (q7 : ∀ s, s ∈ J.faces ↔
      (∃ t ∈ K.faces, s = t.image (fun x => (x, (0 : ℝ)))) ∨ s = {(0, 1)} ∨
        ∃ t ∈ L.faces, s = insert (0, 1) (t.image (fun x => (x, (0 : ℝ)))))
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (fq : ∀ s ∈ L.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 1)
    (number : E → ℕ) (aBt : InjOn number K.vertices)
    (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ K.faces, t.card = 3 → ∀ u ∈ K.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1) :
    ∃ (label : E × ℝ → ℕ) (sigma : Finset (E × ℝ) → ZMod 2),
      InjOn label J.vertices ∧
      ∀ t ∈ J.faces, t.card = 3 → ∀ u ∈ J.faces, u.card = 3 → t ≠ u →
        ∀ s : Finset (E × ℝ), s.card = 2 → s ⊆ t → s ⊆ u →
          (sigma t + aqM label t s) +
            (sigma u + aqM label u s) = 1 := by
  classical
  let z : E → E × ℝ := fun x => (x, 0)
  let apex : E × ℝ := (0, 1)
  have hzi : Function.Injective z := fun _ _ h => congrArg Prod.fst h
  have haz (x : E) : apex ≠ z x := fun h => one_ne_zero (congrArg Prod.snd h)
  have iZ8 (s : Finset E) : apex ∉ s.image z := by
    rintro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact haz x hx.symm
  have hcard (s : Finset E) : (s.image z).card = s.card :=
    Finset.card_image_iff.mpr hzi.injOn
  obtain ⟨N, hN⟩ := ((K.asy hK).image number).bddAbove
  let label : E × ℝ → ℕ := fun y => if y.2 = 0 then number y.1 else N + 1
  have gdD (x : E) : label (z x) = number x := by simp [label, z]
  have ab7R : label apex = N + 1 := by simp [label, apex]
  have kqi (x : E) (hx : x ∈ K.vertices) : label apex ≠ label (z x) := by
    rw [ab7R, gdD]
    have hb := hN (mem_image_of_mem number hx)
    omega
  have aeu (y : E × ℝ) (hy : y ∈ J.vertices) :
      y = apex ∨ ∃ x ∈ K.vertices, y = z x := by
    rcases (q7 {y}).mp hy with ⟨t, ht, heq⟩ | heq | ⟨t, _, heq⟩
    · have hym : y ∈ t.image z := heq ▸ Finset.mem_singleton_self y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hym
      exact Or.inr ⟨x, K.down_closed ht (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty _), hxy.symm⟩
    · exact Or.inl (Finset.singleton_injective heq)
    · have ha : apex ∈ ({y} : Finset (E × ℝ)) := heq.symm ▸ Finset.mem_insert_self _ _
      exact Or.inl (Finset.mem_singleton.mp ha).symm
  have agN : InjOn label J.vertices := by
    intro x hx y hy heq
    rcases aeu x hx with rfl | ⟨a, ha, rfl⟩ <;>
      rcases aeu y hy with rfl | ⟨b, hb, rfl⟩
    · rfl
    · exact (kqi b hb heq).elim
    · exact (kqi a ha heq.symm).elim
    · exact congrArg z (aBt ha hb (by simpa only [gdD] using heq))
  have gO9 (s t : Finset E) :
      aqM label (s.image z) (t.image z) = aqM number s t := by
    let emb : E ↪ E × ℝ := ⟨z, hzi⟩
    have h := mS1 emb label s t
    simpa only [Finset.map_eq_image, emb, Function.Embedding.coeFn_mk,
      Function.comp_def, gdD] using h
  have aj4 (s : Finset E) (a b : E) :
      aSr label (s.image z) (z a) (z b) =
        aSr number s a b := by
    unfold aSr
    have hpair : ({z a, z b} : Finset (E × ℝ)) = ({a, b} : Finset E).image z := by simp
    rw [hpair, gO9, gdD, gdD]
  have hex (s : Finset E) (hs : s ∈ L.faces ∧ s.card = 2) :
      ∃ t, {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} = {t} :=
    ncard_eq_one.mp (fq s hs.1 hs.2)
  let old (s : Finset E) : Finset E := if hs : s ∈ L.faces ∧ s.card = 2 then
    (hex s hs).choose else ∅
  have hold (s : Finset E) (hs : s ∈ L.faces) (hsc : s.card = 2) :
      old s ∈ K.faces ∧ (old s).card = 3 ∧ s ⊆ old s := by
    have h := (hex s ⟨hs, hsc⟩).choose_spec
    have hm := h.symm.subset (mem_singleton _)
    simpa only [old, dif_pos (show s ∈ L.faces ∧ s.card = 2 from ⟨hs, hsc⟩),
      mem_ofPred_eq] using hm
  have hunique (s : Finset E) (hs : s ∈ L.faces) (hsc : s.card = 2)
      (t : Finset E) (ht : t ∈ K.faces) (htc : t.card = 3) (hst : s ⊆ t) : t = old s := by
    have h := (hex s ⟨hs, hsc⟩).choose_spec
    have hm := h.subset ⟨ht, htc, hst⟩
    simpa only [old, dif_pos (show s ∈ L.faces ∧ s.card = 2 from ⟨hs, hsc⟩),
      mem_singleton_iff] using hm
  let cone (s : Finset E) := insert apex (s.image z)
  let sigma (s : Finset (E × ℝ)) : ZMod 2 :=
    if apex ∈ s then
      let b := (s.erase apex).image Prod.fst
      sign (old b) + aqM number (old b) b +
        aqM label s (b.image z) + 1
    else sign (s.image Prod.fst)
  have kqj (s : Finset E) : sigma (s.image z) = sign s := by
    simp [sigma, iZ8, Finset.image_image, z, Function.comp_def]
  have ab7S (s : Finset E) : sigma (cone s) =
      sign (old s) + aqM number (old s) s +
        aqM label (cone s) (s.image z) + 1 := by
    simp [sigma, cone, iZ8, Finset.image_image, z, Function.comp_def]
  have mD (s : Finset E) (hs : s ∈ L.faces) (hsc : s.card = 2)
      (t : Finset E) (ht : t ∈ K.faces) (htc : t.card = 3) (hst : s ⊆ t) :
      (sigma (t.image z) + aqM label (t.image z) (s.image z)) +
        (sigma (cone s) + aqM label (cone s) (s.image z)) = 1 := by
    rw [kqj, gO9, ab7S, hunique s hs hsc t ht htc hst]
    ring_nf
    simp only [mul_two, CharTwo.add_self_eq_zero, add_zero]
  have ads (v a : E) (hva : v ≠ a) (he : {v, a} ∈ L.faces) :
      sigma (cone {v, a}) + aSr label (cone {v, a}) (z v) apex =
        sign (old {v, a}) + aSr number (old {v, a}) v a := by
    have hec : ({v, a} : Finset E).card = 2 := by simp [hva]
    have ht := hold {v, a} he hec
    have hc := mD {v, a} he hec _ ht.1 ht.2.1 ht.2.2
    simp only [Finset.image_insert, Finset.image_singleton] at hc
    have hco := iSm label ((old {v, a}).image z)
      (cone {v, a}) (z v) (z a) _ _ hc
    rw [kqj, aj4] at hco
    have hvK : v ∈ K.vertices := K.down_closed (hLK he) (by simp) (by simp)
    have haK : a ∈ K.vertices := K.down_closed (hLK he) (by simp) (by simp)
    have kiN : label (z v) ≠ label (z a) := by
      rw [gdD, gdD]
      exact fun h => hva (aBt hvK haK h)
    have htri := mS0 label kiN
      (kqi v hvK).symm (kqi a haK).symm
    have hcone : ({z v, z a, apex} : Finset (E × ℝ)) = cone {v, a} := by
      ext x
      simp only [cone, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hcone] at htri
    linear_combination (norm := ring_nf) htri - hco
    simp only [mul_two, CharTwo.add_self_eq_zero]
  refine ⟨label, sigma, agN, ?_⟩
  intro t ht htc u hu huc htu s hsc hst hsu
  have hs : s ∈ J.faces := J.down_closed ht hst (Finset.card_pos.mp (by omega))
  rcases (q7 s).mp hs with ⟨b, hb, rfl⟩ | rfl | ⟨b, hb, rfl⟩
  · have hbc : b.card = 2 := (hcard b).symm.trans hsc
    rcases (gU9 K L J q7 b hbc t).mp ⟨ht, htc, hst⟩ with
      ⟨t0, ht0, rte, ht9, rfl⟩ | ⟨hbL, rfl⟩
    · rcases (gU9 K L J q7 b hbc u).mp ⟨hu, huc, hsu⟩ with
        ⟨u0, hu0, gW2, hu5, rfl⟩ | ⟨hbL, rfl⟩
      · rw [kqj, kqj, gO9, gO9]
        exact hcancel _ ht0 rte _ hu0 gW2 (fun h => htu (h ▸ rfl)) _ hbc ht9 hu5
      · exact mD b hbL hbc t0 ht0 rte ht9
    · rcases (gU9 K L J q7 b hbc u).mp ⟨hu, huc, hsu⟩ with
        ⟨u0, hu0, gW2, hu5, rfl⟩ | ⟨_, rfl⟩
      · rw [add_comm]
        exact mD b hbL hbc u0 hu0 gW2 hu5
      · exact (htu rfl).elim
  · simp only [Finset.card_singleton] at hsc
    omega
  · have hbc : b.card = 1 := by
      rw [Finset.card_insert_of_notMem (iZ8 b), hcard] at hsc
      omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hbc
    simp only [Finset.image_singleton] at hst hsu ⊢
    obtain ⟨e1, he1, hc1, hv1, rfl⟩ :=
      (mVZ K L J q7 v t).mp ⟨ht, htc, hst⟩
    obtain ⟨e2, he2, hc2, hv2, rfl⟩ :=
      (mVZ K L J q7 v u).mp ⟨hu, huc, hsu⟩
    have hpair (e : Finset E) (he : e.card = 2) (hv : v ∈ e) :
        ∃ a, v ≠ a ∧ e = {v, a} := by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨b, hab, rfl⟩
      · have hvb : v = b := Finset.mem_singleton.mp hv
        subst v
        exact ⟨a, hab.symm, Finset.pair_comm _ _⟩
    obtain ⟨a, hva, rfl⟩ := hpair e1 hc1 hv1
    obtain ⟨b, hvb, rfl⟩ := hpair e2 hc2 hv2
    have hab : a ≠ b := fun h => htu (h ▸ rfl)
    have ajv := ab7T K hK number aBt sign hcancel
      hva hvb hab (hLK he1) (hLK he2) (abz v (hLK hb))
      (old {v, a}) (old {v, b})
      (fun q hq hqc hsq => hunique _ he1 hc1 q hq hqc hsq)
      (fun q hq hqc hsq => hunique _ he2 hc2 q hq hqc hsq)
    rw [← ads v a hva he1, ← ads v b hvb he2] at ajv
    simp only [aSr, Finset.pair_comm (z v) apex] at ajv
    change (sigma (cone {v, a}) + aqM label (cone {v, a}) {apex, z v}) +
      (sigma (cone {v, b}) + aqM label (cone {v, b}) {apex, z v}) = 1
    linear_combination (norm := ring_nf) ajv
    simp only [mul_two, CharTwo.add_self_eq_zero, neg_zero]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
def bZe (i sign : Bool) : a7l 0 :=
  ⟨((adl sign, if i then -adl sign else adl sign), 0), by
    cases i <;> cases sign <;> norm_num [a7l, adl]⟩
noncomputable def fyP (i sign : Bool) :
    Path (bZe i sign) (bZe i (!sign)) where
  toFun t := ⟨((bYX (!sign) t,
    if i then -bYX (!sign) t else bYX (!sign) t), 0), by
      have h := fvt (!sign) t
      refine ⟨⟨h, ?_⟩, rfl⟩
      cases i
      · exact h
      · change -1 ≤ -bYX (!sign) t ∧
          -bYX (!sign) t ≤ 1
        constructor <;> linarith [h.1, h.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    cases i <;> dsimp [bYX] <;> fun_prop
  source' := by apply Subtype.ext; simp [bZe]
  target' := by apply Subtype.ext; simp [bZe]
noncomputable def gZt (sign : Bool → Bool) :
    Path (bZe false (sign false)) (bZe true (sign true)) where
  toFun t := ⟨aBL (!(sign false)) (!(sign true)) (bZc true (t, 0)), by
    have hz : bZc true (t, 0) ∈ iG :=
      gZr true ⟨t.property, by norm_num⟩
    have h := (brR (!(sign false)) (!(sign true)) _).mpr hz
    refine ⟨h.1, ?_⟩
    rw [eCg]
    rfl⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (aBL (!(sign false)) (!(sign true))).continuous.comp
    change Continuous (fun t : I ↦ strip (1 / 4) true (0, 2 * (t : ℝ) - 1))
    exact ((iUq (1 / 4) true).1).comp (by fun_prop)
  source' := by
    apply Subtype.ext
    change aBL (!(sign false)) (!(sign true)) (bZc true (0, 0)) = _
    have h := (mZs (!(sign false)) (!(sign true)) 0).1
    convert h using 1 <;>
      norm_num [bZc, gex, strip, bEe, height, bZe]
  target' := by
    apply Subtype.ext
    change aBL (!(sign false)) (!(sign true)) (bZc true (1, 0)) = _
    have h := (mZs (!(sign false)) (!(sign true)) 0).2.2.2
    convert h using 1 <;>
      norm_num [bZc, gex, strip, bEe, height, bZe]
end PoincareMT.aY.dO
end
section
open Set Geometry Topology aDv wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Ann" => m9 8 1
local notation "Index" => (cXb ⊕ Bool)
structure cqc {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
    {s : bBA SA SM SC pA pL pR pC} (H : bVn s D) where
  chart : Ann ≃ₜ (T \ interior H.carrier : Set P2)
  bwT : chart.f8
  outer : ∀ z : Ann, depth 8 (z : P2) = -1 ↔ (chart z : P2) ∈ frontier T
  inner : ∀ z : Ann, depth 8 (z : P2) = 1 ↔ (chart z : P2) ∈ frontier H.carrier
namespace bVn
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  (H : bVn s D)
theorem acz6 : Nonempty (cqc H) := by
  obtain ⟨_, _, _, _, _, _, _, _, hT⟩ := mQN
  have hT' : c8 P2 T (frontier T) :=
    (hT.aGR rfl).symm ▸ hT
  obtain ⟨q, hq, hout, hin⟩ := dYu H.ball hT' H.inside
    (show (0 : ℝ) < 1 by norm_num) (show (2 : ℝ) * 1 < 8 by norm_num)
  exact ⟨⟨q, hq, hout, hin⟩⟩
end bVn
namespace cqc
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  {H : bVn s D} (N : cqc H)
def copy (i : Index) (x : H.aqs i) : Ann :=
  N.chart.symm ⟨H.dil i x, H.i2R i x⟩
theorem fyQ (i : Index) (x : H.aqs i) :
    (N.chart (N.copy i x) : P2) = H.dil i x :=
  congrArg Subtype.val (N.chart.apply_symm_apply _)
theorem rCd (i : Index) : IsEmbedding (N.copy i) :=
  N.chart.symm.isEmbedding.comp
    ((IsEmbedding.subtypeVal.comp (H.rCp i)).codRestrict
      (T \ interior H.carrier) (H.i2R i))
theorem acAB
    (hS : ∀ i, c8 P2 (s.aUK i) (frontier (s.aUK i)))
    (hD : c8 P2 D (frontier D)) (i : Index) :
    ∃ c : P2 → P2, fF c (H.aqs i) ∧
      ∀ x : H.aqs i, (N.copy i x : P2) = c x := by
  obtain ⟨c, hc, hcv⟩ := H.rCo hS hD i
  obtain ⟨r, hr, hrv⟩ := N.bwT.symm
  have hm : MapsTo c (H.aqs i) (T \ interior H.carrier) := by
    intro x hx
    rw [← hcv ⟨x, hx⟩]
    exact H.i2R i ⟨x, hx⟩
  refine ⟨r ∘ c, hr.comp hc hm, ?_⟩
  intro x
  change (N.chart.symm ⟨H.dil i x, H.i2R i x⟩ : P2) = r (c x)
  rw [hrv, hcv]
theorem rCr (i j : Index) (x : H.aqs i) (y : H.aqs j) :
    N.copy i x = N.copy j y ↔ H.dil i x = H.dil j y := by
  constructor
  · intro h
    exact Subtype.ext ((N.fyQ i x).symm.trans
      ((congrArg (fun z : Ann => (N.chart z : P2)) h).trans (N.fyQ j y)))
  · intro h
    exact congrArg N.chart.symm (Subtype.ext (congrArg (fun z : T => (z : P2)) h))
theorem gZw : (⋃ i, range (N.copy i)) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨i, x, hx⟩ := mem_iUnion.mp (H.rCq.symm.subset (N.chart z).property)
  exact mem_iUnion.mpr ⟨i, x, N.chart.injective (Subtype.ext ((N.fyQ i x).trans hx))⟩
theorem ngp (hD : c8 P2 D (frontier D))
    (i : cXb) (x : H.aqs (.inl i)) :
    depth 8 (N.copy (.inl i) x : P2) = 1 ↔ (x : P2) ∈ frontier D := by
  rw [N.inner, N.fyQ, H.ball.isCompact.isClosed.frontier_eq,
    hD.isCompact.isClosed.frontier_eq]
  exact and_congr (H.acAn i ⟨x, x.property.1⟩)
    (not_congr (H.ngq i ⟨x, x.property.1⟩))
theorem rCs (b : Bool) (x : H.aqs (.inr b)) :
    depth 8 (N.copy (.inr b) x : P2) ≠ 1 := by
  intro hx
  have cW := (N.inner _).mp hx
  rw [N.fyQ] at cW
  exact H.rCg b x (H.ball.1 cW)
theorem acz7
    {F X ι : Type*} [Qb F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qc X]
    (e : ι → Qa X F) {u : P2 → X}
    (hu : e5 e u (T \ interior H.carrier)) :
    ∃ g : P2 → X, e5 e g Ann ∧
      (∀ z : Ann, g z = u (N.chart z)) ∧
      (∀ i (x : H.aqs i), g (N.copy i x) = u (H.dil i x)) ∧
      g '' Ann = u '' (T \ interior H.carrier) := by
  obtain ⟨k, hk, hkv⟩ := N.bwT
  let g := u ∘ k
  have hgv (z : Ann) : g z = u (N.chart z) := congrArg u (hkv z).symm
  have hcopy := hk
  obtain ⟨K, hK, hKs, _⟩ := hcopy
  have hm : MapsTo k K.space (T \ interior H.carrier) := by
    intro z hz
    rw [← hkv ⟨z, hKs.subset hz⟩]
    exact (N.chart ⟨z, hKs.subset hz⟩).property
  have hg : e5 e g Ann := hKs ▸
    hu.afH K hK (hKs.symm ▸ hk) hm
  refine ⟨g, hg, hgv, ?_, ?_⟩
  · intro i x
    rw [hgv, N.fyQ]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨N.chart ⟨z, hz⟩, (N.chart ⟨z, hz⟩).property, (hgv ⟨z, hz⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨N.chart.symm ⟨z, hz⟩, (N.chart.symm ⟨z, hz⟩).property, ?_⟩
      rw [hgv, N.chart.apply_symm_apply]
end cqc
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.bRr
open aef Annuli
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
variable {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
def e5x : Set P2 :=
  ((E.first \ interior D) ∪ (E.middle \ interior D)) ∪ (E.last \ interior D)
theorem gez : E.e5x ⊆ T \ interior D := by
  rintro x ((hx | hx) | hx)
  · exact ⟨E.bUc .first hx.1, hx.2⟩
  · exact ⟨E.bUc .middle hx.1, hx.2⟩
  · exact ⟨E.bUc .last hx.1, hx.2⟩
theorem rB4 (hci : ∀ j, InjOn (c j) source) (j : Bool) :
    Disjoint (c j '' arm 0) E.e5x := by
  apply disjoint_left.mpr
  intro x hx hxE
  have hxS : x ∈ c j '' source := image_mono
    ((cVX false).trans (bNo false)) hx
  cases j
  · rcases hxE with (hxE | hxE) | hxE
    · exact disjoint_left.mp (eC6 (c false) (hci false) (!E.s0)) hx
        (E.rB5.subset ⟨hxS, hxE.1⟩)
    · exact disjoint_left.mp (eC6 (c false) (hci false) E.s0) hx
        (E.rB6.subset ⟨hxS, hxE.1⟩)
    · exact disjoint_left.mp E.rB7 hxE.1 hxS
  · rcases hxE with (hxE | hxE) | hxE
    · exact disjoint_left.mp E.rB8 hxE.1 hxS
    · exact disjoint_left.mp (eC6 (c true) (hci true) E.s1) hx
        (E.rB9.subset ⟨hxS, hxE.1⟩)
    · exact disjoint_left.mp (eC6 (c true) (hci true) (!E.s1)) hx
        (E.rCa.subset ⟨hxS, hxE.1⟩)
theorem acz3
    {X ι : Type*} [Qc X] {e : ι → Qa X (Fin 3 → ℝ)}
    {f : P2 → X} {τ : C3 → X} {Q : Set P2} {R : Set X}
    (K : aH5 e f (T \ interior D) Q R)
    (hci : ∀ j, InjOn (c j) source)
    (hcS : ∀ j, MapsTo (c j) source (T \ interior D))
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (kL : (T \ interior D) ∩ f ⁻¹' (τ '' iG) = c false '' source ∪ c true '' source)
    (selected : Bool → K.Index) (hcenter : ∀ j, c j '' arm 0 = K.pieces (selected j)) :
    (∀ k, K.pieces k ⊆ E.e5x ∨ Disjoint (K.pieces k) E.e5x) ∧
      (∀ j, Disjoint (K.pieces (selected j)) E.e5x ∧
        ¬ K.pieces (selected j) ⊆ E.e5x) ∧
      (∀ k, (∀ j, k ≠ selected j) → K.pieces k ⊆ E.e5x) := by
  classical
  have a3i (j : Bool) : Disjoint (K.pieces (selected j)) E.e5x :=
    hcenter j ▸ E.rB4 hci j
  have gSx (k : K.Index) (hk : ∀ j, k ≠ selected j) : K.pieces k ⊆ E.e5x := by
    have aa9 (j : Bool) : Disjoint (K.pieces k) (c j '' source) := by
      apply disjoint_left.mpr
      intro x hx hxS
      have duD : x ∈ aac f (T \ interior D) := K.space ▸ K.c6a k hx
      have hxC := (ksQ c hcS hdis hτ h0 h1 kL j).subset ⟨hxS, duD⟩
      exact disjoint_left.mp (K.disjoint (hk j)) hx (hcenter j ▸ hxC)
    intro x hx
    have ajL : x ∈ T \ interior D := (K.space ▸ K.c6a k hx).1
    have hout : x ∈ (E.first ∪ E.middle) ∪ E.last :=
      (E.cover.symm.subset ajL.1).resolve_right (by
        rintro (hh | hh)
        · exact disjoint_left.mp (aa9 false) hx hh
        · exact disjoint_left.mp (aa9 true) hx hh)
    rcases hout with (hh | hh) | hh
    · exact Or.inl (Or.inl ⟨hh, ajL.2⟩)
    · exact Or.inl (Or.inr ⟨hh, ajL.2⟩)
    · exact Or.inr ⟨hh, ajL.2⟩
  refine ⟨?_, ?_, gSx⟩
  · intro k
    by_cases hk : ∃ j, k = selected j
    · obtain ⟨j, rfl⟩ := hk
      exact Or.inr (a3i j)
    · exact Or.inl (gSx k (fun j hh ↦ hk ⟨j, hh⟩))
  · intro j
    refine ⟨a3i j, ?_⟩
    intro hsub
    obtain ⟨x, hx⟩ := (K.connected (selected j)).nonempty
    exact disjoint_left.mp (a3i j) hx (hsub hx)
end PoincareMT.aY.dO.bRr
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem bjV.aczv
    {X : Type*} [Qc X] {f : Fin 2 → P2 → X} {g : P2 → X}
    (C : bjV f g) {R : Set X} (mark : Bool → Set X)
    (hin : ∀ j, MapsTo (f j) Sq R)
    (cW : ∀ j (z : Sq), f j z ∈ frontier R ↔ (z : P2).2 = 0 ∨ (z : P2).2 = 1)
    (acR : ∀ j (t : I), f j (t, 0) ∈ mark false)
    (htop : ∀ j (t : I), f j (t, 1) ∈ mark true) :
    MapsTo g (m9 8 1) R ∧
      (∀ z ∈ m9 8 1,
        g z ∈ frontier R ↔ depth 8 z = -1 ∨ depth 8 z = 1) ∧
      (∀ z ∈ m9 8 1, depth 8 z = -1 → g z ∈ mark false) ∧
      (∀ z ∈ m9 8 1, depth 8 z = 1 → g z ∈ mark true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, z, rfl⟩ := C.gZs hx
    rw [C.val]
    exact hin j z.property
  · intro x hx
    obtain ⟨j, z, rfl⟩ := C.gZs hx
    rw [C.val, cW, C.outer, C.inner]
  · intro x hx ahb
    obtain ⟨j, z, rfl⟩ := C.gZs hx
    have hz := (C.outer j z).mp ahb
    rw [C.val, show (z : P2) = (z.val.1, 0) from Prod.ext rfl hz]
    exact acR j ⟨z.val.1, z.property.1⟩
  · intro x hx ahb
    obtain ⟨j, z, rfl⟩ := C.gZs hx
    have hz := (C.inner j z).mp ahb
    rw [C.val, show (z : P2) = (z.val.1, 1) from Prod.ext rfl hz]
    exact htop j ⟨z.val.1, z.property.1⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Topology Geometry wZ
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qb U] [Qd ℝ U]
  [Qc M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
theorem Step.acxR
    (step : Step s t) {R : Set M} (he : PoincareMT.aY.j3 e R)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) (hKs : K.space = Ann)
    {j : P2 → t.Carrier} (hj : e5 t.charts j Ann)
    (hemb : IsEmbedding (fun z : Ann => j z))
    (hDR : MapsTo j Ann (t.projection ⁻¹' R))
    (kZ : ∀ z : Ann, j z ∈ frontier (t.projection ⁻¹' R) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    (a b : Ann) (hab : a ≠ b)
    (mSc : j a ∈ frontier (t.projection ⁻¹' R))
    (hpair : step.projection (step.inclusion (j a)) =
      step.projection (step.inclusion (j b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (j a)) ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3),
      j a ∈ w.left.source ∧ j b ∈ w.right.source ∧
      step.projection (step.inclusion (j a)) ∈ Q.source ∧
      Q.source ⊆ W ∩ w.target ∧ Q (step.projection (step.inclusion (j a))) = 0 ∧
      (∀ l, (s.charts l).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' Q.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' Q.source) ∧
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔
        (c (Q y)).1.1 = 0) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (j '' Ann ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      (∀ z : Ann, step.projection (step.inclusion (j z)) ∈ frontier (s.projection ⁻¹' R) ↔
        depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) ∧
      ∀ J : SimplicialComplex ℝ V3, J.faces.Finite → J.space ⊆ Q.target →
        ∃ (P : SimplicialComplex ℝ V3) (q : V3 → P2), P.faces.Finite ∧
          P.space = (w.right.trans Q) '' (j '' Ann ∩ (w.right.trans Q).source) ∩ J.space ∧
          fF q P.space ∧ InjOn q P.space ∧ MapsTo q P.space Ann ∧
          (∀ z ∈ P.space, j (q z) ∈ (w.right.trans Q).source ∧
            (w.right.trans Q) (j (q z)) = z) ∧
          (∀ z ∈ Ann, j z ∈ (w.right.trans Q).source → (w.right.trans Q) (j z) ∈ J.space →
            q ((w.right.trans Q) (j z)) = z) ∧
          ∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior Ann →
            q z ∈ interior (q '' P.space) := by
  classical
  let p := step.projection ∘ step.inclusion
  have hp : Qf p := step.projection.continuous.comp step.inclusion.continuous
  have cF6 : j a ≠ j b := fun h => hab (hemb.injective h)
  obtain ⟨w, ha, hb⟩ := step.dt3.eCO
    (fun y => (step.cc7 y).1)
    (fun y => (step.cc7 y).2) hpair cF6
  have hjK : e5 t.charts j K.space := hKs.symm ▸ hj
  have e4Y : IsEmbedding (fun z : K.space => j z) :=
    hemb.comp (Homeomorph.setCongr hKs).isEmbedding
  obtain ⟨H₀, mYo, _, mYp, wD, iVk, mYq⟩ :=
    PoincareMT.aY.dO.qVq
      (t.f9U he) K hK hKs hjK e4Y
      (fun _ hx => hDR (hKs.subset hx))
      (fun x hx => kZ ⟨x, hKs.subset hx⟩) ⟨a, hKs.symm.subset a.property⟩ mSc
  have acxS : ∀ x ∈ H₀.source,
      x ∈ j '' Ann ↔ 0 ≤ (H₀ x).1.1 ∧ (H₀ x).2 = 0 := by
    simpa only [hKs] using iVk
  obtain ⟨k, hak⟩ := t.cover (j a)
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let T := H₀.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  have aw1 (i : t.Index) : (t.charts i).symm.trans T ∈ jz V3 := by
    have h := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (mYq i).1
    apply (amL _).mpr
    exact h.mono ((t.charts i).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  let V := w.left.source ∩ ((t.charts k).source ∩ p ⁻¹' W)
  have hV : IsOpen V := w.left.open_source.inter
    ((t.charts k).open_source.inter (hW.preimage hp))
  let H := T.restrOpen V hV
  have haH : j a ∈ H.source := ⟨⟨mYo, mem_univ _⟩, ha, hak, haW⟩
  have hHk : H.source ⊆ (t.charts k).source := fun _ hx => hx.2.2.1
  have gaD : H.source ⊆ H₀.source := fun _ hx => hx.1.1
  have hHW : MapsTo p H.source W := fun _ hx => hx.2.2.2
  have apQ : (t.charts k).symm.trans H ∈ jz V3 := by
    apply (amL _).mpr
    exact ((amL _).mp (aw1 k)).mono
      ((t.charts k).symm.trans H).open_source (fun z hz => ⟨hz.1, hz.2.1⟩)
  let Q := w.left.symm.trans H
  have hleft (x : t.Carrier) (hx : x ∈ w.left.source) : w.left.symm (p x) = x :=
    (congrArg w.left.symm (congrFun w.aU2 x)).symm.trans (w.left.left_inv hx)
  have r8 (y : s.Carrier) (hy : y ∈ w.left.target) : p (w.left.symm y) = y :=
    (congrFun w.aU2 (w.left.symm y)).symm.trans (w.left.right_inv hy)
  have haQ : p (j a) ∈ Q.source := by
    refine ⟨?_, ?_⟩
    · change p (j a) ∈ w.left.target
      have heq : w.left (j a) = p (j a) := congrFun w.aU2 (j a)
      exact (congrArg (fun y => y ∈ w.left.target) heq).mp (w.left.map_source ha)
    · change w.left.symm (p (j a)) ∈ H.source
      rw [hleft (j a) ha]
      exact haH
  have hQW : Q.source ⊆ W ∩ w.target := by
    intro y hy
    refine ⟨?_, w.dIL.subset hy.1⟩
    have h := hHW hy.2
    change p (w.left.symm y) ∈ W at h
    rwa [r8 y hy.1] at h
  have hQzero : Q (p (j a)) = 0 := by
    change c.symm (H₀ (w.left.symm (p (j a)))) = 0
    rw [hleft (j a) ha, mYp, map_zero]
  have akn (l : s.Index) : (s.charts l).symm.trans Q ∈ jz V3 :=
    kkb step w.left (fun x _ => congrFun w.aU2 x) H k hHk apQ l
  have bfn (k : t.Index) :
      (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
      (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3 :=
    ⟨step.dhl w.left (fun x _ => congrFun w.aU2 x) Q akn k,
      step.dhl w.right (fun x _ => congrFun w.arF x) Q akn k⟩
  have oL : p ⁻¹' Q.source =
      (w.left.source ∩ p ⁻¹' Q.source) ∪ (w.right.source ∩ p ⁻¹' Q.source) := by
    ext x
    constructor
    · intro hx
      have hxw : x ∈ p ⁻¹' w.target := (hQW hx).2
      rw [w.aS1] at hxw
      exact hxw.elim (fun h => Or.inl ⟨h, hx⟩) (fun h => Or.inr ⟨h, hx⟩)
    · exact fun hx => hx.elim And.right And.right
  have jU (y : s.Carrier) : c (Q y) = H₀ (w.left.symm y) := c.apply_symm_apply _
  have aer (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (j '' Ann ∩ w.left.source) ↔ w.left.symm y ∈ j '' Ann := by
    constructor
    · rintro ⟨x, ⟨hxD, hx⟩, hxy⟩
      rw [← hxy, hleft x hx]
      exact hxD
    · intro hyD
      exact ⟨w.left.symm y, ⟨hyD, w.left.map_target hy.1⟩, r8 y hy.1⟩
  have hr (y : s.Carrier) (hy : y ∈ Q.source) :
        y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1 := by
      have h := wD (w.left.symm y) (gaD hy.2)
      rw [step.c5z R] at h
      change p (w.left.symm y) ∈ s.projection ⁻¹' R ↔
        0 ≤ (H₀ (w.left.symm y)).1.1 at h
      rwa [r8 y hy.1, ← jU] at h
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  have hell : ell.toLinearMap ≠ 0 := by
      intro h
      have hv : ell (c.symm ((1, 0), 0)) = 1 := by
        change (c (c.symm ((1, 0), 0))).1.1 = 1
        rw [c.apply_symm_apply]
      change ell.toLinearMap (c.symm ((1, 0), 0)) = 1 at hv
      rw [h, LinearMap.zero_apply] at hv
      exact zero_ne_one hv
  have cW := Q.aN7
      ell.toContinuousAffineMap hell hr
  refine ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, akn, bfn, oL,
      hr, fun y hy => (cW.apply_mem_iff hy).symm, ?_, ?_, ?_⟩
  · intro y hy
    rw [aer y hy, jU]
    exact acxS (w.left.symm y) (gaD hy.2)
  · intro z
    have h : j z ∈ frontier (t.projection ⁻¹' R) ↔
        p (j z) ∈ frontier (s.projection ⁻¹' R) := by
      rw [step.frontier_preimage R]
      rfl
    exact h.symm.trans (kZ z)
  · intro J hJ hJQ
    have hinj : InjOn j K.space := by
      intro x hx y hy hxy
      exact congrArg Subtype.val (hemb.injective
        (show j (⟨x, hKs.subset hx⟩ : Ann) = j (⟨y, hKs.subset hy⟩ : Ann) from hxy))
    have htarget : (w.right.trans Q).target = Q.target := by
      apply inter_eq_left.mpr
      intro z hz
      exact w.bG6.symm.subset (hQW (Q.map_target hz)).2
    obtain ⟨P, q, hP, hPs, hq, hqD, hright, hleft⟩ :=
      hjK.egd K hK hinj (w.right.trans Q)
        (fun k => (bfn k).2) J hJ (fun z hz => htarget.symm.subset (hJQ hz))
    refine ⟨P, q, hP, ?_, hq, ?_, ?_, hright, ?_, ?_⟩
    · simpa only [hKs] using hPs
    · intro x hx y hy hxy
      exact (hright x hx).2.symm.trans ((congrArg ((w.right.trans Q) ∘ j) hxy).trans
        (hright y hy).2)
    · exact fun z hz => hKs.subset (hqD hz)
    · intro z hz hzQ hzJ
      exact hleft z (hKs.symm.subset hz) hzQ hzJ
    · intro z hz hzJ hzD
      let B := w.right.trans Q
      let O := interior Ann ∩ j ⁻¹' B.source
      have hO : IsOpen O :=
        (hj.continuousOn.mono interior_subset).isOpen_inter_preimage
          isOpen_interior B.open_source
      have hcomp : Qh (B ∘ j) O := B.continuousOn.comp
        (hj.continuousOn.mono (fun _ hx => interior_subset hx.1)) (fun _ hx => hx.2)
      have hN : IsOpen (O ∩ (B ∘ j) ⁻¹' interior J.space) :=
        hcomp.isOpen_inter_preimage hO isOpen_interior
      have hpoint : q z ∈ O ∩ (B ∘ j) ⁻¹' interior J.space := by
        refine ⟨⟨hzD, (hright z hz).1⟩, ?_⟩
        change B (j (q z)) ∈ interior J.space
        rw [(hright z hz).2]
        exact hzJ
      have hsub : O ∩ (B ∘ j) ⁻¹' interior J.space ⊆ q '' P.space := by
        intro x hx
        have hxK : x ∈ K.space := hKs.symm.subset (interior_subset hx.1.1)
        have hxB : j x ∈ B.source := hx.1.2
        have hxJ : B (j x) ∈ J.space := interior_subset hx.2
        refine ⟨B (j x), ?_, hleft x hxK hxB hxJ⟩
        rw [hPs]
        exact ⟨⟨j x, ⟨mem_image_of_mem j hxK, hxB⟩, rfl⟩, hxJ⟩
      exact mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hN.mem_nhds hpoint) hsub)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem aH5.mZD
    {E X ι : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qc X] {aqs a3C : Set E} [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    (old : aH5 e f aqs a3C R) (hf : e5 e f aqs)
    {A B : Set E} {T : Set X} (hA : Qe A) (hB : Qe B)
    (hAG : A ⊆ aac f aqs) (hBG : B ⊆ aac f aqs)
    (hAB : Disjoint A B) (hiA : InjOn f A) (hiB : InjOn f B)
    (kL : ∀ x ∈ aqs, f x ∈ T ↔ x ∈ A ∪ B) :
    ∃ (P Q : SimplicialComplex ℝ E) (U V : Set aqs) (O : Set X),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ aqs ∧ Q.space ⊆ aqs ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : aqs → E) ⁻¹' A ⊆ U ∧
      (Subtype.val : aqs → E) ⁻¹' B ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      e5 e f P.space ∧ e5 e f Q.space ∧
      IsOpen O ∧ T ⊆ O ∧ ∀ x ∈ aqs, f x ∈ O → x ∈ P.space ∪ Q.space := by
  let : CompactSpace aqs := isCompact_iff_compactSpace.mp
    (old.ayU ▸ old.source.adC old.a9B)
  obtain ⟨W, Z, hWo, hZo, hAW, hBZ, hWZ⟩ :=
    normal_separation hA.isClosed hB.isClosed hAB
  obtain ⟨P, U, hP, hPW, hUo, hAU, hUP, hPi, bpB⟩ :=
    old.iVK hf hA hAG hiA
      (hWo.preimage continuous_subtype_val) hAW
  obtain ⟨Q, V, hQ, hQZ, hVo, hBV, hVQ, hQi, akn⟩ :=
    old.iVK hf hB hBG hiB
      (hZo.preimage continuous_subtype_val) hBZ
  have hfc : Qf (fun x : aqs ↦ f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
  let O : Set X := ((fun x : aqs ↦ f x) '' (U ∪ V)ᶜ)ᶜ
  have hOo : IsOpen O := (((hUo.union hVo).isClosed_compl.isCompact).image hfc).isClosed.isOpen_compl
  have hTO : T ⊆ O := by
    intro y hy
    rintro ⟨x, hx, hxy⟩
    have hxT : f x ∈ T := by
      rw [show f x = y from hxy]
      exact hy
    rcases (kL x x.property).mp hxT with ha | hb
    · exact hx (Or.inl (hAU ha))
    · exact hx (Or.inr (hBV hb))
  refine ⟨P, Q, U, V, O, hP, hQ, fun _ hx ↦ (hPW hx).1,
    fun _ hx ↦ (hQZ hx).1, hWZ.mono (fun _ hx ↦ (hPW hx).2)
      (fun _ hx ↦ (hQZ hx).2), hUo, hVo, hAU, hBV, hUP, hVQ,
    hPi, hQi, bpB, akn, hOo, hTO, ?_⟩
  intro x hx hfx
  have hUV : (⟨x, hx⟩ : aqs) ∈ U ∪ V := by
    by_contra hn
    exact hfx ⟨⟨x, hx⟩, hn, rfl⟩
  exact hUV.elim (fun h ↦ Or.inl (hUP ⟨⟨x, hx⟩, h, rfl⟩))
    (fun h ↦ Or.inr (hVQ ⟨⟨x, hx⟩, h, rfl⟩))
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem acu5
    {X : Type*} {H T : Set P2} {f g : P2 → X}
    (hH : c8 P2 H (frontier H))
    (hT : c8 P2 T (frontier T)) (hHT : H ⊆ interior T)
    (C : aIt (T \ interior H) (T \ interior H) f g
      (frontier H ∪ frontier T))
    (D : aIt (T \ interior H) (T \ interior H) g f
      (frontier H ∪ frontier T))
    (apy : ∀ x ∈ T \ interior H, ∀ y ∈ T \ interior H, f x = g y →
      (x ∈ frontier H ∪ frontier T ↔ y ∈ frontier H ∪ frontier T))
    (auI : ∀ x ∈ T \ interior H, ∀ y ∈ T \ interior H, f x = g y →
      (x ∈ frontier H ↔ y ∈ frontier H))
    (a : P2) (fO : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H))) ∩ frontier H = {a})
    (fq : ∀ x : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) : Set P2),
      ∃ y : ((T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier H ∪ frontier T)
    (aqe : ∃ i, Disjoint (C.pieces i) (frontier H)) :
    ∃ i j, ∃ D₀ E₀ U₀ V₀ D₁ E₁ U₁ V₁ : Set P2,
      c8 P2 D₀ (U₀ ∪ D.pieces j) ∧
      c8 P2 E₀ (D.pieces j ∪ V₀) ∧
      c8 ℝ U₀ (U₀ ∩ D.pieces j) ∧
      D₀ ∪ E₀ = T ∧ D₀ ∩ E₀ = D.pieces j ∧
      D₀ ∩ frontier T = U₀ ∧ E₀ ∩ frontier T = V₀ ∧
      Disjoint D₀ H ∧ D₀ ⊆ T \ H ∧
      c8 P2 D₁ (U₁ ∪ C.pieces i) ∧
      c8 P2 E₁ (C.pieces i ∪ V₁) ∧
      D₁ ∪ E₁ = T ∧ D₁ ∩ E₁ = C.pieces i ∧ D₁ ∩ frontier T = U₁ ∧
      Disjoint D₁ H ∧ D₁ ⊆ T \ H ∧
      c8 ℝ (D.pieces j) (D.pieces j ∩ (frontier T ∪ frontier H)) ∧
      f '' D.pieces j = g '' C.pieces i ∧
      (∀ x ∈ D₁, g x ∈ f '' (T \ interior H) → x ∈ C.pieces i) ∧
      IsClosed (((T \ interior H) ∩ f ⁻¹' (g '' (T \ interior H))) \ D.pieces j) := by
  classical
  let := C.dtC
  have aBf (i) : C.pieces i ⊆ T \ interior H := fun x hx ↦
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩))).1
  have aBz (j) : D.pieces j ⊆ T \ interior H := fun x hx ↦
    (D.bcY.subset (D.cover.symm.subset (mem_iUnion.mpr ⟨j, hx⟩))).1
  have btb : (⋃ i, C.pieces i) = (T \ interior H) ∩ g ⁻¹' (f '' (T \ interior H)) :=
    C.cover.symm.trans C.bcY
  have ayf := C.acvX fq
  obtain ⟨i, D₁, E₁, U₁, V₁, hD₁, hE₁, _, a8F, c4M, egS, _, _,
    dtI, gZk, ajC⟩ := acvQ hH hT hHT
      C.pieces aBf C.disjoint ayf a (btb ▸ fO) aqe
  obtain ⟨c, hc⟩ := C.gR5 D
  let j := c.symm i
  have aar : f '' D.pieces j = g '' C.pieces i := by
    rw [hc]
    simp only [j, c.apply_symm_apply]
  have f7G : C.pieces i ⊆ D₁ := subset_union_right.trans hD₁.1
  have acvY : Disjoint (C.pieces i) (frontier H) :=
    dtI.mono f7G hH.1
  have nfO : Disjoint (D.pieces j) (frontier H) := by
    refine disjoint_left.mpr fun x hx hxH ↦ ?_
    obtain ⟨y, hy, hyx⟩ := aar.subset ⟨x, hx, rfl⟩
    exact disjoint_left.mp acvY hy
      ((auI x (aBz j hx) y (aBf i hy) hyx.symm).mp hxH)
  have ee5 : c8 ℝ (D.pieces j)
      (D.pieces j ∩ (frontier H ∪ frontier T)) := by
    rcases D.models j with hj | ⟨_, _, _, _, _, acvZ⟩
    · exact hj
    · obtain ⟨u, v, _, huv⟩ := (ayf i).brT
      have hu := huv.superset (show u ∈ ({u, v} : Set P2) from Or.inl rfl)
      obtain ⟨x, hx, hxu⟩ := aar.superset ⟨u, hu.1, rfl⟩
      exact (disjoint_left.mp acvZ hx
        ((apy x (aBz j hx) u (aBf i hu.1) hxu).mpr hu.2)).elim
  obtain ⟨u, v, huv, rP⟩ := ee5.brT
  have hu : u ∈ frontier T := by
    have hh := rP.superset (show u ∈ ({u, v} : Set P2) from Or.inl rfl)
    exact hh.2.resolve_left (fun hq ↦ disjoint_left.mp nfO hh.1 hq)
  have hv : v ∈ frontier T := by
    have hh := rP.superset (show v ∈ ({u, v} : Set P2) from Or.inr rfl)
    exact hh.2.resolve_left (fun hq ↦ disjoint_left.mp nfO hh.1 hq)
  have kZ : D.pieces j \ {u, v} ⊆ interior T := by
    rw [hT.aYn rfl]
    exact fun x hx ↦ ⟨(aBz j hx.1).1,
      fun hq ↦ hx.2 (rP.subset ⟨hx.1, Or.inr hq⟩)⟩
  have hDH : Disjoint (D.pieces j) H := by
    refine disjoint_left.mpr fun x hx hxH ↦ ?_
    exact disjoint_left.mp nfO hx ⟨subset_closure hxH, (aBz j hx).2⟩
  have hW : c8 ℝ (D.pieces j) {u, v} := rP ▸ ee5
  obtain ⟨D₀, E₀, U₀, V₀, hU₀, _, _, _, hD₀, hE₀, a5N, cLX,
    cww, i2I, _, dIo, ksr, _⟩ :=
    rA6 hH hT hHT hW huv hu hv kZ hDH
  have nfM : U₀ ∩ D.pieces j = {u, v} := by
    apply Subset.antisymm
    · exact fun x hx ↦ rP.subset ⟨hx.2, Or.inr (cww.superset hx.1).2⟩
    · exact fun x hx ↦ ⟨hU₀.1 hx, hW.1 hx⟩
  refine ⟨i, j, D₀, E₀, U₀, V₀, D₁, E₁, U₁, V₁, hD₀, hE₀, nfM.symm ▸ hU₀,
    a5N, cLX, cww, i2I, dIo, ksr, hD₁, hE₁, a8F, c4M,
    egS, dtI, gZk, ?_, aar, ?_, D.gSn j⟩
  · simpa only [union_comm] using ee5
  · intro x hx hgx
    exact ajC.subset ⟨hx, btb.superset ⟨⟨(gZk hx).1,
      fun hin ↦ (gZk hx).2 (interior_subset hin)⟩, hgx⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Q₀" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Q₁" => Set.ofPred (fun x : P2 => depth 8 x = 1)
local notation "Rim" => Q₀ ∪ Q₁
theorem acpB
    {κ : Type*} [Finite κ] (pieces : κ → Set P2)
    (hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)))
    (hsub : ∀ i, pieces i ⊆ {x : P2 | -1 ≤ depth 8 x ∧ depth 8 x ≤ 1})
    (ayf : ∀ i, c8 ℝ (pieces i) (pieces i ∩ Rim) ∨
      ∃ (n : ℕ) (P : Polygon P2 (n + 3)), Function.Injective P ∧
        P.vH ∧ P.boundary ℝ = pieces i ∧ Disjoint (pieces i) Rim)
    (a : P2) (fO : (⋃ i, pieces i) ∩ Q₀ = {a})
    (agL : ∃ i, Disjoint (pieces i) Rim) :
    ∃ (i : κ) (n : ℕ) (P : Polygon P2 (n + 3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = pieces i ∧
      c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      closure P.inside ⊆ {x : P2 | -1 < depth 8 x ∧ depth 8 x < 1} ∧
      closure P.inside ∩ (⋃ j, pieces j) = P.boundary ℝ ∧
      Disjoint P.inside (⋃ j, pieces j) := by
  classical
  have hQ : Disjoint Q₀ Q₁ := disjoint_left.mpr fun x hx hy => by
    change depth 8 x = -1 at hx
    change depth 8 x = 1 at hy
    linarith
  obtain ⟨s,b,ha,hb,hab,hs,iY6,hs₀,hs₁,_,_⟩ :=
    neJ pieces Q₀ Q₁ a hQ hdis fO ayf
  let C := {i : κ // Disjoint (pieces i) Rim}
  let A := {i : κ // ¬ Disjoint (pieces i) Rim}
  have : Nonempty C := by
    obtain ⟨i,hi⟩ := agL
    exact ⟨⟨i,hi⟩⟩
  have a8Y (i : C) : ∃ (n : ℕ) (P : Polygon P2 (n + 3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = pieces i := by
    rcases ayf i with hi | ⟨n,P,hPi,hP,hPb,_⟩
    · obtain ⟨u,v,_,huv⟩ := hi.brT
      have hu := huv.symm.subset (show u ∈ ({u,v} : Set P2) from Or.inl rfl)
      exact (disjoint_left.mp i.property hu.1 hu.2).elim
    · exact ⟨n,P,hPi,hP,hPb⟩
  choose n P hPi hP hPb using a8Y
  have acpC (i : C) (x : P2) (hx : x ∈ (P i).boundary ℝ) :
      -1 < depth 8 x ∧ depth 8 x < 1 := by
    have hxi := (hPb i).subset hx
    have hxB := hsub i hxi
    refine ⟨lt_of_le_of_ne hxB.1 ?_,lt_of_le_of_ne hxB.2 ?_⟩
    · intro hh
      exact disjoint_left.mp i.property hxi (Or.inl hh.symm)
    · intro hh
      exact disjoint_left.mp i.property hxi (Or.inr hh)
  have acpD : Pairwise (fun i j : C =>
      Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) := by
    intro i j hij
    rw [hPb i,hPb j]
    exact hdis (fun hh => hij (Subtype.ext hh))
  have hsc (i : C) : Disjoint (pieces s) ((P i).boundary ℝ) := by
    rw [hPb i]
    apply hdis
    intro hsi
    have has : a ∈ pieces s := hs.1 (Or.inl rfl)
    exact disjoint_left.mp i.property (hsi ▸ has) (Or.inl ha)
  have awT (i : A) : c8 ℝ (pieces i) (pieces i ∩ Rim) := by
    rcases ayf i with hi | ⟨_,_,_,_,_,hi⟩
    · exact hi
    · exact (i.property hi).elim
  have acpE (i : A) : (pieces i ∩ Rim).Nonempty := by
    obtain ⟨u,v,_,huv⟩ := (awT i).brT
    exact ⟨u,huv.symm.subset (Or.inl rfl)⟩
  have hac (i : A) (j : C) : Disjoint (pieces i) ((P j).boundary ℝ) := by
    rw [hPb j]
    apply hdis
    intro hij
    exact i.property (hij.symm ▸ j.property)
  obtain ⟨i,hball,lU,_,_,hinter,kO⟩ :=
    acpz n P hP hPi acpC acpD
      hs.isConnected.2 hsc ⟨a,hs.1 (Or.inl rfl),ha⟩ ⟨b,hs.1 (Or.inr rfl),hb⟩
      (fun i : A => pieces i) (fun i => (awT i).isConnected.2) acpE hac
  have hunion : (⋃ i : A, pieces i) ∪ (⋃ i : C, (P i).boundary ℝ) = ⋃ i, pieces i := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i,hi⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i,(hPb i).subset hi⟩
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hc : Disjoint (pieces i) Rim
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hc⟩,(hPb ⟨i,hc⟩).symm.subset hi⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hc⟩,hi⟩)
  exact ⟨i,n i,P i,hPi i,hP i,hPb i,hball,lU,
    hunion ▸ hinter,hunion ▸ kO⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "E" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aes.actn
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qa X V3} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) :
    ∃ (F : X ≃ₜ X) (K : Set X),
      Qe K ∧ K ⊆ U ∧ EqOn F id Kᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      F ⁻¹' T = T ∧ y ∉ F '' S ∧
      ∀ (R : Set X) (A : Set (ℝ × ℝ)),
        (∀ z ∈ C.coordinates.source,
          C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ A) → F ⁻¹' R = R := by
  let Q := (C.chart.trans C.coordinates).symm
  have hyQ : y ∈ Q.target := ⟨C.a3y, C.bnt⟩
  have hQy : Q.symm y = 0 := C.center_zero
  have bPz : (0 : E) ∈ Q.source := hQy ▸ Q.map_target hyQ
  have hQzero : Q 0 = y := by rw [← hQy, Q.right_inv hyQ]
  let O : Set E := Q.source ∩ Q ⁻¹' U
  have hO : IsOpen O := Q.isOpen_inter_preimage hU
  have dgP : (0 : E) ∈ O := ⟨bPz, by change Q 0 ∈ U; rw [hQzero]; exact hyU⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO 0 dgP
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have rAr : closedBall (0 : E) r ⊆ O := by
    intro z hz
    apply hεO
    exact (mem_closedBall.mp hz).trans_lt (half_lt_self hε)
  have eEO := rAr.trans inter_subset_left
  obtain ⟨H, apQ, d0H, fO, _, kO⟩ :=
    bh9.actc (r := r)
      (c := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  obtain ⟨F, hFQ, bQx⟩ :=
    Q.efT H (isCompact_closedBall _ _) eEO d0H
  have yI (i j : ι) : (e i).symm.trans
      (F.toOpenPartialHomeomorph.trans (e j)) ∈ jz V3 := by
    apply bh9.rAo Q (e i).symm (e j).symm H F
      (isCompact_closedBall _ _) eEO d0H hFQ bQx apQ
    · have h := ((aTW V3 _).mp (C.compatible i)).1
      simpa only [Q, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_source, preimage_inter, preimage_comp, inter_assoc,
        Function.comp_assoc] using C.bwO.comp h
    · have h := ((aTW V3 _).mp
        ((jz V3).symm (C.compatible j))).1
      simpa only [Q, OpenPartialHomeomorph.symm_symm,
        OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        preimage_inter, preimage_comp, inter_assoc,
        Function.comp_assoc] using h.comp C.bQR
    · exact he i j
  have bs7 (R : Set X) (A : Set (ℝ × ℝ))
      (hR : ∀ z ∈ C.coordinates.source,
        C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ A) : F ⁻¹' R = R := by
    apply Q.iUD H F eEO d0H hFQ bQx
      (B := {p : E | p.1 ∈ A})
    · intro p hp
      have hpc : p ∈ C.coordinates.target := hp.1
      have hsrc := C.coordinates.map_target hpc
      change C.chart.symm (C.coordinates.symm p) ∈ R ↔ p.1 ∈ A
      simpa only [C.coordinates.right_inv hpc] using hR _ hsrc
    · intro p
      change (H p).1 ∈ A ↔ p.1 ∈ A
      rw [fO]
  refine ⟨F, Q '' closedBall (0 : E) r,
    (isCompact_closedBall _ _).image_of_continuousOn (Q.continuousOn.mono eEO),
    ?_, bQx, yI, ?_, ?_, ?_, bs7⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (rAr hz).2
  · intro i j
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using
      (jz V3).symm (yI j i)
  · exact bs7 T {p : ℝ × ℝ | p.1 = 0 ∧ (b = true → 0 ≤ p.2)}
      C.bpz
  · rintro ⟨x, hxS, hxy⟩
    have hxQ : x ∈ Q.target := by
      by_contra hn
      have hxK : x ∉ Q '' closedBall (0 : E) r := by
        rintro ⟨z, hz, rfl⟩
        exact hn (Q.map_source (eEO hz))
      have hxeq : x = y := (bQx hxK).symm.trans hxy
      exact hn (hxeq.symm ▸ hyQ)
    have gZh : (Q.symm x).2 = 0 := by
      have hsrc : C.chart x ∈ C.coordinates.source := hxQ.2
      have hs := (C.bnu _ hsrc).mp
        (by simpa only [C.chart.left_inv hxQ.1] using hxS)
      exact hs.1
    have hHxQ : H (Q.symm x) ∈ Q.source := by
      by_contra hn
      have hout : H (Q.symm x) ∉ closedBall (0 : E) r := fun h => hn (eEO h)
      have heq : H (Q.symm x) = Q.symm x := H.injective (d0H hout)
      exact hn (heq.symm ▸ Q.map_target hxQ)
    have a92 : H (Q.symm x) = 0 := by
      apply Q.injOn hHxQ bPz
      exact (hFQ hxQ).symm.trans (hxy.trans hQzero.symm)
    exact disjoint_left.mp kO ⟨Q.symm x, gZh, a92⟩
      ⟨rfl, mem_ball_self hr⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 4 : ℝ)) (1 / 4)
theorem ach3 {a : ℝ} (ha : 0 < a) (q : E → E)
    (hq : fF q (Q ×ˢ Icc (-a) a))
    (hqi : InjOn q (Q ×ˢ Icc (-a) a))
    (hqm : MapsTo q (Q ×ˢ Icc (-a) a)
      (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hqc : ∀ z ∈ Q, q (z, 0) = (z, 0))
    (hopen : IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
      (q '' (Q ×ˢ Ioo (-a) a)))) :
    ∃ f : E → E, fF f (D ×ˢ I) ∧ InjOn f (D ×ˢ I) ∧
      MapsTo f (D ×ˢ I) (D ×ˢ Ioo (-1 : ℝ) 1) ∧
      (∀ z ∈ D ×ˢ I, (f z).1 ∈ Q ↔ z.1 ∈ Q) ∧
      (∀ z ∈ Q, ∀ t ∈ I, f (z, t) = q (z, a * t)) ∧
      (∀ z ∈ D, f (z, 0) = (z, 0)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : (D ×ˢ I : Set E) → E) ⁻¹'
          (f '' (D ×ˢ Ioo (-v) v))) := by
  obtain ⟨hB, hBi, hBm, hBc, hBo⟩ := ab04 ha q hq hqi hqm hqc hopen
  obtain ⟨g, hg, hgi, hgm, hgb, hgl, hgc, hgo⟩ :=
    ach8 (q ∘ e4W a) hB hBi hBm hBc hBo
  let r : E →ᴬ[ℝ] E :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((1 / 4 : ℝ) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have aLk : MapsTo r (D ×ˢ I) (D ×ˢ J) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change -(1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * z.2 ∧ (1 / 4 : ℝ) * z.2 ≤ 1 / 4
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hri : Function.Injective r := by
    intro z w hzw
    have fO := congrArg (fun x : E => x.1) hzw
    have kJ := congrArg (fun x : E => x.2) hzw
    change z.1 = w.1 at fO
    change (1 / 4 : ℝ) * z.2 = (1 / 4 : ℝ) * w.2 at kJ
    exact Prod.ext fO (by linarith)
  obtain ⟨K, hK, hKS⟩ := gYT
  have hr : fF r (D ×ˢ I) :=
    ⟨K, hK, hKS, K.wY r⟩
  refine ⟨g ∘ r, hg.comp hr aLk, fun z hz w hw hzw =>
    hri (hgi (aLk hz) (aLk hw) hzw), hgm.comp aLk,
    fun z hz => hgb (r z) (aLk hz), ?_, ?_, ?_⟩
  · intro z hz t ht
    have aiw : (1 / 4 : ℝ) * t ∈ J :=
      (@aLk (z, t) ⟨sphere_subset_closedBall hz, ht⟩).2
    change g (z, (1 / 4 : ℝ) * t) = q (z, a * t)
    rw [hgl z hz _ aiw]
    change q (z, 4 * a * ((1 / 4 : ℝ) * t)) = q (z, a * t)
    have htime : 4 * a * ((1 / 4 : ℝ) * t) = a * t := by ring
    rw [htime]
  · intro z hz
    change g (z, (1 / 4 : ℝ) * 0) = (z, 0)
    rw [mul_zero]
    exact hgc z hz
  · intro v hv cbM
    have aNN : r '' (D ×ˢ Ioo (-v) v) = D ×ˢ Ioo (-(v / 4)) (v / 4) := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨hz.1, ?_⟩
        change -(v / 4) < (1 / 4 : ℝ) * z.2 ∧ (1 / 4 : ℝ) * z.2 < v / 4
        constructor <;> linarith [hz.2.1, hz.2.2]
      · intro z hz
        refine ⟨(z.1, 4 * z.2), ⟨hz.1, ?_⟩, ?_⟩
        · constructor <;> linarith [hz.2.1, hz.2.2]
        · change (z.1, (1 / 4 : ℝ) * (4 * z.2)) = z
          exact Prod.ext rfl (by ring)
    rw [Set.image_comp, aNN]
    exact hgo (v / 4) (by positivity) (by linarith)
end PoincareMT.aY
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
noncomputable def ngV (P : Qg K.vertices)
    (hP : P ≤ K.lJ.pZ) :
    P.bHc ↪g K.aaB.lJ.pZ :=
  (K.lJ.q8m P hP).trans
    K.cME.toEmbedding
noncomputable def aT4 (P : Qg K.vertices)
    (hP : P ≤ K.lJ.pZ) : Set K.aaB.vertices :=
  Set.range (ngV K P hP)
noncomputable def cdB (v : K.vertices) :
    K.aaB.vertices :=
  K.cME ⟨{v}, K.lJ.singleton_mem v⟩
noncomputable def aRC
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
    K.aaB.vertices :=
  K.cME ⟨e.val, e.property.1⟩
theorem i3e
    (P : Qg K.vertices) (hP : P ≤ K.lJ.pZ)
    (v : K.vertices) : cdB K v ∈ aT4 K P hP :=
  ⟨Sum.inl v, rfl⟩
theorem ks6
    (P : Qg K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e) :
    aRC K e ∉ aT4 K P hP := by
  rintro ⟨x, hx⟩
  have hx' : K.lJ.cMF P hP x = ⟨e.val, e.property.1⟩ :=
    K.cME.injective hx
  have hmem : (⟨e.val, e.property.1⟩ : K.lJ.faces) ∈
      Set.range (K.lJ.cMF P hP) := ⟨x, hx'⟩
  rcases (K.lJ.q8j P hP _).mp hmem with
    hcard | ⟨f, hf, hef⟩
  · have hc := e.property.2
    change e.val.card = 1 at hcard
    omega
  · exact he ((Subtype.ext hef : e = f).symm ▸ hf)
theorem fyT
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val) :
    K.aaB.lJ.pZ.Adj
      (cdB K v) (aRC K e) := by
  apply K.cME.map_rel_iff.mpr
  apply (K.lJ.toPreAbstractSimplicialComplex.kkn
    ⟨{v}, K.lJ.singleton_mem v⟩ ⟨e.val, e.property.1⟩ ?_).mpr
  · exact Finset.singleton_subset_iff.mpr hv
  · change ({v} : Finset K.vertices).card < e.val.card
    rw [Finset.card_singleton, e.property.2]
    omega
theorem acCm [Fintype K.vertices]
    [Fintype K.aaB.faces]
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (P : Qg K.vertices) (hP : P ≤ K.lJ.pZ)
    (duN : P.IsTree) :
    c8 (ℝ × ℝ)
      (K.aaB.aH1 (aT4 K P hP))
      (K.aaB.bez (aT4 K P hP)) := by
  classical
  have hfinite : (aT4 K P hP).Finite :=
    Set.finite_range (ngV K P hP)
  let S := hfinite.toFinset
  have hS : (S : Set K.aaB.vertices) = aT4 K P hP :=
    hfinite.coe_toFinset
  have htree : (K.aaB.lJ.pZ.induce
      (S : Set K.aaB.vertices)).IsTree := by
    rw [hS]
    exact (SimpleGraph.Embedding.isoInduceRange (ngV K P hP)).isTree_iff.mp
      (SimpleGraph.IsTree.bHc P duN)
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, ht⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have cjc : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, hst⟩
  have hball := K.aaB.kh5
    (K.eCS cjc)
    (K.fuY hbound k9)
    (fun p hp => K.khN cjc
      (fun q hq => by simpa only [K.aYo] using abz q hq) hp)
    S htree
  rwa [hS] at hball
noncomputable def cdC [Fintype K.aaB.faces]
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) : Set E :=
  (K.aaB.m6
    {(cdB K v).val, (aRC K e).val}).space
theorem acCn [Fintype K.aaB.faces]
    (P : Qg K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e)
    (v : K.vertices) :
    cdC K e v ⊆
      K.aaB.bez (aT4 K P hP) := by
  unfold cdC
  convert PoincareMT.aY.rCO
    (K := K.aaB)
    (p := cdB K v) (q := aRC K e)
    (i3e K P hP v)
    (ks6 K P hP e he) using 1
  congr 2
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
theorem ks7 [Fintype K.aaB.faces]
    (s t : K.lJ.faces) (hne : s ≠ t) (hcard : s.val.card = t.val.card) :
    Disjoint
      (K.aaB.m6 {(K.cME s).val}).space
      (K.aaB.m6 {(K.cME t).val}).space := by
  let p := K.cME s
  let q := K.cME t
  have hpq : p ≠ q := fun h ↦ hne (K.cME.injective h)
  have hnot : ({p.val, q.val} : Finset E) ∉ K.aaB.faces := by
    intro hf
    have hadj : K.aaB.lJ.pZ.Adj p q := by
      refine ⟨hpq, ?_⟩
      change (({p, q} : Finset K.aaB.vertices).map
        (Function.Embedding.subtype _)) ∈ K.aaB.faces
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using hf
    exact K.lJ.toPreAbstractSimplicialComplex.iUw
      s t hcard (K.cME.map_rel_iff.mp hadj)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxy := (K.aaB.c47 p.val q.val).subset ⟨hx, hy⟩
  rw [K.aaB.bh1
    (Finset.insert_nonempty _ _) hnot] at hxy
  exact hxy
theorem ngW [Fintype K.aaB.faces]
    (e f : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v w : K.vertices) (hne : e ≠ f ∨ v ≠ w) :
    Disjoint (cdC K e v) (cdC K f w) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' := (K.aaB.c47
    (cdB K v).val (aRC K e).val).symm.subset hx
  have hy' := (K.aaB.c47
    (cdB K w).val (aRC K f).val).symm.subset hy
  rcases hne with hef | hvw
  · have hn : (⟨e.val, e.property.1⟩ : K.lJ.faces) ≠ ⟨f.val, f.property.1⟩ :=
      fun h ↦ hef (Subtype.ext (congrArg (fun z : K.lJ.faces ↦ z.val) h))
    exact Set.disjoint_left.mp (ks7 K _ _ hn
      (e.property.2.trans f.property.2.symm)) hx'.2 hy'.2
  · have hn : (⟨{v}, K.lJ.singleton_mem v⟩ : K.lJ.faces) ≠
        ⟨{w}, K.lJ.singleton_mem w⟩ :=
      fun h ↦ hvw (Finset.singleton_injective (congrArg Subtype.val h))
    exact Set.disjoint_left.mp (ks7 K _ _ hn
      (by simp only [Finset.card_singleton])) hx'.1 hy'.1
noncomputable def aK5
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) (v : K.vertices) : E :=
  ({(cdB K v).val, (aRC K e).val} : Finset E).centroid ℝ id
theorem eES [Fintype K.aaB.faces]
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val) :
    aK5 K e v ∈ cdC K e v := by
  have hadj := fyT K e v hv
  have n8 : ({(cdB K v).val, (aRC K e).val} : Finset E) ∈
      K.aaB.faces := by
    have hf := hadj.2
    change (({cdB K v, aRC K e} :
      Finset K.aaB.vertices).map (Function.Embedding.subtype _)) ∈
      K.aaB.faces at hf
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using hf
  exact (K.aaB.m6 _).vertices_subset_space
    (K.aaB.blJ n8)
theorem ngX [Fintype K.aaB.faces]
    (P : Qg K.vertices) (hP : P ≤ K.lJ.pZ)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e)
    (v : K.vertices) (hv : v ∈ e.val) :
    aK5 K e v ∈
      K.aaB.bez (aT4 K P hP) :=
  acCn K P hP e he v (eES K e v hv)
theorem i3f [Fintype K.aaB.faces]
    (e f : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v w : K.vertices) (hv : v ∈ e.val) (hw : w ∈ f.val)
    (hne : e ≠ f ∨ v ≠ w) : aK5 K e v ≠ aK5 K f w := by
  intro h
  exact Set.disjoint_left.mp (ngW K e f v w hne)
    (eES K e v hv) (h ▸ eES K f w hw)
end PoincareMT.aY.ash
end
section
open Set Topology Geometry
namespace PoincareMT.aY.aqa
variable (p : ℝ) [Fact (0 < p)]
def aMN : Set (ℝ × ℝ) := Icc (0 : ℝ) p ×ˢ Icc (0 : ℝ) p
def ks3 : Square p ≃ₜ (aMN p) :=
  { toFun := fun z => ⟨(z.1, z.2), z.1.property, z.2.property⟩
    invFun := fun z =>
      (⟨z.1.1, z.2.1.1, z.2.1.2⟩, ⟨z.1.2, z.2.2.1, z.2.2.2⟩)
    left_inv := by
      intro z
      rfl
    right_inv := by
      intro z
      apply Subtype.ext
      rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
structure aGT {E : Type*} [Qb E] [Qd ℝ E]
    (K : SimplicialComplex ℝ E) where
  map : C(Square p, K.space)
  surjective : Function.Surjective map
  fibers : ∀ z w, map z = map w ↔ Relation.EqvGen (dvv p) z w
  d0s :
      ∃ F : (ℝ × ℝ) → E,
      fF F (aMN p) ∧
        ∀ z : Square p, F (z.1, z.2) = (map z : E)
noncomputable def aGT.acBG
    {E : Type*} [Qb E] [Qd ℝ E]
    {K : SimplicialComplex ℝ E}
    (f : C(Square p, K.space))
    (geF : Function.Surjective f)
    (kH : ∀ (i : Fin 2) (t : Icc (0 : ℝ) p),
      f (ag3 p i false t) = f (ag3 p i true t))
    (ngN : ∀ z w, f z = f w → projection p z = projection p w)
    (hfpa : ∃ F : (ℝ × ℝ) → E,
      fF F (aMN p) ∧
        ∀ z : Square p, F (z.1, z.2) = (f z : E)) :
    aGT p K := by
  have hpair : ∀ z w : Square p, dvv p z w → f z = f w := by
    intro z w hzw
    rcases hzw with ⟨hz, hw, ht⟩ | ⟨hz, hw, hs⟩
    · have hz' : z = ag3 p 1 false z.2 := by
        apply Prod.ext
        · apply Subtype.ext
          exact hz
        · rfl
      have hw' : w = ag3 p 1 true z.2 := by
        apply Prod.ext
        · apply Subtype.ext
          exact hw
        · exact ht.symm
      rw [hz', hw']
      exact kH 1 z.2
    · have hz' : z = ag3 p 0 false z.1 := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact hz
      have hw' : w = ag3 p 0 true z.1 := by
        apply Prod.ext
        · exact hs.symm
        · apply Subtype.ext
          exact hw
      rw [hz', hw']
      exact kH 0 z.1
  have abD : ∀ z w : Square p,
      f z = f w ↔ Relation.EqvGen (dvv p) z w := by
    intro z w
    constructor
    · intro hzw
      exact (eED p).mp (ngN z w hzw)
    · intro hzw
      induction hzw with
      | rel z w h => exact hpair z w h
      | refl z => rfl
      | symm z w h ih => exact ih.symm
      | trans z w v hzw hwv ndf ndg => exact ndf.trans ndg
  refine { map := f, surjective := geF, fibers := abD, d0s := ?_ }
  exact hfpa
noncomputable def aGT.acBI
    {E : Type*} [Qb E] [Qd ℝ E]
    {K : SimplicialComplex ℝ E}
    (f : C(Square p, K.space))
    (F : (ℝ × ℝ) → E)
    (hF : fF F (aMN p))
    (hvalue : ∀ z : Square p, F (z.1, z.2) = (f z : E))
    (geF : Function.Surjective f)
    (kH : ∀ (i : Fin 2) (t : Icc (0 : ℝ) p),
      F ((ag3 p i false t).1, (ag3 p i false t).2) =
        F ((ag3 p i true t).1, (ag3 p i true t).2))
    (ngN : ∀ z w : Square p,
      F (z.1, z.2) = F (w.1, w.2) → projection p z = projection p w) :
    aGT p K := by
  apply aGT.acBG (p := p) f geF
  · intro i t
    apply Subtype.ext
    calc
      (f (ag3 p i false t) : E) =
          F ((ag3 p i false t).1, (ag3 p i false t).2) :=
        (hvalue (ag3 p i false t)).symm
      _ = F ((ag3 p i true t).1, (ag3 p i true t).2) := kH i t
      _ = (f (ag3 p i true t) : E) := hvalue (ag3 p i true t)
  · intro z w hzw
    apply ngN z w
    calc
      F (z.1, z.2) = (f z : E) := hvalue z
      _ = (f w : E) := congrArg Subtype.val hzw
      _ = F (w.1, w.2) := (hvalue w).symm
  · exact ⟨F, hF, hvalue⟩
noncomputable def aGT.acuv
    {E : Type*} [Qb E] [Qd ℝ E]
    {K : SimplicialComplex ℝ E}
    (h : (Qj p × Qj p) ≃ₜ K.space)
    (u : ℝ × ℝ → E)
    (hu : fF u (aMN p))
    (hvalue : ∀ z : Square p, u (z.1, z.2) = (h (projection p z) : E)) :
    aGT p K := by
  let map : C(Square p, K.space) :=
    ⟨fun z => h (projection p z), h.continuous.comp (projection p).continuous⟩
  have hsurj : Function.Surjective map := by
    intro y
    obtain ⟨z, hz⟩ := e5f p (h.symm y)
    refine ⟨z, ?_⟩
    apply Subtype.ext
    dsimp [map]
    rw [hz, h.apply_symm_apply]
  have abD (z w : Square p) :
      map z = map w ↔ Relation.EqvGen (dvv p) z w := by
    change h (projection p z) = h (projection p w) ↔ _
    rw [h.injective.eq_iff, eED p]
  refine { map := map, surjective := hsurj, fibers := abD, d0s := ?_ }
  refine ⟨u, hu, ?_⟩
  intro z
  exact hvalue z
theorem ncd
    {E : Type*} [Qb E] [Qd ℝ E]
    {K : SimplicialComplex ℝ E} (M : aGT p K) :
    ∃ h : (Qj p × Qj p) ≃ₜ K.space,
      ∀ z, h (projection p z) = M.map z := by
  exact rwA p M.map M.surjective M.fibers
end PoincareMT.aY.aqa
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
open Classical
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem rCS
    {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
    [Fintype K.aaB.faces]
    (P : Qg K.vertices)
    (D : Qg (PreAbstractSimplicialComplex.afK.Triangle
      K.lJ.toPreAbstractSimplicialComplex))
    (hD : D ≤ ayq
      K.lJ.toPreAbstractSimplicialComplex P)
    (r : (ayq
      K.lJ.toPreAbstractSimplicialComplex P).bHc ↪g
      K.aaB.lJ.pZ)
    {S : Set K.aaB.vertices}
    (hS : S = Set.range
      ((PoincareMT.aY.ks2 K.lJ P D hD).trans r))
    (s : (ayq
      K.lJ.toPreAbstractSimplicialComplex P).edgeSet)
    (hs : s.val ∉ D.edgeSet) :
    r (Sum.inr s) ∉ S := by
  rw [hS]
  rintro ⟨x, hx⟩
  have hEq := r.injective hx.symm
  rcases x with x | x
  · cases hEq
  · change Sum.inr s = Sum.inr
      (⟨x.val, SimpleGraph.edgeSet_mono hD x.property⟩ :
        (ayq
          K.lJ.toPreAbstractSimplicialComplex P).edgeSet) at hEq
    have hsub : s = ⟨x.val, SimpleGraph.edgeSet_mono hD x.property⟩ :=
      Sum.inr.inj hEq
    apply hs
    rw [congrArg Subtype.val hsub]
    exact x.property
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
def ejT (side : Bool) : Set P2 :=
  {x | x ∈ Ann ∧ if side then 0 ≤ depth 8 x else depth 8 x ≤ 0}
theorem ace4 (side : Bool) :
    ∃ A : Ann ≃ₜ ejT side, A.f8 ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * 8)) (u : Icc (-1 : ℝ) 1),
        (A ⟨aen 8 (by norm_num) ((s : Circle), u),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ u⟩ : P2) =
          aen 8 (by norm_num) ((s : Circle), ((u : ℝ) + if side then 1 else -1) / 2)) ∧
      ∀ x : Ann, depth 8 (A x : P2) = (depth 8 (x : P2) + if side then 1 else -1) / 2 := by
  classical
  let a : P2 →ᴬ[ℝ] P2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((2 : ℝ)⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ P2 (if side then 1 else -1)))
  have ha (x : P2) : a x = (x.1, (x.2 + if side then 1 else -1) / 2) := by
    apply Prod.ext
    · rfl
    · change (2 : ℝ)⁻¹ * (x.2 + if side then 1 else -1) = _
      ring
  have hau {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
      (u + if side then 1 else -1) / 2 ∈ Icc (-1 : ℝ) 1 := by
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [hu.1, hu.2]
  have hw := cpr
    (L := (8 : ℝ)) (d := 1) (by norm_num) (by norm_num)
  have e47 := hw
  obtain ⟨K, hK, hKs, _⟩ := e47
  have a3w : fF a (rectangle (4 * 8) 1) :=
    ⟨K, hK, hKs, K.wY a⟩
  let f : P2 → P2 := aRz 8 ∘ a
  have hf : fF f (rectangle (4 * 8) 1) :=
    hw.comp a3w (by intro x hx; rw [ha]; exact ⟨hx.1, hau hx.2⟩)
  have hval (x : P2) (hx : x ∈ rectangle (4 * 8) 1) :
      f x = aen 8 (by norm_num)
        ((x.1 : Circle), (x.2 + if side then 1 else -1) / 2) := by
    change aRz 8 (a x) = _
    rw [ha]
    exact (bBr (by norm_num)
      (by have hh := abs_le.mpr (hau hx.2); linarith) hx.1).symm
  have abD (x : P2) (hx : x ∈ rectangle (4 * 8) 1)
      (y : P2) (hy : y ∈ rectangle (4 * 8) 1) :
      f x = f y ↔ x.2 = y.2 ∧ (x.1 : Circle) = (y.1 : Circle) := by
    rw [hval x hx, hval y hy]
    constructor
    · intro h
      have hh := cVJ (L := (8 : ℝ)) (d := 1)
        (by norm_num) (by norm_num)
        (a₁ := ((x.1 : Circle), ⟨_, hau hx.2⟩))
        (a₂ := ((y.1 : Circle), ⟨_, hau hy.2⟩)) h
      refine ⟨?_, congrArg Prod.fst hh⟩
      have hv := congrArg (fun z : Circle × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) hh
      dsimp only at hv
      linarith
    · rintro ⟨hu, hs⟩
      rw [hu, hs]
  obtain ⟨A, hA, _, hAv, hAp⟩ :=
    _root_.dO.df9
      (L := 8) (d := 1) (by norm_num) (by norm_num) f hf abD
  have crD (x : P2) (hx : x ∈ rectangle (4 * 8) 1) :
      depth 8 (f x) = (x.2 + if side then 1 else -1) / 2 := by
    rw [hval x hx]
    exact bpu (by norm_num)
      (by have hh := abs_le.mpr (hau hx.2); linarith) _
  have himage : f '' rectangle (4 * 8) 1 = ejT side := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨arO.mpr ?_, ?_⟩
      · rw [crD x hx]
        exact hau hx.2
      · rw [crD x hx]
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          linarith [hx.2.1, hx.2.2]
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := a4R
        (L := (8 : ℝ)) (d := 1) (by norm_num) (by norm_num) ⟨x, hx.1⟩
      let u := 2 * depth 8 x - if side then 1 else -1
      have hu : u ∈ Icc (-1 : ℝ) 1 := by
        have hd := arO.mp hx.1
        cases side <;> simp only [ejT, mem_ofPred_eq,
          Bool.false_eq_true, ↓reduceIte] at hx <;>
          dsimp [u] <;> constructor <;> linarith [hd.1, hd.2, hx.2]
      refine ⟨(s, u), ⟨hs, hu⟩, ?_⟩
      rw [hval _ ⟨hs, hu⟩, show (u + if side then 1 else -1) / 2 = depth 8 x by dsimp [u]; ring]
      exact hxs.symm
  refine ⟨A.trans (Homeomorph.setCongr himage), hA.setCongr rfl himage, ?_, ?_⟩
  · intro s hs u
    exact (hAv s hs u).trans (hval _ ⟨hs, u.property⟩)
  · intro x
    obtain ⟨s, hs, hxs⟩ := a4R
      (L := (8 : ℝ)) (d := 1) (by norm_num) (by norm_num) x
    change depth 8 (A x : P2) = _
    rw [hAp x s hs hxs]
    exact crD _ ⟨hs, arO.mp x.property⟩
theorem kqZ : ejT false ∪ ejT true = Ann := by
  ext x
  simp only [ejT, mem_union, mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro hx
    exact (le_total (depth 8 x) 0).elim (fun h => Or.inl ⟨hx, h⟩)
      (fun h => Or.inr ⟨hx, h⟩)
theorem rvC (side : Bool) :
    ∃ A : Ann ≃ₜ ejT side, A.f8 ∧
      (∀ x : Ann, depth 8 (A x : P2) =
        (depth 8 (x : P2) + if side then 1 else -1) / 2) ∧
      (∀ z : Circle, (A (ab3 false z) : P2) =
        if side then aU1 z else ab3 false z) ∧
      ∀ z : Circle, (A (ab3 true z) : P2) =
        if side then ab3 true z else aU1 z := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨A, hA, hval, ahb⟩ := ace4 side
  refine ⟨A, hA, ahb, ?_, ?_⟩
  all_goals
    intro z
    let s := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
    have hs : (s : ℝ) ∈ Icc 0 (4 * (8 : ℝ)) :=
      ⟨s.property.1, by simpa only [zero_add] using s.property.2.le⟩
    have hsz : ((s : ℝ) : Circle) = z := AddCircle.coe_equivIco
  · have h := hval s hs ⟨-1, by norm_num⟩
    rw [hsz] at h
    cases side <;> simpa [ab3, gSM] using h
  · have h := hval s hs ⟨1, by norm_num⟩
    rw [hsz] at h
    cases side <;> simpa [ab3, gSM] using h
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem ace0
    (H : I → Ann ≃ₜ Ann) (F : (ℝ × P2) → P2)
    (hF : fF F (Icc (0 : ℝ) 1 ×ˢ Ann))
    (hv : ∀ t : I, ∀ x : Ann, F (t, x) = (H t x : P2)) (t : I) :
    (H t).f8 := by
  obtain ⟨K, hK, hKs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num : 4 * (1 : ℝ) < 8)
  let a : P2 →ᴬ[ℝ] (ℝ × P2) :=
    (ContinuousAffineMap.const ℝ P2 (t : ℝ)).prod (ContinuousAffineMap.id ℝ P2)
  have ha : fF a Ann := ⟨K, hK, hKs, K.wY a⟩
  exact ⟨F ∘ a, hF.comp ha (fun x hx => ⟨t.property, hx⟩), fun x => (hv t x).symm⟩
def bHk (G : Ann ≃ₜ Ann) : Prop :=
  ∃ (H : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
    H 0 = Homeomorph.refl Ann ∧ H 1 = G ∧
    fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
    fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
    (∀ t : I, ∀ x : Ann, F (t, x) = (H t x : P2)) ∧
    (∀ t : I, ∀ x : Ann, Fi (t, x) = ((H t).symm x : P2)) ∧
    Qf (fun p : I × Ann => H p.1 p.2) ∧
    Qf (fun p : I × Ann => (H p.1).symm p.2) ∧
    ∀ t side z, H t (ab3 side z) = ab3 side z
theorem bHk.ncG {G : Ann ≃ₜ Ann}
    (h : bHk G) : G.f8 := by
  obtain ⟨H, F, _, _, h1, hF, _, hv, _⟩ := h
  exact h1 ▸ ace0 H F hF hv 1
theorem bHk.aia {G : Ann ≃ₜ Ann}
    (h : bHk G) :
    ∀ side z, G (ab3 side z) = ab3 side z := by
  obtain ⟨H, _, _, _, h1, _, _, _, _, _, _, hr⟩ := h
  exact h1 ▸ hr 1
theorem bHk.symm {G : Ann ≃ₜ Ann}
    (h : bHk G) : bHk G.symm := by
  obtain ⟨H, F, Fi, h0, h1, hF, hFi, hv, hiv, hc, hci, hr⟩ := h
  refine ⟨fun t => (H t).symm, Fi, F, ?_, ?_, hFi, hF, hiv, ?_, hci, ?_, ?_⟩
  · change (H 0).symm = _
    rw [h0]
    rfl
  · change (H 1).symm = _
    rw [h1]
  · exact hv
  · exact hc
  · intro t side z
    exact (H t).symm_apply_eq.mpr (hr t side z).symm
private theorem rvA
    (H K : I → Ann ≃ₜ Ann) (F G : (ℝ × P2) → P2)
    (hF : fF F (Icc (0 : ℝ) 1 ×ˢ Ann))
    (hG : fF G (Icc (0 : ℝ) 1 ×ˢ Ann))
    (hv : ∀ t : I, ∀ x : Ann, F (t, x) = (H t x : P2))
    (hw : ∀ t : I, ∀ x : Ann, G (t, x) = (K t x : P2)) :
    fF (fun x => G (x.1, F x)) (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
    ∀ t : I, ∀ x : Ann, G (t, F (t, x)) = (K t (H t x) : P2) := by
  have hcopy := hF
  obtain ⟨J, hJ, hJs, _⟩ := hcopy
  have hfst : fF (fun x : ℝ × P2 => x.1)
      (Icc (0 : ℝ) 1 ×ˢ Ann) :=
    ⟨J, hJ, hJs, J.wY (ContinuousLinearMap.fst ℝ ℝ P2).toContinuousAffineMap⟩
  refine ⟨hG.comp (hfst.prod_mk hF) ?_, ?_⟩
  · intro x hx
    refine ⟨hx.1, ?_⟩
    change F x ∈ Ann
    rw [show F x = (H ⟨x.1, hx.1⟩ ⟨x.2, hx.2⟩ : P2) from
      hv ⟨x.1, hx.1⟩ ⟨x.2, hx.2⟩]
    exact (H _ _).property
  · intro t x
    rw [hv, hw]
theorem bHk.trans {G K : Ann ≃ₜ Ann}
    (hG : bHk G) (hK : bHk K) :
    bHk (G.trans K) := by
  obtain ⟨H, F, Fi, h0, h1, hF, hFi, hv, hiv, hc, hci, hr⟩ := hG
  obtain ⟨J, Q, Qi, j0, j1, hQ, hQi, jv, jiv, jc, jci, jr⟩ := hK
  obtain ⟨yI, hfv⟩ := rvA H J F Q hF hQ hv jv
  obtain ⟨yQ, hiv'⟩ := rvA (fun t => (J t).symm)
    (fun t => (H t).symm) Qi Fi hQi hFi jiv hiv
  refine ⟨fun t => (H t).trans (J t), (fun x => Q (x.1, F x)),
    (fun x => Fi (x.1, Qi x)), ?_, ?_, yI, yQ, hfv, hiv', ?_, ?_, ?_⟩
  · change (H 0).trans (J 0) = _
    rw [h0, j0]
    rfl
  · change (H 1).trans (J 1) = _
    rw [h1, j1]
  · exact jc.comp (continuous_fst.prodMk hc)
  · exact hci.comp (continuous_fst.prodMk jci)
  · intro t side z
    change J t (H t (ab3 side z)) = _
    rw [hr, jr]
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
theorem acgd {f : ℝ → ℝ} {c x a b : ℝ}
    (hax : a < x) (hxb : x < b)
    (hleft : ∀ y ∈ Ioo a x, c < f y) (hright : ∀ y ∈ Ioo x b, c < f y)
    (hreg : ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
      ∀ y ∈ Icc u v, f y - c = m * (y - x)) : False := by
  obtain ⟨u, v, m, hux, hxv, hm, oA⟩ := hreg
  obtain ⟨l, hl0, hl1⟩ := exists_between (max_lt hax hux)
  obtain ⟨r, hr0, hr1⟩ := exists_between (lt_min hxb hxv)
  have bsA := hleft l ⟨(le_max_left a u).trans_lt hl0, hl1⟩
  have hrpos := hright r ⟨hr0, hr1.trans_le (min_le_left b v)⟩
  have hfl := oA l ⟨((le_max_right a u).trans_lt hl0).le, hl1.le.trans hxv.le⟩
  have hfr := oA r ⟨hux.le.trans hr0.le, (hr1.trans_le (min_le_right b v)).le⟩
  rcases lt_or_gt_of_ne hm with hm | hm
  · have := mul_neg_of_neg_of_pos hm (sub_pos.mpr hr0)
    linarith
  · have := mul_neg_of_pos_of_neg hm (sub_neg.mpr hl1)
    linarith
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
private theorem rvX {q : ℝ → P2}
    (hq : fF q (Icc 0 1)) (hi : InjOn q (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ T : SimplicialComplex ℝ P2, T.faces.Finite ∧ T.space = q '' Icc a b := by
  have hball : c8 ℝ (q '' Icc a b) {q a, q b} := by
    simpa only [image_pair] using (aa2 hab).aqT hq
      (fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩) hi
  obtain ⟨_, C, _, _, _, e, ⟨f, ⟨T, hT, hTs, _⟩, _⟩, _⟩ := hball
  exact ⟨T, hT, hTs⟩
theorem acf1
    {q : ℝ → P2} (hq : fF q (Icc 0 1))
    (hi : InjOn q (Icc 0 1)) {u v : ℝ} (huv : u < v)
    (mo : ∀ x ∈ Ioo u v, 0 < (q x).2)
    (hleft : ∃ a b m : ℝ, 0 ≤ a ∧ a < u ∧ u < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (q x).2 - 0 = m * (x - u))
    (hright : ∃ a b m : ℝ, 0 ≤ a ∧ a < v ∧ v < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (q x).2 - 0 = m * (x - v))
    {B : Set P2} (hB : B ∩ (q '' Icc (0 : ℝ) 1) = q '' Icc u v) :
    ∃ (l t : ℝ) (T : SimplicialComplex ℝ P2) (E : Set P2),
      0 < l ∧ l < u ∧ v < t ∧ t < 1 ∧ T.faces.Finite ∧
      T.space = q '' Icc l u ∪ q '' Icc v t ∧
      (∀ x ∈ T.space, x.2 ≤ 0) ∧
      (∀ x ∈ T.space, x.2 = 0 → x = q u ∨ x = q v) ∧
      (∃ m n : ℝ, 0 < m ∧ n < 0 ∧
        (∀ s ∈ Icc l u, (q s).2 = m * (s - u)) ∧
        (∀ s ∈ Icc v t, (q s).2 = n * (s - v))) ∧
      Qe E ∧ Disjoint B E ∧
      E = q '' Icc 0 l ∪ q '' Icc t 1 ∧
      q '' (Icc (0 : ℝ) 1 \ Ioo u v) ⊆ T.space ∪ E := by
  obtain ⟨a₀, b₀, m, ha₀, hau, hub, hb₀, hm, hfm⟩ := hleft
  obtain ⟨a₁, b₁, n, ha₁, hav, hvb, hb₁, hn, hfn⟩ := hright
  have hδ : 0 < min (u - a₀) (b₁ - v) :=
    lt_min (sub_pos.mpr hau) (sub_pos.mpr hvb)
  obtain ⟨ε, l, t, hε, _, hl, hlu, hvt, ht, _, _, _, i1C, i1D, kqS, kqT⟩ :=
    ruZ huv hδ
      mo ⟨a₀, b₀, m, ha₀, hau, hub, hb₀, hm, hfm⟩
      ⟨a₁, b₁, n, ha₁, hav, hvb, hb₁, hn, hfn⟩
  have hal : a₀ < l := by have := min_le_left (u - a₀) (b₁ - v); linarith
  have htb : t < b₁ := by have := min_le_right (u - a₀) (b₁ - v); linarith
  have a2D : 0 < m := by
    obtain ⟨x, hux, hx⟩ := exists_between (lt_min hub huv)
    have hp := mo x ⟨hux, (lt_min_iff.mp hx).2⟩
    have he := hfm x ⟨hau.le.trans hux.le, (lt_min_iff.mp hx).1.le⟩
    nlinarith
  have dPn : n < 0 := by
    obtain ⟨x, hx, hxv⟩ := exists_between (max_lt hav huv)
    have hp := mo x ⟨(max_lt_iff.mp hx).2, hxv⟩
    have he := hfn x ⟨(max_lt_iff.mp hx).1.le, hxv.le.trans hvb.le⟩
    nlinarith
  have hu : 0 < u := hl.trans hlu
  have hv : v < 1 := hvt.trans ht
  have hqu : (q u).2 = 0 := by
    simpa using hfm u ⟨hau.le, hub.le⟩
  have hqv : (q v).2 = 0 := by
    simpa using hfn v ⟨hav.le, hvb.le⟩
  obtain ⟨L, hL, hLs⟩ := rvX hq hi hl.le hlu (huv.le.trans hv.le)
  obtain ⟨R, hR, hRs⟩ := rvX hq hi (hu.le.trans huv.le) hvt ht.le
  obtain ⟨T, hT, hTs⟩ := L.a8k R hL hR
  rw [hLs, hRs] at hTs
  let E := q '' Icc 0 l ∪ q '' Icc t 1
  have hEc : Qe E :=
    (isCompact_Icc.image_of_continuousOn (hq.continuousOn.mono
      (fun x hx => ⟨hx.1, hx.2.trans (hlu.trans (huv.trans hv)).le⟩))).union
    (isCompact_Icc.image_of_continuousOn (hq.continuousOn.mono
      (fun x hx => ⟨(hu.trans (huv.trans hvt)).le.trans hx.1, hx.2⟩)))
  have hBE : Disjoint B E := by
    apply disjoint_left.mpr
    intro x hxB hxE
    rcases hxE with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (hlu.trans (huv.trans hv)).le⟩
      obtain ⟨y, hy, hys⟩ := hB.subset ⟨hxB, mem_image_of_mem q hsI⟩
      have he := hi ⟨hu.le.trans hy.1, hy.2.trans hv.le⟩ hsI hys
      linarith [hy.1, hs.2]
    · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(hu.trans (huv.trans hvt)).le.trans hs.1, hs.2⟩
      obtain ⟨y, hy, hys⟩ := hB.subset ⟨hxB, mem_image_of_mem q hsI⟩
      have he := hi ⟨hu.le.trans hy.1, hy.2.trans hv.le⟩ hsI hys
      linarith [hy.2, hs.1]
  refine ⟨l, t, T, E, hl, hlu, hvt, ht, hT, hTs, ?_, ?_, ?_, hEc, hBE, rfl, ?_⟩
  · intro x hx
    rw [hTs] at hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · by_cases he : s = u
      · simp [he, hqu]
      · exact (i1C s ⟨hs.1, lt_of_le_of_ne hs.2 he⟩).le
    · by_cases he : s = v
      · simp [he, hqv]
      · exact (i1D s ⟨lt_of_le_of_ne hs.1 (Ne.symm he), hs.2⟩).le
  · intro x hx hz
    rw [hTs] at hx
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · by_cases he : s = u
      · exact Or.inl (congrArg q he)
      · exact ((i1C s ⟨hs.1, lt_of_le_of_ne hs.2 he⟩).ne hz).elim
    · by_cases he : s = v
      · exact Or.inr (congrArg q he)
      · exact ((i1D s ⟨lt_of_le_of_ne hs.1 (Ne.symm he), hs.2⟩).ne hz).elim
  · exact ⟨m, n, a2D, dPn,
      fun s hs => by simpa using hfm s ⟨hal.le.trans hs.1, hs.2.trans hub.le⟩,
      fun s hs => by simpa using hfn s ⟨hav.le.trans hs.1, hs.2.trans htb.le⟩⟩
  · rintro x ⟨s, ⟨hs, eri⟩, rfl⟩
    by_cases hsl : s ≤ l
    · exact Or.inr (Or.inl (mem_image_of_mem q ⟨hs.1, hsl⟩))
    by_cases hts : t ≤ s
    · exact Or.inr (Or.inr (mem_image_of_mem q ⟨hts, hs.2⟩))
    apply Or.inl
    rw [hTs]
    by_cases hsu : s ≤ u
    · exact Or.inl (mem_image_of_mem q ⟨le_of_lt (lt_of_not_ge hsl), hsu⟩)
    · exact Or.inr (mem_image_of_mem q ⟨le_of_not_gt (fun hsv =>
        eri ⟨lt_of_not_ge hsu, hsv⟩), le_of_lt (lt_of_not_ge hts)⟩)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdI
    {r q : ℝ → V} (hr : fF r (Icc 0 1))
    (hq : fF q (Icc 0 1)) (hi : InjOn q (Icc 0 1))
    {u v δ : ℝ} (huv : u < v) (hδ : 0 < δ)
    (mo : ∀ x ∈ Ioo u v, 0 < (r x).2)
    (hleft : ∃ a b m : ℝ, 0 ≤ a ∧ a < u ∧ u < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (r x).2 = m * (x - u))
    (hright : ∃ a b m : ℝ, 0 ≤ a ∧ a < v ∧ v < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
      ∀ x ∈ Icc a b, (r x).2 = m * (x - v))
    (nT : ∀ x ∈ Icc (0 : ℝ) 1 \ Ioo u v, q x = r x)
    (hflat : q '' Icc u v = segment ℝ (r u) (r v))
    {U : Set V} (hU : IsOpen U) (ddI : segment ℝ (r u) (r v) ⊆ U) :
    ∃ (ε l t : ℝ) (C : Set V), 0 < ε ∧ ε < δ ∧
      0 < l ∧ l < u ∧ v < t ∧ t < 1 ∧ IsOpen C ∧ Convex ℝ C ∧ C ⊆ U ∧
      c8 ℝ (q '' Icc l t) {q l, q t} ∧ q '' Icc l t ⊆ C ∧
      q l ≠ q t ∧ ((r u).1 < (r v).1 → (q l).1 < (q t).1) ∧
      (q l).2 = -ε ∧ (q t).2 = -ε ∧
      (q '' Icc l t) ∩ {x | x.2 = -ε} = {q l, q t} ∧
      (∀ x ∈ Ioo l t, -ε < (q x).2) ∧
      (∀ x ∈ Icc l t, (q x).2 ≤ 0) ∧
      (q '' Icc l t) ∩ {x | x.2 = 0} = segment ℝ (r u) (r v) ∧
      u - l < δ ∧ t - v < δ := by
  obtain ⟨a₀, b₀, m₀, ha₀, hau, hub, hb₀, hm₀, hf₀⟩ := hleft
  obtain ⟨a₁, b₁, m₁, ha₁, hav, hvb, hb₁, hm₁, hf₁⟩ := hright
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨ha₀.trans hau.le, hub.le.trans hb₀⟩
  have hv : v ∈ Icc (0 : ℝ) 1 := ⟨ha₁.trans hav.le, hvb.le.trans hb₁⟩
  have hru : (r u).2 = 0 := by simpa using hf₀ u ⟨hau.le, hub.le⟩
  have hrv : (r v).2 = 0 := by simpa using hf₁ v ⟨hav.le, hvb.le⟩
  obtain ⟨ρ, hC, hρ, hCopen, ncw, b0P, hCU, eSz, acdP⟩ :=
    ru6 hU ddI
  have hqu : q u = r u := nT u ⟨hu, by simp⟩
  have hqv : q v = r v := nT v ⟨hv, by simp⟩
  have hne : (r v).1 - (r u).1 ≠ 0 := by
    intro he
    have hp : r u = r v := Prod.ext (by linarith) (hru.trans hrv.symm)
    exact huv.ne (hi hu hv (hqu.trans (hp.trans hqv.symm)))
  let η := min ρ (|(r v).1 - (r u).1| / 3)
  have hη : 0 < η := lt_min hρ (div_pos (abs_pos.mpr hne) (by norm_num))
  obtain ⟨δL, hδL, kqS⟩ := Metric.continuousWithinAt_iff.mp (hr.continuousOn u hu) η hη
  obtain ⟨δR, hδR, kqT⟩ := Metric.continuousWithinAt_iff.mp (hr.continuousOn v hv) η hη
  let δ' := min δ (min δL δR)
  have hδ' : 0 < δ' := lt_min hδ (lt_min hδL hδR)
  obtain ⟨ε, l, t, hε, hεδ', hl, hlu, hvt, ht, hrl, hrt, hpos, i1C, i1D, acdR, acdS⟩ :=
    ruZ huv hδ' mo
      ⟨a₀, b₀, m₀, ha₀, hau, hub, hb₀, hm₀, by simpa using hf₀⟩
      ⟨a₁, b₁, m₁, ha₁, hav, hvb, hb₁, hm₁, by simpa using hf₁⟩
  have hlt : l < t := hlu.trans (huv.trans hvt)
  have hsub : Icc l t ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hl.le.trans hx.1, hx.2.trans ht.le⟩
  have ru7 (x : ℝ) (hx : x ∈ Icc l u) : dist (r x) (r u) < η := by
    apply kqS ⟨hl.le.trans hx.1, hx.2.trans hu.2⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    have hh : δ' ≤ δL := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hx.1]
  have ru8 (x : ℝ) (hx : x ∈ Icc v t) : dist (r x) (r v) < η := by
    apply kqT ⟨hv.1.trans hx.1, hx.2.trans ht.le⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    have hh : δ' ≤ δR := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hx.2]
  have cph (x : ℝ) (hx : x ∈ Icc l u) : q x = r x :=
    nT x ⟨⟨hl.le.trans hx.1, hx.2.trans hu.2⟩, fun h => (not_lt_of_ge hx.2) h.1⟩
  have dhv (x : ℝ) (hx : x ∈ Icc v t) : q x = r x :=
    nT x ⟨⟨hv.1.trans hx.1, hx.2.trans ht.le⟩, fun h => (not_lt_of_ge hx.1) h.2⟩
  have i1E (x : ℝ) (hx : x ∈ Icc u v) : q x ∈ segment ℝ (r u) (r v) :=
    hflat.subset (mem_image_of_mem q hx)
  have dhD (x : V) (hx : x ∈ segment ℝ (r u) (r v)) : x.2 = 0 :=
    Polygon.coQ hru hrv hx
  have hball : c8 ℝ (q '' Icc l t) {q l, q t} := by
    simpa only [image_pair] using (aa2 hlt).aqT hq hsub hi
  have hqC : q '' Icc l t ⊆ hC := by
    rintro x ⟨s, hs, rfl⟩
    by_cases hsu : s ≤ u
    · rw [cph s ⟨hs.1, hsu⟩]
      exact eSz ((ru7 s ⟨hs.1, hsu⟩).trans_le (min_le_left _ _))
    · by_cases hvs : v ≤ s
      · rw [dhv s ⟨hvs, hs.2⟩]
        exact acdP ((ru8 s ⟨hvs, hs.2⟩).trans_le (min_le_left _ _))
      · exact b0P (i1E s ⟨(lt_of_not_ge hsu).le, (lt_of_not_ge hvs).le⟩)
  have hql : q l = r l := cph l ⟨le_rfl, hlu.le⟩
  have hqt : q t = r t := dhv t ⟨hvt.le, le_rfl⟩
  have ru9 : (q l).2 = -ε := by simpa [hql] using hrl
  have rva : (q t).2 = -ε := by simpa [hqt] using hrt
  have cCE (x : ℝ) (hx : x ∈ Ioo l t) : -ε < (q x).2 := by
    by_cases hsu : x ≤ u
    · rw [cph x ⟨hx.1.le, hsu⟩]
      simpa using hpos x hx
    · by_cases hvs : v ≤ x
      · rw [dhv x ⟨hvs, hx.2.le⟩]
        simpa using hpos x hx
      · rw [dhD _ (i1E x ⟨(lt_of_not_ge hsu).le, (lt_of_not_ge hvs).le⟩)]
        linarith
  have acdT (x : ℝ) (hx : x ∈ Icc l t) : (q x).2 ≤ 0 := by
    by_cases hsu : x < u
    · rw [cph x ⟨hx.1, hsu.le⟩]
      exact (i1C x ⟨hx.1, hsu⟩).le
    · by_cases hvs : v < x
      · rw [dhv x ⟨hvs.le, hx.2⟩]
        exact (i1D x ⟨hvs, hx.2⟩).le
      · exact (dhD _ (i1E x ⟨le_of_not_gt hsu, le_of_not_gt hvs⟩)).le
  refine ⟨ε, l, t, hC, hε, hεδ'.trans_le (min_le_left _ _), hl, hlu, hvt, ht,
    hCopen, ncw, hCU, hball, hqC, ?_, ?_, ru9, rva, ?_, cCE, acdT,
    ?_, acdR.trans_le (min_le_left _ _), acdS.trans_le (min_le_left _ _)⟩
  · exact fun he => hlt.ne (hi (hsub ⟨le_rfl, hlt.le⟩) (hsub ⟨hlt.le, le_rfl⟩) he)
  · intro horder
    rw [hql, hqt]
    have dko := (max_lt_iff.mp (show max (dist (r l).1 (r u).1)
      (dist (r l).2 (r u).2) < η from ru7 l ⟨le_rfl, hlu.le⟩)).1
    have a0p := (max_lt_iff.mp (show max (dist (r t).1 (r v).1)
      (dist (r t).2 (r v).2) < η from ru8 t ⟨hvt.le, le_rfl⟩)).1
    rw [Real.dist_eq] at dko a0p
    have eKr : η ≤ ((r v).1 - (r u).1) / 3 := by
      simpa only [η, abs_of_pos (sub_pos.mpr horder)] using (min_le_right ρ (|(r v).1 - (r u).1| / 3))
    linarith [(abs_lt.mp dko).2, (abs_lt.mp a0p).1]
  · apply Subset.antisymm
    · rintro x ⟨⟨s, hs, rfl⟩, hsc⟩
      by_cases hsl : s = l
      · simp [hsl]
      by_cases hst : s = t
      · simp [hst]
      have hh := cCE s ⟨lt_of_le_of_ne hs.1 (Ne.symm hsl), lt_of_le_of_ne hs.2 hst⟩
      exact (not_lt_of_ge (le_of_eq hsc) hh).elim
    · rintro x (rfl | rfl)
      · exact ⟨mem_image_of_mem q ⟨le_rfl, hlt.le⟩, ru9⟩
      · exact ⟨mem_image_of_mem q ⟨hlt.le, le_rfl⟩, rva⟩
  · apply Subset.antisymm
    · rintro x ⟨⟨s, hs, rfl⟩, hs0⟩
      by_cases hsu : s < u
      · rw [cph s ⟨hs.1, hsu.le⟩] at hs0
        exact ((ne_of_lt (i1C s ⟨hs.1, hsu⟩)) hs0).elim
      by_cases hvs : v < s
      · rw [dhv s ⟨hvs.le, hs.2⟩] at hs0
        exact ((ne_of_lt (i1D s ⟨hvs, hs.2⟩)) hs0).elim
      exact i1E s ⟨le_of_not_gt hsu, le_of_not_gt hvs⟩
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := hflat.symm.subset hx
      exact ⟨mem_image_of_mem q ⟨hlu.le.trans hs.1, hs.2.trans hvt.le⟩,
        dhD _ (i1E s hs)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem ncg
    {E V G X ι : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb G] [Qd ℝ G] [FiniteDimensional ℝ G]
    [Qc X]
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {A : Set E} {B : Set X} (H : A ≃ₜ B)
    (F : E → X) (hF : e5 e F A)
    (aos : ∀ x : A, F x = (H x : X))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (gamma : C(K.space, B))
    (g : G → X) (hg : e5 e g K.space)
    (ag6 : ∀ x : K.space, g x = (gamma x : X)) :
    ∃ q : G → E, fF q K.space ∧
      ∀ x : K.space, q x = (H.symm (gamma x) : E) := by
  classical
  let q : G → E := fun z => if hz : z ∈ K.space then
    (H.symm (gamma ⟨z, hz⟩) : E) else 0
  have abR (x : K.space) : q x = (H.symm (gamma x) : E) := by
    simp only [q, dif_pos x.property]
  have hq : Qh q K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (H.symm.continuous.comp gamma.continuous)).congr
      (fun x => (abR x).symm)
  have hmap : MapsTo q K.space A := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (H.symm (gamma ⟨x, hx⟩)).property
  have hinj : InjOn F A := by
    intro x hx y hy heq
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [← aos] using heq
    exact congrArg Subtype.val (H.injective he)
  have hcomp : e5 e (F ∘ q) K.space := hg.congr (by
    intro x hx
    change g x = F (q x)
    rw [abR ⟨x, hx⟩, aos, H.apply_symm_apply]
    exact ag6 ⟨x, hx⟩)
  exact ⟨q, hF.a4T lV hinj K hK hq hmap hcomp, abR⟩
end PoincareMT.aY
namespace PoincareMT.aY.dO
open Metric wZ
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem accT
    {X V ι : Type*} [Qc X]
    [Qb V] [Qd ℝ V] [FiniteDimensional ℝ V]
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {B : Set X} (H : Ann ≃ₜ B)
    (F : (ℝ × ℝ) → X) (hF : e5 e F Ann)
    (aos : ∀ x : Ann, F x = (H x : X))
    (gamma : C(Q2, B)) (hinj : Function.Injective gamma)
    (g : V2 → X) (hg : e5 e g Q2)
    (ag6 : ∀ x : Q2, g x = (gamma x : X))
    (ahb : ∀ x : Q2, -1 < depth 8 (H.symm (gamma x) : ℝ × ℝ) ∧
      depth 8 (H.symm (gamma x) : ℝ × ℝ) < 1)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1) :
    ∃ q : Q2 ≃ₜ Circle,
      Nonempty (gamma.Homotopy
        ((⟨H, H.continuous⟩ : C(Ann, B)).comp
          (aU1.comp ⟨q, q.continuous⟩))) := by
  let K := aK2.aSn a7i
  have hK : K.faces.Finite :=
    aK2.bew a7i
  have hKs : K.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  let T : K.space ≃ₜ Q2 := Homeomorph.setCongr hKs
  let bFb : C(K.space, B) := gamma.comp ⟨T, T.continuous⟩
  obtain ⟨f, hf, hfv⟩ := ncg e lV H F hF aos
    K hK bFb g (hKs.symm ▸ hg) (fun x => ag6 (T x))
  let delta : C(Q2, Ann) := ⟨fun x => H.symm (gamma x), H.symm.continuous.comp gamma.continuous⟩
  have hvalue (x : Q2) : f x = (delta x : ℝ × ℝ) := hfv (T.symm x)
  have hdelta : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map delta.continuous)) ≠ 1 := by
    have hi := FundamentalGroup.dJ2
      (⟨H.symm, H.symm.continuous⟩ : C(B, Ann)) ⟨H, H.continuous⟩
      H.apply_symm_apply (gamma ajf)
    intro hn
    apply anv
    apply hi
    rw [map_one]
    exact hn
  obtain ⟨q, ⟨G⟩⟩ := accM delta
    (H.symm.injective.comp hinj) f (hKs ▸ hf) hvalue ahb hdelta
  refine ⟨q, ⟨{
    toFun := fun z => H (G z)
    continuous_toFun := H.continuous.comp G.continuous
    map_zero_left := ?_
    map_one_left := fun x => congrArg H (G.apply_one x)
  }⟩⟩
  intro x
  rw [G.apply_zero]
  exact H.apply_symm_apply (gamma x)
end PoincareMT.aY.dO
end
section
open Set
namespace amA.cMM
variable {X : Type*} [Qc X] {S : Set X} (C : cMM S)
def dZF : Set X := (Subtype.val : C.positive → X) '' C.dhw
def dZG : Set X := (Subtype.val : C.negative → X) '' C.eiK
def cxb : Set X := C.dZF ∪ C.dZG
theorem mZ5 : C.positive ⊆ C.neighborhood := by
  rw [← C.union_eq]
  exact subset_union_left
theorem mZ6 : C.negative ⊆ C.neighborhood := by
  rw [← C.union_eq]
  exact subset_union_right
theorem gWc : C.dZF ⊆ C.positive := by
  rintro _ ⟨p, _, rfl⟩
  exact p.property
theorem gWd : C.dZG ⊆ C.negative := by
  rintro _ ⟨p, _, rfl⟩
  exact p.property
theorem abrn (p : C.positive) :
    (p : X) ∈ C.dZF ↔ p ∈ C.dhw := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hqp : q = p := Subtype.ext heq
    simpa only [hqp] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩
theorem abro (p : C.negative) :
    (p : X) ∈ C.dZG ↔ p ∈ C.eiK := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hqp : q = p := Subtype.ext heq
    simpa only [hqp] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩
theorem iVT : S ⊆ C.dZF := by
  intro x hx
  let b : S := ⟨x, hx⟩
  exact ⟨(C.dZH (aeM b) : C.positive),
    (C.dZH (aeM b)).property, C.fwC b⟩
theorem rcY : S ⊆ C.dZG := by
  intro x hx
  let b : S := ⟨x, hx⟩
  exact ⟨(C.fwD (aeM b) : C.negative),
    (C.fwD (aeM b)).property, C.gWe b⟩
theorem abrp : C.dZF ∩ C.dZG = S := by
  apply Subset.antisymm
  · intro x hx
    rw [← C.inter_eq]
    exact ⟨C.gWc hx.1, C.gWd hx.2⟩
  · exact subset_inter C.iVT C.rcY
theorem mZ7 : C.cxb ⊆ C.neighborhood :=
  union_subset (C.gWc.trans C.mZ5)
    (C.gWd.trans C.mZ6)
theorem rcZ : C.cxb ∩ C.positive = C.dZF := by
  apply Subset.antisymm
  · rintro x ⟨hp | hm, hx⟩
    · exact hp
    · apply C.iVT
      rw [← C.inter_eq]
      exact ⟨hx, C.gWd hm⟩
  · exact subset_inter subset_union_left C.gWc
theorem rc3 : C.cxb ∩ C.negative = C.dZG := by
  apply Subset.antisymm
  · rintro x ⟨hp | hm, hx⟩
    · apply C.rcY
      rw [← C.inter_eq]
      exact ⟨C.gWc hp, hx⟩
    · exact hm
  · exact subset_inter subset_union_right C.gWd
theorem klF : IsOpen C.cxb := by
  let ip := Set.inclusion C.mZ5
  let im := Set.inclusion C.mZ6
  have cvg : IsClosed (ip '' C.dhwᶜ) :=
    (Topology.IsClosedEmbedding.inclusion C.mZ5
      C.gWf).isClosedMap _ C.dZI.isClosed_compl
  have abrq : IsClosed (im '' C.eiKᶜ) :=
    (Topology.IsClosedEmbedding.inclusion C.mZ6
      C.gWg).isClosedMap _ C.eDS.isClosed_compl
  have heq : ((Subtype.val : C.neighborhood → X) ⁻¹' C.cxb)ᶜ =
      ip '' C.dhwᶜ ∪ im '' C.eiKᶜ := by
    ext y
    constructor
    · intro hy
      have hyu : (y : X) ∈ C.positive ∪ C.negative := by
        rw [C.union_eq]
        exact y.property
      rcases hyu with hyp | hym
      · refine Or.inl ⟨⟨y.val, hyp⟩, ?_, Subtype.ext rfl⟩
        intro h
        exact hy (Or.inl ⟨⟨y.val, hyp⟩, h, rfl⟩)
      · refine Or.inr ⟨⟨y.val, hym⟩, ?_, Subtype.ext rfl⟩
        intro h
        exact hy (Or.inr ⟨⟨y.val, hym⟩, h, rfl⟩)
    · rintro (hy | hy)
      · rcases hy with ⟨p, hp, rfl⟩
        intro h
        have himage : (p : X) ∈ C.dZF := by
          rw [← C.rcZ]
          exact ⟨h, p.property⟩
        exact hp ((C.abrn p).mp himage)
      · rcases hy with ⟨p, hp, rfl⟩
        intro h
        have himage : (p : X) ∈ C.dZG := by
          rw [← C.rc3]
          exact ⟨h, p.property⟩
        exact hp ((C.abro p).mp himage)
  have hopen : IsOpen ((Subtype.val : C.neighborhood → X) ⁻¹' C.cxb) := by
    apply isClosed_compl_iff.mp
    rw [heq]
    exact cvg.union abrq
  have himage := C.iVV.isOpenMap_subtype_val _ hopen
  rw [Subtype.image_preimage_coe,
    inter_eq_right.mpr C.mZ7] at himage
  exact himage
theorem abrr :
    IsClosed ((Subtype.val : C.cxb → X) ⁻¹' C.dZF) := by
  have heq : (Subtype.val : C.cxb → X) ⁻¹' C.dZF =
      (Subtype.val : C.cxb → X) ⁻¹' C.positive := by
    ext x
    constructor
    · intro hx
      exact C.gWc hx
    · intro hx
      rw [mem_preimage, ← C.rcZ]
      exact ⟨x.property, hx⟩
  rw [heq]
  exact C.gWf.preimage (continuous_inclusion C.mZ7)
theorem abrs :
    IsClosed ((Subtype.val : C.cxb → X) ⁻¹' C.dZG) := by
  have heq : (Subtype.val : C.cxb → X) ⁻¹' C.dZG =
      (Subtype.val : C.cxb → X) ⁻¹' C.negative := by
    ext x
    constructor
    · intro hx
      exact C.gWd hx
    · intro hx
      rw [mem_preimage, ← C.rc3]
      exact ⟨x.property, hx⟩
  rw [heq]
  exact C.gWg.preimage (continuous_inclusion C.mZ7)
noncomputable def fwE :
    (S × Ico (0 : ℝ) 1) ≃ₜ C.dZF :=
  C.dZH.trans (Topology.IsEmbedding.subtypeVal.homeomorphImage C.dhw)
noncomputable def fwF :
    (S × Ico (0 : ℝ) 1) ≃ₜ C.dZG :=
  C.fwD.trans (Topology.IsEmbedding.subtypeVal.homeomorphImage C.eiK)
noncomputable def duJ : S × Ico (0 : ℝ) 1 → C.cxb :=
  Set.inclusion subset_union_left ∘ C.fwE
noncomputable def eDT : S × Ico (0 : ℝ) 1 → C.cxb :=
  Set.inclusion subset_union_right ∘ C.fwF
theorem klG (s : S) :
    (C.duJ (aeM s) : X) = (s : X) := C.fwC s
theorem mZ8 (s : S) :
    (C.eDT (aeM s) : X) = (s : X) := C.gWe s
theorem klH : Topology.IsClosedEmbedding C.duJ :=
  (Topology.IsClosedEmbedding.inclusion subset_union_left C.abrr).comp
    C.fwE.isClosedEmbedding
theorem klI : Topology.IsClosedEmbedding C.eDT :=
  (Topology.IsClosedEmbedding.inclusion subset_union_right C.abrs).comp
    C.fwF.isClosedEmbedding
end amA.cMM
end
section
open Set Metric
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
theorem mZ0 {S : Set V3} (hS : bh0 S) :
    Nonempty (amA.cMM S) := by
  let : CompactSpace (sphere (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V3) 1)
  let : CompactSpace S := hS.parametrization.compactSpace
  have hcompact : Qe S := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨x0, hx0⟩ :=
    (show (sphere (0 : V3) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  let : Nonempty S := ⟨hS.parametrization ⟨x0, hx0⟩⟩
  obtain ⟨a, ha, lV⟩ := hS.kcI
  obtain ⟨E, hcover, hpair, acP⟩ :=
    hS.gV9.rcQ a ha lV
  exact amA.mZ0 hcompact E hcover hpair acP
end PoincareMT.aY.bh0
end
section
open Set Geometry alF
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ}
theorem abHK
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (rja : InjOn A K.vertices) (c : ℝ)
    (P : Polygon E (n + 3)) (hP : P.vH)
    (bOZ : Function.Injective P)
    (adi : P.boundary ℝ = K.space ∩ {x | A x = c})
    (ajv : ∀ x ∈ K.space, A x = c →
      x ∈ closure (K.space ∩ {y | A y < c}) ∧
        x ∈ closure (K.space ∩ {y | c < A y}))
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = c}))
    (aiW : d ⊆ {x | A x = c}) {eta : ℝ} (jh : 0 < eta) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)) (r tau : ℝ) (T : Set E)
      (G : (Q.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
        Set (E × (ℝ × ℝ))) ≃ₜ T),
      Q.vH ∧ Function.Injective Q ∧
      Q.boundary ℝ = K.space ∩ {x | A x = c} ∧
      r ∈ Ioo 0 eta ∧ tau ∈ Ioo 0 eta ∧ G.f8 ∧
      (∀ p, A (G p) = c + (p : E × (ℝ × ℝ)).2.1) ∧
      (∀ p, (G p : E) ∈ K.space ↔ (p : E × (ℝ × ℝ)).2.2 = 0) ∧
      (∀ p : (Q.boundary ℝ ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) :
        Set (E × (ℝ × ℝ))), (p : E × (ℝ × ℝ)).2 = 0 →
          (G p : E) = (p : E × (ℝ × ℝ)).1) ∧
      K.space ∩ {x | |A x - c| ≤ tau} ⊆ T := by
  classical
  obtain ⟨N, Q, t, b, hQ, hQi, hQS, ht, hmarks, abHL⟩ :=
    abHx K hK hpure k9 abz hdim
      A rja c P hP bOZ adi
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨u, _, huc, hsu⟩ := hpure s hs
    exact (Finset.card_le_card hsu).trans_eq huc
  have abHM (i : Fin (N + 3)) : A (Q.atc t i) = c := by
    apply (hQS.subset _).2
    exact mem_iUnion.mpr ⟨i, Q.rjb t ⟨(ht i).1.le, (ht i).2.le⟩⟩
  obtain ⟨R0, f0, hR0, hf0, abHN⟩ :=
    K.abHO hK hbound hdim A rja c
      (Q.atc t) (Q.gXc hQ hQi t ht) abHM hmarks
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _) jh
  have hdQ : c8 (ℝ × ℝ) d (Q.boundary ℝ) := by rwa [hQS]
  obtain ⟨R, f, hR, _, hf, _⟩ :=
    Q.abHP hQ hQi t ht K.space A hA
      hdim c hQS hdQ aiW (fun _ => univ) hR0.1 f0
      (fun i => ⟨(hf0 i).1, (hf0 i).2.1, (hf0 i).2.2.2.1, (hf0 i).2.2.2.2⟩)
      abHN jh
  have hfzero (i : Fin (N + 3)) : f i 0 = Q.atc t i := (hf i).1
  have bJQ (i : Fin (N + 3)) (x : (ℝ × ℝ) × ℝ) :
      A (f i x) = c + x.1.1 := (hf i).2.2.2.2.1 x
  have abHQ (i : Fin (N + 3)) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box R) :
      f i x ∈ K.space ↔ x.2 = 0 := (hf i).2.2.2.2.2.1 x hx
  have abHR (i : Fin (N + 3)) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box R) :
      f i x ∈ Q.aT2 t i ↔ x.1.1 = 0 ∧ x.2 = 0 ∧ 0 ≤ x.1.2 :=
    ((hf i).2.2.2.2.2.2.1 x hx).1
  have abHS (i : Fin (N + 3)) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ box R)
      (a7N : x.1.1 = 0) : f i x ∈ d ↔ 0 ≤ x.2 :=
    (hf i).2.2.2.2.2.2.2 x hx a7N
  choose s hs hsc htri using hmarks
  have hq (i : Fin (N + 3)) : Q (finRotate (N + 3) i) ∈ K.space ∩ {x | A x = c} :=
    hQS.subset (Q.aWK _)
  have ae3 (i : Fin (N + 3)) := abHT K hdim A c
    Q hQ hQi hQS t ht i (b i)
    (ajv _ (hq i).1 (hq i).2).2 (ajv _ (hq i).1 (hq i).2).1
    (fun j : Bool => s (if j then finRotate (N + 3) i else i))
    (fun j => hs _) (fun j => hsc _) (fun j => htri _) (abHL i)
    (fun j : Bool => f (if j then finRotate (N + 3) i else i))
    (fun j => hfzero _) hR.1 (fun j x hx => abHR _ x hx)
    (fun j x => bJQ _ x) (fun j x hx => abHQ _ x hx)
    hd aiW (fun j x hx a7N => abHS _ x hx a7N) jh
  choose radii H F k bLB cQ hk hsource zF bLS hF awv hball
    ju awY ahi e4p gb8 yI lP using ae3
  let sigma : Fin (N + 3) → Bool → ℝ := fun _ j => if j then 1 else -1
  have oO (i : Fin (N + 3)) : sigma i false < sigma i true := by norm_num [sigma]
  obtain ⟨r, F', hr, _, acg, kS, hdisjoint⟩ :=
    Q.abHU hQ hQi t ht radii (fun i => (bLB i).1)
      F H sigma k oO hk zF bLS yI hF awv lP A c ju
      awY f hfzero e4p gb8 jh
  have hF' (i) : fF (F' i) (box r) := (acg i).2.2.1
  have abHV (i) : InjOn (F' i) (box r) := (acg i).2.2.2.1
  have c3Y (i) : ∀ x ∈ box r, A (F' i x) = c + x.1.1 :=
    (acg i).2.2.2.2.2.2.2.1
  have abHW (i) : ∀ x ∈ box r, F' i x ∈ K.space ↔ x.2 = 0 :=
    (acg i).2.2.2.2.2.2.2.2.1
  have cte (i) : F' i '' (({0} ×ˢ Icc (-r) r) ×ˢ {0}) = Q.aT2 t i :=
    (acg i).2.2.2.2.2.2.2.2.2.1
  have m4A (i) : ∀ (j : Bool) u z, u ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F' i ((u, if j then r else -r), z) =
        f (if j then finRotate (N + 3) i else i) ((u, 0), z) :=
    (acg i).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨tau, kB, G, hG, bgb, e4h, cUC, sW⟩ :=
    abEX Q t (fun i => ⟨(ht i).1.le, (ht i).2.le⟩)
      hr.1 jh F' f hF' abHV cte m4A kS hdisjoint
      (K.adC hK) A c A.continuous_of_finiteDimensional.continuousOn
      hQS.symm c3Y abHW
  exact ⟨N, Q, r, tau, ⋃ i, F' i '' box r, G, hQ, hQi, hQS,
    hr, kB, hG, bgb, e4h, cUC, sW⟩
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
  {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
  {C : cdk T c}
theorem fxA.ft4
    (F : fxA C) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2) :
    ∃ P : knn C s,
      (∀ t ∈ T.disk.faces, t.card = 3 → s ⊆ t →
        ∀ x ∈ T.apH t ×ˢ I, P.map x = F.map t x.2) ∧
      (s ∈ T.boundary.faces →
        (fun t : ℝ => P.map (s.centroid ℝ id, t)) '' I =
          T.ad3 s ∩ frontier R) := by
  classical
  obtain ⟨endpoints⟩ := F.iWJ h3 kZ hs hcard
  obtain ⟨p0, hp0⟩ := T.disk.nonempty_of_mem_faces hs
  let p : T.disk.vertices := ⟨p0, T.disk.ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  have hN := T.e3Y h3 p hps hs hcard
  have hsource := T.ei2 p hps
  have hzero : T.ad3 s ∩ {x | C.labels.height p x = 0} = T.apH s := by
    ext x
    exact and_congr_right (fun hx => C.labels.height_eq_zero_iff p (hsource hx) hx.2)
  have ajO : T.ak6 s ∩ {x | C.labels.height p x = 0} =
      {endpoints.endpoint false, endpoints.endpoint true} := by
    rw [← endpoints.fwT]
    ext x
    exact and_congr_right (fun hx =>
      C.labels.height_eq_zero_iff p (hsource (hN.1 hx)) (hN.1 hx).2)
  obtain ⟨G, hG, hG0, hGF, duu, bbN, ga7⟩ := gWy
    endpoints.endpoint hN endpoints.base endpoints.distinct (C.labels.height p)
    ((C.labels.erF p).mono hsource) hzero ajO endpoints.fiber
    endpoints.afd endpoints.injective endpoints.central endpoints.image_subset
    endpoints.disjoint (fun i t ht => endpoints.positive i p hps t ht)
    (fun i t ht => endpoints.negative i p hps t ht)
  obtain ⟨g, hg, hval⟩ := hG
  have hi : InjOn g (T.apH s ×ˢ I) := by
    intro x hx y hy he
    have hxy : G ⟨x, hx⟩ = G ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (G.injective hxy)
  have him : g '' (T.apH s ×ˢ I) = T.ad3 s := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval ⟨x, hx⟩) ▸ (G ⟨x, hx⟩).property
    · intro y hy
      let x := G.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      exact (hval x).symm.trans (congrArg Subtype.val (G.apply_symm_apply ⟨y, hy⟩))
  have haB (i : Bool) : endpoints.endpoint i ∈ T.apH s := by
    apply endpoints.base.1
    cases i <;> simp
  have aas (i : Bool) (t : ℝ) (ht : t ∈ I) :
      g (endpoints.endpoint i, t) = endpoints.fiber i t :=
    (hval ⟨(endpoints.endpoint i, t), haB i, ht⟩).symm.trans (hGF i ⟨t, ht⟩)
  have fq (hsF : s ∈ T.boundary.faces) :
      (fun t : ℝ => g (s.centroid ℝ id, t)) '' I = T.ad3 s ∩ frontier R := by
    obtain ⟨i, hi0, hiF⟩ := endpoints.boundary hsF
    rw [← hiF]
    apply image_congr
    intro t ht
    simpa only [hi0] using aas i t ht
  have iWK : ∀ x ∈ T.apH s ×ˢ I,
      g x ∈ frontier R ↔ x.1 ∈ frontier R := by
    intro x hx
    by_cases hsF : s ∈ T.boundary.faces
    · have kS := T.duT kZ hs hcard hsF
      have hcs : s.centroid ℝ id ∈ T.apH s ∩ frontier R :=
        kS.symm.subset rfl
      constructor
      · intro hgf
        obtain ⟨t, ht, he⟩ := (fq hsF).symm.subset
          ⟨him.subset (mem_image_of_mem g hx), hgf⟩
        have hxeq := hi ⟨hcs.1, ht⟩ hx he
        have fO := congrArg (fun z : E × ℝ => z.1) hxeq
        exact fO ▸ hcs.2
      · intro hxf
        have fO : x.1 = s.centroid ℝ id := kS.subset ⟨hx.1, hxf⟩
        have hxval : g (s.centroid ℝ id, x.2) = g x :=
          congrArg g (Prod.ext fO.symm rfl)
        exact ((fq hsF).subset ⟨x.2, hx.2, hxval⟩).2
    · let : Fintype T.ambient.faces := T.finite.fintype
      have hint : T.ad3 s ⊆ interior R :=
        inter_subset_left.trans (T.e4m hs hsF)
      exact iff_of_false (fun h => h.2 (hint (him.subset (mem_image_of_mem g hx))))
        (fun h => h.2 (hint hx.1.1))
  have iWL : ∀ x ∈ T.apH s ×ˢ I,
      g x ∈ T.ak6 s ↔ x.1 ∈ T.ak6 s ∩ D ∨
        x.2 ∈ ({-1, 1} : Set ℝ) := by
    intro x hx
    rw [← hval ⟨x, hx⟩, duu, endpoints.fwT]
  have d9C : ∀ q : T.disk.vertices, (q : E) ∈ s → ∀ x ∈ T.apH s ×ˢ I,
      0 ≤ C.labels.height q (g x) ↔ 0 ≤ x.2 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have he : 0 ≤ C.labels.height q (g x) ↔ 0 ≤ C.labels.height p (g x) :=
      ⟨fun h => ((C.agreement s hs p q hps hqs).symm.subset ⟨hxm, h⟩).2,
        fun h => ((C.agreement s hs p q hps hqs).subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact bbN ⟨x, hx⟩
  have fwU : ∀ q : T.disk.vertices, (q : E) ∈ s → ∀ x ∈ T.apH s ×ˢ I,
      C.labels.height q (g x) ≤ 0 ↔ x.2 ≤ 0 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have he : C.labels.height q (g x) ≤ 0 ↔ C.labels.height p (g x) ≤ 0 :=
      ⟨fun h => ((C.gW3 hs p q hps hqs).symm.subset ⟨hxm, h⟩).2,
        fun h => ((C.gW3 hs p q hps hqs).subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact ga7 ⟨x, hx⟩
  let P : knn C s :=
    { map := g
      afd := hg
      injective := hi
      image_eq := him
      central := fun x hx =>
        (hval ⟨(x, 0), hx, by norm_num⟩).symm.trans (hG0 ⟨x, hx⟩)
      proper := iWK
      rim := iWL
      positive := d9C
      negative := fwU }
  refine ⟨P, ?_, fq⟩
  intro t ht htc hst x hx
  obtain ⟨i, hi0, hieq⟩ := endpoints.coface t ht htc hst
  have fO : x.1 = endpoints.endpoint i :=
    ((T.duR ht htc).subset hx.1).trans hi0.symm
  calc
    P.map x = g (endpoints.endpoint i, x.2) := congrArg g (Prod.ext fO rfl)
    _ = endpoints.fiber i x.2 := aas i x.2 hx.2
    _ = F.map t x.2 := hieq hx.2
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace AddCircle
theorem abJu
    (p : ℝ) [Fact (0 < p)] (r : ℝ) (hr : r < p / 2) :
    ∃ (e : Qa (Qj p) ℝ) (K : Set ℝ),
      e.source = {((-p / 2 : ℝ) : Qj p)}ᶜ ∧
      e.target = Ioo (-p / 2) (p / 2) ∧ Qe K ∧
      e '' e.source ⊆ K ∧
      (∀ x ∈ Icc (-r) r, (x : Qj p) ∈ e.source ∧ e x = x) ∧
      ∀ a : ℝ, (openPartialHomeomorphCoe p a).trans e ∈ jz ℝ := by
  obtain ⟨e, hsource, htarget, lP, hPL⟩ :=
    rjU p r hr
  refine ⟨e, Icc (-p / 2) (p / 2), hsource, htarget, isCompact_Icc, ?_, lP, hPL⟩
  rintro _ ⟨x, hx, rfl⟩
  have hy := e.map_source hx
  rw [htarget] at hy
  exact ⟨hy.1.le, hy.2.le⟩
end AddCircle
namespace wZ
theorem abJw {L d D : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hdD : d < D)
    (oT : 4 * D < L) (lP : 6 * D ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    let q := AddCircle.b75 (4 * L) 0
    ∃ (f : (AddCircle (4 * L) × AddCircle (4 * L)) → ℝ × ℝ) (B : Set (ℝ × ℝ)),
      IsLocalHomeomorphOn f {q}ᶜ ∧ IsCompact B ∧ f '' {q}ᶜ ⊆ B ∧
      (∀ s ∈ Ioo (-d / 2) (d / 2), ∀ t ∈ Ioo (-d / 2) (d / 2),
        f ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ,
        let T := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
          (AddCircle.openPartialHomeomorphCoe (4 * L) b)
        k7 (f ∘ T) (T.source ∩ T ⁻¹' {q}ᶜ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let Q := AddCircle.b75 (4 * L)
  let K := {x : ℝ × ℝ | ‖x‖ ≤ (4 * L) / 2 - d / 2}
  let O := (Q '' K)ᶜ
  have a8Z : d < (4 * L) / 2 := by linarith
  have hRB : (4 * L) / 2 - d / 2 < (4 * L) / 2 := by linarith
  have hKS : K ⊆ Q.source :=
    AddCircle.m6s (4 * L) hRB
  have hO : IsOpen O :=
    (AddCircle.abOo (4 * L) hRB).isClosed.isOpen_compl
  have hOU : O ⊆ cdn L d :=
    rlH hL hd a8Z (by linarith)
  let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Icc (-d) d
  let N : Set (AddCircle (4 * L) × AddCircle (4 * L)) :=
    (univ ×ˢ arc) ∪ (arc ×ˢ univ)
  have afn : IsCompact arc := isCompact_Icc.image (AddCircle.continuous_mk' (4 * L))
  have hN : IsCompact N :=
    (isCompact_univ.prod afn).union (afn.prod isCompact_univ)
  have hUN : cdn L d ⊆ N := by
    rintro z (hz | hz)
    · rcases hz.2 with ⟨t, ht, he⟩
      exact Or.inl ⟨mem_univ _, t, ⟨ht.1.le, ht.2.le⟩, he⟩
    · rcases hz.1 with ⟨s, hs, he⟩
      exact Or.inr ⟨⟨s, ⟨hs.1.le, hs.2.le⟩, he⟩, mem_univ _⟩
  have hNW : N ⊆ cdn L D := by
    rintro z (hz | hz)
    · rcases hz.2 with ⟨t, ht, he⟩
      exact Or.inl ⟨mem_univ _, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, he⟩
    · rcases hz.1 with ⟨s, hs, he⟩
      exact Or.inr ⟨⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, he⟩, mem_univ _⟩
  have hUW := hUN.trans hNW
  obtain ⟨H, C, hHS, hHT, apQ, hC, cv2, ejd, bM2, m6t⟩ :=
    abOp hL hd a8Z
  let e := Q.symm.trans (H.trans Q)
  obtain ⟨F, hF, fxF, akw⟩ :=
    abOq hL (hd.trans hdD) oT lP
  have hFQ : k7 (F ∘ Q)
      (Q.source ∩ Q ⁻¹' cdn L D) :=
    AddCircle.abOr (4 * L)
      F (cdn L D) (akw 0 0)
  have hHQ : Q '' H.target ⊆ cdn L D := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hHT] at hx
    exact hUW ((koi hL hd a8Z hx.2).mpr hx.1)
  have hES (z : AddCircle (4 * L) × AddCircle (4 * L))
      (hzQ : z ∈ Q.target)
      (hz : z ∈ ({Q 0} : Set (AddCircle (4 * L) × AddCircle (4 * L)))ᶜ) :
      z ∈ e.source := by
    have hxQ : Q.symm z ∈ Q.source := Q.map_target hzQ
    have hxB : ‖Q.symm z‖ < (4 * L) / 2 := by
      simpa only [Q, AddCircle.fxQ, mem_ofPred_eq] using hxQ
    have aF3 : Q.symm z ≠ 0 := by
      intro he
      apply hz
      exact mem_singleton_iff.mpr ((Q.right_inv hzQ).symm.trans (congrArg Q he))
    have hxH : Q.symm z ∈ H.source := by
      rw [hHS]
      exact ⟨norm_pos_iff.mpr aF3, hxB⟩
    refine ⟨hzQ, hxH, ?_⟩
    rw [AddCircle.fxQ]
    have hxT := H.map_source hxH
    rw [hHT] at hxT
    exact hxT.2
  refine ⟨F ∘ C, F '' N, hF.comp hC (fun z hz => hUW (cv2 hz)),
    hN.image_of_continuousOn (hF.continuousOn.mono hNW), ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨C z, hUN (cv2 hz), rfl⟩
  · intro s hs t ht
    have eoI : ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) ∈
        cdn L (d / 2) := by
      exact Or.inl ⟨mem_univ _, ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩⟩
    change F (C ((s : AddCircle (4 * L)), (t : AddCircle (4 * L)))) = (s, t)
    rw [m6t eoI]
    exact fxF s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro a b
    let T := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
      (AddCircle.openPartialHomeomorphCoe (4 * L) b)
    let A := T.trans Q.symm
    let U := T.source ∩ T ⁻¹' {Q 0}ᶜ
    have hU : IsOpen U :=
      T.continuousOn_toFun.isOpen_inter_preimage T.open_source isClosed_singleton.isOpen_compl
    have b23 : k7 A A.source :=
      (aTW (ℝ × ℝ) A).mp
        (AddCircle.abOs (4 * L) a b) |>.1
    have hH : k7 H H.source :=
      (aTW (ℝ × ℝ) H).mp apQ |>.1
    have lU := (hFQ.comp hH).comp b23
    apply k7.locality
    intro x hx
    by_cases hzQ : T x ∈ Q.target
    · let V := (T.trans e).source
      have hxV : x ∈ V := ⟨hx.1, hES (T x) hzQ hx.2⟩
      refine ⟨V, hxV, ?_⟩
      have hsub : U ∩ V ⊆ A.source ∩ A ⁻¹'
          (H.source ∩ H ⁻¹' (Q.source ∩ Q ⁻¹' cdn L D)) := by
        intro y hy
        have hzE : T y ∈ e.source := hy.2.2
        change (T y ∈ Q.target ∧ Q.symm (T y) ∈ H.source ∧
          H (Q.symm (T y)) ∈ Q.source) at hzE
        refine ⟨⟨hy.2.1, hzE.1⟩, hzE.2.1, hzE.2.2, ?_⟩
        exact hHQ ⟨H (Q.symm (T y)), H.map_source hzE.2.1, rfl⟩
      apply (lU.mono (hU.inter (T.trans e).open_source) hsub).congr
      intro y hy
      change F (Q (H (Q.symm (T y)))) = F (C (T y))
      exact congrArg F (ejd hy.2.2).symm
    · have hzO : T x ∈ O := by
        rintro ⟨y, hyK, he⟩
        exact hzQ (he ▸ Q.map_source (hKS hyK))
      let V := T.source ∩ T ⁻¹' O
      have hV : IsOpen V := T.continuousOn_toFun.isOpen_inter_preimage T.open_source hO
      refine ⟨V, ⟨hx.1, hzO⟩, ?_⟩
      have hsub : U ∩ V ⊆ T.source ∩ T ⁻¹' cdn L D :=
        fun _ hy => ⟨hy.2.1, hUW (hOU hy.2.2)⟩
      apply ((akw a b).mono (hU.inter hV) hsub).congr
      intro y hy
      change F (T y) = F (C (T y))
      exact congrArg F (bM2 hy.2.2).symm
end wZ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "M" => (ℝ × (Fin 2 → ℝ))
variable {X : Type*} [Qc X] {Y : Set X} {ι : Type*}
theorem j3.abJM
    {e : ι → Qa Y V3} {K : Set Y} (hKD : j3 e K)
    {D S : Set X} {eps : ℝ} {U : Set D} (g : (S × Ico (0 : ℝ) eps) ≃ₜ U)
    (c d : cE5 (E := Fin 2 → ℝ) (D := D)
      (fun p => ((g p : D) : X)))
    (B0 B1 : Qa Y V3)
    (hB0 : ∀ i, (e i).symm.trans B0 ∈ jz V3)
    (hB1 : ∀ i, (e i).symm.trans B1 ∈ jz V3)
    (a b : V3 ≃ᴬ[ℝ] M) {Nc Nd : Set Y}
    (a6y : ∀ z ∈ c.original.target, a.symm z ∈ B0.target ∧
      B0.symm (a.symm z) ∈ Nc ∧ c.original.symm z = (B0.symm (a.symm z) : X))
    (hds : d.original.source = (Subtype.val : Y → X) '' (B1.source ∩ Nd))
    (aSG : ∀ z : Y, z ∈ B1.source ∩ Nd → d.original z = b (B1 z))
    (q : M ≃ᴬ[ℝ] V3) :
    (c.chart.transHomeomorph q.toHomeomorph).symm.trans
      (d.chart.transHomeomorph q.toHomeomorph) ∈ jz V3 := by
  have hBB : B0.symm.trans B1 ∈ jz V3 :=
    iOk e B0 B1 (fun x _ => hKD.cover x) hB0 hB1
  have hold : c.original.symm.trans d.original ∈ jz M := by
    apply OpenPartialHomeomorph.iYS
      (Subtype.val : Y → X) Subtype.val_injective B0 B1 hBB a b c.original d.original
    · intro z hz
      exact ⟨(a6y z hz).1, (a6y z hz).2.2⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hds.subset hx
      exact ⟨y, hy.1, rfl, aSG y hy⟩
  have hnew : c.chart.symm.trans d.chart ∈ jz M := by
    apply c.compatible d (fun p => (g p : D).property) ?_ hold
    intro p r hpr
    apply g.injective
    apply Subtype.ext
    exact Subtype.ext hpr
  apply OpenPartialHomeomorph.iYS
    (fun x : X => x) Function.injective_id c.chart d.chart hnew q q
    (c.chart.transHomeomorph q.toHomeomorph) (d.chart.transHomeomorph q.toHomeomorph)
  · intro z hz
    exact ⟨hz, rfl⟩
  · intro x hx
    exact ⟨x, hx, rfl, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (ℝ × ℝ)
local notation "W" => (ℝ × V2)
def aNn : Set W := Icc (-1) 1 ×ˢ sphere 0 (3 / 2)
private theorem knK :
    interior aoP = Ioo (-1) 1 ×ˢ ball (0 : V2) 2 := by
  rw [aoP, interior_prod_eq, interior_Icc, interior_closedBall _ (by norm_num)]
private theorem abJk : interior atW =
    Ioo (-1) 1 ×ˢ {v : V2 | (3 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 2} := by
  have hrep : ((norm : V2 → ℝ) ⁻¹' Icc (3 / 2) 2) =
      closedBall (0 : V2) 2 ∩ (ball 0 (3 / 2))ᶜ := by
    ext v
    simp only [mem_preimage, mem_Icc, mem_inter_iff, mem_compl_iff,
      mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact and_comm
  rw [atW, interior_prod_eq, interior_Icc, hrep, interior_inter,
    interior_closedBall _ (by norm_num), interior_compl, closure_ball _ (by norm_num)]
  congr 1
  ext v
  simp only [mem_inter_iff, mem_compl_iff, mem_ball_zero_iff,
    mem_closedBall_zero_iff, not_le, mem_ofPred_eq]
  exact and_comm
theorem gcc :
    frontier atW = aNn ∪ cE4 := by
  have hc : IsClosed atW :=
    isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm)
  have hL : IsClosed aoP := isClosed_Icc.prod isClosed_closedBall
  rw [frontier, hc.closure_eq, abJk]
  ext x
  change (x ∈ atW ∧ x ∉ Ioo (-1) 1 ×ˢ
    {v : V2 | (3 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 2}) ↔
    x ∈ aNn ∨ (x ∈ frontier aoP ∧ (3 / 2 : ℝ) ≤ ‖x.2‖)
  rw [frontier, hL.closure_eq, knK]
  simp only [atW, aNn, aoP, mem_sdiff,
    mem_prod, mem_preimage, mem_Icc, mem_Ioo, mem_sphere_zero_iff_norm,
    mem_closedBall_zero_iff, mem_ball_zero_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hs, hr0, hr2⟩, hn⟩
    by_cases hr : ‖x.2‖ = (3 / 2 : ℝ)
    · exact Or.inl ⟨hs, hr⟩
    · right
      refine ⟨⟨⟨hs, hr2⟩, ?_⟩, hr0⟩
      rintro ⟨hsi, hri⟩
      exact hn ⟨hsi, lt_of_le_of_ne hr0 (Ne.symm hr), hri⟩
  · rintro (⟨hs, hr⟩ | ⟨⟨⟨hs, hr2⟩, hn⟩, hr0⟩)
    · refine ⟨⟨hs, ?_, ?_⟩, ?_⟩
      · exact hr.ge
      · linarith
      · intro hi
        exact (lt_irrefl (3 / 2 : ℝ)) (hr ▸ hi.2.1)
    · exact ⟨⟨hs, hr0, hr2⟩, fun hi => hn ⟨hi.1, hi.2.2⟩⟩
private theorem m4Y : aNn ∩ cE4 = bc7 := by
  ext x
  constructor
  · rintro ⟨hxI, xQ⟩
    refine ⟨?_, hxI.2⟩
    have hn : ‖x.2‖ = (3 / 2 : ℝ) := mem_sphere_zero_iff_norm.mp hxI.2
    have hs : x.1 = -1 ∨ x.1 = 1 := by
      by_contra h
      push Not at h
      apply xQ.1.2
      rw [knK]
      exact ⟨⟨lt_of_le_of_ne hxI.1.1 (Ne.symm h.1),
        lt_of_le_of_ne hxI.1.2 h.2⟩, mem_ball_zero_iff.mpr (by linarith)⟩
    simpa only [mem_insert_iff, mem_singleton_iff] using hs
  · intro hx
    have hs : x.1 = -1 ∨ x.1 = 1 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hx.1
    have hsI : x.1 ∈ Icc (-1 : ℝ) 1 := by
      rcases hs with hs | hs <;> rw [hs] <;> norm_num
    have hn : ‖x.2‖ = (3 / 2 : ℝ) := mem_sphere_zero_iff_norm.mp hx.2
    refine ⟨⟨hsI, hx.2⟩, ⟨?_, hn.ge⟩⟩
    refine ⟨subset_closure ⟨hsI, mem_closedBall_zero_iff.mpr (by linarith)⟩, ?_⟩
    intro hi
    rw [knK] at hi
    rcases hs with hs | hs
    · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hi.1.1)
    · exact (lt_irrefl (1 : ℝ)) (hs ▸ hi.1.2)
private def iYR (i : Fin 4) : W →L[ℝ] ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ V2),
    -((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ V2)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ V2),
    -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ V2))] i
private theorem abJl (x : W) (i : Fin 4) : iYR i x ≤ ‖x.2‖ := by
  change iYR i x ≤ max |x.2.1| |x.2.2|
  fin_cases i
  · exact (le_abs_self _).trans (le_max_left _ _)
  · exact (neg_le_abs _).trans (le_max_left _ _)
  · exact (le_abs_self _).trans (le_max_right _ _)
  · exact (neg_le_abs _).trans (le_max_right _ _)
private theorem abJm (x : W) : ∃ i, iYR i x = ‖x.2‖ := by
  by_cases h : |x.2.1| ≤ |x.2.2|
  · rcases le_total 0 x.2.2 with hp | hn
    · refine ⟨2, ?_⟩
      change x.2.2 = max |x.2.1| |x.2.2|
      rw [max_eq_right h, abs_of_nonneg hp]
    · refine ⟨3, ?_⟩
      change -x.2.2 = max |x.2.1| |x.2.2|
      rw [max_eq_right h, abs_of_nonpos hn]
  · rcases le_total 0 x.2.1 with hp | hn
    · refine ⟨0, ?_⟩
      change x.2.1 = max |x.2.1| |x.2.2|
      rw [max_eq_left (not_le.mp h).le, abs_of_nonneg hp]
    · refine ⟨1, ?_⟩
      change -x.2.1 = max |x.2.1| |x.2.2|
      rw [max_eq_left (not_le.mp h).le, abs_of_nonpos hn]
private theorem abJn :
    fF (id : W → W) cE4 := by
  have hbase : alF.base 2 = closedBall (0 : V2) 2 := by
    ext v
    simp only [alF.base, mem_prod, mem_Icc, mem_closedBall_zero_iff,
      Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  have aPN := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
    (alF.b22 (by norm_num : (0 : ℝ) < 2))
  rw [hbase] at aPN
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := aPN
  let J := K.aVZ aoP
  have hJ : J.faces.Finite := K.a8i aoP hK
  have hJs : J.space = frontier aoP := K.a8j
    (isClosed_Icc.prod isClosed_closedBall)
    ((convex_Icc (-1 : ℝ) 1).prod (convex_closedBall (0 : V2) 2))
    ⟨0, by rw [knK]; norm_num [mem_ball_zero_iff]⟩ hKs
  choose L hL hLs using fun i : Fin 4 => J.fs5 hJ
    (iYR i).toLinearMap.toAffineMap (3 / 2) 2
  obtain ⟨N, hN, hNs, _⟩ := SimplicialComplex.bcW L hL
  have oD : N.space = cE4 := hNs.trans (by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [hLs i, hJs] at hi
      exact ⟨hi.1, hi.2.1.trans (abJl x i)⟩
    · intro hx
      obtain ⟨i, hi⟩ := abJm x
      refine ⟨i, ?_⟩
      rw [hLs i, hJs]
      refine ⟨hx.1, ?_⟩
      change iYR i x ∈ Icc (3 / 2 : ℝ) 2
      rw [hi]
      exact ⟨hx.2, mem_closedBall_zero_iff.mp
        (((isClosed_Icc.prod isClosed_closedBall : IsClosed aoP).frontier_subset hx.1).2)⟩)
  exact ⟨N, hN, oD, N.wY (ContinuousAffineMap.id ℝ W)⟩
theorem rjR {T : Set W}
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (apy : T ∩ frontier aoP = bc7)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x) :
    ∃ e : frontier atW ≃ₜ (T ∪ cE4 : Set W), e.f8 ∧
      (∀ x : aNn, ∀ hx : (x : W) ∈ frontier atW,
        (e ⟨x, hx⟩ : W) = tau x) ∧
      ∀ x : cE4, ∀ hx : (x : W) ∈ frontier atW,
        (e ⟨x, hx⟩ : W) = x := by
  have fxG : T ∩ cE4 = bc7 := by
    ext x
    constructor
    · intro hx
      exact apy ▸ ⟨hx.1, hx.2.1⟩
    · intro hx
      have h := apy.symm ▸ hx
      exact ⟨h.1, h.2, (mem_sphere_zero_iff_norm.mp hx.2).ge⟩
  let d := Homeomorph.refl cE4
  have hd : d.f8 := ⟨id, abJn, fun _ => rfl⟩
  have hover (x : aNn) : (x : W) ∈ cE4 ↔
      (tau x : W) ∈ cE4 := by
    constructor
    · intro hx
      have hr : (x : W) ∈ bc7 := m4Y ▸ ⟨x.property, hx⟩
      rwa [hfix x hr]
    · intro hx
      have hr : (tau x : W) ∈ bc7 := fxG ▸ ⟨(tau x).property, hx⟩
      have hpre := m4Y.symm ▸ hr
      let y : aNn := ⟨tau x, hpre.1⟩
      have heq : tau y = tau x := Subtype.ext (hfix y hr)
      have hxy := tau.injective heq
      have hval : (x : W) = tau x := (congrArg Subtype.val hxy).symm
      rwa [hval]
  obtain ⟨H, hH, hinner, o9⟩ := Homeomorph.a8h tau d kB hd hover
    (fun x hxI xQ => hfix ⟨x, hxI⟩ (m4Y ▸ ⟨hxI, xQ⟩))
  let e := (Homeomorph.setCongr gcc).trans H
  refine ⟨e, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hfeq⟩ := hH
    refine ⟨f, gcc.symm ▸ hf, ?_⟩
    intro x
    exact hfeq ((Homeomorph.setCongr gcc) x)
  · intro x hx
    exact hinner x
  · intro x hx
    exact o9 x
end PoincareMT.aY.afP
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem rlc (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    interior {x | 0 ≤ ell x} = {x | 0 < ell x} ∧
      closure (interior {x | 0 ≤ ell x}) = {x | 0 ≤ ell x} := by
  have hopen : IsOpenMap (ell : V3 → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hint : interior {x | 0 ≤ ell x} = {x | 0 < ell x} := by
    change interior ((ell : V3 → ℝ) ⁻¹' Ici 0) = (ell : V3 → ℝ) ⁻¹' Ioi 0
    rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
  refine ⟨hint, ?_⟩
  rw [hint]
  change closure ((ell : V3 → ℝ) ⁻¹' Ioi 0) = (ell : V3 → ℝ) ⁻¹' Ici 0
  rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
private theorem abM6 (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    ∃ a : V3 ≃ᴬ[ℝ] V3, ∀ x, a x 0 = ell x := by
  exact rjt ell hell
variable {X : Type*} [Qc X] {ι : Type*}
theorem j3.aJn {e : ι → Qa X V3}
    {K : Set X} (hK : j3 e K) : closure (interior K) = K := by
  apply Subset.antisymm (closure_minimal interior_subset hK.closed)
  intro x hx
  by_cases hi : x ∈ interior K
  · exact subset_closure hi
  have hf : x ∈ frontier K := ⟨hK.closed.closure_eq.symm ▸ hx, hi⟩
  obtain ⟨ell, v, B, hv, hxB, _, _, kF⟩ := hK.halfspace x hf
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro hz
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [hz] at hv'
    norm_num at hv'
  have himage : B.IsImage K {z | 0 ≤ ell z} := fun {y} hy => (kF y hy).symm
  apply (himage.interior.closure.apply_mem_iff hxB).mp
  rw [(rlc ell hell).2]
  exact (kF x hxB).mp hx
variable [T2Space X] [CompactSpace X]
theorem j3.abM7
    (brown : dhy) {Y : Set X} (hY : IsOpen Y)
    {e : ι → Qa Y V3} {K : Set Y}
    (hK : Qe K) (hKD : j3 e K)
    (s : oG e (frontier K))
    (c : Qa X V3)
    (hc : (interior ((Subtype.val : Y → X) '' K))ᶜ ⊆ c.source) :
    aPk V3 (interior ((Subtype.val : Y → X) '' K))ᶜ
      ((Subtype.val : Y → X) '' frontier K) := by
  classical
  let x0 : sphere (0 : V3) 1 := ⟨fun _ => 1, by simp⟩
  let : Nonempty Y := ⟨(s.parametrization x0 : Y)⟩
  let j : Qa Y X :=
    hY.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Y → X)
  have hjs : j.source = univ := rfl
  have hjt : j.target = Y := by simp [j]
  let KX : Set X := (Subtype.val : Y → X) '' K
  let D : Set X := (interior KX)ᶜ
  let S : Set X := (Subtype.val : Y → X) '' frontier K
  have hKX : Qe KX := hK.image continuous_subtype_val
  have hD : IsClosed D := isOpen_interior.isClosed_compl
  have hjK : j.IsImage K KX := by
    intro y _
    change (y : X) ∈ (Subtype.val : Y → X) '' K ↔ y ∈ K
    exact Subtype.val_injective.mem_set_image
  have abM8 : closure (interior KX) = KX := by
    apply Subset.antisymm (closure_minimal interior_subset hKX.isClosed)
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ closure (interior K) := hKD.aJn.symm ▸ hy
    exact closure_mono (hY.isOpenMap_subtype_val.image_interior_subset K)
      (image_closure_subset_closure_image continuous_subtype_val ⟨y, hy', rfl⟩)
  have aHS : frontier KX = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hKX.isClosed.frontier_subset hx
      exact ⟨y, (hjK.frontier.apply_mem_iff (hjs.symm ▸ mem_univ y)).mp hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hjK.frontier.apply_mem_iff (hjs.symm ▸ mem_univ y)).mpr hy
  have bhB : frontier D = S := by
    calc
      frontier D = frontier KX := by
        change frontier ((interior KX)ᶜ) = frontier KX
        rw [frontier_compl]
        simp only [frontier, abM8, interior_interior, hKX.isClosed.closure_eq]
      _ = S := aHS
  let T : Set V3 := c '' D
  have hT : Qe T := hD.isCompact.image_of_continuousOn (c.continuousOn.mono hc)
  have hcD : c.IsImage D T := by
    intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (c.injOn (hc hy) hx heq) ▸ hy
    · intro hxD
      exact mem_image_of_mem c hxD
  have c4Y : frontier T = c '' frontier D := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := hT.isClosed.frontier_subset hz
      exact ⟨x, (hcD.frontier.apply_mem_iff (hc hx)).mp hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hcD.frontier.apply_mem_iff (hc (hD.frontier_subset hx))).mpr hx
  let jS : frontier K ≃ₜ S := j.homeomorphOfImageSubsetSource
    (by rw [hjs]; exact subset_univ _) rfl
  let cS : frontier D ≃ₜ frontier T := c.homeomorphOfImageSubsetSource
    (hD.frontier_subset.trans hc) c4Y.symm
  let sT : sphere (0 : V3) 1 ≃ₜ frontier T :=
    ((s.parametrization.trans jS).trans (Homeomorph.setCongr bhB.symm)).trans cS
  have eTP : ∀ z ∈ frontier T,
      ∃ B : Qa V3 V3, z ∈ B.source ∧
        B z 0 = 0 ∧ ∀ w ∈ B.source, w ∈ T ↔ 0 ≤ B w 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := c4Y.subset hz
    obtain ⟨y, hy, rfl⟩ := bhB.subset hx
    obtain ⟨ell, v, B, hv, hyB, hzero, _, kF⟩ := hKD.halfspace y hy
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro hz
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [hz] at hv'
      norm_num at hv'
    have hneg : (-ell).toAffineMap.linear ≠ 0 := by
      intro hz
      apply hell
      apply LinearMap.ext
      intro u
      have hu := congrArg (fun f : V3 →ₗ[ℝ] ℝ => f u) hz
      change -(ell.toAffineMap.linear u) = 0 at hu
      exact neg_eq_zero.mp hu
    obtain ⟨a, ha⟩ := abM6 (-ell) hneg
    let F := j.trans c
    let B' := (F.symm.trans B).transHomeomorph a.toHomeomorph
    have hyD : (y : X) ∈ D := hD.frontier_subset hx
    have hyF : y ∈ F.source := by
      refine ⟨?_, hc hyD⟩
      change y ∈ j.source
      rw [hjs]
      exact mem_univ y
    have m4Q : c (y : X) ∈ B'.source := by
      change F y ∈ F.target ∧ F.symm (F y) ∈ B.source
      exact ⟨F.map_source hyF, by rw [F.left_inv hyF]; exact hyB⟩
    refine ⟨B', m4Q, ?_, ?_⟩
    · change a (B (F.symm (F y))) 0 = 0
      rw [F.left_inv hyF, ha]
      change -ell (B y) = 0
      rw [hzero, neg_zero]
    · intro w hw
      have hwF : w ∈ F.target := hw.1
      have hwB : F.symm w ∈ B.source := hw.2
      have hwc : w ∈ c.target := hwF.1
      have hwj : c.symm w ∈ j.target := hwF.2
      have aOM : (F.symm w : X) = c.symm w := j.right_inv hwj
      have hBF : B.IsImage K {u | 0 ≤ ell u} := fun {u} hu => (kF u hu).symm
      have hBi : B.IsImage (interior K) {u | 0 < ell u} := by
        simpa only [(rlc ell hell).1] using hBF.interior
      have hwi : c.symm w ∈ interior KX ↔ F.symm w ∈ interior K := by
        rw [← aOM]
        exact hjK.interior.apply_mem_iff (hjs.symm ▸ mem_univ _)
      change w ∈ T ↔ 0 ≤ a (B (F.symm w)) 0
      rw [ha]
      change w ∈ T ↔ 0 ≤ -ell (B (F.symm w))
      rw [neg_nonneg]
      calc
        w ∈ T ↔ c.symm w ∈ D := (hcD.symm_apply_mem_iff hwc).symm
        _ ↔ ¬ F.symm w ∈ interior K := not_congr hwi
        _ ↔ ¬ 0 < ell (B (F.symm w)) := not_congr (hBi.apply_mem_iff hwB).symm
        _ ↔ ell (B (F.symm w)) ≤ 0 := not_lt
  have hpair := rjw brown hT sT eTP
  apply hpair.bnm (show S ⊆ D from by
    rw [← bhB]
    exact hD.frontier_subset)
    (c.homeomorphOfImageSubsetSource hc rfl)
  intro x
  change (x : X) ∈ S ↔ c (x : X) ∈ frontier T
  rw [← bhB]
  exact (hcD.frontier.apply_mem_iff (hc x.property)).symm
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.aIv
variable {E F : Type*}
  [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem abSj
    (W : aIv E) (hdim : Module.finrank ℝ E = 3)
    (dJV : W.bRc)
    (fxV : W.bwY)
    (bi8 : W.cxf) (c : ℝ) (gbN : W.aDx c ≠ 0)
    {D : Set F} (hD : Qe D) (hcv : Convex ℝ D)
    (hne : (interior D).Nonempty) (cMd : Module.finrank ℝ F = 3)
    (e : W.carrier ≃ₜ frontier D) (he : e.f8)
    {C : Set E} (hC : Convex ℝ C) (hWC : W.carrier ⊆ interior C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, W.height.linear v = 1 ∧ ∃ d s s' rim : Set E,
      c8 (ℝ × ℝ) d rim ∧
      c8 (ℝ × ℝ) s rim ∧
      c8 (ℝ × ℝ) s' rim ∧
      d ⊆ {x | W.height x = c} ∧ d ∩ W.carrier = rim ∧
      s ∪ s' = W.carrier ∧ s ∩ s' = rim ∧
      s ∩ d = rim ∧ s' ∩ d = rim ∧ d ⊆ interior C ∧
      ∃ δ : ℝ, δ ∈ Ioo 0 ε ∧ ∃ H G : E ≃ₜ E,
        (∀ K : SimplicialComplex ℝ E, K.faces.Finite →
          fF (H : E → E) K.space) ∧
        (∀ K : SimplicialComplex ℝ E, K.faces.Finite →
          fF (G : E → E) K.space) ∧
        (∀ x, x ∉ interior C → H x = x ∧ G x = x) ∧
        (∀ x, δ ≤ |W.height x - c| → H x = x ∧ G x = x) ∧
        H '' C = C ∧ G '' C = C ∧
        ∃ L R : aIv E,
          L.carrier = H '' (s ∪ d) ∧ R.carrier = G '' (s' ∪ d) ∧
          L.height = W.height - AffineMap.const ℝ E c ∧
          R.height = W.height - AffineMap.const ℝ E c ∧
          L.carrier ⊆ interior C ∧ R.carrier ⊆ interior C ∧
          L.complexity + R.complexity < W.complexity ∧
          L.bRc ∧ R.bRc ∧
          L.bwY ∧ R.bwY ∧
          L.cxf ∧ R.cxf ∧
          (∃ eL : L.carrier ≃ₜ frontier (aoI.aqr 1), eL.f8) ∧
          (∃ eR : R.carrier ≃ₜ frontier (aoI.aqr 1), eR.f8) := by
  have hzero : (W.bX7 c).aDx 0 ≠ 0 := by
    simpa only [abSy, zero_add] using gbN
  obtain ⟨v, hv, d, s, s', rim, hd, hs, hs', aiW, hcap, hss, hinter,
      hsd, fxX, hdC, δ, hδ, H, G, cWL, cWM, hfix, abC, _, _,
      L, R, hL, hR, hLA, hRA, hLC, hRC, aRe, gcv, gcw,
      gcx, gcy, gcz, gcA, m7i, m7j⟩ :=
    (W.bX7 c).abRj hdim
      (dJV.bX7 c) (fxV.bX7 c) (bi8.bX7 c) hzero
      hD hcv hne cMd e he isOpen_interior hC.interior hWC hε
  have hHC : H '' C = C := H.fxp
    (fun x hx => (hfix x (fun hi => hx (interior_subset hi))).1)
  have hGC : G '' C = C := G.fxp
    (fun x hx => (hfix x (fun hi => hx (interior_subset hi))).2)
  have hv' : W.height.linear v = 1 := by
    simpa only [bX7, AffineMap.sub_linear, AffineMap.const_linear, sub_zero] using hv
  refine ⟨v, hv', d, s, s', rim, hd, hs, hs', ?_, hcap, hss, hinter,
    hsd, fxX, hdC, δ, hδ, H, G, cWL, cWM, hfix, ?_, hHC, hGC,
    L, R, hL, hR, hLA, hRA, hLC, hRC, ?_, gcv, gcw,
    gcx, gcy, gcz, gcA, m7i, m7j⟩
  · simpa only [koJ, sub_eq_zero] using aiW
  · exact abC
  · simpa only [abSz] using aRe
end Geometry.aIv
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (C : ahm A)
  (p : aqG.{u}.carrier)
theorem qJH :
    (coI C p).map '' (C.map '' Metric.ball 0 (3 / 2)) =
      (bBj p).map '' Metric.ball 0 (3 / 2) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [kbj C p
      (Metric.ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2) hz)]
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨C.map z, ⟨z, hz, rfl⟩, kbj C p
      (Metric.ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2) hz)⟩
variable {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (B₀ B₁ : ahm A)
  (hB₀ : B₀.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
  (hB₁ : B₁.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1)
def efO : Set A.carrier :=
  (C.map '' Metric.ball 0 (3 / 2)) \ (B₀.closedBall ∪ B₁.closedBall)
def efN : Set aqG.{u}.carrier :=
  ((bBj p).map '' Metric.ball 0 (3 / 2)) \
    ((bNa B₀ C p ha ha8 hB₀).closedBall ∪
      (bNa B₁ C p ha ha8 hB₁).closedBall)
theorem qJI :
    (coI C p).map '' efO C B₀ B₁ =
      efN C p ha ha8 B₀ B₁ hB₀ hB₁ := by
  unfold efN efO
  rw [qJJ, qJJ, ← Set.image_union]
  let E := coI C p
  have ahJ : B₀.closedBall ∪ B₁.closedBall ⊆ C.map '' Metric.ball 0 2 :=
    Set.union_subset (qJK B₀ C hB₀)
      (qJK B₁ C hB₁)
  have cQ : C.map '' Metric.ball 0 (3 / 2) ⊆ C.map '' Metric.ball 0 2 :=
    Set.image_mono (Metric.ball_subset_ball (by norm_num))
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨(qJH C p).subset ⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    have heq : z = x := E.tA.injOn (ahJ hz) (cQ hx.1) hzx
    exact hx.2 (heq ▸ hz)
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := (qJH C p).symm ▸ hy.1
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    intro hxb
    exact hy.2 ⟨x, hxb, hxy⟩
theorem aagX : IsOpen (efO C B₀ B₁) :=
  (ka8 C (3 / 2) (by norm_num)).sdiff
    ((bGR B₀ 1 (by norm_num)).isClosed.union
      (bGR B₁ 1 (by norm_num)).isClosed)
theorem aagY :
    IsOpen (efN C p ha ha8 B₀ B₁ hB₀ hB₁) :=
  (ka8 (bBj p) (3 / 2) (by norm_num)).sdiff
    ((bGR (bNa B₀ C p ha ha8 hB₀)
      1 (by norm_num)).isClosed.union
      (bGR (bNa B₁ C p ha ha8 hB₁)
        1 (by norm_num)).isClosed)
noncomputable def aagZ :
    ak4 A aqG.{u} (efO C B₀ B₁)
      (efN C p ha ha8 B₀ B₁ hB₀ hB₁) := by
  let E := coI C p
  have hsource : efO C B₀ B₁ ⊆ C.map '' Metric.ball 0 2 :=
    Set.sdiff_subset.trans (Set.image_mono (Metric.ball_subset_ball (by norm_num)))
  have htarget : efN C p ha ha8 B₀ B₁ hB₀ hB₁ ⊆
      (bBj p).map '' Metric.ball 0 2 :=
    Set.sdiff_subset.trans (Set.image_mono (Metric.ball_subset_ball (by norm_num)))
  exact {
    map := E.map
    inverse := E.inverse
    aoi := qJI C p ha ha8 B₀ B₁ hB₀ hB₁
    axZ := by
      rw [← qJI C p ha ha8 B₀ B₁ hB₀ hB₁]
      exact E.tA.image_image' hsource
    tA := E.tA.mono hsource
    z7 := E.z7.mono htarget
    agA := E.agA.mono hsource
    yF := E.yF.mono htarget }
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
local instance : LocallyConnectedSpace (F.slice (F.event T hT).kQ).carrier :=
  ChartedSpace.locallyConnectedSpace cZ _
local instance : LocallyConnectedSpace (bQD F T hT) :=
  (bQD F T hT).isOpen.locallyConnectedSpace
local instance : LocallyConnectedSpace (azS F T hT) :=
  (azS F T hT).isOpen.locallyConnectedSpace
def qFc : Bool ⊕ Fin (F.event T hT).w6 →
    TopologicalSpace.Opens (F.slice (F.event T hT).kQ).carrier
  | Sum.inl false => bQD F T hT
  | Sum.inl true => azS F T hT
  | Sum.inr i => ⟨(P i).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1),
      (P i).b7v.open_target⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem aaiX :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (iLL F T hT P) := by
  intro x
  cases x with
  | inl p =>
      have hq := aaiU (F.slice T) (aN6 F T hT P) p
      exact hq.of_comp (f := iLL F T hT P)
        (aaiN F T hT P p)
  | inr d =>
      have hq := aaiV (F.slice T) (aN6 F T hT P) d
      exact hq.of_comp (f := iLL F T hT P)
        (aaiR F T hT P d)
noncomputable def aafI :
    Diffeomorph (𝓡 3) (𝓡 3)
      (a5Y (F.slice T) (aN6 F T hT P)).carrier
      (aN5 F T hT P Set.univ).carrier ∞ :=
  (aaiX F T hT P).diffeomorphOfBijective
    ⟨aaiE F T hT P, aaiH F T hT P⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (x : azS F T hT) (D : l5.{u})
  (B : b2U F T hT P x → ahm D)
  (E : ak4 D (av7 (dHs F T hT) x)
    (⋃ i, (B i).closedBall)ᶜ univ)
noncomputable def z9i :
    ak4 D
      (av7 (aN6 F T hT P)
        (azT F T hT P x))
      (⋃ i, (B i).closedBall)ᶜ
      (⋃ i, (dW8 F T hT P x i).closedBall)ᶜ :=
  cDF E (iKJ F T hT P x)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
variable {A B : l5.{u}}
noncomputable def qIE
    {U W : Set A.carrier} {V : Set B.carrier}
    (E : ak4 A B U V)
    (H : Diffeomorph (𝓡 3) (𝓡 3) B.carrier B.carrier ∞)
    (hH : H '' V ⊆ V) (hW : W = E.inverse '' (H '' V)) :
    ak4 A B W V := by
  have hWU : W ⊆ U := by
    rw [hW]
    exact (image_mono hH).trans E.axZ.subset
  have hmap (x : A.carrier) (hx : x ∈ W) : H.symm (E.map x) ∈ V := by
    rw [hW] at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
    rw [E.z7 (hH (mem_image_of_mem H hy)), H.symm_apply_apply]
    exact hy
  have yQ (y : B.carrier) (hy : y ∈ V) : E.inverse (H y) ∈ W := by
    rw [hW]
    exact mem_image_of_mem _ (mem_image_of_mem _ hy)
  refine {
    map := H.symm ∘ E.map
    inverse := E.inverse ∘ H
    aoi := ?_
    axZ := ?_
    tA := ?_
    z7 := ?_
    agA := H.symm.contMDiff.comp_contMDiffOn (E.agA.mono hWU)
    yF := E.yF.comp H.contMDiff.contMDiffOn
      (fun y hy => hH (mem_image_of_mem H hy)) }
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hmap x hx
    · intro y hy
      refine ⟨E.inverse (H y), yQ y hy, ?_⟩
      change H.symm (E.map (E.inverse (H y))) = y
      rw [E.z7 (hH (mem_image_of_mem H hy)), H.symm_apply_apply]
  · rw [image_comp, hW]
  · intro x hx
    change E.inverse (H (H.symm (E.map x))) = x
    rw [H.apply_symm_apply, E.tA (hWU hx)]
  · intro y hy
    change H.symm (E.map (E.inverse (H y))) = y
    rw [E.z7 (hH (mem_image_of_mem H hy)), H.symm_apply_apply]
theorem aaew
    (A : l5.{u}) (C : bhy A.carrier)
    (H : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞)
    (hH : H '' closure C.ayh ⊆ C.ayh)
    (D : ahm aTR.{u})
    (hD : D.closedBallᶜ =
      (dXf A C.cJa).inverse ''
        (H '' C.ayh))
    {r : ℝ} (hr : r ≤ 1)
    (ad6 : ∀ (z : aZ) (s : ℝ), |s| < r →
      D.map ((1 + s) • z.val) =
        (dXf A C.cJa).inverse
          (H (C.collar (z, -s)))) :
    let E := qIE
      (dXf A C.cJa) H
      ((image_mono subset_closure).trans hH) hD
    ∀ (z : aZ) (s : ℝ), s ∈ Ioo (-r) 0 →
      C.collar (z, s) = E.map (D.map ((1 - s) • z.val)) := by
  intro E z s hs
  have hsr : |-s| < r := by rw [abs_neg, abs_of_neg hs.2]; linarith [hs.1]
  have hs1 : s ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith [hs.1, hs.2]
  have hU : C.collar (z, s) ∈ C.ayh :=
    (ka3 C z hs1).mpr hs.2
  have hHU : H (C.collar (z, s)) ∈ C.ayh :=
    hH (mem_image_of_mem _ (subset_closure hU))
  change C.collar (z, s) = H.symm
    ((dXf A C.cJa).map
      (D.map ((1 - s) • z.val)))
  rw [sub_eq_add_neg, ad6 z (-s) hsr, neg_neg,
    (dXf A C.cJa).z7 hHU,
    H.symm_apply_apply]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S R : Set (Fin (F.event T hT).w6)) (hSR : S ⊆ R)
noncomputable def qJi : Set (aN5 F T hT P R).carrier :=
  ⋃ a : {a : R × Bool // a.1.val ∉ S}, (bYv F T hT P R a.val).closedBall
theorem aafN (j : efJ F T hT P S R)
    (b : {a : R × Bool // a.1.val ∉ S}) :
    Disjoint (Set.range (dXi F T hT P S R hSR j))
      (bYv F T hT P R b.val).closedBall := by
  cases j with
  | inl y =>
      apply (qGb F T hT P R b.val).symm.mono_left
      rintro q ⟨x, rfl⟩
      exact ⟨a9w F T hT P R (.inl y) x,
        cLk F T hT P R y x⟩
  | inr a =>
      have hab : dfK F T hT S R hSR a ≠ b.val := by
        intro h
        exact b.property ((congrArg (fun z : R × Bool => z.1.val) h) ▸ a.1.property)
      exact (f41 F T hT P R _ b.val hab).mono_right
        (z92 F T hT P R b.val)
theorem aafO :
    (bM9 F T hT P S R hSR : Set (aN5 F T hT P R).carrier) =
      (qJi F T hT P S R)ᶜ := by
  classical
  apply Set.Subset.antisymm
  · intro q hq hnew
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hnew
    exact Set.disjoint_left.mp (aafN F T hT P S R hSR j b) hj hb
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
        rcases z with ⟨j, x⟩
        cases j with
        | inl y =>
            intro _
            exact Set.mem_iUnion.mpr ⟨Sum.inl y, Set.mem_range_self x⟩
        | inr a =>
            intro hnew
            by_cases ha : a.1.val ∈ S
            · let b : S × Bool := (⟨a.1.val, ha⟩, a.2)
              have hab : dfK F T hT S R hSR b = a := Prod.ext (Subtype.ext rfl) rfl
              refine Set.mem_iUnion.mpr ⟨Sum.inr b, x, ?_⟩
              change a5Z F T hT P R
                (.inr (dfK F T hT S R hSR b)) x = _
              rw [hab]
              rfl
            · have hx : 1 < ‖x.val‖ := by
                by_contra hn
                apply hnew
                refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
                rw [kat]
                exact ⟨x, le_of_not_gt hn, rfl⟩
              have hmem := fsl F T hT P S R hSR
                (aL9 F T hT P R a x)
              change a5Z F T hT P R (.inr a) x ∈
                bM9 F T hT P S R hSR
              rw [← gPQ F T hT P R a x hx]
              exact hmem
noncomputable def fsm : Set (aN5 F T hT P S).carrier :=
  aNk F T hT P S ''
    {y : aEE F T hT P S | y.val ∈ cUM F T hT P (R \ S)}
theorem aafP (j : efJ F T hT P S R) :
    Disjoint (Set.range (eZT F T hT P S R hSR j))
      (fsm F T hT P S R) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨x, rfl⟩ ⟨y, hy, heq⟩
  cases j with
  | inl z =>
      have h := (dHr F T hT P S).injective heq
      have hmem : y.val ∈ aEE F T hT P R := by
        rw [h]
        exact (a9w F T hT P R (.inl z) x).property
      exact (mAv F T hT P S R hSR y).mp hmem hy
  | inr a =>
      obtain ⟨hx, hxy⟩ := (f5m F T hT P S y a x).mp heq
      rw [← qGm F T hT P S R hSR a x hx] at hxy
      have hmem : y.val ∈ aEE F T hT P R := by
        rw [hxy]
        exact (aL9 F T hT P R (dfK F T hT S R hSR a) x).property
      exact (mAv F T hT P S R hSR y).mp hmem hy
theorem mBC :
    Set.range (efK F T hT P S R hSR) = (fsm F T hT P S R)ᶜ := by
  apply Set.Subset.antisymm
  · intro q hq hnew
    rw [aafQ] at hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    exact Set.disjoint_left.mp (aafP F T hT P S R hSR j) hj hnew
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
        rcases z with ⟨j, x⟩
        cases j with
        | inl y =>
            intro hnew
            let p := a9w F T hT P S (.inl y) x
            have hp : p.val ∉ cUM F T hT P (R \ S) := by
              intro hbad
              exact hnew ⟨p, hbad, cLk F T hT P S y x⟩
            let r : aEE F T hT P R :=
              ⟨p.val, (mAv F T hT P S R hSR p).mpr hp⟩
            refine ⟨⟨aNk F T hT P R r,
              fsl F T hT P S R hSR r⟩, ?_⟩
            rw [qJj]
            have heq : dfJ F T hT P S R hSR r = p := Subtype.ext rfl
            rw [heq]
            exact cLk F T hT P S y x
        | inr a =>
            intro _
            exact ⟨⟨a5Z F T hT P R
              (.inr (dfK F T hT S R hSR a)) x,
                Set.mem_iUnion.mpr ⟨Sum.inr a, Set.mem_range_self x⟩⟩,
                  aafR F T hT P S R hSR a x⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
theorem aacZ (z : aZ) {t : ℝ} (ht : 0 < t) :
    cUR (t • z.val) = aFY t • z.val := by
  rw [cUR, bwF, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    show ‖z.val‖ = 1 by simp, mul_one, smul_smul, div_mul_cancel₀ _ ht.ne']
noncomputable def cDN (a : vG)
    (L : cZ ≃L[ℝ] cZ) :
    Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞ :=
  a4P
    (L.trans (cUN a).toContinuousLinearEquiv)
theorem aac0 (a : vG)
    (L : cZ ≃L[ℝ] cZ) (z : aZ) :
    (cDN a L z).val =
      cUN a (a4P L z).val := by
  rw [cDN, iKH]
  change ‖cUN a (L z.val)‖⁻¹ •
      cUN a (L z.val) = _
  rw [(cUN a).norm_map, iKH,
    map_smul]
variable (B₀ B₁ : ahm aqG.{u})
  (hdisjoint : Disjoint (B₀.map '' Metric.ball 0 2) (B₁.map '' Metric.ball 0 2))
noncomputable def iLh
    (D : ae2 (f5d B₀ B₁ hdisjoint).closedBallᶜ) :
    ae2 (B₀.closedBall ∪ B₁.closedBall)ᶜ :=
  qED (kaS B₀ B₁ hdisjoint) D
theorem aacN
    (D : ae2 (f5d B₀ B₁ hdisjoint).closedBallᶜ)
    (L : cZ ≃L[ℝ] cZ)
    (hinner : ∀ z : aZ, ∀ t : ℝ, 1 < t → t ≤ 5 / 4 →
      D.inverse ((f5d B₀ B₁ hdisjoint).map (t • z.val)) =
        (a4P L z, 1 - 1 / t))
    (z : aZ) {t : ℝ} (ht : 1 < t) (htop : t ≤ 5 / 4) :
    (iLh B₀ B₁ hdisjoint D).inverse (B₁.map (t • z.val)) =
      (a4P L z, 1 - 1 / t) := by
  have hball : t • z.val ∈ Metric.ball (0 : cZ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans ht), show ‖z.val‖ = 1 by simp, mul_one]
    linarith
  change D.inverse ((gP8 B₀).map (B₁.map (t • z.val))) = _
  exact hinner z t ht htop
variable (a : vG) (L₀ : cZ ≃L[ℝ] cZ)
  {b : ℝ} (hb : 0 < b)
  (hcenter : (B₀.map 0).down = a)
  (hnormal : ∀ x : cZ, ‖x‖ ≤ 5 / 4 →
    B₀.map x = ULift.up (blF (-a) (L₀ (b • x))))
include hb hcenter hnormal in
theorem aac1 (z : aZ) {t : ℝ}
    (ht : 1 < t) (htop : t < 2) (bJg : aFY t ≤ 5 / 4) :
    (kaS B₀ B₁ hdisjoint).map (B₀.map (t • z.val)) =
      ULift.up ((4 / (b * aFY t * ‖L₀ z.val‖)) •
        (cDN a L₀ z).val) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hu : 0 < aFY t := (fsh t).mpr ht
  have hball : t • z.val ∈ Metric.ball (0 : cZ) 2 := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht0, show ‖z.val‖ = 1 by simp, mul_one] using htop
  have hnorm : ‖aFY t • z.val‖ ≤ 5 / 4 := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hu,
      show ‖z.val‖ = 1 by simp, mul_one] using bJg
  rw [aac2, qHR B₀ hball,
    aacZ z ht0, hnormal _ hnorm]
  apply ULift.ext
  change stereographic' 3 (B₀.map 0).down
    (blF (-a) (L₀ (b • (aFY t • z.val)))) = _
  rw [hcenter, smul_smul, qFs]
  have hrad : 0 < b * aFY t * ‖L₀ z.val‖ :=
    mul_pos (mul_pos hb hu) (norm_pos_iff.mpr (cDJ L₀ z))
  rw [blF,
    qGW a (a4P L₀ z) hrad,
    aac0]
include hb hcenter hnormal in
theorem aacO
    (D : ae2 (f5d B₀ B₁ hdisjoint).closedBallᶜ)
    {r R : ℝ}
    (o9 : ∀ y : aQM.{u}.carrier, R ≤ ‖y.down‖ →
      D.inverse y = (aAq y.down, 1 - r / ‖y.down‖))
    (z : aZ) {t : ℝ} (ht : 1 < t) (htop : t < 2)
    (bJg : aFY t ≤ 5 / 4)
    (acH : R ≤ 4 / (b * aFY t * ‖L₀ z.val‖)) :
    (iLh B₀ B₁ hdisjoint D).inverse (B₀.map (t • z.val)) =
      (cDN a L₀ z,
        1 - r * b * aFY t * ‖L₀ z.val‖ / 4) := by
  have hu : 0 < aFY t := (fsh t).mpr ht
  have hrad : 0 < 4 / (b * aFY t * ‖L₀ z.val‖) :=
    div_pos (by norm_num) (mul_pos (mul_pos hb hu)
      (norm_pos_iff.mpr (cDJ L₀ z)))
  have hnorm : ‖(4 / (b * aFY t * ‖L₀ z.val‖)) •
      (cDN a L₀ z).val‖ =
        4 / (b * aFY t * ‖L₀ z.val‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad,
      show ‖(cDN a L₀ z).val‖ = 1 by simp, mul_one]
  change D.inverse ((kaS B₀ B₁ hdisjoint).map
    (B₀.map (t • z.val))) = _
  rw [aac1 B₀ B₁ hdisjoint a L₀ hb hcenter hnormal z ht htop bJg]
  rw [o9 _ (by simpa only [hnorm] using acH)]
  change (aAq ((4 / (b * aFY t * ‖L₀ z.val‖)) •
    (cDN a L₀ z).val),
      1 - r / ‖(4 / (b * aFY t * ‖L₀ z.val‖)) •
        (cDN a L₀ z).val‖) = _
  rw [efF _ hrad, hnorm]
  congr 1
  congr 1
  rw [div_div_eq_mul_div]
  ring
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def aadK {A B C : l5.{u}}
    (S : a66 A B C) (D : l5.{u}) :
    a66 (a5Y A D) B (a5Y C D) := by
  let E := f4N C D ⟨S.bet.map (S.aP1.map 0)⟩
  let E₀ := qIe D S.bet
    (bGR S.aP1 1 (by norm_num)).isClosed.isOpen_compl
    S.bC6
  refine {
    aP1 := mBa S.aP1 D
    aYi := S.aYi
    ayh := dHA D S.ayh
    aGn := Sum.inl '' S.aGn
    bC6 := qIf D S.bC6
    bAM := isOpenMap_inl _ S.bAM
    bet := {
      map := E₀.map
      inverse := E₀.inverse
      aoi := by rw [ka1]; exact E₀.aoi
      axZ := by rw [ka1]; exact E₀.axZ
      tA := by rw [ka1]; exact E₀.tA
      z7 := E₀.z7
      agA := by rw [ka1]; exact E₀.agA
      yF := E₀.yF }
    bbe := cDF S.bbe
      (eA3 E S.aGn (Set.subset_univ _))
    b2H := qIg D S.b2H
    bMX := S.bMX
    collar := Sum.inl ∘ S.collar
    bYe := S.bYe ∘ E.inverse
    b7j := ContMDiff.inl.comp_contMDiffOn S.b7j
    b7k := ?_
    cC8 := ?_
    drP := ?_
    bMk := ?_
    cKM := ?_
    deS := ?_
    b2I := ?_
    cover := ?_ }
  · apply S.b7k.comp (E.yF.mono ?_) ?_
    · rintro q ⟨z, hz, rfl⟩
      exact Set.mem_range_self _
    · rintro q ⟨z, hz, rfl⟩
      change E.inverse (E.map (S.collar z)) ∈
        S.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
      rw [E.tA (Set.mem_univ _)]
      exact ⟨z, hz, rfl⟩
  · intro z hz
    change S.bYe (E.inverse (E.map (S.collar z))) = z
    rw [E.tA (Set.mem_univ _)]
    exact S.cC8 hz
  · rintro q ⟨z, hz, rfl⟩
    change Sum.inl (S.collar (S.bYe (E.inverse (E.map (S.collar z))))) =
      Sum.inl (S.collar z)
    rw [E.tA (Set.mem_univ _),
      S.drP (Set.mem_image_of_mem _ hz)]
  · rw [Set.image_comp]
    exact isOpenMap_inl _ S.bMk
  · intro z s hs
    change Sum.inl (S.collar (z, s)) =
      Sum.inl (S.bet.map (S.aP1.map ((1 - s) • z.val)))
    exact congrArg Sum.inl (S.cKM z s hs)
  · intro z s hs
    change Sum.inl (S.collar (z, s)) =
      Sum.inl (S.bbe.map
        (S.aYi.map ((1 + s) • (S.bMX z).val)))
    exact congrArg Sum.inl (S.deS z s hs)
  · apply Set.disjoint_left.mpr
    rintro q ⟨z, hz, rfl⟩ ((fO | ⟨d, hd⟩) | kJ)
    · obtain ⟨x, hx, hxeq⟩ := fO
      have heq : x = S.collar z := Sum.inl_injective hxeq
      exact Set.disjoint_left.mp S.b2I ⟨z, hz, rfl⟩ (Or.inl (heq ▸ hx))
    · cases hd
    · obtain ⟨x, hx, hxeq⟩ := kJ
      have heq : x = S.collar z := Sum.inl_injective hxeq
      exact Set.disjoint_left.mp S.b2I ⟨z, hz, rfl⟩ (Or.inr (heq ▸ hx))
  · apply Set.eq_univ_of_forall
    intro q
    cases q with
    | inl x =>
        have hx : x ∈ S.ayh ∪ S.aGn ∪
            S.collar '' (Set.univ ×ˢ ({0} : Set ℝ)) := S.cover.symm ▸ Set.mem_univ x
        rcases hx with (hx | hx) | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))
        · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
        · exact Or.inr ⟨z, hz, rfl⟩
    | inr x => exact Or.inl (Or.inl (Or.inr (Set.mem_range_self x)))
noncomputable def aadL {A B C : l5.{u}}
    (U : aAF ![A, B] C) (D : l5.{u})
    (hC : Nonempty C.carrier) :
    aAF ![a5Y A D, B] (a5Y C D) := by
  let E := f4N C D hC
  let E₀ := qIe D (U.identify 0) isOpen_univ (U.aKS 0)
  let E₁ := cDF (U.identify 1)
    (eA3 E (U.region 1) (Set.subset_univ _))
  have kL : dHA D (Set.univ : Set A.carrier) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    cases q with
    | inl x => exact Or.inl ⟨x, Set.mem_univ x, rfl⟩
    | inr x => exact Or.inr (Set.mem_range_self x)
  let F₀ : ak4 (a5Y A D) (a5Y C D) Set.univ
      (dHA D (U.region 0)) := {
    map := E₀.map
    inverse := E₀.inverse
    aoi := by rw [← kL]; exact E₀.aoi
    axZ := by rw [← kL]; exact E₀.axZ
    tA := by rw [← kL]; exact E₀.tA
    z7 := E₀.z7
    agA := by rw [← kL]; exact E₀.agA
    yF := E₀.yF }
  have hdis : Disjoint (dHA D (U.region 0)) (Sum.inl '' U.region 1) :=
    qIg D (U.pairwise_disjoint 0 1 (by decide))
  refine {
    region := ![dHA D (U.region 0), Sum.inl '' U.region 1]
    aKS := ?_
    by2 := ?_
    identify := fun i => Fin.cases F₀
      (fun j => Fin.cases E₁ (fun k => Fin.elim0 k) j) i
    pairwise_disjoint := ?_
    cover := ?_ }
  · intro i
    fin_cases i
    · exact qIf D (U.aKS 0)
    · exact isOpenMap_inl _ (U.aKS 1)
  · intro i
    fin_cases i
    · exact aadI D (U.by2 0)
    · exact isClosedMap_inl _ (U.by2 1)
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  · apply Set.eq_univ_of_forall
    intro q
    cases q with
    | inl x =>
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (U.cover.symm ▸ Set.mem_univ x)
        fin_cases i
        · exact Set.mem_iUnion.mpr ⟨0, Or.inl ⟨x, hi, rfl⟩⟩
        · exact Set.mem_iUnion.mpr ⟨1, ⟨x, hi, rfl⟩⟩
    | inr x => exact Set.mem_iUnion.mpr ⟨0, Or.inr (Set.mem_range_self x)⟩
theorem aadM {A C : l5.{u}}
    (h : bhQ A C) (D : l5.{u}) :
    bhQ (a5Y A D) (a5Y C D) := by
  obtain ⟨B, E, ⟨U⟩, ⟨S⟩⟩ := h
  have hA : Nonempty A.carrier := ⟨(U.identify 0).map (S.aP1.map 0)⟩
  exact ⟨a5Y B D, E, ⟨aadL U D hA⟩, ⟨aadK S D⟩⟩
theorem kaI {A C : l5.{u}}
    (h : Relation.ReflTransGen bhQ A C) (D : l5.{u}) :
    Relation.ReflTransGen bhQ (a5Y A D) (a5Y C D) := by
  induction h with
  | refl => exact .refl
  | tail h hstep ih => exact ih.tail (aadM hstep D)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (B : ahm A)
noncomputable def gPN :
    Qa cZ A.carrier where
  toFun := B.map
  invFun := B.inverse
  source := Metric.ball 0 2
  target := B.map '' Metric.ball 0 2
  map_source' := fun _ hx => Set.mem_image_of_mem _ hx
  map_target' := fun _ hx => cUV B hx
  left_inv' := B.tA
  right_inv' := B.z7
  open_source := Metric.isOpen_ball
  open_target := c4i B
  continuousOn_toFun := B.agA.continuousOn
  continuousOn_invFun := B.yF.continuousOn
theorem aafD :
    (gPN B).IsImage (Metric.closedBall 0 1) B.closedBall := by
  intro x hx
  change B.map x ∈ B.closedBall ↔ x ∈ Metric.closedBall 0 1
  rw [gQk B (Set.mem_image_of_mem _ hx), B.tA hx]
  simp only [Metric.mem_closedBall, dist_zero_right]
theorem eZA :
    frontier B.closedBall = B.map '' Metric.sphere 0 1 := by
  have h := (aafD B).frontier
  rw [frontier_closedBall (0 : cZ) (by norm_num : (1 : ℝ) ≠ 0)] at h
  have hclosed : IsClosed B.closedBall :=
    (bGR B 1 (by norm_num)).isClosed
  apply Set.Subset.antisymm
  · intro y hy
    have jIu := cwb B (hclosed.frontier_subset hy)
    obtain ⟨x, hx, rfl⟩ := jIu
    exact ⟨x, (h hx).mp hy, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)
      (Metric.sphere_subset_closedBall hx))).mpr hx
theorem iKI : IsConnected B.closedBall :=
  (Metric.isConnected_closedBall (by norm_num : (0 : ℝ) ≤ 1)).image _
    (B.agA.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
theorem f4V : IsConnected (frontier B.closedBall) := by
  rw [eZA]
  exact (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp))
    (0 : cZ) (zero_le_one : (0 : ℝ) ≤ 1)).image _
      (B.agA.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))))
theorem aafE
    (B : ahm aqG.{u}) : IsConnected B.closedBallᶜ := by
  let E := gP8 B
  rw [← E.axZ]
  have hE : IsConnected (Set.univ : Set aQM.{u}.carrier) := by
    change IsConnected (Set.univ : Set (ULift.{u} cZ))
    exact isConnected_univ
  exact hE.image _ E.yF.continuousOn
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aaff {A : l5.{u}}
    (B D : ahm A)
    (hBD : Disjoint (B.map '' Metric.ball (0 : cZ) 2)
      (D.map '' Metric.ball (0 : cZ) 2))
    (hD : D.map 0 ∈ connectedComponent (B.map 0)) :
    ∃ C : ahm A,
      B.map '' Metric.closedBall 0 (5 / 4) ∪
        D.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1 := by
  classical
  let v : cZ := EuclideanSpace.single (0 : Fin 3) (1 / 4 : ℝ)
  have aB7 : ‖v‖ = 1 / 4 := by norm_num [v]
  have hv : v ∈ Metric.ball (0 : cZ) 2 := by
    simp only [Metric.mem_ball, dist_zero_right, aB7]
    norm_num
  have hv0 : v ≠ 0 := by
    intro heq
    rw [heq, norm_zero] at aB7
    norm_num at aB7
  have hne : D.map 0 ≠ B.map 0 := by
    intro heq
    exact Set.disjoint_left.mp hBD
      (show B.map 0 ∈ B.map '' Metric.ball 0 2 from ⟨0, by simp, rfl⟩)
      (show B.map 0 ∈ D.map '' Metric.ball 0 2 from ⟨0, by simp, heq⟩)
  obtain ⟨e0, fO, kJ, _⟩ :=
    aafb B D hD hne v hv hv0
  let B0 := dXd B e0
  let D0 := dXd D e0
  have hBD0 : Disjoint (B0.map '' Metric.ball (0 : cZ) 2)
      (D0.map '' Metric.ball (0 : cZ) 2) := by
    dsimp only [B0, D0]
    rw [iLf, iLf]
    exact Set.disjoint_image_of_injective e0.injective hBD
  let O : Set A.carrier := B.map '' Metric.ball (0 : cZ) 1
  have hO : IsOpen O := ka8 B 1 (by norm_num)
  have hB0 : B0.map 0 ∈ O := by
    change e0 (B.map 0) ∈ B.map '' Metric.ball 0 1
    rw [fO]
    exact ⟨0, by simp, rfl⟩
  have hD0 : D0.map 0 ∈ O := by
    change e0 (D.map 0) ∈ B.map '' Metric.ball 0 1
    rw [kJ]
    refine ⟨v, ?_, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right, aB7]
    norm_num
  obtain ⟨e1, c, d, _, _, _, _, _, _, himage, _⟩ :=
    aafh B0 D0 hBD0 hO hB0 hD0
  let e := e0.trans e1
  refine ⟨dXd B e.symm, ?_⟩
  intro x hx
  have he0 : e0 x ∈ B0.map '' Metric.closedBall 0 (5 / 4) ∪
      D0.map '' Metric.closedBall 0 (5 / 4) := by
    rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨z, hz, rfl⟩
    · exact Or.inr ⟨z, hz, rfl⟩
  have he : e x ∈ O := himage ⟨e0 x, he0, rfl⟩
  obtain ⟨z, hz, hmap⟩ := he
  refine ⟨z, hz, ?_⟩
  change e.symm (B.map z) = x
  rw [hmap, e.symm_apply_apply]
end PoincareMT.M38
end
