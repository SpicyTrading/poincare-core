/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.Covering.Basic
import Mathlib.GroupTheory.Commensurable
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactification.OnePoint.Sphere
import PoincareCore.Part231
import PoincareCore.Part230
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => Continuous
local notation:max "Qh" => DiscreteTopology
local notation:max "Qi" => DecidableEq
local notation:max "Qj" => IsCoveringMap
local notation:max "Qk" => MetricSpace
local notation:max "Ql" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Ql Real (Fin 3)
private theorem qxQ {v : E3}
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v)) (a b : Real) :
    aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
        (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1) := by
  rw [eAr]
  ext y
  constructor
  · rintro ⟨⟨t, x⟩, ⟨ht, ⟨q, hq, rfl⟩⟩, rfl⟩
    exact ⟨(t, q), ⟨ht, hq⟩, rfl⟩
  · rintro ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
    exact ⟨(t, A q), ⟨ht, mem_image_of_mem A hq⟩, rfl⟩
private theorem qxR
    {v : E3} (hv : ‖v‖ = 1)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a b s w : Real} (hab : a ≤ b) (hs : s < 0) (hw : 0 < w)
    (N Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN : EqOn N Q {y | b ≤ inner Real v y}) {E : Set E3}
    (himage : N '' E =
      agE hv a s hs.ne A '' ah3 v ∪
        aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b)
    {y : E3}
    (hy : y ∈ Q.symm '' (agE hv b w hw.ne' A '' ah3 v))
    (hh : inner Real v y = b) : y ∈ E := by
  obtain ⟨z, hz, rfl⟩ := hy
  have c3b : inner Real v z = b := by
    rw [← Q.apply_symm_apply z, hQ]
    exact hh
  have lW : z ∈ (fun x : Hemisphere.Plane v => b • v + (A x : E3)) '' sphere 0 1 := by
    have sO := eY7 hv b w hw.ne' A
      (show (0 : Real) ∈ Ico 0 1 by constructor <;> norm_num)
    simp only [mul_zero, add_zero] at sO
    rw [← sO]
    exact ⟨hz, c3b⟩
  have hzN : z ∈ N '' E := by
    rw [himage]
    apply Or.inr
    rw [qxQ]
    obtain ⟨x, hx, rfl⟩ := lW
    exact ⟨(b, x), ⟨⟨hab, le_rfl⟩, hx⟩, rfl⟩
  obtain ⟨x, hx, heq⟩ := hzN
  have heq' : N (Q.symm z) = z := by
    rw [hN (by change b ≤ inner Real v (Q.symm z); exact hh.ge), Q.apply_symm_apply]
  exact (N.injective (heq.trans heq'.symm)) ▸ hx
theorem zPi
    {v : E3} (hv : ‖v‖ = 1)
    (A B : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    {a d b s t u w : Real} (hab : a ≤ b) (hdb : d ≤ b)
    (hs : s < 0) (ht : t < 0) (hu : 0 < u) (hw : 0 < w)
    (hAB : A '' closedBall 0 1 ⊆ B '' ball 0 1) (jg : 2 * u < w)
    (N₁ N₂ Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN₁ : EqOn N₁ Q {y | b ≤ inner Real v y})
    (hN₂ : EqOn N₂ Q {y | b ≤ inner Real v y})
    {E M : Set E3} (hEM : Disjoint E M)
    (aRv : ∀ y ∈ E, inner Real v y ≤ b)
    (eY8 : ∀ y ∈ M, inner Real v y ≤ b)
    (hE : N₁ '' E = agE hv a s hs.ne A '' ah3 v ∪
      aYk (A '' sphere (0 : Hemisphere.Plane v) 1) a b)
    (hM : N₂ '' M = agE hv d t ht.ne B '' ah3 v ∪
      aYk (B '' sphere (0 : Hemisphere.Plane v) 1) d b) :
    ∃ B₁ B₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      B₁ '' sphere (0 : E3) 1 = E ∪
        Q.symm '' (agE hv b u hu.ne' A '' ah3 v) ∧
      B₂ '' sphere (0 : E3) 1 = M ∪
        Q.symm '' (agE hv b w hw.ne' B '' ah3 v) ∧
      B₁ '' closedBall (0 : E3) 1 ⊆ B₂ '' ball (0 : E3) 1 := by
  obtain ⟨B₁, hB₁⟩ := mva hv A hab hs hu
    N₁ Q hQ hN₁ hE
  obtain ⟨B₂, hB₂⟩ := mva hv B hdb ht hw
    N₂ Q hQ hN₂ hM
  refine ⟨B₁, B₂, hB₁, hB₂, ?_⟩
  have bs3 (y : E3) : inner Real v (Q.symm y) = inner Real v y := by
    rw [← hQ (Q.symm y), Q.apply_symm_apply]
  have j4 (C : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
      (r : Real) (hr : 0 < r) :
      ∀ y ∈ Q.symm '' (agE hv b r hr.ne' C '' ah3 v),
        b ≤ inner Real v y := by
    rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    rw [bs3, bKP]
    exact le_add_of_nonneg_right (mul_nonneg hr.le
      (cUy hx))
  have hdis : Disjoint
      (Q.symm '' (agE hv b u hu.ne' A '' ah3 v))
      (Q.symm '' (agE hv b w hw.ne' B '' ah3 v)) := by
    exact (disjoint_image_iff Q.symm.injective).mpr
      (mvB hv b u w hu hw A B hAB jg)
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] Ql Real (Fin 2) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hv0; simp [hv0] at hv)).repr
  let : Nontrivial (Hemisphere.Plane v) := Module.nontrivial_of_finrank_pos
    (R := Real) (by rw [J.toLinearEquiv.finrank_eq]; norm_num)
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := Hemisphere.Plane v) (x := 0)).mpr
    (show (0 : Real) ≤ 1 by norm_num)
  let p : E3 := (b + u * (1 / 2)) • v + (A x : E3)
  have aVM : inner Real v p = b + u * (1 / 2) := cF8 hv (_, A x)
  have edf : p ∈ agE hv b u hu.ne' A '' ah3 v := by
    have sO := eY7 hv b u hu.ne' A
      (show (1 / 2 : Real) ∈ Ico 0 1 by constructor <;> norm_num)
    have hp : p ∈ (fun q : Hemisphere.Plane v => (b + u * (1 / 2)) • v + (A q : E3)) ''
        sphere (0 : Hemisphere.Plane v) 1 := ⟨x, hx, rfl⟩
    rw [← sO] at hp
    exact hp.1
  have aiA : (B₂.trans N₂) '' sphere (0 : E3) 1 =
      (agE hv d t ht.ne B '' ah3 v) ∪
      ((fun z : Real × Hemisphere.Plane v => z.1 • v + (B z.2 : E3)) ''
        (Icc d b ×ˢ sphere (0 : Hemisphere.Plane v) 1)) ∪
      (agE hv b w hw.ne' B '' ah3 v) := by
    change (N₂ ∘ B₂) '' sphere (0 : E3) 1 = _
    rw [image_comp, hB₂, image_union, hM, qxQ, image_image]
    congr 1
    have heq : EqOn (N₂ ∘ Q.symm) id
        (agE hv b w hw.ne' B '' ah3 v) := by
      intro z hz
      change N₂ (Q.symm z) = z
      rw [hN₂ (j4 B w hw _ (mem_image_of_mem Q.symm hz)), Q.apply_symm_apply]
    simpa only [Function.comp_def, image_id] using image_congr heq
  have zPj : p ∈ (B₂.trans N₂) '' ball (0 : E3) 1 := by
    apply zPk hv hdb (neg_pos.mpr ht) hw B
      (B₂.trans N₂).toHomeomorph
    · convert aiA using 1
      · rfl
      · simp only [neg_neg]
    · rw [aVM]
      constructor <;> linarith
    · have r8 : (Hemisphere.Plane v).orthogonalProjectionOnto p = A x :=
        congrArg Prod.snd ((aDg hv).symm_apply_apply (_, A x))
      rw [r8]
      exact hAB (mem_image_of_mem A (sphere_subset_closedBall hx))
  have zPl : Q.symm p ∈ B₂ '' ball (0 : E3) 1 := by
    obtain ⟨z, hz, heq⟩ := zPj
    refine ⟨z, hz, N₂.injective ?_⟩
    change N₂ (B₂ z) = N₂ (Q.symm p)
    rw [hN₂ (x := Q.symm p) (by change b ≤ inner Real v (Q.symm p); rw [bs3, aVM]; linarith),
      Q.apply_symm_apply]
    exact heq
  exact zPm B₁ B₂ hB₁ hB₂ hEM hdis aRv eY8
    (j4 A u hu) (j4 B w hw)
    (fun y hy hh => qxR hv A hab hs hu N₁ Q hQ hN₁ hE hy hh)
    (fun y hy hh => qxR hv B hdb ht hw N₂ Q hQ hN₂ hM hy hh)
    (mem_image_of_mem Q.symm edf) zPl
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Ql Real (Fin 2)
private abbrev E3 := Ql Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace amr
variable {v : E3} {f g : S2 -> E3} (P : amr v f g)
theorem iJA
    (hP : P.aIS ((fun p => inner Real v (f p)) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0}))
    {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p = 0) :
    p ∈ interior P.core := by
  by_contra hnot
  have cW : p ∈ frontier P.core :=
    ⟨subset_closure hp, hnot⟩
  have hc0 := (P.gO3 p hp).symm.trans hc
  exact Set.disjoint_left.mp (P.zVI hP)
    (P.zVJ p cW) ⟨p, hc0, (P.eZg hp).symm⟩
theorem zVK
    (hP : P.aIS ((fun p => inner Real v (f p)) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0})) :
    ∀ p ∈ frontier P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0 := by
  intro p hp hc
  exact hp.2 (P.iJA hP (P.dfq.frontier_subset hp) hc)
end amr
namespace ama
variable {f : S2 -> E3} (M : ama f)
theorem f39 {g : S2 -> E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g) :
    {p ∈ P.core | mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0}.Subsingleton := by
  obtain ⟨b, _, sW, _, af9⟩ := M.zVs hg
  intro p hp q hq
  apply af9
  · refine ⟨(P.gO3 p hp.1).symm.trans hp.2, ?_⟩
    have heq : inner Real (M.v : E3) (g p) = inner Real (M.v : E3) (M.D (f p)) :=
      P.eZg hp.1
    rw [← heq]
    exact sW ⟨p, rfl⟩
  · refine ⟨(P.gO3 q hq.1).symm.trans hq.2, ?_⟩
    have heq : inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (M.D (f q)) :=
      P.eZg hq.1
    rw [← heq]
    exact sW ⟨q, rfl⟩
theorem j8K {g : S2 -> E3}
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) p = 0) :
    ∃ (e : Qa E2 S2) (σ : Fin 2 -> Real),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      e.target ⊆ interior P.core ∧
      ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
        inner Real (M.v : E3) (g p) + ∑ i : Fin 2, σ i * x i ^ 2 := by
  have hc0 := (P.gO3 p hp).symm.trans hc
  obtain ⟨e, σ, hσ, he0, hep, he, hei, zF⟩ := M.coordinates p hc0
  have aMk := P.iJA hP hp hc
  let d := (e.symm.restrOpen (interior P.core) isOpen_interior).symm
  have hd0 : 0 ∈ d.source := ⟨he0, by change e 0 ∈ interior P.core; rw [hep]; exact aMk⟩
  refine ⟨d, σ, hσ, hd0, hep, he.mono inter_subset_left,
    hei.mono inter_subset_left, inter_subset_right, ?_⟩
  intro x hx
  have hxp : e x ∈ P.core := interior_subset hx.2
  have ju : inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (M.D (f (e x))) := P.eZg hxp
  have zVL : inner Real (M.v : E3) (g p) =
      inner Real (M.v : E3) (M.D (f p)) := P.eZg hp
  change inner Real (M.v : E3) (g (e x)) = _
  rw [ju, zF x hx.1, zVL]
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := Ql Real (Fin 2)
private abbrev E3 := Ql Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
private theorem qzn (q : S1) {t : Real}
    (ht : t ∈ Ioo (-S.ε) S.ε) (hout : t ≤ -S.a ∨ S.a ≤ t) :
    S.T (q, t) ∈ S.ap9 '' closedBall (0 : E2) 1 ∪
      S.apw '' closedBall (0 : E2) 1 := by
  have hcover : S.T (q, t) ∈ S.ap9 '' closedBall (0 : E2) 1 ∪
      S.T '' (univ ×ˢ Icc (-S.a) S.a) ∪ S.apw '' closedBall (0 : E2) 1 := by
    rw [S.iHX]
    exact mem_univ _
  rcases hcover with (aec | ⟨⟨q', u⟩, ⟨_, hu⟩, heq⟩) | aeB
  · exact Or.inl aec
  · have hsource : (q', u) ∈ S.T.source := by
      rw [S.iG_source]
      exact ⟨mem_univ _, by linarith [hu.1, S.bgd, S.a_pos],
        by linarith [hu.2, S.bgd, S.a_pos]⟩
    have heq' := S.T.injOn hsource (by rw [S.iG_source]; exact ⟨mem_univ _, ht⟩) heq
    have hut : u = t := congrArg Prod.snd heq'
    rcases hout with afvT | afvU
    · have eeA : t = -S.a := by linarith [hu.1]
      left
      apply image_mono sphere_subset_closedBall
      rw [S.eYC, eeA]
      exact mem_range_self q
    · have eeA : t = S.a := by linarith [hu.2]
      right
      apply image_mono sphere_subset_closedBall
      rw [S.eYD, eeA]
      exact mem_range_self q
  · exact Or.inr aeB
private theorem qzo {K : Set S2}
    (hK : IsPreconnected K)
    (hsub : K ⊆ S.ap9 '' closedBall 0 1 ∪ S.apw '' closedBall 0 1) :
    ¬ ((K ∩ (S.ap9 '' closedBall 0 1)).Nonempty ∧
      (K ∩ (S.apw '' closedBall 0 1)).Nonempty) := by
  rintro ⟨hm, hp⟩
  have hcm := (isCompact_closedBall (0 : E2) 1).image_of_continuousOn
    (S.ap9.continuousOn.mono S.cDi)
  have hcp := (isCompact_closedBall (0 : E2) 1).image_of_continuousOn
    (S.apw.continuousOn.mono S.cDj)
  obtain ⟨x, _, hx⟩ := isPreconnected_closed_iff.mp hK _ _
    hcm.isClosed hcp.isClosed hsub hm hp
  exact disjoint_left.mp S.eeW hx.1 hx.2
theorem qzp (q : S1) {t : Real}
    (ht : -S.ε < t) (hta : t ≤ -S.a) :
    S.T (q, t) ∈ S.ap9 '' closedBall (0 : E2) 1 := by
  let K := (fun u : Real => S.T (q, u)) '' Icc t (-S.a)
  have hs : MapsTo (fun u : Real => (q, u)) (Icc t (-S.a)) S.T.source := by
    intro u hu
    rw [S.iG_source]
    exact ⟨mem_univ _, ht.trans_le hu.1,
      by linarith [hu.2, S.a_pos, S.ε_pos]⟩
  have hK : IsPreconnected K := isPreconnected_Icc.image _
    (S.T.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hs)
  have hsub : K ⊆ S.ap9 '' closedBall 0 1 ∪ S.apw '' closedBall 0 1 := by
    rintro y ⟨u, hu, rfl⟩
    exact S.qzn q (by simpa [S.iG_source] using hs hu)
      (Or.inl hu.2)
  have hm : (K ∩ (S.ap9 '' closedBall 0 1)).Nonempty := by
    refine ⟨S.T (q, -S.a), ⟨-S.a, ⟨hta, le_rfl⟩, rfl⟩, ?_⟩
    apply image_mono sphere_subset_closedBall
    rw [S.eYC]
    exact mem_range_self q
  have htk : S.T (q, t) ∈ K := ⟨t, ⟨le_rfl, hta⟩, rfl⟩
  rcases hsub htk with hm' | hp'
  · exact hm'
  · exact False.elim (S.qzo hK hsub ⟨hm, ⟨_, htk, hp'⟩⟩)
theorem qzq (q : S1) {t : Real}
    (ht : t < S.ε) (hta : S.a ≤ t) :
    S.T (q, t) ∈ S.apw '' closedBall (0 : E2) 1 := by
  let K := (fun u : Real => S.T (q, u)) '' Icc S.a t
  have hs : MapsTo (fun u : Real => (q, u)) (Icc S.a t) S.T.source := by
    intro u hu
    rw [S.iG_source]
    exact ⟨mem_univ _, by linarith [hu.1, S.a_pos, S.ε_pos], hu.2.trans_lt ht⟩
  have hK : IsPreconnected K := isPreconnected_Icc.image _
    (S.T.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hs)
  have hsub : K ⊆ S.ap9 '' closedBall 0 1 ∪ S.apw '' closedBall 0 1 := by
    rintro y ⟨u, hu, rfl⟩
    exact S.qzn q (by simpa [S.iG_source] using hs hu)
      (Or.inr hu.1)
  have hp : (K ∩ (S.apw '' closedBall 0 1)).Nonempty := by
    refine ⟨S.T (q, S.a), ⟨S.a, ⟨le_rfl, hta⟩, rfl⟩, ?_⟩
    apply image_mono sphere_subset_closedBall
    rw [S.eYD]
    exact mem_range_self q
  have htk : S.T (q, t) ∈ K := ⟨t, ⟨hta, le_rfl⟩, rfl⟩
  rcases hsub htk with hm' | hp'
  · exact False.elim (S.qzo hK hsub ⟨⟨_, htk, hm'⟩, hp⟩)
  · exact hp'
end Poincare.Manifold.kG.aAp
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY.dO.aef
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.abkr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R)
    (hf : e5 e f D2) (he : j3 e R)
    (hin : MapsTo f D2 R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (K A : SimplicialComplex ℝ V2) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hcover : K.space ∪ A.space = D2) (hAQ : Disjoint A.space Q2)
    (a : V2 → X) (ha : e5 e a A.space)
    (haR : MapsTo a A.space (interior R)) (haj : InjOn a A.space)
    (hagree : ∀ x ∈ K.space, x ∈ A.space → f x = a x)
    (mD : ∀ x ∈ A.space, ∀ y ∈ K.space, a x = f y → x = y)
    (i : old.Index) (htrace : A.space ∩ aac f D2 = old.pieces i)
    (a3i : Disjoint K.space (old.pieces i)) :
    ∃ g : V2 → X, e5 e g D2 ∧
      EqOn g f K.space ∧ EqOn g a A.space ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      g '' D2 = f '' K.space ∪ a '' A.space ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  have hKD : K.space ⊆ D2 := fun x hx ↦ hcover.subset (Or.inl hx)
  have hAD : A.space ⊆ D2 := fun x hx ↦ hcover.subset (Or.inr hx)
  have oL : ∀ j, old.pieces j ⊆ K.space ∨ Disjoint (old.pieces j) K.space := by
    intro j
    by_cases hji : j = i
    · subst j
      exact Or.inr a3i.symm
    · apply Or.inl
      intro x hx
      have duD : x ∈ aac f D2 :=
        old.cover.subset (mem_iUnion.mpr ⟨j, hx⟩)
      apply (hcover.symm.subset duD.1).resolve_right
      intro hxA
      exact disjoint_left.mp (old.disjoint hji) hx (htrace.subset ⟨hxA, duD⟩)
  have kO : Disjoint (K.space ∩ aac f D2) A.space := by
    apply disjoint_left.mpr
    intro x hx hxA
    exact disjoint_left.mp a3i hx.1 (htrace.subset ⟨hxA, hx.2⟩)
  have hiQ : Disjoint (old.pieces i) Q2 :=
    hAQ.mono_left (htrace.symm.subset.trans inter_subset_left)
  have hiK : ¬ old.pieces i ⊆ K.space := by
    intro hi
    obtain ⟨x, hx⟩ := (old.connected i).nonempty
    exact disjoint_left.mp a3i (hi hx) hx
  obtain ⟨g, hg, hgK, hgA⟩ := _root_.dO.bJ8
    he.compatible K A hK hA (hf.restrict_finite K hK hKD) ha hagree
  have hgD : e5 e g D2 := hcover ▸ hg
  let j : K.space → V2 := Subtype.val
  have hjs : range j = K.space := Subtype.range_val
  have mX9 : range j ∪ A.space = D2 := by rw [hjs, hcover]
  have af9 : ∀ z ∈ A.space, ∀ w ∈ D2, g w = g z → w = z := by
    intro z hz w hw hwz
    rcases hcover.symm.subset hw with hwK | hwA
    · rw [hgK hwK, hgA hz] at hwz
      exact (mD z hz w hwK hwz.symm).symm
    · rw [hgA hwA, hgA hz] at hwz
      exact haj hwA hz hwz
  have facts : bnA f g K.space j := {
    bur := hKD
    injective := Subtype.val_injective
    continuous := continuous_subtype_val
    mapsTo := fun x ↦ hKD x.property
    keep := fun x ↦ hgK x.property
    boundary := fun _ ↦ Iff.rfl
    fva := eCR j Subtype.val_injective
      mX9 (fun x ↦ hgK x.property) af9
    fu7 := e2r j Subtype.val_injective
      mX9 (fun x ↦ hgK x.property) af9 }
  have hid : fF (id : V2 → V2) K.space :=
    ⟨K, hK, rfl, K.wY (ContinuousAffineMap.id ℝ V2)⟩
  have hAcompact : Qd A.space :=
    (show fF (id : V2 → V2) A.space from
      ⟨A, hA, rfl, A.wY (ContinuousAffineMap.id ℝ V2)⟩).isCompact
  obtain ⟨H⟩ := facts.iVg hid.isCompact
    hAcompact.isClosed hAcompact.isClosed hcover.symm.subset mX9.symm.subset
    (fun _ hx ↦ hx) (fun x hx ↦ disjoint_left.mp kO ⟨x.property, hx⟩)
  obtain ⟨model, fq, hinterior⟩ := facts.mX7 old
    hf.continuousOn hgD.continuousOn ⟨id, hid, fun _ ↦ rfl⟩ H oL i hiQ hiK
  have lW : EqOn g f Q2 := by
    intro x hx
    exact hgK ((hcover.symm.subset (sphere_subset_closedBall hx)).resolve_right
      (fun hxa ↦ disjoint_left.mp hAQ hxa hx))
  refine ⟨g, hgD, hgK, hgA, ?_, lW, ?_, ?_, fq, hinterior, model⟩
  · intro x hx
    rcases hcover.symm.subset hx with hxK | hxA
    · rw [hgK hxK]
      exact hin hx
    · rw [hgA hxA]
      exact interior_subset (haR hxA)
  · intro x hx
    rcases hcover.symm.subset hx with hxK | hxA
    · rw [hgK hxK]
      exact cW x hx
    · rw [hgA hxA]
      exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (haR hxA) h)
        (fun h ↦ disjoint_left.mp hAQ hxA h)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hcover.symm.subset hx with hxK | hxA
      · exact Or.inl ⟨x, hxK, (hgK hxK).symm⟩
      · exact Or.inr ⟨x, hxA, (hgA hxA).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, hKD hx, hgK hx⟩
      · exact ⟨x, hAD hx, hgA hx⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anM.mUB
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (i : old.Index)
    (P : SimplicialComplex ℝ V2) (hP : P.faces.Finite) (hPs : P.space = old.pieces i)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ (s : Finset (f '' old.pieces i)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (B : f '' old.pieces i → Qa X V3),
      Qd C ∧ f '' old.pieces i ⊆ interior C ∧ C ⊆ W ∧ Qg F ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧ A ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = F '' C ∧ A.space = (F ∘ f) '' old.pieces i ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z ↦ (g z : X)) K.space ∧
      fF (F ∘ f) (old.pieces i) ∧
      (∀ y, (y : X) ∈ (B y).source ∧ (B y).source ⊆ W ∧
        (∀ k, (e k).symm.trans (B y) ∈ jz V3) ∧
        ∀ z ∈ (B y).source,
          z ∈ f '' old.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      (∀ p ∈ A.vertices, ∃ y : f '' old.pieces i,
        MapsTo (fun z ↦ (g z : X)) (K.jZ p).space (B y).source ∧
        (K.jZ p).n9 (fun z ↦ B y (g z))) ∧
      (∀ z : f '' old.pieces i, ∃ (x y : V2) (D : aU6 e f R x y),
        f x = z ∧ (B z : X → V3) = D.chart ∧ (B z).source ⊆ D.chart.source) ∧
      ∃ (S : SimplicialComplex ℝ (s → ℝ × V3)) (T : SimplicialComplex ℝ V2),
        S ≤ K ∧ (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ S.vertices) → t ∈ S.faces) ∧
        T.faces.Finite ∧ T.space = D2 ∩ f ⁻¹' C ∧
        fF (F ∘ f) T.space ∧
        S.space = (F ∘ f) '' T.space := by
  classical
  obtain ⟨O, B, hO, hAO, hOW, _, hB⟩ := old.mUC hf i hW hAW
  have hPD : P.space ⊆ D2 := fun x hx ↦ (old.aDw i (hPs ▸ hx)).1
  have hAc : Qd (f '' old.pieces i) := (old.compact i).image_of_continuousOn
    (hf.continuousOn.mono (fun x hx ↦ (old.aDw i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Q, hQ, hQs, _⟩, _⟩, _⟩ :=
    (arl : c8 V2 D2 (sphere (0 : V2) 1))
  let sources (b : Bool) := if b then Q else P
  have mUD (b : Bool) : (sources b).faces.Finite := by
    cases b <;> assumption
  have duo (b : Bool) : e5 e f (sources b).space := by
    cases b
    · exact hf.restrict_finite P hP hPD
    · exact hQs.symm ▸ hf
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, _, hsep, hK0,
      hJ, aGr, _, _, bQh, hT, hH0, _, hg, abw, _⟩ :=
    iTf he hAc hAn hO hAO (fun _ : Bool ↦ V2)
      sources mUD (fun _ ↦ f) duo
  have htrace : K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) =
      F '' (f '' old.pieces i) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, hgz, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxC : x ∈ C := interior_subset (hAC hx)
      have hxK : F x ∈ K0.space := aGr.symm ▸ mem_image_of_mem F hxC
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hxC⟩)
      change (g (F x) : X) ∈ f '' old.pieces i
      rw [hv]
      exact hx
  have hJa : (J (.inr false)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [bQh, htrace, show (sources false).space = P.space from rfl, hPs]
    congr 1
    exact inter_eq_right.mpr (fun x hx ↦ interior_subset (hAC hx))
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJK (j : Sum Bool Bool) : (J j).space ⊆ K0.space :=
    SimplicialComplex.zV (hJ j).1
  obtain ⟨K, M, hK, asp, hM, ac6⟩ := f5W
    e he.compatible he.cover K0 hK0 abw hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr false) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have b0B : (T false).space = old.pieces i := by
    rw [(hT false).2.1, show (sources false).space = P.space from rfl, hPs]
    apply inter_eq_left.mpr
    intro x hx
    change f x ∈ C
    exact interior_subset (hAC ⟨x, hx, rfl⟩)
  have hAs : (M (.inr false)).space = (F ∘ f) '' old.pieces i := by
    rw [(hM (.inr false)).2.1, hJa, htrace, image_comp]
  have hFf : fF (F ∘ f) (old.pieces i) := by
    simpa only [b0B] using (hT false).2.2.1
  refine ⟨s, F, C, K, M (.inr false), H, g, B, hC, hAC, hCO.trans hOW, hFc, hsep,
    hK, (hM (.inr false)).1, (hM (.inr false)).2.2, asp.aaN.trans aGr,
    hAs, hH0, (fun z ↦ hg ⟨z, asp.aaN.subset z.property⟩),
    asp.aaN.symm ▸ abw, hFf, ?_, ?_, fun z => (hB z).2.2.2.2, ?_⟩
  · intro y
    exact ⟨(hB y).1, (hB y).2.1.trans hOW, (hB y).2.2.1, (hB y).2.2.2.1⟩
  · intro p hp
    obtain ⟨q, hq⟩ := ac6 p hp
    exact ⟨⟨g q, q.property.2⟩, hq⟩
  · refine ⟨M (.inr true), T true, (hM (.inr true)).1, (hM (.inr true)).2.2,
      (hT true).1, ?_, (hT true).2.2.1, ?_⟩
    · simpa only [sources, if_true, hQs] using (hT true).2.1
    · exact (hM (.inr true)).2.1.trans (hT true).2.2.2.symm
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem Step.aa1J
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    (old : aSq t R wS base aEH) :
    ∃ (new : aSq t R wS base aEH)
      (eta : old.rim.Homotopy new.rim) (K A : SimplicialComplex ℝ V2),
      new.aFh = old.aFh.trans (eta.evalAt ajf) ∧
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Rim ∧
      ∃ (n : ℕ) (order : Fin n → K.faces) (P : ℕ → SimplicialComplex ℝ V2)
        (boundary : Fin n → Bool)
        (Q : Fin n → Qa t.Carrier V3)
        (B : Fin n → Qa s.Carrier V3)
        (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier)
        (states : ℕ → e2h t K U R wS)
        (motions : ∀ i : Fin n, bBs step K (P i.val) (P (i.val + 1))
          (states i.val).map (Q i) (B i) (J i) U R wS (boundary i)),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        (∀ k, P k ≤ K ∧
          (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
        (∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
          convexHull ℝ ((order i).val : Set V2)) ∧
        (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
        (∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3) ∧
        (∀ i k, (s.charts k).symm.trans (B i) ∈ jz V3) ∧
        (∀ i z, Q i z = B i (step.projection (step.inclusion z))) ∧
        (∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source) ∧
        (∀ i, U (order i) ⊆ (Q i).source) ∧
        (states 0).map = old.map ∧ new.map = (states n).map ∧
        (∀ i : Fin n, (states (i.val + 1)).map =
          (motions i).ambient 1 ∘ (states i.val).map) ∧
        (∀ i k, i ≤ k → k ≤ n → EqOn (states k).map (states i).map (P i).space) ∧
        (∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ new.map)
          (convexHull ℝ (a.val : Set V2))) ∧
        ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
          (first : Z.space ≃ₜ G.space) (E : Set (V2 × V2)),
          Z.faces.Finite ∧ G.faces.Finite ∧
          Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
            step.projection (step.inclusion (new.map z.1)) =
              step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
          G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
            step.projection (step.inclusion (new.map x)) =
              step.projection (step.inclusion (new.map y))} ∧
          (∀ a ∈ Z.faces, a.card ≤ 2) ∧ (∀ a ∈ G.faces, a.card ≤ 2) ∧
          first.f8 ∧ first.symm.f8 ∧
          (∀ z : Z.space, (first z : V2) = z.val.1) ∧ E.Finite ∧
          E = {z | z ∈ Z.space ∧ ∃ a ∈ K.faces, a.card ≤ 2 ∧
            (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))} ∧
          ∀ a b : D, a ≠ b →
            step.projection (step.inclusion (new.map a)) =
              step.projection (step.inclusion (new.map b)) →
            ((a : V2), (b : V2)) ∉ E →
            ∀ W : Set s.Carrier, IsOpen W →
              step.projection (step.inclusion (new.map a)) ∈ W →
              ∃ (a' b' : D) (w : a3z (step.projection ∘ step.inclusion))
                (c : V3 ≃L[ℝ] C3) (T : Qa s.Carrier V3),
                ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
                new.map a' ∈ w.left.source ∧ new.map b' ∈ w.right.source ∧
                step.projection (step.inclusion (new.map a)) ∈ T.source ∧
                T.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
                T (step.projection (step.inclusion (new.map a))) = 0 ∧
                (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                (∀ k, (t.charts k).symm.trans (w.left.trans T) ∈
                  jz V3 ∧
                  (t.charts k).symm.trans (w.right.trans T) ∈ jz V3) ∧
                (step.projection ∘ step.inclusion) ⁻¹' T.source =
                  (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                    (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                (∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0 := by
  classical
  obtain ⟨_, K, A, _, _, hK, hKs, hA, hAK, hAs, _,
    n, order, horder, aeP, zW, P, hP, _, _, _,
    boundary, Q, B, J, U, fq, dZi, _, abp, _, eDA,
    states, fv6, bPs, aBd, hcell,
    _, aWJ, eta, _, _, _, _, _, _, b3k, bOA⟩ :=
    step.abgL he hF hopen old.afd old.embedding
      old.inside old.bYU old.rim old.brW old.aFh aEH old.outside
  choose motions bW0 using fun i : Fin n => bPs i.val i.isLt
  have hP' : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a} := fun k => (hP k).2
  have hQ := fun i => (abp i).2.1
  have hB := fun i => (abp i).2.2.1
  have hval := fun i => (abp i).2.2.2.2.1
  have hmaps := fun i => (abp i).2.2.2.2.2.1
  have hUQ : ∀ i, U (order i) ⊆ (Q i).source := fun i _ hx => (eDA i hx).1
  let new : aSq t R wS base aEH := {
    map := (states n).map
    rim := aWJ
    afd := by simpa only [hKs] using (states n).bnz
    embedding := (states n).embedding.comp (Homeomorph.setCongr hKs.symm).isEmbedding
    inside := by simpa only [hKs] using (states n).region
    brW := b3k
    bYU := fun x => (states n).proper x (hKs.symm.subset x.property)
    aFh := old.aFh.trans (eta.evalAt ajf)
    outside := bOA }
  obtain ⟨Z, G, first, hZ, hG, hZs, hGs, abl9, hGcard, fO, eCN, dt2⟩ :=
    step.abma hK A hAs order horder aeP zW
      P hP' dZi boundary fq Q B J hQ hB hval hmaps U hUQ
      states motions bW0 aBd hcell
  let E : Set (V2 × V2) := {z | z ∈ Z.space ∧ ∃ a ∈ K.faces, a.card ≤ 2 ∧
    (z.1 ∈ convexHull ℝ (a : Set V2) ∨ z.2 ∈ convexHull ℝ (a : Set V2))}
  have hE : E.Finite := by
    apply (step.aa1A hK A hAs order horder aeP zW
      P hP' dZi boundary fq Q B J hQ hval hmaps U hUQ
      states motions bW0 aBd hcell).subset
    intro z hz
    have hz' := hZs.subset hz.1
    exact ⟨hz'.1, hz'.2.1, hz'.2.2.2, hz'.2.2.1, hz.2⟩
  refine ⟨new, eta, K, A, rfl, hK, hKs, hA, hAK, hAs,
    n, order, P, boundary, Q, B, J, U, states, motions,
    horder, aeP, zW, hP', dZi, fq, hQ, hB, hval, hmaps, hUQ,
    fv6, rfl, bW0, aBd, hcell,
    Z, G, first, E, hZ, hG, ?_, ?_, abl9, hGcard,
    fO, eCN, dt2, hE, rfl, ?_⟩
  · simpa only [hKs] using hZs
  · simpa only [hKs] using hGs
  intro a b hab hpair hoff W hW haW
  let p := step.projection ∘ step.inclusion
  let jf := new.map
  let lower : V2 → s.Carrier := p ∘ jf
  let y₀ := lower a
  have hinj : InjOn jf K.space := by
    intro x hx y hy heq
    have heq' : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states n).embedding.injective heq
    exact congrArg Subtype.val heq'
  have haK : (a : V2) ∈ K.space := hKs.symm.subset a.property
  have hbK : (b : V2) ∈ K.space := hKs.symm.subset b.property
  have hab' : (a : V2) ≠ b := fun h => hab (Subtype.ext h)
  have rar : ((a : V2), (b : V2)) ∈ Z.space :=
    hZs.symm.subset ⟨haK, hbK, hpair, hab'⟩
  have rau : ∀ c ∈ K.faces, c.card ≤ 2 →
      (a : V2) ∉ convexHull ℝ (c : Set V2) ∧ (b : V2) ∉ convexHull ℝ (c : Set V2) := by
    intro c hc hcard
    constructor
    · intro hac
      exact hoff ⟨rar, c, hc, hcard, Or.inl hac⟩
    · intro hbc
      exact hoff ⟨rar, c, hc, hcard, Or.inr hbc⟩
  obtain ⟨i, k, x, y, H, hki, hswap, aGG, bzl, hi3, hk3, _hfalse,
    _hxQ, hyB, agh, hpH, _hHB, hH0, apQ, _hHiPL, iUj, iUk⟩ :=
    step.abmb hK A hAs order horder aeP
      P hP' dZi boundary fq Q B J hQ hB hval hmaps U hUQ
      states motions bW0 aBd hcell haK hbK hab' hpair rau
  have hxK : x ∈ K.space := K.convexHull_subset_space (order i).property
    (intrinsicInterior_subset aGG)
  have hyK : y ∈ K.space := K.convexHull_subset_space (order k).property
    (intrinsicInterior_subset bzl)
  let a' : D := ⟨x, hKs.subset hxK⟩
  let b' : D := ⟨y, hKs.subset hyK⟩
  have jj4 : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) :=
    hswap.elim (fun h => Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
      (fun h => Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
  have brx : lower x = y₀ := by
    rcases hswap with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact congrArg lower hx
    · exact (congrArg lower hx).trans hpair.symm
  have bOe : lower y = y₀ := by
    rcases hswap with ⟨_, hy⟩ | ⟨_, hy⟩
    · exact (congrArg lower hy).trans hpair.symm
    · exact congrArg lower hy
  have aF3 : x ≠ y := by
    intro heq
    have haa : a' = b' := Subtype.ext heq
    rcases jj4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab haa
    · exact hab haa.symm
  obtain ⟨w, hxw, hyw⟩ := step.dt3.eCO
    (fun z => (step.cc7 z).1)
    (fun z => (step.cc7 z).2)
    (brx.trans bOe.symm) (fun h => aF3 (hinj hxK hyK h))
  have rav {v : V2} {c : Finset V2} (hc : c ∈ K.faces) (hc3 : c.card = 3)
      (hv : v ∈ intrinsicInterior ℝ (convexHull ℝ (c : Set V2))) :
      v ∈ interior (convexHull ℝ (c : Set V2)) := by
    let L := K.ayT (c : Set V2)
    have hs : L.space = convexHull ℝ (c : Set V2) := K.fv9 hc
    have hint := L.fwq
      (show c ∈ L.faces from ⟨hc, fun _ hz => hz⟩)
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hc3) hv
    simpa only [hs] using hint
  have aga := rav (order i).property hi3 aGG
  have aB5 := rav (order k).property hk3 bzl
  have hbad (c : Finset V2) : IsClosed (jf '' (K.space \ interior (convexHull ℝ (c : Set V2)))) :=
    (((K.adC hK).diff isOpen_interior).image_of_continuousOn
      ((states n).bnz.continuousOn.mono sdiff_subset)).isClosed
  have isolate (branch : Qa t.Carrier s.Carrier)
      (ajQ : (branch : t.Carrier → s.Carrier) = p) (hbt : branch.target = w.target)
      {v : V2} (hvK : v ∈ K.space) (hvb : jf v ∈ branch.source)
      (d3h : lower v = y₀) {c : Finset V2}
      (hv : v ∈ interior (convexHull ℝ (c : Set V2))) :
      ∃ V : Set s.Carrier, IsOpen V ∧ y₀ ∈ V ∧ V ⊆ w.target ∧
        ∀ z ∈ V, ∀ q ∈ D, jf q ∈ branch.source → lower q = z →
          q ∈ interior (convexHull ℝ (c : Set V2)) := by
    let bad := jf '' (K.space \ interior (convexHull ℝ (c : Set V2)))
    let V := branch.target ∩ branch.symm ⁻¹' badᶜ
    have hV : IsOpen V := branch.isOpen_inter_preimage_symm (hbad c).isOpen_compl
    have hleft (q : t.Carrier) (hq : q ∈ branch.source) : branch.symm (p q) = q := by
      rw [← congrFun ajQ q]
      exact branch.left_inv hq
    have hyV : y₀ ∈ V := by
      refine ⟨?_, ?_⟩
      · have hpoint : branch (jf v) = y₀ := (congrFun ajQ (jf v)).trans d3h
        exact hpoint ▸ branch.map_source hvb
      · change branch.symm y₀ ∉ bad
        rw [← d3h]
        change branch.symm (p (jf v)) ∉ bad
        rw [hleft _ hvb]
        rintro ⟨q, ⟨hq, bDc⟩, heq⟩
        exact bDc ((hinj hq hvK heq).symm ▸ hv)
    refine ⟨V, hV, hyV, fun _ hz => hbt.subset hz.1, ?_⟩
    intro z hz q hqD hqb hqz
    by_contra bDc
    apply hz.2
    have bZr : branch.symm z = jf q := by
      rw [← hqz]
      exact hleft _ hqb
    exact ⟨q, ⟨hKs.symm.subset hqD, bDc⟩, bZr.symm⟩
  obtain ⟨V, hV, hyV, hVw, hVL⟩ :=
    isolate w.left w.aU2 w.dIL hxK hxw brx aga
  obtain ⟨V', hV', hyV', _hV'w, hVR⟩ :=
    isolate w.right w.arF w.bG6 hyK hyw bOe aB5
  have abmd : (a : V2) ∉ Rim := by
    intro bG7
    obtain ⟨c, hc, hac⟩ := SimplicialComplex.mem_space_iff.mp (hAs.symm.subset bG7)
    have hint : interior A.space = ∅ := by rw [hAs, interior_sphere']
    have hc2 : c.card ≤ 2 := by
      simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
        A.fsQ hint hc
    exact (rau c (hAK hc) hc2).1 hac
  have hyR : y₀ ∈ interior (s.projection ⁻¹' R) := by
    have abme : y₀ ∈ s.projection ⁻¹' R :=
      (step.c5z R).subset (new.inside a.property)
    by_contra hn
    have auv : y₀ ∈ frontier (s.projection ⁻¹' R) := ⟨subset_closure abme, hn⟩
    have j4 : new.map a ∈ frontier (t.projection ⁻¹' R) :=
      (step.frontier_preimage R).symm.subset auv
    exact abmd ((new.bYU a).mp j4)
  let N := W ∩ (interior (s.projection ⁻¹' R) ∩ (V ∩ V'))
  have hN : IsOpen N := hW.inter (isOpen_interior.inter (hV.inter hV'))
  have hyN : y₀ ∈ N := ⟨haW, hyR, hyV, hyV'⟩
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let coord := H.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
  let T₀ := (B i).trans coord
  let T := T₀.restrOpen N hN
  have hyBi : y₀ ∈ (B i).source := by
    change lower y ∈ (B i).source at hyB
    exact bOe ▸ hyB
  have bHz : B i y₀ = Q i (jf x) := (congrArg (B i) bOe).symm.trans agh.symm
  have hyT : y₀ ∈ T.source :=
    ⟨⟨hyBi, bHz.symm ▸ hpH, mem_univ _⟩, hyN⟩
  have hTw : T.source ⊆ w.target := fun _ hz => hVw hz.2.2.2.1
  have rax (z : s.Carrier) : c (T z) = H (B i z) := c.apply_symm_apply _
  have aw1 (l : s.Index) : (s.charts l).symm.trans T ∈ jz V3 := by
    have jU := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp apQ
    have hcomp := jU.comp (hB i l).1
    apply (amL _).mpr
    exact hcomp.mono ((s.charts l).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1, hz.2.1.1⟩, hz.2.1.2⟩)
  have raz (branch : Qa t.Carrier s.Carrier)
      (ajQ : (branch : t.Carrier → s.Carrier) = p) (k : t.Index) :
      (t.charts k).symm.trans (branch.trans T) ∈ jz V3 := by
    apply (amL _).mpr
    intro z hz
    obtain ⟨l, hl⟩ := s.cover (branch ((t.charts k).symm z))
    let F := (t.charts k).symm.trans (branch.trans (s.charts l))
    let G := (s.charts l).symm.trans T
    have hF : F ∈ jz V3 := step.e2l branch
      (fun x _ => congrFun ajQ x) k l
    have hG : G ∈ jz V3 := aw1 l
    have hzF : z ∈ F.source := ⟨hz.1, hz.2.1, hl⟩
    have hzG : F z ∈ G.source := by
      refine ⟨(s.charts l).map_source hl, ?_⟩
      change (s.charts l).symm ((s.charts l) (branch ((t.charts k).symm z))) ∈ T.source
      rw [(s.charts l).left_inv hl]
      exact hz.2.2
    obtain ⟨L, hL, hzL, hLF, hLG⟩ := hG.1.comp hF.1 z ⟨hzF, hzG⟩
    refine ⟨L, hL, hzL, ?_, ?_⟩
    · intro q hq
      have hf := (hLF hq).1
      have hg := (hLF hq).2
      refine ⟨hf.1, hf.2.1, ?_⟩
      have he := (s.charts l).left_inv hf.2.2
      exact (congrArg (fun v => v ∈ T.source) he).mp hg.2
    · apply hLG.congr
      intro q hq
      have hf := (hLF hq).1
      change T ((s.charts l).symm ((s.charts l) (branch ((t.charts k).symm q)))) =
        T (branch ((t.charts k).symm q))
      exact congrArg T ((s.charts l).left_inv hf.2.2)
  have oL : p ⁻¹' T.source =
      (w.left.source ∩ p ⁻¹' T.source) ∪ (w.right.source ∩ p ⁻¹' T.source) := by
    ext z
    constructor
    · intro hz
      rcases w.aS1.subset (hTw hz) with hl | hr
      · exact Or.inl ⟨hl, hz⟩
      · exact Or.inr ⟨hr, hz⟩
    · exact fun hz => hz.elim And.right And.right
  have aDj : (order i).val ≠ (order k).val := by
    intro heq
    exact (ne_of_gt hki) (horder.injective (Subtype.ext heq))
  have hno (u v : K.faces) (hu3 : u.val.card = 3) (hv3 : v.val.card = 3)
      (huv : u.val ≠ v.val) {q : V2}
      (hqu : q ∈ convexHull ℝ (u.val : Set V2))
      (hqv : q ∈ interior (convexHull ℝ (v.val : Set V2))) : False := by
    have hsub := K.aIr v.property u.property
      (interior_subset_intrinsicInterior (𝕜 := ℝ) hqv) hqu
    exact huv ((Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  have hleft (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (jf '' D ∩ w.left.source) ↔
        z ∈ lower '' convexHull ℝ ((order i).val : Set V2) := by
    constructor
    · rintro ⟨v, ⟨⟨q, hqD, rfl⟩, hqL⟩, hqz⟩
      exact ⟨q, interior_subset (hVL z hz.2.2.2.1 q hqD hqL hqz), hqz⟩
    · rintro ⟨q, aRd, hqz⟩
      have hqD := hKs.subset (K.convexHull_subset_space (order i).property aRd)
      have dzr : jf q ∈ w.left.source ∪ w.right.source := by
        apply w.aS1.subset
        change lower q ∈ w.target
        rw [hqz]
        exact hTw hz
      rcases dzr with hqL | hqR
      · exact ⟨jf q, ⟨mem_image_of_mem jf hqD, hqL⟩, hqz⟩
      · exact (hno (order i) (order k) hi3 hk3 aDj aRd
          (hVR z hz.2.2.2.2 q hqD hqR hqz)).elim
  have hright (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (jf '' D ∩ w.right.source) ↔
        z ∈ lower '' convexHull ℝ ((order k).val : Set V2) := by
    constructor
    · rintro ⟨v, ⟨⟨q, hqD, rfl⟩, hqR⟩, hqz⟩
      exact ⟨q, interior_subset (hVR z hz.2.2.2.2 q hqD hqR hqz), hqz⟩
    · rintro ⟨q, aRd, hqz⟩
      have hqD := hKs.subset (K.convexHull_subset_space (order k).property aRd)
      have dzr : jf q ∈ w.left.source ∪ w.right.source := by
        apply w.aS1.subset
        change lower q ∈ w.target
        rw [hqz]
        exact hTw hz
      rcases dzr with hqL | hqR
      · exact (hno (order k) (order i) hk3 hi3 aDj.symm aRd
          (hVL z hz.2.2.2.1 q hqD hqL hqz)).elim
      · exact ⟨jf q, ⟨mem_image_of_mem jf hqD, hqR⟩, hqz⟩
  have apV (c₀ : Finset V2) (z : s.Carrier) (hz : z ∈ (B i).source) :
      z ∈ lower '' convexHull ℝ (c₀ : Set V2) ↔
        B i z ∈ B i '' (lower '' convexHull ℝ (c₀ : Set V2) ∩ (B i).source) := by
    constructor
    · intro e1O
      exact mem_image_of_mem (B i) ⟨e1O, hz⟩
    · rintro ⟨v, ⟨eoV, hvB⟩, heq⟩
      exact (B i).injOn hvB hz heq ▸ eoV
  refine ⟨a', b', w, c, T, jj4, hxw, hyw, hyT,
    fun z hz => ⟨hz.2.1, hz.2.2.1, hTw hz⟩, ?_, aw1,
    fun k => ⟨raz w.left w.aU2 k, raz w.right w.arF k⟩,
    oL, ?_, ?_⟩
  · change c.symm (H (B i y₀)) = 0
    rw [bHz, hH0]
    exact map_zero _
  · intro z hz
    rw [rax]
    exact (hleft z hz).trans ((apV (order i).val z hz.1.1).trans
      (iUj (B i z) hz.1.2.1))
  · intro z hz
    rw [rax]
    exact (hright z hz).trans ((apV (order k).val z hz.1.1).trans
      (iUk (B i z) hz.1.2.1))
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
open aef
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aa7s
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V2)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V2 → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    (hPD : ∀ i, (P i).space ⊆ D2)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (bSo : D2 ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (dhq : fF tau iG)
    (cWp : InjOn tau iG) (cEV : MapsTo tau iG K.space)
    (aer : ∀ i z, z ∈ iG →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1))
    {Z R : Set X} {base : Z} {J : Subgroup (FundamentalGroup Z base)} [J.Normal]
    (old : anM e f R)
    (selected : Fin 2 → old.Index)
    (alpha : ∀ i, Icc (0 : ℝ) 1 ≃ₜ old.pieces (selected i))
    (hAP : ∀ i, old.pieces (selected i) ⊆ (P i).space)
    (mJ : ∀ i (t : Icc (0 : ℝ) 1), tau ((0, 0), t) = F (f (alpha i t)))
    (hf : e5 e f D2)
    (rim : C(Q2, Z)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ J)
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (ra7 : ∀ z ∈ iG, (g (tau z) : X) ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hfR : MapsTo f D2 R) (kld : MapsTo (fun z => (g (tau z) : X)) iG R)
    (f8S : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (abmQ : ∀ z ∈ iG,
      (g (tau z) : X) ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ (f' : V2 → X) (aWJ : C(Q2, Z)) (e2A : Path base (aWJ ajf)),
      e5 e f' D2 ∧ MapsTo f' D2 R ∧
      (∀ x : Q2, f' x = (aWJ x : X)) ∧
      (∀ x ∈ D2, f' x ∈ Z ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, f' x ∈ frontier R ↔ x ∈ Q2) ∧
      e2A.auX (acZ.map aWJ.continuous) ∉ J ∧
      aQS f' D2 Q2 < aQS f D2 Q2 ∧
      aTY f' D2 Q2 ≤ aTY f D2 Q2 ∧
      Nonempty (anM e f' R) := by
  obtain ⟨c, hc, hcd, aar, hte, hcv, kL, _, akf, kZ⟩ :=
    mYN e C K F H g hH hg abw hsep
      P T M f hinj aKo hPL himage hMK hPD hdisj bSo tau dhq cWp cEV
      aer (fun i => old.pieces (selected i)) alpha hAP mJ
  have hci (i : Bool) : InjOn (c i) source := by
    intro p hp q hq he
    exact congrArg Subtype.val ((hc i).2.1.injective
      (show (fun p : source => c i p) ⟨p, hp⟩ =
        (fun p : source => c i p) ⟨q, hq⟩ from he))
  have hti : InjOn (fun z => (g (tau z) : X)) iG := by
    intro z hz w hw he
    exact congrArg Subtype.val (hte.injective
      (show (fun z : iG => (g (tau z) : X)) ⟨z, hz⟩ =
        (fun z : iG => (g (tau z) : X)) ⟨w, hw⟩ from he))
  exact aa7v e lV old hf rim fq aFh abY
    c (fun i => (hc i).1) hci (fun i => (hc i).2.2) (kZ Z Q2 hfZ ra7) hcd
    aar hti kL (hcv false) (hcv true) hfZ ra7 hfR kld f8S
    abmQ (selected 0) (selected 1) (akf false).symm (akf true).symm
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
structure aT0 {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (i : old.Index) where
  gam : old.mate i ≠ i
  source : Fin 3 → SimplicialComplex ℝ V2
  a9B : ∀ j, (source j).faces.Finite
  ayI : ∀ j, (source j).space ⊆ D2
  dY8 : ∀ j, e5 e f (source j).space
  dJx : (source 2).space = old.pieces i
  eC7 : old.pieces i ⊆ (source 0).space
  eC8 : old.pieces (old.mate i) ⊆ (source 1).space
  disjoint : Disjoint (source 0).space (source 1).space
  brY : IsEmbedding (fun x : (source 0).space ↦ f x)
  brZ : IsEmbedding (fun x : (source 1).space ↦ f x)
  bEg : Set D2
  bEh : Set D2
  kkx : IsOpen bEg
  kky : IsOpen bEh
  kkz : (Subtype.val : D2 → V2) ⁻¹' old.pieces i ⊆ bEg
  kkA : (Subtype.val : D2 → V2) ⁻¹' old.pieces (old.mate i) ⊆ bEh
  kkB : Subtype.val '' bEg ⊆ (source 0).space
  kkC : Subtype.val '' bEh ⊆ (source 1).space
  target : Set X
  dFM : IsOpen target
  kkD : f '' old.pieces i ⊆ target
  b3s : ∀ x ∈ D2, f x ∈ target → x ∈ (source 0).space ∪ (source 1).space
  intersection : target ∩ (f '' (source 0).space ∩ f '' (source 1).space) = f '' old.pieces i
  charts : f '' old.pieces i → Qa X V3
  eDm : ∀ y, (y : X) ∈ (charts y).source
  eWK : ∀ y, (charts y).source ⊆ target
  eDn : ∀ y k, (e k).symm.trans (charts y) ∈ jz V3
  gan : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' (source 0).space ↔ charts y z 0 = 0 ∧ z ∈ R)
  gao : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' (source 1).space ↔ charts y z 1 = 0 ∧ z ∈ R)
  dJb : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' old.pieces i ↔ z ∈ R ∧ charts y z 0 = 0 ∧ charts y z 1 = 0)
  gaq : ∀ y, (charts y).source ⊆ interior R ∨
    ((∀ z ∈ (charts y).source, z ∈ R ↔ 0 ≤ charts y z 2) ∧
      ∀ z ∈ (charts y).source, z ∈ frontier R ↔ charts y z 2 = 0)
  sample : Finset (f '' old.pieces i)
  graph : X → (sample → ℝ × V3)
  core : Set X
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  marks : Sum Bool (Fin 3) → SimplicialComplex ℝ (sample → ℝ × V3)
  homeomorph : core ≃ₜ complex.space
  inverse : (sample → ℝ × V3) → core
  clips : Fin 3 → SimplicialComplex ℝ V2
  b6I : Qd core
  bEi : f '' old.pieces i ⊆ interior core
  bem : core ⊆ target
  b7Y : Qg graph
  dYd : ∀ k, k7 (graph ∘ (e k).symm) (e k).target
  bgq : ∀ x ∈ core, ∀ y : X, graph x = graph y → x = y
  aJU : complex.faces.Finite
  bh6 : ∀ j, marks j ≤ complex ∧ (marks j).faces.Finite ∧
    ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ (marks j).vertices) → t ∈ (marks j).faces
  iUZ : complex.space = graph '' core
  duF : (marks (.inl false)).space = graph '' (core ∩ R)
  dJy : (marks (.inl true)).space = graph '' (core ∩ frontier R)
  cWk : ∀ j, (marks (.inr j)).space = graph '' (core ∩ (f '' (source j).space))
  bbw : ∀ j, (clips j).faces.Finite ∧
    (clips j).space = (source j).space ∩ f ⁻¹' core ∧
    fF (graph ∘ f) (clips j).space ∧
    (graph ∘ f) '' (clips j).space = (marks (.inr j)).space
  bnB : ∀ x : core, (homeomorph x : sample → ℝ × V3) = graph x
  b6b : Qf inverse complex.space
  aU4 : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  bbs : e5 e (fun z ↦ (inverse z : X)) complex.space
  kkE : ∀ x ∈ core, ∃ (k : ι) (V : Set X)
    (a : (sample → ℝ × V3) →ᴬ[ℝ] V3),
    IsOpen V ∧ x ∈ V ∧ V ⊆ (e k).source ∧ EqOn (a ∘ graph) (e k) V
  dJc : ∀ p ∈ (marks (.inr 2)).vertices,
    ∃ y : f '' old.pieces i,
      MapsTo (fun z ↦ (inverse z : X)) (complex.jZ p).space (charts y).source ∧
      (complex.jZ p).n9 (charts y ∘ (fun z ↦ (inverse z : X)))
theorem anM.mZw
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ Q2))
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    Nonempty (aT0 old i) := by
  classical
  have hne := (old.kkH hf hin cW i hball).1
  obtain ⟨P, Q, U, V, O, B, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
      hO, hAO, kL, hinter, hB⟩ := old.kkw hf i hne
  have htri : ∃ S : SimplicialComplex ℝ V2, S.faces.Finite ∧ S.space = old.pieces i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨S, hS, hSs, _⟩, _⟩, _⟩ := hball
    exact ⟨S, hS, hSs⟩
  obtain ⟨S, hS, hSs⟩ := htri
  let source : Fin 3 → SimplicialComplex ℝ V2 := ![P, Q, S]
  have hsource : ∀ j, (source j).faces.Finite := by
    intro j
    fin_cases j <;> assumption
  have hSD : S.space ⊆ D2 := fun x hx ↦ (old.aDw i (hSs ▸ hx)).1
  have cGA : ∀ j, (source j).space ⊆ D2 := by
    intro j
    fin_cases j <;> assumption
  have iUX := hf.restrict_finite S hS hSD
  have duo : ∀ j, e5 e f (source j).space := by
    intro j
    fin_cases j <;> assumption
  have hAc : Qd (f '' old.pieces i) :=
    (old.compact i).image_of_continuousOn
      (hf.continuousOn.mono (fun x hx ↦ (old.aDw i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, akw, hsep, hK0,
      hJ, aGr, hJR, hJF, bQh, hT, hH0, hgc, hg, abw, r8⟩ :=
    iTf he hAc hAn hO hAO (fun _ : Fin 3 ↦ V2)
      source hsource (fun _ ↦ f) duo
  have htrace (Z : Set X) :
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, ⟨(g z).property, hgz⟩, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK : F x ∈ K0.space := aGr.symm ▸ mem_image_of_mem F hx.1
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hx.1⟩)
      change (g (F x) : X) ∈ Z
      rw [hv]
      exact hx.2
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJa : (J (.inr 2)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [bQh, htrace]
    change F '' (C ∩ (f '' S.space)) = _
    rw [hSs]
  have hJK (j : Sum Bool (Fin 3)) : (J j).space ⊆ K0.space := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hz
    exact K0.convexHull_subset_space ((hJ j).1 ht) hzt
  obtain ⟨K, L, hK, asp, hL, ac6⟩ := f5W
    e he.compatible he.cover K0 hK0 abw hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr 2) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  refine ⟨{
    gam := hne
    source := source
    a9B := hsource
    ayI := cGA
    dY8 := duo
    dJx := hSs
    eC7 := hiP
    eC8 := hmQ
    disjoint := hPQ
    brY := hPi
    brZ := hQi
    bEg := U
    bEh := V
    kkx := hU
    kky := hV
    kkz := hiU
    kkA := hmV
    kkB := hUP
    kkC := hVQ
    target := O
    dFM := hO
    kkD := hAO
    b3s := kL
    intersection := hinter
    charts := B
    eDm := fun y ↦ (hB y).1
    eWK := fun y ↦ (hB y).2.1
    eDn := fun y ↦ (hB y).2.2.1
    gan := fun y ↦ (hB y).2.2.2.1
    gao := fun y ↦ (hB y).2.2.2.2.1
    dJb := fun y ↦ (hB y).2.2.2.2.2.1
    gaq := fun y ↦ (hB y).2.2.2.2.2.2
    sample := s
    graph := F
    core := C
    complex := K
    marks := L
    homeomorph := H
    inverse := g
    clips := T
    b6I := hC
    bEi := hAC
    bem := hCO
    b7Y := hFc
    dYd := akw
    bgq := hsep
    aJU := hK
    bh6 := fun j ↦ ⟨(hL j).1, hK.subset (hL j).1, (hL j).2.2⟩
    iUZ := asp.aaN.trans aGr
    duF := (hL (.inl false)).2.1.trans hJR
    dJy := (hL (.inl true)).2.1.trans hJF
    cWk := fun j ↦ (hL (.inr j)).2.1.trans (bQh j)
    bbw := fun j ↦ ⟨(hT j).1, (hT j).2.1, (hT j).2.2.1,
      (hT j).2.2.2.trans (hL (.inr j)).2.1.symm⟩
    bnB := hH0
    b6b := asp.aaN.symm ▸ hgc
    aU4 := fun z ↦ hg ⟨z, asp.aaN.subset z.property⟩
    bbs := asp.aaN.symm ▸ abw
    kkE := r8
    dJc := ?_
  }⟩
  intro p hp
  obtain ⟨q, hq⟩ := ac6 p hp
  exact ⟨⟨g q, q.property.2⟩, hq⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aaK3
    {X ι : Type*} [Qk X]
    {e : ι → Qa X V3} {S D B R U : Set X}
    (s : oG e S) (b : adW e D B)
    (hR : Qd R) (he : j3 e R) (hDR : D ⊆ interior R)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qd C ∧ C ⊆ U ∩ interior R ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (F '' S)) ∧ Disjoint (F '' S) D := by
  obtain ⟨Q,hDQ,hQU,hQT,hQ⟩ := b.kcC hR he hDR hU hDU
  obtain ⟨F,C,hC,hCQ,hfix,hPL,hinv,sF,hdis⟩ :=
    s.aaK4 b.isCompact he.cover he.compatible Q hQT hQ hDQ
  exact ⟨F,C,hC,hCQ.trans hQU,hfix,hPL,hinv,sF,hdis⟩
theorem oG.aaK1
    {X ι κ : Type*} [Qk X] [Finite κ]
    {e : ι → Qa X V3} {S R U : Set X}
    (s : oG e S) (D B : κ → Set X)
    (b : ∀ j, adW e (D j) (B j))
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hR : Qd R) (he : j3 e R) (hDR : ∀ j, D j ⊆ interior R)
    (hU : IsOpen U) (hDU : ∀ j, D j ⊆ U) :
    ∃ (F : X ≃ₜ X) (C : Set X),
      Qd C ∧ C ⊆ U ∩ interior R ∧ EqOn F id Cᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (F '' S)) ∧ Disjoint (F '' S) (⋃ j,D j) := by
  classical
  letI := Fintype.ofFinite κ
  have hd : Pairwise (fun i j => Disjoint (𝓝ˢ (D i)) (𝓝ˢ (D j))) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact (b i).isCompact
      (b j).isCompact (hdis hij)).disjoint_nhdsSet
  obtain ⟨O,hO,hOD⟩ := hd.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (D i))
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈ jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he.compatible i j
  have hfinite (T : Finset κ) :
      ∃ (F : X ≃ₜ X) (C : Set X),
        Qd C ∧ C ⊆ U ∩ interior R ∧ EqOn F id Cᶜ ∧
        (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        Nonempty (oG e (F '' S)) ∧
        ∀ j ∈ T, Disjoint (F '' S) (D j) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl X,∅,isCompact_empty,empty_subset _,by intro x _; rfl,
        hid,hid,s.cDU (Homeomorph.refl X) he.cover hid,by simp⟩
    | @insert j T hj ih =>
      obtain ⟨F,C,hC,hCU,arE,akw,auc,⟨sF⟩,aSe⟩ := ih
      obtain ⟨G,A,hA,hAO,atp,anu,apS,_,hnew⟩ :=
        sF.aaK3 (b j) hR he (hDR j) ((hO j).1.inter hU)
          (subset_inter (hO j).2 (hDU j))
      have hPL := b3b e he.cover F G akw anu
      refine ⟨F.trans G,C ∪ A,hC.union hA,union_subset hCU
        (fun _ hx => ⟨(hAO hx).1.2,(hAO hx).2⟩),?_,hPL,
        b3b e he.cover G.symm F.symm apS auc,
        s.cDU (F.trans G) he.cover hPL,?_⟩
      · intro x hx
        change G (F x) = x
        rw [arE (fun h => hx (Or.inl h))]
        exact atp (fun h => hx (Or.inr h))
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [image_image] at hnew
          exact hnew
        · have hjk : j ≠ k := fun h => hj (h.symm ▸ hk)
          apply disjoint_left.mpr
          rintro y ⟨x,hx,hxy⟩ hy
          have hGy : G y = y := atp (fun hyA =>
            disjoint_left.mp (hOD hjk) (hAO hyA).1.1 ((hO k).2 hy))
          have hFy : F x = y := G.injective (hxy.trans hGy.symm)
          exact disjoint_left.mp (aSe k hk) ⟨x,hx,hFy⟩ hy
  obtain ⟨F,C,hC,hCU,hfix,hPL,hinv,sF,aSe⟩ := hfinite Finset.univ
  exact ⟨F,C,hC,hCU,hfix,hPL,hinv,sF,
    disjoint_iUnion_right.mpr (fun j => aSe j (Finset.mem_univ j))⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem qLu
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (N.space ×ˢ I)) (hci : InjOn c (N.space ×ˢ I))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε ≤ 1 / 4) (positive : Bool) :
    ∃ C : E × ℝ → X, e5 e C (N.space ×ˢ I) ∧
      InjOn C (N.space ×ˢ I) ∧
      C '' (N.space ×ˢ J) = c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε)) ∧
      C '' (N.space ×ˢ ({1 / 2} : Set ℝ)) = c '' (N.space ×ˢ ({0} : Set ℝ)) ∧
      C '' (N.space ×ˢ ({-(1 / 2)} : Set ℝ)) =
        c '' (N.space ×ˢ {if positive then -ε else ε}) := by
  let δ : ℝ := if positive then ε else -ε
  let T : ℝ →ᴬ[ℝ] ℝ := δ • (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (1/2))
  have bmv (t : ℝ) : T t = δ * (t - 1/2) := rfl
  have hδ : δ ≠ 0 := by cases positive <;> dsimp [δ] <;> linarith
  have hid : fF (id : E → E) N.space :=
    ⟨N,hN,rfl,N.wY (ContinuousAffineMap.id ℝ E)⟩
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLI,_⟩,_⟩,_⟩ :=
    aa2 (by norm_num : (-1 : ℝ) < 1)
  have hT : fF T I := ⟨L,hL,hLI,L.wY T⟩
  let G := Prod.map (id : E → E) T
  have hG : fF G (N.space ×ˢ I) := hid.prodMap hT
  have bt2 (t : ℝ) (ht : t ∈ I) : T t ∈ I := by
    rw [bmv]
    cases positive <;> dsimp [δ] <;> constructor <;> nlinarith [ht.1,ht.2]
  have a6r : MapsTo G (N.space ×ˢ I) (N.space ×ˢ I) := fun z hz => ⟨hz.1,bt2 _ hz.2⟩
  let C := c ∘ G
  have hC : e5 e C (N.space ×ˢ I) := by
    obtain ⟨M,hM,hMs,q7⟩ := hG
    rw [←hMs]
    exact hc.afH M hM ⟨M,hM,rfl,q7⟩
      (fun z hz => a6r (hMs.subset hz))
  have hCi : InjOn C (N.space ×ˢ I) := by
    intro z hz w hw heq
    have hh := hci (a6r hz) (a6r hw) heq
    have hh1 := congrArg Prod.fst hh
    change z.1 = w.1 at hh1
    apply Prod.ext hh1
    have hh' : T z.2 = T w.2 := congrArg Prod.snd hh
    rw [bmv,bmv] at hh'
    linarith [mul_left_cancel₀ hδ hh']
  have bO7 (t : ℝ) (ht : t ∈ J) : T t ∈ if positive then Icc (-ε) 0 else Icc 0 ε := by
    rw [bmv]
    cases positive <;> dsimp [δ] <;> constructor <;> nlinarith [ht.1,ht.2]
  have a15 : G '' (N.space ×ˢ J) = N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hz.1,bO7 _ hz.2⟩
    · rintro ⟨x,u⟩ ⟨hx,hu⟩
      have hcase (v : ℝ) (hv : v ∈ J) (hTv : T v = u) :
          (x,u) ∈ G '' (N.space ×ˢ J) := ⟨(x,v),⟨hx,hv⟩,Prod.ext rfl hTv⟩
      cases positive
      · apply hcase (1/2-u/ε)
        · change u ∈ Icc 0 ε at hu
          have h0 := div_nonneg hu.1 hε.le
          have h1 : u / ε ≤ 1 := (div_le_iff₀ hε).mpr (by simpa using hu.2)
          constructor <;> linarith
        · rw [bmv]
          dsimp [δ]
          field_simp
          ring
      · apply hcase (u/ε+1/2)
        · change u ∈ Icc (-ε) 0 at hu
          have h0 : -1 ≤ u/ε := (le_div_iff₀ hε).mpr (by linarith [hu.1])
          have h1 := div_nonpos_of_nonpos_of_nonneg hu.2 hε.le
          constructor <;> linarith
        · rw [bmv]
          dsimp [δ]
          field_simp
          ring
  have oW (u : ℝ) : G '' (N.space ×ˢ {u}) = N.space ×ˢ {T u} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hw.1,congrArg T hw.2⟩
    · rintro ⟨hz,ht⟩
      exact ⟨(z.1,u),⟨hz,rfl⟩,Prod.ext rfl ht.symm⟩
  refine ⟨C,hC,hCi,?_,?_,?_⟩
  · exact (image_comp c G _).trans (congrArg (image c) a15)
  · rw [show C = c ∘ G from rfl,image_comp,oW,bmv,sub_self,mul_zero]
  · rw [show C = c ∘ G from rfl,image_comp,oW,bmv]
    congr 3
    cases positive <;> dsimp [δ] <;> ring
end PoincareMT.aY
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Cube" => closedBall (0 : V3) 1
theorem aaYg {S : Set V4}
    (e : S ≃ₜ frontier Cube) (he : e.f8) (hSS : S ⊆ Sphere)
    (p : V4) (hp : p ∈ Sphere) (hpS : p ∉ S) :
    ∃ B : Set V4, c8 V3 B S ∧ B ⊆ Sphere ∧ p ∉ B ∧
      IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B \ S)) ∧
      c8 V3 (Sphere \ (B \ S)) S := by
  classical
  have bjN := he
  obtain ⟨f₀, ⟨JS, hJS, mNM, _⟩, _⟩ := bjN
  have hSc : Qd S := mNM ▸ JS.adC hJS
  obtain ⟨J₀, _, hJ₀, dgJ, _, _⟩ := dXA.aN8
  obtain ⟨J₁, _, hJ₁, iQl, _, _⟩ := gQR.aN8
  obtain ⟨J, hJ, hJs⟩ := J₀.a8k J₁ hJ₀ hJ₁
  rw [dgJ, iQl, e0c] at hJs
  obtain ⟨D, b, hD, hDS, hSD, hpD, bLP⟩ :=
    J.egh hJ
      (isCompact_closedBall (0 : V4) 1) (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hJs
      (F := V3) (by simp) ⟨p, hp⟩ hSc hSS hpS
  obtain ⟨Q, f, g, hQs, hQt, hf, hg, hQf, hQg, hgm, hgf, hfg⟩ :=
    hD.iPl (ContinuousLinearEquiv.refl ℝ V3) hDS bLP
  have hsource (x : V4) (hx : x ∈ S) : (⟨x, hSS hx⟩ : Sphere) ∈ Q.source := by
    rw [hQs]
    exact hSD hx
  have hfS : fF f S := by
    rw [← mNM]
    exact hf.restrict JS hJS (mNM.subset.trans (hSD.trans sdiff_subset))
  obtain ⟨j, hj, _⟩ := hfS.akI
    (hgf.injOn.mono (hSD.trans sdiff_subset))
  have himage : f '' S ⊆ interior Cube := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hQf ⟨x, hSS hx⟩, ← hQt]
    exact Q.map_source (hsource x hx)
  have c4V := hg
  obtain ⟨JC, hJC, mNN, _⟩ := c4V
  obtain ⟨U, hU, _, hUf, hUC, hUB, _⟩ :=
    (hj.symm.trans he).egB
      (isCompact_closedBall _ _) (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp) (by simp)
      (isCompact_closedBall _ _) (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ himage JC hJC mNN
  let B := g '' closure U
  have wL : g '' (f '' S) = S := by
    rw [image_image]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change g (f x) ∈ S
      rwa [hgf ((hSD hx).1)]
    · intro x hx
      exact ⟨x, hx, hgf ((hSD hx).1)⟩
  have dUq : c8 P3 B S := by
    have hh := hUB.aqT hg (hUC.trans interior_subset) hfg.injOn
    rwa [wL] at hh
  let coord : P3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨c, hc, hcb⟩ := dUq.aXz coord
  have hball : c8 V3 B S :=
    ⟨dUq.1, Cube, isCompact_closedBall _ _, convex_closedBall _ _,
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩, c, hc, hcb⟩
  have hBD : B ⊆ D := image_subset_iff.mpr fun _ hx => hgm (interior_subset (hUC hx))
  have hpB : p ∉ B := fun hx => hpD (hBD hx)
  have hBS : B ⊆ Sphere := hBD.trans hDS
  have hpre : (Subtype.val : Sphere → V4) ⁻¹' (B \ S) = Q.symm '' U := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxS⟩
      have hyU : y ∈ U := by
        by_contra hn
        have hyf : y ∈ frontier U := ⟨hy, by simpa only [hU.interior_eq] using hn⟩
        exact hxS (hyx ▸ wL.subset ⟨y, hUf.subset hyf, rfl⟩)
      exact ⟨y, hyU, Subtype.ext ((hQg y (interior_subset (hUC hy))).trans hyx)⟩
    · rintro ⟨y, hy, rfl⟩
      change (Q.symm y : V4) ∈ B \ S
      rw [hQg y (interior_subset (hUC (subset_closure hy)))]
      refine ⟨⟨y, subset_closure hy, rfl⟩, ?_⟩
      intro hgyS
      have hyS : y ∈ f '' S := ⟨g y, hgyS, hfg (interior_subset (hUC (subset_closure hy)))⟩
      exact (hUf.symm.subset hyS).2 (hU.interior_eq.symm ▸ hy)
  have hopen : IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B \ S)) := by
    rw [hpre]
    exact Q.symm.isOpen_image_of_subset_source hU
      (subset_closure.trans (hUC.trans hQt.symm.subset))
  exact ⟨B, hball, hBS, hpB, hopen, hball.iQm hBS hopen⟩
end Set
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Cube" => closedBall (0 : V3) 1
private theorem aaYp {ρ : ℝ} (hρ : 0 < ρ) :
    c8 V3 (closedBall (0 : V3) ρ) (Metric.sphere (0 : V3) ρ) := by
  classical
  let A : Fin 3 ⊕ Fin 3 → V3 →ᵃ[ℝ] ℝ := fun i =>
    (bwR i).toAffineMap - AffineMap.const ℝ V3 ρ
  let H := Finset.univ.image A
  have hrep : closedBall (0 : V3) ρ = {x | ∀ a ∈ H, a x ≤ 0} := by
    ext x
    constructor
    · intro hx a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      change bwR i x - ρ ≤ 0
      exact sub_nonpos.mpr ((eg8 i x).trans
        (mem_closedBall_zero_iff.mp hx))
    · intro hx
      apply mem_closedBall_zero_iff.mpr
      apply (pi_norm_le_iff_of_nonneg hρ.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      have hp : x i ≤ ρ := sub_nonpos.mp
        (hx (A (.inl i)) (Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩))
      have hn : -x i ≤ ρ := sub_nonpos.mp
        (hx (A (.inr i)) (Finset.mem_image.mpr ⟨.inr i,Finset.mem_univ _,rfl⟩))
      exact abs_le.mpr ⟨by linarith,hp⟩
  have hball := e11 (isCompact_closedBall _ _) H hrep
    ⟨0,ball_subset_interior_closedBall (mem_ball_self hρ)⟩
  simpa only [frontier_closedBall _ hρ.ne'] using hball
theorem c8.aaXZ
    {A r K : Set V4} (hA : c8 V3 A r) (hAS : A ⊆ Sphere)
    (hAopen : IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A \ r)))
    (hK : Qd K) (hKS : K ⊆ Sphere) (hAK : Disjoint A K) :
    ∃ B t : Set V4, c8 V3 B t ∧ B ⊆ Sphere ∧
      A ⊆ B \ t ∧ Disjoint B K ∧
      IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B \ t)) ∧
      c8 V3 (Sphere \ (B \ t)) t := by
  classical
  let C := Sphere \ (A \ r)
  have hC : c8 V3 C r := hA.iQm hAS hAopen
  have hKC : K ⊆ C \ r := by
    intro x hx
    have hxA : x ∉ A := fun ha => disjoint_left.mp hAK ha hx
    exact ⟨⟨hKS hx,fun h => hxA h.1⟩,fun hr => hxA (hA.1 hr)⟩
  obtain ⟨e,he,heb⟩ := hC.aXz (ContinuousLinearEquiv.refl ℝ V3)
  have bjN := he
  obtain ⟨f,hf,aeh⟩ := bjN
  have mNx := he.symm
  obtain ⟨g,hg,ag6⟩ := mNx
  have hgf {x : V4} (hx : x ∈ C) : g (f x) = x := by
    rw [← aeh ⟨x,hx⟩,← ag6,e.symm_apply_apply]
  have hgi : InjOn g Cube := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.symm.injective
      (Subtype.ext ((ag6 ⟨x,hx⟩).trans (hxy.trans (ag6 ⟨y,hy⟩).symm))))
  have hfKc : Qd (f '' K) :=
    hK.image_of_continuousOn (hf.continuousOn.mono (hKC.trans sdiff_subset))
  have aaYr : f '' K ⊆ ball (0 : V3) 1 := by
    rintro _ ⟨x,hx,rfl⟩
    have hxc := (hKC hx).1
    have hfx := aeh ⟨x,hxc⟩
    have hfc : f x ∈ Cube := hfx ▸ (e ⟨x,hxc⟩).property
    rw [← interior_closedBall (0 : V3) one_ne_zero]
    by_contra hn
    exact (hKC hx).2 ((heb ⟨x,hxc⟩).mpr (hfx.symm ▸ And.intro (subset_closure hfc) hn))
  obtain ⟨ρ,hρ,hfKρ⟩ := exists_pos_lt_subset_ball (by norm_num : (0 : ℝ) < 1)
    hfKc.isClosed aaYr
  have cQ := aaYp hρ.1
  have kgR : closedBall (0 : V3) ρ ⊆ Cube := closedBall_subset_closedBall hρ.2.le
  let D := g '' closedBall (0 : V3) ρ
  let q := g '' Metric.sphere (0 : V3) ρ
  have hD : c8 V3 D q := cQ.aqT hg kgR hgi
  have hDC : D ⊆ C \ r := by
    rintro _ ⟨x,hx,rfl⟩
    have hxc := kgR hx
    have hgx := ag6 ⟨x,hxc⟩
    refine ⟨hgx ▸ (e.symm ⟨x,hxc⟩).property,?_⟩
    intro hr
    have hh := (heb (e.symm ⟨x,hxc⟩)).mp (hgx.symm ▸ hr)
    rw [e.apply_symm_apply,frontier_closedBall _ one_ne_zero] at hh
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hh
    have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
    linarith [hρ.2]
  have hKD : K ⊆ D \ q := by
    intro x hx
    have hfx := hfKρ (mem_image_of_mem f hx)
    refine ⟨⟨f x,ball_subset_closedBall hfx,hgf (hKC hx).1⟩,?_⟩
    rintro ⟨y,hy,hyx⟩
    have heq : y = f x := hgi (kgR (sphere_subset_closedBall hy))
      (kgR (ball_subset_closedBall hfx)) (hyx.trans (hgf (hKC hx).1).symm)
    exact (mem_ball.mp hfx).ne (heq ▸ mem_sphere.mp hy)
  have hAC : A ∩ C = r := by
    ext x
    have hrr := @hA.1 x
    have hrs := @hAS x
    change (x ∈ A ∧ x ∈ Sphere ∧ ¬ (x ∈ A ∧ x ∉ r)) ↔ x ∈ r
    tauto
  have oL : A ∪ C = Sphere := by
    ext x
    have hx := @hAS x
    change (x ∈ A ∨ x ∈ Sphere ∧ ¬ (x ∈ A ∧ x ∉ r)) ↔ x ∈ Sphere
    tauto
  have bLP : IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (D \ q)) := by
    have hh := hA.qZL hC hAC hD hDC
    rwa [oL] at hh
  have hDS : D ⊆ Sphere := hDC.trans (sdiff_subset.trans sdiff_subset)
  let B := Sphere \ (D \ q)
  have hB : c8 V3 B q := hD.iQm hDS bLP
  have hAD : Disjoint A D := by
    apply disjoint_left.mpr
    intro x hxA hxD
    exact (hDC hxD).2 (hAC.subset ⟨hxA,(hDC hxD).1⟩)
  have hAB : A ⊆ B \ q := by
    intro x hx
    have hxD : x ∉ D := fun hd => disjoint_left.mp hAD hx hd
    exact ⟨⟨hAS hx,fun h => hxD h.1⟩,fun hq => hxD (hD.1 hq)⟩
  have hBK : Disjoint B K := disjoint_left.mpr fun x hx hk => hx.2 (hKD hk)
  have hBopen : IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B \ q)) := by
    have heq : (Subtype.val : Sphere → V4) ⁻¹' (B \ q) =
        ((Subtype.val : Sphere → V4) ⁻¹' D)ᶜ := by
      ext x
      have hq := @hD.1 (x : V4)
      change ((x : V4) ∈ Sphere ∧ ¬ ((x : V4) ∈ D ∧ (x : V4) ∉ q)) ∧
        (x : V4) ∉ q ↔ (x : V4) ∉ D
      have hx := x.property
      tauto
    rw [heq]
    exact (hD.isCompact.isClosed.preimage continuous_subtype_val).isOpen_compl
  exact ⟨B,q,hB,sdiff_subset,hAB,hBK,hBopen,
    hB.iQm sdiff_subset hBopen⟩
end Set
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem apP.aauo
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (sS : oG e S)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ ({w, p, q} : Set E))) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
        convexHull ℝ (A '' ({w, p, q} : Set E))) ∩ U, ∃ B ∈ L, x ∈ B := by
  exact h.qQA sS.mEM hgi hSV hpq hwp
    hwq ht hy Q hQ A hmap hA
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem qNs
    (B : Qa V3 C3)
    (hB : k7 B B.source)
    (hBi : k7 B.symm B.target)
    {p : V3} (hp : p ∈ B.source) (hBp : B p = 0)
    (D : Fin 2 → Set V3)
    (hD0 : ∀ x ∈ B.source, x ∈ D 0 ↔ (B x).1.1 = 0)
    (hD1 : ∀ x ∈ B.source, x ∈ D 1 ↔ (B x).2 = 0) :
    ∃ H : Qa V3 V3,
      H ∈ jz V3 ∧ p ∈ H.source ∧
      H.source = B.source ∧ H p = 0 ∧
      ∀ i x, x ∈ H.source → (x ∈ D i ↔ H x i.castSucc = 0) := by
  let E := cLQ
  let H := B.trans E.toHomeomorph.toOpenPartialHomeomorph
  have hH : H ∈ jz V3 := by
    exact ⟨(adV E.toContinuousAffineMap isOpen_univ).comp hB,
      hBi.comp (adV E.symm.toContinuousAffineMap isOpen_univ)⟩
  have hs : H.source = B.source := by
    change B.source ∩ B ⁻¹' univ = B.source
    simp
  refine ⟨H, hH, hs.symm.subset hp, hs, ?_, ?_⟩
  · change E (B p) = 0
    rw [hBp]
    ext i
    fin_cases i <;> rfl
  · intro i x hx
    fin_cases i
    · exact hD0 x (hs.subset hx)
    · exact hD1 x (hs.subset hx)
theorem aapN
    (A : Set V3) (D : Fin 2 → Set V3) (p : Fin 2 → V3)
    (hne : p 0 ≠ p 1)
    (W : Set V3) (hW : IsOpen W)
    (hpW : ∀ i, p i ∈ W)
    (aZ6 : ∀ x ∈ W, x ∈ A ↔ x ∈ D 0 ∧ x ∈ D 1)
    (B : Fin 2 → Qa V3 V3)
    (hB : ∀ i, B i ∈ jz V3)
    (hpB : ∀ i, p i ∈ (B i).source) (hBp : ∀ i, B i (p i) = 0)
    (adp : ∀ i x, x ∈ (B i).source →
      (x ∈ D 0 ↔ B i x 0 = 0 ∧ 0 ≤ B i x 2))
    (aaW : ∀ i x, x ∈ (B i).source → (x ∈ D 1 ↔ B i x 1 = 0)) :
    ∃ H : Fin 2 → Qa V3 V3,
      (∀ i, H i ∈ jz V3 ∧ p i ∈ (H i).source ∧
        (H i).source ⊆ W ∧ H i (p i) = 0) ∧
      Pairwise (fun i j => Disjoint (H i).source (H j).source) ∧
      (∀ i x, x ∈ (H i).source →
        (x ∈ A ↔ H i x 0 = 0 ∧ H i x 1 = 0 ∧ 0 ≤ H i x 2)) ∧
      (∀ i x, x ∈ (H i).source →
        (x ∈ D 0 ↔ H i x 0 = 0 ∧ 0 ≤ H i x 2)) ∧
      ∀ i x, x ∈ (H i).source → (x ∈ D 1 ↔ H i x 1 = 0) := by
  classical
  obtain ⟨U0, U1, hU0, hU1, hp0, hp1, hdis⟩ := t2_separation hne
  let U : Fin 2 → Set V3 := ![U0, U1]
  have hU (i : Fin 2) : IsOpen (U i) := by fin_cases i <;> assumption
  have hpU (i : Fin 2) : p i ∈ U i := by fin_cases i <;> assumption
  let H (i : Fin 2) := (B i).restrOpen (W ∩ U i) (hW.inter (hU i))
  have hsource (i : Fin 2) : (H i).source ⊆ W := fun _ hx => hx.2.1
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨⟨(hB i).1.mono (H i).open_source inter_subset_left,
      (hB i).2.mono (H i).open_target inter_subset_left⟩,
      ⟨hpB i, hpW i, hpU i⟩, hsource i, hBp i⟩
  · intro i j hij
    have hUi : (H i).source ⊆ U i := fun _ hx => hx.2.2
    have hUj : (H j).source ⊆ U j := fun _ hx => hx.2.2
    apply Disjoint.mono hUi hUj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  · intro i x hx
    rw [aZ6 x (hsource i hx), adp i x hx.1, aaW i x hx.1]
    tauto
  · exact fun i x hx => adp i x hx.1
  · exact fun i x hx => aaW i x hx.1
end PoincareMT.aY
end
section
set_option maxHeartbeats 1400000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aanA
    {X ι κ : Type*} [TopologicalSpace X] [T2Space X]
    {E : κ → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (N : ∀ i, SimplicialComplex ℝ (E i)) (c : ∀ i, E i × ℝ → X) (δ : κ → ℝ)
    (z4 : ∀ i, (N i).faces.Finite ∧
      e5 e (c i) ((N i).space ×ˢ J) ∧
      Topology.IsEmbedding (fun z : ((N i).space ×ˢ J : Set (E i × ℝ)) => c i z) ∧
      0 < δ i ∧ δ i ≤ 1 ∧
      MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (interior R) ∧
      IsOpen (c i '' ((N i).space ×ˢ Ioo (-δ i) (δ i))))
    (hdis : Pairwise fun i j =>
      Disjoint (c i '' ((N i).space ×ˢ Icc (-δ i) (δ i)))
        (c j '' ((N j).space ×ˢ Icc (-δ j) (δ j)))) :
    ∃ d : ∀ i, Bool → E i × ℝ → X,
      (∀ i b x r, d i b (x, r) = c i (x,
        if b then δ i / 2 + (δ i - δ i / 2) * r else -(δ i / 2 + (δ i - δ i / 2) * r))) ∧
      let Q := R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
      ∀ i b, e5 e (d i b) ((N i).space ×ˢ I) ∧
        Topology.IsEmbedding (fun z : ((N i).space ×ˢ I : Set (E i × ℝ)) => d i b z) ∧
        MapsTo (d i b) ((N i).space ×ˢ I) Q ∧
        MapsTo (d i b) ((N i).space ×ˢ I)
          (c i '' ((N i).space ×ˢ Icc (-δ i) (δ i))) ∧
        (∀ x, d i b (x, 0) = c i (x, if b then δ i / 2 else -(δ i / 2))) ∧
        (∀ z ∈ (N i).space ×ˢ I,
          d i b z ∈ c i '' ((N i).space ×ˢ
            ({if b then δ i / 2 else -(δ i / 2)} : Set ℝ)) ↔ z.2 = 0) ∧
        ∀ η : ℝ, 0 < η → η < 1 →
          IsOpen ((Subtype.val : Q → X) ⁻¹' (d i b '' ((N i).space ×ˢ Ico 0 η))) := by
  classical
  have hex (i : κ) := aamM (N i) (z4 i).1 (c i)
    (z4 i).2.1 (z4 i).2.2.1
    (by linarith [(z4 i).2.2.2.1] : 0 < δ i / 2)
    (by linarith [(z4 i).2.2.2.1] : δ i / 2 < δ i)
    (z4 i).2.2.2.2.1 (z4 i).2.2.2.2.2.1 (z4 i).2.2.2.2.2.2
  choose d hd af9 using hex
  let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
  let C : κ → Set X := fun i => c i '' ((N i).space ×ˢ Icc (-δ i) (δ i))
  let Q := R \ ⋃ i, O i
  have hOC (i : κ) : O i ⊆ C i := by
    apply image_mono
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, (z4 i).2.2.2.1]⟩
  refine ⟨d, hd, ?_⟩
  dsimp only
  intro i b
  obtain ⟨hPL, hci, hQi, hbase, hzero, hopen⟩ := af9 i b
  have o9 : MapsTo (d i b) ((N i).space ×ˢ I) (C i) := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    rw [hd]
    refine ⟨(x, if b then δ i / 2 + (δ i - δ i / 2) * r
      else -(δ i / 2 + (δ i - δ i / 2) * r)), ⟨hx, ?_⟩, rfl⟩
    have hpos : 0 < δ i := (z4 i).2.2.2.1
    have hlo : δ i / 2 ≤ δ i / 2 + (δ i - δ i / 2) * r := by nlinarith [hr.1]
    have hhi : δ i / 2 + (δ i - δ i / 2) * r ≤ δ i := by nlinarith [hr.2]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  have b5A : MapsTo (d i b) ((N i).space ×ˢ I) Q := by
    intro z hz
    refine ⟨(hQi hz).1, ?_⟩
    intro xQ
    obtain ⟨j, hxj⟩ := mem_iUnion.mp xQ
    by_cases hij : i = j
    · subst j
      exact (hQi hz).2 hxj
    · exact disjoint_left.mp (hdis hij) (o9 hz) (hOC j hxj)
  refine ⟨hPL, hci, b5A, o9, hbase, hzero, ?_⟩
  intro η hη bbM
  have hsub : Q ⊆ R \ O i := by
    intro x hx
    exact ⟨hx.1, fun hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)⟩
  exact (hopen η hη bbM).preimage (continuous_inclusion hsub)
theorem aanB
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (t : κ → Finset R) (F : ∀ i, X → (t i → ℝ × V3))
      (N : ∀ i, SimplicialComplex ℝ (t i → ℝ × V3))
      (HB : ∀ i, (N i).space ≃ₜ S i)
      (c : ∀ i, (t i → ℝ × V3) × ℝ → X) (δ : κ → ℝ),
      (∀ i, Continuous (F i) ∧
        (∀ j, k7 (F i ∘ (e j).symm) (e j).target) ∧
        InjOn (F i) R ∧ (N i).space = F i '' S i) ∧
      (∀ i, (N i).faces.Finite ∧
        e5 e (c i) ((N i).space ×ˢ J) ∧
        Topology.IsEmbedding (fun z : ((N i).space ×ˢ J :
          Set ((t i → ℝ × V3) × ℝ)) => c i z) ∧
        MapsTo (c i) ((N i).space ×ˢ J) R ∧
        (∀ x : (N i).space, c i ((x : t i → ℝ × V3), 0) = HB i x) ∧
        (∀ z : ((N i).space ×ˢ J : Set ((t i → ℝ × V3) × ℝ)),
          c i z ∈ S i ↔ (z : (t i → ℝ × V3) × ℝ).2 = 0) ∧
        0 < δ i ∧ δ i ≤ 1 / 2 ∧
        MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (U ∩ interior R) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ i →
          IsOpen (c i '' ((N i).space ×ˢ Ioo (-ε) ε))) ∧
      Pairwise (fun i j =>
        Disjoint (c i '' ((N i).space ×ˢ Icc (-δ i) (δ i)))
          (c j '' ((N j).space ×ˢ Icc (-δ j) (δ j)))) ∧
      ∃ d : ∀ i, Bool → (t i → ℝ × V3) × ℝ → X,
        (∀ i b x r, d i b (x, r) = c i (x,
          if b then δ i / 2 + (δ i - δ i / 2) * r else -(δ i / 2 + (δ i - δ i / 2) * r))) ∧
        let Q := R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
        IsCompact Q ∧ j3 e Q ∧
        ∀ i b, e5 e (d i b) ((N i).space ×ˢ I) ∧
          Topology.IsEmbedding (fun z : ((N i).space ×ˢ I :
            Set ((t i → ℝ × V3) × ℝ)) => d i b z) ∧
          MapsTo (d i b) ((N i).space ×ˢ I) Q ∧
          MapsTo (d i b) ((N i).space ×ˢ I)
            (c i '' ((N i).space ×ˢ Icc (-δ i) (δ i))) ∧
          (∀ x, d i b (x, 0) = c i (x, if b then δ i / 2 else -(δ i / 2))) ∧
          (∀ z ∈ (N i).space ×ˢ I,
            d i b z ∈ c i '' ((N i).space ×ˢ
              ({if b then δ i / 2 else -(δ i / 2)} : Set ℝ)) ↔ z.2 = 0) ∧
          ∀ η : ℝ, 0 < η → η < 1 →
            IsOpen ((Subtype.val : Q → X) ⁻¹' (d i b '' ((N i).space ×ˢ Ico 0 η))) := by
  classical
  obtain ⟨t, F, N, HB, c, δ, f5C, oq, hdisjoint⟩ :=
    qLE S sS hdis hR he hSR hU hSU
  have z4 : ∀ i, (N i).faces.Finite ∧
      e5 e (c i) ((N i).space ×ˢ J) ∧
      Topology.IsEmbedding (fun z : ((N i).space ×ˢ J :
        Set ((t i → ℝ × V3) × ℝ)) => c i z) ∧
      0 < δ i ∧ δ i ≤ 1 ∧
      MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (interior R) ∧
      IsOpen (c i '' ((N i).space ×ˢ Ioo (-δ i) (δ i))) := by
    intro i
    obtain ⟨hN, hPL, hc, _, _, _, hd, hds, hi, ho⟩ := oq i
    exact ⟨hN, hPL, hc, hd, by linarith, fun _ hz => (hi hz).2, ho (δ i) hd le_rfl⟩
  obtain ⟨d, hd, mDA⟩ := aanA N c δ z4 hdisjoint
  let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
  have kF (i : κ) : 0 < δ i / 2 ∧ δ i / 2 < δ i := by
    constructor <;> linarith [(z4 i).2.2.2.1]
  have hO (i : κ) : IsOpen (O i) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, ho⟩ := oq i
    exact ho (δ i / 2) (kF i).1 (kF i).2.le
  have hclosure (i : κ) : closure (O i) =
      c i '' ((N i).space ×ˢ Icc (-(δ i / 2)) (δ i / 2)) :=
    (z4 i).2.1.continuousOn.eBr
      ((N i).adC (z4 i).1) (kF i).1
      ((kF i).2.le.trans (z4 i).2.2.2.2.1)
  have cQ (i : κ) : (N i).space ×ˢ Icc (-(δ i / 2)) (δ i / 2) ⊆
      (N i).space ×ˢ Icc (-δ i) (δ i) := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, (z4 i).2.2.2.1]⟩
  have eBs (i : κ) : closure (O i) ⊆ interior R := by
    rw [hclosure i]
    rintro _ ⟨z, hz, rfl⟩
    exact (z4 i).2.2.2.2.2.1 (cQ i hz)
  have coP : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)) := by
    intro i j hij
    rw [hclosure i, hclosure j]
    exact (hdisjoint hij).mono (image_mono (cQ i)) (image_mono (cQ j))
  have j8 (i : κ) : j3 e (R \ O i) := by
    obtain ⟨_, hF, hFi, hNs⟩ := f5C i
    exact (sS i).qLF hR he (F i) hF
      (hFi.mono ((hSR i).trans interior_subset)) hNs
      ((N i).adC (z4 i).1) (c i) (z4 i).2.1 (z4 i).2.2.1
      (kF i).1 (kF i).2 (z4 i).2.2.2.2.1 (z4 i).2.2.2.2.2.1 (hO i)
  have hcompact := (cU4 hR hO eBs coP).1
  have hPL := he.qLr hR hO eBs coP j8
  exact ⟨t, F, N, HB, c, δ, f5C, oq, hdisjoint, d, hd, hcompact, hPL, mDA⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem j3.mDa
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (hR : Qd R) :
    ∃ P : Set X, Qd P ∧ R ⊆ interior P ∧ j3 e P := by
  let := ChartedSpace.cwj e he.cover
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace V3 X
  obtain ⟨P, hP, hRP, _, kF⟩ :=
    OpenPartialHomeomorph.dfX e he.compatible
      he.cover hR isOpen_univ (subset_univ _)
  exact ⟨P, hP, hRP, he.cover, he.compatible, hP.isClosed, kF⟩
theorem aalI
    {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3} {R P V : Set X}
    (t : κ → Finset P)
    (N : ∀ i, SimplicialComplex ℝ (t i → ℝ × V3))
    (c : ∀ i, (t i → ℝ × V3) × ℝ → X) (δ : κ → ℝ)
    (hN : ∀ i, (N i).faces.Finite)
    (hc : ∀ i, e5 e (c i) ((N i).space ×ˢ J))
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ 1 / 2)
    (lU : ∀ i, MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i))
      (V ∩ interior R))
    (hRP : R ⊆ interior P)
    (hQ : IsClosed (P \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2)))) :
    let O := ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
    IsOpen O ∧ closure O ⊆ V ∩ interior R ∧
      ∀ b : κ × Bool,
        c b.1 '' ((N b.1).space ×ˢ
          ({if b.2 then δ b.1 / 2 else -(δ b.1 / 2)} : Set ℝ)) ⊆ closure O := by
  let O := ⋃ i, c i '' ((N i).space ×ˢ Ioo (-(δ i / 2)) (δ i / 2))
  let D := ⋃ i, c i '' ((N i).space ×ˢ Icc (-δ i) (δ i))
  have hOD : O ⊆ D := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨i, z, ⟨hz.1, ?_⟩, rfl⟩
    constructor <;> linarith [(hδ i).1, hz.2.1, hz.2.2]
  have hDR : D ⊆ V ∩ interior R := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact lU i hz
  have hDc : IsCompact D := by
    apply isCompact_iUnion
    intro i
    apply ((N i).adC (hN i)).prod isCompact_Icc |>.image_of_continuousOn
    apply (hc i).continuousOn.mono
    intro z hz
    refine ⟨hz.1, ?_⟩
    constructor <;> linarith [(hδ i).2, hz.2.1, hz.2.2]
  have hOP : O ⊆ interior P :=
    hOD.trans hDR |>.trans inter_subset_right |>.trans interior_subset |>.trans hRP
  have bnl : O = interior P \ (P \ O) := by
    ext x
    constructor
    · exact fun hx => ⟨hOP hx, fun hn => hn.2 hx⟩
    · intro hx
      by_contra hn
      exact hx.2 ⟨interior_subset hx.1, hn⟩
  refine ⟨?_, (closure_minimal hOD hDc.isClosed).trans hDR, ?_⟩
  · change IsOpen O
    rw [bnl]
    exact isOpen_interior.sdiff hQ
  · intro b
    have hcl := (hc b.1).continuousOn.eBr
      ((N b.1).adC (hN b.1))
      (by linarith [(hδ b.1).1] : 0 < δ b.1 / 2)
      (by linarith [(hδ b.1).2] : δ b.1 / 2 ≤ 1)
    apply subset_trans _ (closure_mono (subset_iUnion _ b.1))
    rw [hcl]
    apply image_mono
    rintro z ⟨hzN, hzt⟩
    refine ⟨hzN, ?_⟩
    change z.2 = (if b.2 then δ b.1 / 2 else -(δ b.1 / 2)) at hzt
    rw [hzt]
    split_ifs <;> constructor <;> linarith [(hδ b.1).1]
end PoincareMT.aY
end
section
set_option maxHeartbeats 1600000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem qLD
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ)} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : IsCompact R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (t : κ → Finset R)
      (N : ∀ i, SimplicialComplex ℝ (t i → ℝ × (Fin 3 → ℝ)))
      (HB : ∀ i, (N i).space ≃ₜ S i)
      (c : ∀ i, (t i → ℝ × (Fin 3 → ℝ)) × ℝ → X)
      (ε : κ → ℝ) (Q : Set X) (B : κ × Bool → Set X)
      (H : ∀ b, S b.1 ≃ₜ B b)
      (_sB : ∀ b, oG e (B b)),
      let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))
      let C : κ → Set X := fun i => c i '' ((N i).space ×ˢ Icc (-ε i) (ε i))
      (∀ i, (N i).faces.Finite ∧
        e5 e (c i) ((N i).space ×ˢ Icc (-1 : ℝ) 1) ∧
        Topology.IsEmbedding (fun z : ((N i).space ×ˢ Icc (-1 : ℝ) 1 :
          Set ((t i → ℝ × (Fin 3 → ℝ)) × ℝ)) => c i z) ∧
        (∀ x : (N i).space, c i ((x : t i → ℝ × (Fin 3 → ℝ)), 0) = HB i x) ∧
        0 < ε i ∧ ε i ≤ 1 / 4 ∧ IsOpen (O i) ∧
        IsCompact (C i) ∧ closure (O i) = C i ∧ C i ⊆ U ∩ interior R) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (∀ b, B b = c b.1 '' ((N b.1).space ×ˢ
        ({if b.2 then ε b.1 else -ε b.1} : Set ℝ))) ∧
      (∀ b (x : S b.1), (H b x : X) =
        c b.1 (((HB b.1).symm x : t b.1 → ℝ × (Fin 3 → ℝ)),
          if b.2 then ε b.1 else -ε b.1)) ∧
      Pairwise (fun b d => Disjoint (B b) (B d)) ∧
      (⋃ b, B b) ⊆ U ∩ interior R ∧
      Q = R \ ⋃ i, O i ∧ IsCompact Q ∧ j3 e Q ∧
      interior Q = interior R \ ⋃ i, C i ∧
      frontier Q = frontier R ∪ ⋃ b, B b ∧
      (∀ i, C i ∩ Q = B (i, false) ∪ B (i, true)) ∧
      (⋃ i, C i) ∩ Q = ⋃ b, B b ∧
      (⋃ i, C i) ∪ Q = R ∧
      Disjoint (frontier R) (⋃ b, B b) ∧ frontier R ⊆ Q ∧
      Q \ U = R \ U ∧ Disjoint (⋃ i, S i) Q := by
  classical
  obtain ⟨t, F, N, HB, c, δ, f5C, oq, mDb⟩ :=
    qLE S sS hdis hR he hSR hU hSU
  let ε : κ → ℝ := fun i => δ i / 2
  let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))
  let C : κ → Set X := fun i => c i '' ((N i).space ×ˢ Icc (-ε i) (ε i))
  let level : κ × Bool → ℝ := fun b => if b.2 then ε b.1 else -ε b.1
  let B : κ × Bool → Set X := fun b => c b.1 '' ((N b.1).space ×ˢ ({level b} : Set ℝ))
  have oT (i : κ) : 0 < ε i ∧ ε i ≤ 1 / 4 ∧ ε i < δ i ∧ δ i ≤ 1 := by
    obtain ⟨_, _, _, _, _, _, hd, hds, _⟩ := oq i
    dsimp [ε]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have a1J (i : κ) : ε i ≤ 1 := by linarith [(oT i).2.1]
  have cQ (i : κ) :
      (N i).space ×ˢ Icc (-ε i) (ε i) ⊆ (N i).space ×ˢ Icc (-δ i) (δ i) := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, (oT i).2.2.1]⟩
  have coP : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact (mDb hij).mono (image_mono (cQ i)) (image_mono (cQ j))
  have oW (b : κ × Bool) : level b ∈ J := by
    rcases b with ⟨i, b⟩
    cases b <;> simp only [level, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(oT i).1, a1J i]
  have mDc (b : κ × Bool) : level b ∈ Icc (-ε b.1) (ε b.1) := by
    rcases b with ⟨i, b⟩
    cases b <;> simp only [level, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [(oT i).1]
  have hBsub (b : κ × Bool) : B b ⊆ C b.1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, (show z.2 = level b from hz.2) ▸ mDc b⟩, rfl⟩
  have bpj : ∀ i, IsOpen (O i) ∧ IsCompact (C i) ∧ closure (O i) = C i ∧
      frontier (O i) = B (i, false) ∪ B (i, true) := by
    intro i
    obtain ⟨hN, hPL, hc, _, _, _, _, _, _, ho⟩ := oq i
    have hA := (N i).adC hN
    have hopen := ho (ε i) (oT i).1 (oT i).2.2.1.le
    have hsub : (N i).space ×ˢ Icc (-ε i) (ε i) ⊆ (N i).space ×ˢ J := by
      rintro ⟨x, r⟩ ⟨hx, hr⟩
      exact ⟨hx, by constructor <;> linarith [hr.1, hr.2, a1J i]⟩
    exact ⟨hopen, (hA.prod isCompact_Icc).image_of_continuousOn (hPL.continuousOn.mono hsub),
      hPL.continuousOn.eBr hA (oT i).1 (a1J i),
      hc.iL3 hA (oT i).1 (a1J i) hopen⟩
  have eBs (i : κ) : C i ⊆ U ∩ interior R := by
    obtain ⟨_, _, _, _, _, _, _, _, hi, _⟩ := oq i
    rintro _ ⟨z, hz, rfl⟩
    exact hi (cQ i hz)
  have kbP (i : κ) : closure (O i) ⊆ interior R := by
    rw [(bpj i).2.2.1]
    exact fun _ hx => (eBs i hx).2
  have kbQ : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) := by
    intro i j hij
    simpa only [(bpj i).2.2.1, (bpj j).2.2.1] using coP hij
  have cOi (b : κ × Bool) : Nonempty (oG e (B b)) := by
    obtain ⟨_, hF, hFi, hNs⟩ := f5C b.1
    obtain ⟨_, hPL, hc, _⟩ := oq b.1
    obtain ⟨q, _⟩ := (sS b.1).gQG (F b.1) hF
      (hFi.mono ((hSR b.1).trans interior_subset)) hNs (c b.1) hPL hc (oW b)
    exact ⟨q⟩
  let sB : ∀ b, oG e (B b) := fun b => Classical.choice (cOi b)
  have j8 (i : κ) : j3 e (R \ O i) := by
    obtain ⟨_, hF, hFi, hNs⟩ := f5C i
    obtain ⟨hN, hPL, hc, _, _, _, _, _, hi, _⟩ := oq i
    exact (sS i).qLF hR he (F i) hF
      (hFi.mono ((hSR i).trans interior_subset)) hNs ((N i).adC hN)
      (c i) hPL hc (oT i).1 (oT i).2.2.1 (oT i).2.2.2
      (fun _ hz => (hi hz).2) (bpj i).1
  have hmarked : ∀ b : κ × Bool, ∃ Hb : S b.1 ≃ₜ B b,
      ∀ x, (Hb x : X) = c b.1 (((HB b.1).symm x : t b.1 → ℝ × V3), level b) := by
    intro b
    obtain ⟨hN, _, hc, _⟩ := oq b.1
    obtain ⟨H, hH, _⟩ := qLz
      ((N b.1).adC hN) (c b.1) hc (oW b)
    exact ⟨(HB b.1).symm.trans H, fun x => hH ((HB b.1).symm x)⟩
  choose H hH using hmarked
  have kbR : Pairwise (fun b d => Disjoint (B b) (B d)) := by
    intro b d hbd
    by_cases hi : b.1 = d.1
    · rcases b with ⟨i, b⟩
      rcases d with ⟨j, d⟩
      change i = j at hi
      subst j
      obtain ⟨_, _, hc, _⟩ := oq i
      have hl : level (i, b) ≠ level (i, d) := by
        cases b <;> cases d
        · exact False.elim (hbd rfl)
        · dsimp [level]
          linarith [(oT i).1]
        · dsimp [level]
          linarith [(oT i).1]
        · exact False.elim (hbd rfl)
      exact mC8 (c i) hc (oW (i, b)) (oW (i, d)) hl
    · exact (coP hi).mono (hBsub b) (hBsub d)
  have efX : (⋃ i, frontier (O i)) = ⋃ b, B b := by
    simp only [(bpj _).2.2.2]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rcases hi with hi | hi
      · exact mem_iUnion.mpr ⟨(i, false), hi⟩
      · exact mem_iUnion.mpr ⟨(i, true), hi⟩
    · intro hx
      obtain ⟨⟨i, b⟩, hi⟩ := mem_iUnion.mp hx
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      cases b
      · exact Or.inl hi
      · exact Or.inr hi
  have mDd : (⋃ i, closure (O i)) = ⋃ i, C i := by
    simp only [(bpj _).2.2.1]
  obtain ⟨hQ, hQi, hQf, adq, aalV, hcover, _, aalW, hold⟩ :=
    cU4 hR (fun i => (bpj i).1) kbP kbQ
  let Q := R \ ⋃ i, O i
  have akn : j3 e Q := he.qLr hR
    (fun i => (bpj i).1) kbP kbQ j8
  have hSQ : Disjoint (⋃ i, S i) Q := by
    apply disjoint_left.mpr
    intro x hx hxQ
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨_, _, _, _, hc0, _⟩ := oq i
    let y := (HB i).symm ⟨x, hxi⟩
    apply hxQ.2
    apply mem_iUnion.mpr
    refine ⟨i, ((y : t i → ℝ × V3), 0), ⟨y.property, ?_, (oT i).1⟩, ?_⟩
    · linarith [(oT i).1]
    · exact (hc0 y).trans (congrArg Subtype.val ((HB i).apply_symm_apply ⟨x, hxi⟩))
  have abY : Q \ U = R \ U := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · rintro ⟨hxR, hxU⟩
      refine ⟨⟨hxR, ?_⟩, hxU⟩
      intro xQ
      obtain ⟨i, hxi⟩ := mem_iUnion.mp xQ
      have hxC : x ∈ C i := (bpj i).2.2.1.subset (subset_closure hxi)
      exact hxU (eBs i hxC).1
  refine ⟨t, N, HB, c, ε, Q, B, H, sB, ?_, coP,
    (fun _ => rfl), hH, kbR, ?_, rfl, hQ, akn, ?_, ?_, ?_, ?_, ?_,
    ?_, hold, abY, hSQ⟩
  · intro i
    obtain ⟨hN, hPL, hc, _, hc0, _⟩ := oq i
    exact ⟨hN, hPL, hc, hc0, (oT i).1, (oT i).2.1,
      (bpj i).1, (bpj i).2.1, (bpj i).2.2.1, eBs i⟩
  · intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    exact eBs b.1 (hBsub b hb)
  · simpa only [mDd] using hQi
  · simpa only [efX] using hQf
  · intro i
    simpa only [(bpj i).2.2.1, (bpj i).2.2.2] using adq i
  · simpa only [mDd, efX] using aalV
  · simpa only [mDd] using hcover
  · simpa only [efX] using aalW
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem oG.aamy
    {X ι : Type*} [Qk X]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : P2 → X) (hj : Qf j Disk)
    (kZ : ∀ z ∈ Disk, j z ∈ S ↔ z ∈ Rim) :
    ∃ K B : Set X, Qd K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint S B ∧
      frontier K = S ∪ B ∧ K ∩ (j '' Disk) = j '' Rim := by
  classical
  obtain ⟨t,F,N,HB,c,ε,positive,_,hF,hFi,hNF,hN,hc,hci,hc0,_,hε,au7,
      cQ,hopen,kS⟩ :=
    s.qLs hR he hSR hU hSU j hj kZ
  let E := t → ℝ × V3
  let a : ℝ := if positive then -ε else 0
  let b : ℝ := if positive then 0 else ε
  have ha : -1 < a := by cases positive <;> dsimp [a] <;> linarith
  have hab : a < b := by cases positive <;> dsimp [a,b] <;> linarith
  have hb : b < 1 := by cases positive <;> dsimp [b] <;> linarith
  have fsG : Icc a b ⊆ Icc (-ε) ε := by
    cases positive <;> dsimp [a,b] <;> exact Icc_subset_Icc (by linarith) (by linarith)
  have hinj : InjOn c (N.space ×ˢ I) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  let O := c '' (N.space ×ˢ Ioo a b)
  have hO : IsOpen O := by
    let V : Set (N.space ×ˢ I : Set (E × ℝ)) := {z | z.1.2 ∈ Ioo a b}
    have hV : IsOpen V := isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
    have hVe : (fun z : (N.space ×ˢ I : Set (E × ℝ)) => c z) '' V = O := by
      apply Subset.antisymm
      · rintro _ ⟨z,hz,rfl⟩
        exact ⟨z,⟨z.property.1,hz⟩,rfl⟩
      · rintro _ ⟨z,hz,rfl⟩
        exact ⟨⟨z,hz.1,ha.le.trans hz.2.1.le,hz.2.2.le.trans hb.le⟩,hz.2,rfl⟩
    rw [←hVe]
    apply hci.isInducing.df1 hV (hopen ε hε le_rfl)
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨z,⟨z.property.1,?_⟩,rfl⟩
      change a < z.1.2 ∧ z.1.2 < b at hz
      cases positive <;> dsimp [a,b] at hz <;> constructor <;> linarith [hz.1,hz.2]
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,rfl⟩
  obtain ⟨hK,_,hreg,cW⟩ := qLZ
    (N.adC hN) c hc.continuousOn hinj ha hab hb hO
  let K := c '' (N.space ×ˢ Icc a b)
  let B := c '' (N.space ×ˢ {if positive then -ε else ε})
  have hzero : c '' (N.space ×ˢ ({0} : Set ℝ)) = S := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have ht0 : z.2 = 0 := hz.2
      have hv : c (z.1,0) ∈ S := (hc0 ⟨z.1,hz.1⟩).symm ▸ (HB ⟨z.1,hz.1⟩).property
      simpa only [←ht0] using hv
    · intro x hx
      refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,rfl⟩,?_⟩
      exact (hc0 _).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩))
  have arA : frontier K = S ∪ B := by
    dsimp [K] at cW ⊢
    cases positive <;> simpa only [a,b,B,Bool.false_eq_true,reduceIte,hzero,union_comm] using cW
  have hSB : Disjoint S B := by
    rw [←hzero]
    apply disjoint_left.mpr
    rintro x ⟨z,hz,hzx⟩ ⟨w,hw,hwx⟩
    have ht0 : z.2 = 0 := hz.2
    have htB : w.2 = if positive then -ε else ε := hw.2
    have heq := congrArg Prod.snd (hinj
      ⟨hz.1,by rw [ht0]; norm_num⟩
      ⟨hw.1,by rw [htB]; cases positive <;> norm_num <;> constructor <;> linarith⟩
      (hzx.trans hwx.symm))
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at htB <;> linarith
  obtain ⟨sB,_⟩ := s.gQG F hF
    (hFi.mono (hSR.trans interior_subset)) hNF c hc hci
    (show (if positive then -ε else ε) ∈ I by
      cases positive <;> norm_num <;> constructor <;> linarith)
  have aRw : j3 e K := by
    refine ⟨he.cover,he.compatible,hK.isClosed,?_⟩
    intro x hx
    rcases arA.subset hx with hxS | hxB
    · exact s.eBt hK.isClosed hreg sB.isCompact.isClosed
        he.compatible he.cover (arA.trans (union_comm _ _)) hxS
        (fun hxB => disjoint_left.mp hSB hxS hxB)
    · exact sB.eBt hK.isClosed hreg s.isCompact.isClosed
        he.compatible he.cover arA hxB (fun hxS => disjoint_left.mp hSB hxS hxB)
  refine ⟨K,B,hK,aRw,?_,⟨sB⟩,hSB,arA,?_⟩
  · rintro x ⟨z,hz,rfl⟩
    exact cQ ⟨hz.1,fsG hz.2⟩
  · cases positive <;> simpa only [K,a,b,Bool.false_eq_true,reduceIte] using kS
theorem oG.aamw
    {X ι E : Type*} [Qk X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R S U : Set X} {d q : Set E}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (hd : c8 P2 d q) (j : E → X) (hj : Qf j d)
    (kZ : ∀ z ∈ d, j z ∈ S ↔ z ∈ q) :
    ∃ K B : Set X, Qd K ∧ j3 e K ∧ K ⊆ U ∩ interior R ∧
      Nonempty (oG e B) ∧ Disjoint S B ∧
      frontier K = S ∪ B ∧ K ∩ (j '' d) = j '' q := by
  classical
  have aSZ : c8 P2 Disk Rim := by
    have h := alF.b22 (by norm_num : (0 : ℝ) < 1)
    have heq : alF.base 1 = Disk := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have hb := h.aGR rfl
    rw [heq,frontier_closedBall _ one_ne_zero] at hb
    rwa [heq,←hb] at h
  obtain ⟨H,hH,hHr⟩ := hd.buh aSZ
  obtain ⟨f,hf,hHf⟩ := hH.symm
  have hfd : MapsTo f Disk d := fun z hz =>
    (hHf ⟨z,hz⟩) ▸ (H.symm ⟨z,hz⟩).property
  have a3J (z : P2) (hz : z ∈ Disk) : j (f z) ∈ S ↔ z ∈ Rim := by
    rw [kZ _ (hfd hz),←hHf ⟨z,hz⟩]
    have hh := hHr (H.symm ⟨z,hz⟩)
    simpa only [H.apply_symm_apply,frontier_closedBall _ one_ne_zero] using hh
  have mC0 : f '' Disk = d := by
    apply Subset.antisymm (image_subset_iff.mpr hfd)
    intro z hz
    refine ⟨H ⟨z,hz⟩,(H ⟨z,hz⟩).property,?_⟩
    rw [←hHf,H.symm_apply_apply]
  have mC1 : f '' Rim = q := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hh := hHr (H.symm ⟨z,sphere_subset_closedBall hz⟩)
      rw [H.apply_symm_apply] at hh
      simpa only [hHf] using hh.mpr hz
    · intro z hz
      refine ⟨H ⟨z,hd.1 hz⟩,?_,?_⟩
      · have hh := (hHr ⟨z,hd.1 hz⟩).mp hz
        simpa only [frontier_closedBall _ one_ne_zero] using hh
      · rw [←hHf,H.symm_apply_apply]
  obtain ⟨K,B,hK,aRw,hKU,hB,hSB,cW,kS⟩ :=
    s.aamy hR he hSR hU hSU (j ∘ f)
      (hj.comp hf.continuousOn hfd) a3J
  refine ⟨K,B,hK,aRw,hKU,hB,hSB,cW,?_⟩
  simpa only [image_comp,mC0,mC1] using kS
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem mLg
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K) :
    (Subtype.val : K.space → E) ⁻¹' (K.auK N).space =
      closure (((Subtype.val : K.space → E) ⁻¹' N.space)ᶜ) := by
  rw [K.qVc N hK hNK,
    Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  congr 2
  ext x
  constructor
  · rintro ⟨hxK, hxN⟩
    exact ⟨⟨x, hxK⟩, hxN, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
theorem qVr
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hreg : closure (interior ((Subtype.val : K.space → E) ⁻¹' N.space)) =
      (Subtype.val : K.space → E) ⁻¹' N.space) :
    K.auK (K.auK N) = N := by
  classical
  let C := K.auK N
  let T := K.auK C
  have hTK : T ≤ K := K.egW C
  have hpre : (Subtype.val : K.space → E) ⁻¹' T.space =
      (Subtype.val : K.space → E) ⁻¹' N.space := by
    rw [K.mLg C hK
      (K.egW N),
      K.mLg N hK hNK,
      ← interior_compl, compl_compl, hreg]
  have oD : T.space = N.space := by
    ext x
    constructor
    · intro hx
      exact Set.ext_iff.mp hpre ⟨x, zV hTK hx⟩ |>.mp hx
    · intro hx
      exact Set.ext_iff.mp hpre ⟨x, zV hNK hx⟩ |>.mpr hx
  have q7 : T.faces = N.faces := by
    ext s
    have aE3 (A B : SimplicialComplex ℝ E) (hAK : A ≤ K) (hBK : B ≤ K)
        (hAB : A.space = B.space) (hs : s ∈ A.faces) : s ∈ B.faces := by
      obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
        (Finset.coe_nonempty.mpr (A.nonempty_of_mem_faces hs)).convexHull
      exact K.bNj B hBK (hAK hs) hx
        (hAB.subset (A.convexHull_subset_space hs (intrinsicInterior_subset hx)))
    exact ⟨aE3 T N hTK hNK oD, aE3 N T hNK hTK oD.symm⟩
  exact le_antisymm q7.subset q7.symm.subset
theorem qVs
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hreg : closure (interior ((Subtype.val : K.space → E) ⁻¹' N.space)) =
      (Subtype.val : K.space → E) ⁻¹' N.space) :
    ∀ s ∈ N.faces, ∃ t ∈ N.faces, t.card = 3 ∧ s ⊆ t := by
  have ht := K.f7v (K.auK N) hpure
  rwa [K.qVr N hK hNK hreg]
    at ht
open Classical in
theorem aaNC
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hreg : closure (interior ((Subtype.val : K.space → E) ⁻¹' N.space)) =
      (Subtype.val : K.space → E) ⁻¹' N.space)
    {s : Finset E} (hs : s ∈ N.faces) (hsc : s.card = 2) :
    {t : Finset E | t ∈ N.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
      if s ∈ (N ⊓ K.auK N).faces then 1 else 2 := by
  classical
  have aEM := K.qVr
    N hK hNK hreg
  have h := K.mLh (K.auK N) hK
    (K.egW N) hpure (K.f7v N hpure)
    k9 (s := s) (aEM.symm ▸ hs) hsc
  simpa only [aEM, show s ∈ (N ⊓ K.auK N).faces ↔
    s ∈ (K.auK N).faces from and_iff_right hs] using h
end Geometry.SimplicialComplex
namespace PoincareMT.aY
open Metric
local notation "V3" => (Fin 3 → ℝ)
theorem aaND
    (ι κ : Type*) [Fintype ι] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [Qh L] :
    closure (interior ((Subtype.val : frontier (p7 ι κ L) →
        lY ι κ L) ⁻¹' aCn ι κ L (3 / 2))) =
      (Subtype.val : frontier (p7 ι κ L) →
        lY ι κ L) ⁻¹' aCn ι κ L (3 / 2) := by
  let S := sphere (0 : ι → ℝ) 1
  let Y := (κ → ℝ) ⧸ L.toAddSubgroup
  let R := p7 ι κ L
  have hR : frontier R = S ×ˢ (univ : Set Y) := by
    change frontier (p7 ι κ L) = _
    rw [p7, frontier_prod_univ_eq,
      frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  let H : (S × Y) ≃ₜ frontier R :=
    { toEquiv :=
        { toFun := fun x => ⟨(x.1, x.2), hR.symm.subset ⟨x.1.property, mem_univ _⟩⟩
          invFun := fun x => (⟨x.val.1, (hR.subset x.property).1⟩, x.val.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q : (S × (κ → ℝ)) → (S × Y) := fun z => (z.1, QuotientAddGroup.mk z.2)
  have hq : IsLocalHomeomorph q :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod.isLocalHomeomorph
  let C : Set (S × (κ → ℝ)) := univ ×ˢ closedBall 0 (3 / 2)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ι → ℝ) 1)
  have hC : Qd C := isCompact_univ.prod (isCompact_closedBall _ _)
  have jtH : closure (interior C) = C := by
    change closure (interior ((univ : Set S) ×ˢ closedBall (0 : κ → ℝ) (3 / 2))) = _
    rw [interior_prod_eq, interior_univ,
      interior_closedBall _ (by norm_num : (3 / 2 : ℝ) ≠ 0),
      closure_prod_eq, closure_univ, closure_ball _ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have cfr : closure (interior (q '' C)) = q '' C := by
    apply Subset.antisymm (closure_minimal interior_subset
      ((hC.image hq.continuous).isClosed))
    calc
      q '' C = q '' closure (interior C) := congrArg (Set.image q) jtH.symm
      _ ⊆ closure (q '' interior C) := image_closure_subset_closure_image hq.continuous
      _ ⊆ closure (interior (q '' C)) := closure_mono (hq.isOpenMap.image_interior_subset C)
  have hmark : H '' (q '' C) =
      (Subtype.val : frontier R → lY ι κ L) ⁻¹'
        aCn ι κ L (3 / 2) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z.1, z.2), ⟨z.1.property, hz.2⟩, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      refine ⟨q (⟨z.1, hz.1⟩, z.2), ⟨(⟨z.1, hz.1⟩, z.2), ⟨mem_univ _, hz.2⟩, rfl⟩, ?_⟩
      exact Subtype.ext hzx
  change closure (interior ((Subtype.val : frontier R → lY ι κ L) ⁻¹'
    aCn ι κ L (3 / 2))) = _
  rw [← hmark, ← H.image_interior, ← H.image_closure, cfr]
theorem aiV.aaNE
    {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [Qh L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L)) (hpos : 0 < Fintype.card ι)
    (A J : SimplicialComplex ℝ E)
    (F : lY ι κ L → E) (hF : Qg F)
    (hinj : InjOn F (p7 ι κ L))
    (hAs : A.space = F '' frontier (p7 ι κ L))
    (hJs : J.space = F '' aCn ι κ L (3 / 2)) :
    closure (interior ((Subtype.val : A.space → E) ⁻¹' J.space)) =
      (Subtype.val : A.space → E) ⁻¹' J.space := by
  let R := p7 ι κ L
  let T := aCn ι κ L (3 / 2)
  have hmark : D ∩ frontier R = T := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hmark⟩
    · omega
    · exact hmark
  have hTR : T ⊆ frontier R := hmark.symm.subset.trans inter_subset_right
  let f : frontier R → A.space := fun x => ⟨F x, hAs.symm.subset ⟨x, x.property, rfl⟩⟩
  have : CompactSpace (frontier R) := isCompact_iff_compactSpace.mp
    ((bDR ι κ L).of_isClosed_subset isClosed_frontier
      he.closed.frontier_subset)
  have hf : Qg f := (hF.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact hinj (he.closed.frontier_subset x.property)
      (he.closed.frontier_subset y.property) (congrArg Subtype.val hxy)
  have hfs : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := hAs.subset hz
    exact ⟨⟨x, hx⟩, rfl⟩
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  have himage : H '' ((Subtype.val : frontier R → lY ι κ L) ⁻¹' T) =
      (Subtype.val : A.space → E) ⁻¹' J.space := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hJs.symm.subset ⟨y, hy, rfl⟩
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hJs.subset hx
      exact ⟨⟨y, hTR hy⟩, hy, Subtype.ext hyx⟩
  rw [← himage, ← H.image_interior, ← H.image_closure,
    aaND ι κ L]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aaIR
    {X α κ : Type*} [Qk X] [Fintype κ]
    {e : α → Qa X V3} {S : Set X}
    (s : oG e S)
    (L : Submodule ℤ (κ → ℝ)) [Qh L]
    {A qA W : Set P2} {f : P2 → X}
    (hA : c8 P2 A qA)
    (hf : Qf f A) (hfi : InjOn f A)
    (hWA : W ⊆ A) (hW : IsConnected W)
    (kS : f '' A ∩ S = f '' W)
    (q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup))
    {End Z : Set X} (F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup))
    (hFi : Function.Injective F)
    (dgv : F.Homotopic (q.comp ⟨Subtype.val,continuous_subtype_val⟩))
    (hZE : Z ⊆ End) (hZS : Z ⊆ S ∪ f '' A) :
    ∃ J : C(Z,κ → ℝ), Function.Injective J ∧
      ∀ x : Z, QuotientAddGroup.mk (J x) = F ⟨x,hZE x.property⟩ := by
  obtain ⟨G,hG⟩ := s.aaES L hA hf hfi hWA hW kS q
  let djK : C(Z,↥(S ∪ f '' A)) := ⟨Set.inclusion hZS,continuous_inclusion _⟩
  let incE : C(Z,End) := ⟨Set.inclusion hZE,continuous_inclusion _⟩
  let first : C(Z,κ → ℝ) := G.comp djK
  obtain ⟨H⟩ := dgv.symm.comp (ContinuousMap.Homotopic.refl incE)
  have hp := (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap
  have hzero (x : Z) : H (0,x) = QuotientAddGroup.mk (first x) := by
    rw [H.apply_zero]
    exact (hG (djK x)).symm
  let lifted := hp.liftHomotopy H.toContinuousMap first hzero
  let J : C(Z,κ → ℝ) := lifted.comp ⟨fun x => (1,x),by fun_prop⟩
  have hJ (x : Z) : QuotientAddGroup.mk (J x) = F ⟨x,hZE x.property⟩ := by
    have hh := congrFun (hp.liftHomotopy_lifts H.toContinuousMap first hzero) (1,x)
    exact hh.trans (H.apply_one x)
  refine ⟨J,?_,hJ⟩
  intro x y hxy
  apply Subtype.ext
  have hh := hFi ((hJ x).symm.trans ((congrArg QuotientAddGroup.mk hxy).trans (hJ y)))
  exact congrArg (fun z : End => (z : X)) hh
theorem qR8
    {Z Y κ : Type*} [Qb Z] [Qb Y]
    [PreconnectedSpace Y] [Nonempty Y] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [Qh L]
    (F : C(Z,(κ → ℝ) ⧸ L.toAddSubgroup)) (J : C(Z,κ → ℝ))
    (hJi : Function.Injective J) (hJ : ∀ z, QuotientAddGroup.mk (J z) = F z)
    (c : C(Y,Z)) (v : C(Y,κ → ℝ))
    (hv : ∀ y, QuotientAddGroup.mk (v y) = F (c y)) :
    ∃ K : C(Z,κ → ℝ), Function.Injective K ∧
      (∀ z, QuotientAddGroup.mk (K z) = F z) ∧ ∀ y, K (c y) = v y := by
  classical
  let y0 : Y := Classical.choice inferInstance
  let d := v y0 - J (c y0)
  let K : C(Z,κ → ℝ) := ⟨fun z => J z + d,J.continuous.add continuous_const⟩
  have hd : (QuotientAddGroup.mk d : (κ → ℝ) ⧸ L.toAddSubgroup) = 0 := by
    change (QuotientAddGroup.mk' L.toAddSubgroup) (v y0 - J (c y0)) = 0
    rw [map_sub]
    change QuotientAddGroup.mk (v y0) - QuotientAddGroup.mk (J (c y0)) = 0
    rw [hv,hJ,sub_self]
  refine ⟨K,?_,?_,?_⟩
  · intro x y hh
    exact hJi (add_right_cancel hh)
  · intro z
    change (QuotientAddGroup.mk' L.toAddSubgroup) (J z + d) = _
    rw [map_add]
    change QuotientAddGroup.mk (J z) + QuotientAddGroup.mk d = F z
    rw [hd,add_zero,hJ]
  · intro y
    have hh := mKO L (J.comp c) v
      (fun z => (hJ (c z)).trans (hv z).symm) y0 y
    change J (c y) - J (c y0) = v y - v y0 at hh
    change J (c y) + (v y0 - J (c y0)) = v y
    linear_combination hh
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaFg
    {X Y : Type*} [Qc X] [AddCommGroup Y]
    (p : X →+ Y) {U T : Set X}
    (hU : IsOpen U) (hT : IsPreconnected T)
    (hi : InjOn p (closure U)) (hdis : Disjoint (closure U) T)
    (cW : Disjoint (p '' frontier U) (p '' T))
    (hmark : (frontier U ∩ closure T).Nonempty) :
    Disjoint (p '' closure U) (p '' T) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨t,ht,hpt⟩
  let d := x - t
  have hpd : p d = 0 := by dsimp [d]; rw [map_sub,hpt,sub_self]
  let V := (fun z => d + z) '' T
  have hc : IsPreconnected V := hT.image _ (continuous_const.add continuous_id).continuousOn
  have hvx : x ∈ V := ⟨t,ht,by dsimp [d]; abel⟩
  have etM : Disjoint V (frontier U) := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hu
    apply disjoint_left.mp cW (mem_image_of_mem p hu)
    refine ⟨z,hz,?_⟩
    rw [map_add,hpd,zero_add]
  have hcover : V ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases hu : z ∈ U
    · exact Or.inl hu
    · refine Or.inr (fun hcl => disjoint_left.mp etM hz ?_)
      rw [hU.frontier_eq]
      exact ⟨hcl,hu⟩
  have aqU : Disjoint U (closure U)ᶜ :=
    disjoint_left.mpr (fun _ hu hn => hn (subset_closure hu))
  have hVU : V ⊆ U := by
    rcases hc.subset_or_subset hU isClosed_closure.isOpen_compl aqU hcover with hh | hh
    · exact hh
    · exact False.elim (hh hvx hx)
  obtain ⟨m,hmU,hmT⟩ := hmark
  have hdm : d + m ∈ closure U := by
    apply closure_mono hVU
    exact mem_closure_image (continuous_const.add continuous_id).continuousAt hmT
  have heq : d + m = m := hi hdm (frontier_subset_closure hmU) (by
    rw [map_add,hpd,zero_add])
  have hd : d = 0 := add_right_cancel (heq.trans (zero_add m).symm)
  have hxt : x = t := sub_eq_zero.mp hd
  exact disjoint_left.mp hdis hx (hxt ▸ ht)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
private theorem kmr
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 3).faces)
    (hscard : s.card = 2) :
    let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
    ((T.marked 3).m6 s).space = {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  change ((T.marked 3).m6 s).space = {s.centroid ℝ id}
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
    have am4 : (a : Set (T.index → ℝ × V3)) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨t, ht, hst, hty⟩ := ha.2 y hy
      have hts : t = s := (Finset.eq_of_subset_of_card_le hst (by
        have hbound := T.i0k ht
        omega)).symm
      exact hty.symm.trans (congrArg (fun v => v.centroid ℝ id) hts)
    simpa only [convexHull_singleton] using convexHull_mono am4 hxa
  · rintro x rfl
    exact ((T.marked 3).m6 s).vertices_subset_space
      ((T.marked 3).blJ hs)
theorem gbp
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) :
    ∃ a z : (T.index → ℝ × V3), a ≠ z ∧
      c8 ℝ (T.ad3 s ∩ (T.marked 2).space) {a, z} ∧
      T.ak6 s ∩ (T.marked 2).space = {a, z} := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  let L := (T.marked 2).m6 s
  let B := (T.marked 3).m6 s
  let cs := s.centroid ℝ id
  have hzero : T.ad3 s ∩ (T.marked 2).space = L.space :=
    T.eEc s
  have lW : T.ak6 s ∩ (T.marked 2).space =
      (L.link cs).space ∪ B.space := T.m3L hs
  have hbound : ∀ v ∈ (T.marked 2).faces, v.card ≤ 2 + 1 :=
    fun _ hv => T.cE2 hv
  by_cases hsQ : s ∈ (T.marked 3).faces
  · obtain ⟨t, ht, hst, htc, hunique⟩ := T.iWO hs hscard hsQ
    have hpair := (T.marked 2).gRH
      hbound hs ht hscard htc hst hunique
    have hB : B.space = {cs} := kmr T hsQ hscard
    have hne : cs ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : (T.marked 2).faces) = ⟨t, ht⟩ :=
        (T.marked 2).aGt he
      have hst' : s = t := congrArg Subtype.val heq
      rw [hst', htc] at hscard
      omega
    refine ⟨cs, t.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.2.1
    · rw [lW, hpair.2.2, hB]
      ext x
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
  · obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, k9⟩ :=
      T.iWQ hs hscard hsQ
    have hpair := (T.marked 2).dgQ
      hbound hs ht hv hscard htc hvc hst hsv htv k9
    have ace := (T.marked 2).ef6
      hbound hs ht hv hscard htc hvc hst hsv k9
    have hB : B.space = ∅ :=
      (T.marked 3).bh1
        ((T.marked 2).nonempty_of_mem_faces hs) hsQ
    have hne : t.centroid ℝ id ≠ v.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 2).faces) = ⟨v, hv⟩ :=
        (T.marked 2).aGt he
      exact htv (congrArg Subtype.val heq)
    refine ⟨t.centroid ℝ id, v.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.1
    · rw [lW, ace, hB, union_empty]
end PoincareMT.aY.aoJ
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
def bNH (g : C(X0, X0)) : C(R0, R0) :=
  ⟨fun x => ⟨g x, br7.symm.subset (mem_univ _)⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem i0C (phi : C(H0, H0)) :
    bNH (q5 phi) =
      acD (Fin 0) (Fin 3) L0 phi := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl
theorem ab9R
    {E ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) {c : E × ℝ → X0}
    (hc : e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1))
    (hi : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {delta r : ℝ} (hdelta : 0 < delta) (b9Q : delta ≤ 1)
    (oT : 2 * r < delta)
    (hopen : IsOpen (c '' (L.space ×ˢ Ioo (-delta) delta)))
    (g : C(X0, X0))
    (hg : e5 d (fun z => g (c z))
      (L.space ×ˢ Icc (-delta) delta))
    (nT : ∀ y : X0, y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) →
      g y = q5 phi y) :
    aa8 e d (bNH g) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let C := c '' (L.space ×ˢ Icc (-(2 * r)) (2 * r))
  let W := c '' (L.space ×ˢ Ioo (-delta) delta)
  have cQ : L.space ×ˢ Icc (-(2 * r)) (2 * r) ⊆
      L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hC : IsClosed C :=
    ((L.adC hL).prod isCompact_Icc).image_of_continuousOn
      (hc.continuousOn.mono cQ) |>.isClosed
  have hCW : C ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, rfl⟩
  let U : Set R0 := (Subtype.val : R0 → X0) ⁻¹' Cᶜ
  have hU : IsOpen U := hC.isOpen_compl.preimage continuous_subtype_val
  have hagree : EqOn (acD (Fin 0) (Fin 3) L0 phi)
      (bNH g) U := by
    intro y hy
    rw [← i0C]
    apply Subtype.ext
    apply (nT y ?_).symm
    intro fev
    apply hy
    obtain ⟨z, hz, hzy⟩ := fev
    exact ⟨z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hzy⟩
  have ayC := jw.congr_mono hU (subset_univ _) hagree
  apply ejj (E := E × ℝ) e d
    (bNH g) ayC
  intro x hx
  have hxC : (x : X0) ∈ C := not_not.mp hx
  obtain ⟨K, hK, hKs⟩ := L.bJ0 hL
    (show -delta < delta by linarith)
  have hsub : K.space ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    have hz' := hKs.subset hz
    exact ⟨hz'.1, by linarith [hz'.2.1], hz'.2.2.trans b9Q⟩
  let q : E × ℝ → R0 := fun z =>
    ⟨c z, by rw [br7]; trivial⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    hc.restrict_finite K hK hsub
  have hq : Qf q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  have hiK : Topology.IsEmbedding (fun z : K.space => c z) :=
    hi.comp (Topology.IsEmbedding.inclusion hsub)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hiK.codRestrict R0 (fun _ => by rw [br7]; trivial)
  have b7D : (Subtype.val : R0 → X0) ⁻¹' W ⊆
      range (fun z : K.space => q z) := by
    rintro y ⟨z, hz, hzy⟩
    have hzK : z ∈ K.space := hKs.symm.subset ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    exact ⟨⟨z, hzK⟩, Subtype.ext hzy⟩
  have hxW : x ∈ (Subtype.val : R0 → X0) ⁻¹' W := hCW hxC
  obtain ⟨z, hzx⟩ := b7D hxW
  have hnhds : range (fun z : K.space => q z) ∈ 𝓝 x :=
    Filter.mem_of_superset ((hopen.preimage continuous_subtype_val).mem_nhds hxW) b7D
  have hgq : e5 d
      (fun z => (bNH g (q z) : X0)) K.space :=
    hg.restrict_finite K hK hKs.subset
  exact ⟨K, q, z, hK, hq, hiq, hzx, hnhds, akv, hgq⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem iWB (p : (T.marked 2).vertices) :
    ∃ (boundary : Bool) (C : Set C3) (L : (Fin 3 ⊕ Fin 3) → C3 →ₗ[ℝ] ℝ)
      (G : (T.aiQ p).space ≃ₜ C),
      Qd C ∧ Convex ℝ C ∧ (0 : C3) ∈ interior C ∧
      C = {x | ∀ i, L i x ≤ 1} ∧ G.f8 ∧
      (boundary = true ↔ (p : T.index → ℝ × V3) ∈ (T.marked 1).space) ∧
      (∀ x : (T.aiQ p).space,
        (x : T.index → ℝ × V3) ∈ ((T.aiQ p).link p).space ↔
          (G x : C3) ∈ frontier C) ∧
      (∀ x : (T.aiQ p).space,
        ((G x : C3).2 = 0 ↔ T.height p x = 0) ∧
          (0 ≤ (G x : C3).2 ↔ 0 ≤ T.height p x)) ∧
      (∀ x : (T.aiQ p).space,
        (x : T.index → ℝ × V3) ∈ (T.marked 0).space ↔
          (boundary = true → 0 ≤ (G x : C3).1.1)) ∧
      (∀ x : (T.aiQ p).space,
        (x : T.index → ℝ × V3) ∈ (T.marked 2).space ↔
          (boundary = true → 0 ≤ (G x : C3).1.1) ∧ (G x : C3).2 = 0) ∧
      ∀ x : (T.aiQ p).space,
        (x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔
          boundary = true ∧ (G x : C3).1.1 = 0 := by
  classical
  let N := T.aiQ p
  obtain ⟨hN, hpN, ab8, _⟩ := T.dhH p
  obtain ⟨boundary, f, hf, hinj, hfp, hint, ju, wD, aj9, fq⟩ :=
    T.gbs p (T.weight (T.aS5 p))
      (T.fyh (T.aS5 p))
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hN
  have hJs : J.space = f '' N.space := hf.akX hinj
  have bpr : (J.jZ 0).space = f '' N.space := by
    have h := hf.df7 hinj hpN
    simpa only [hfp, ab8] using h
  have a2e : (J.link 0).space = f '' (N.link p).space := by
    have h := hf.blI hinj hpN
    simpa only [hfp] using h
  have hzJ : (0 : C3) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hpN, hfp⟩
  let c : C3 ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  let A : Bool → C3 →ₗ[ℝ] ℝ := fun k => if k then LinearMap.snd ℝ P2 ℝ else
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
  obtain ⟨C, L, H, hC, hcv, hz, _, hrep, hH, m1q, ahw⟩ :=
    J.fuw hJ hzJ
      (hJs.symm ▸ hint) c A
  let u : N.space ≃ₜ (J.jZ 0).space :=
    (hf.homeomorphImage hN hinj).trans (Homeomorph.setCongr bpr.symm)
  have hu : u.f8 := ⟨f, hf.afb hN, fun _ => rfl⟩
  let G := u.trans H
  have hG : G.f8 := hu.trans hH
  have bc1 : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (show N.link p ≤ N from fun _ hs => hs.1)
  have ace (x : N.space) : (x : T.index → ℝ × V3) ∈ (N.link p).space ↔
      (G x : C3) ∈ frontier C := by
    have hfx : f x ∈ (J.link 0).space ↔ (x : T.index → ℝ × V3) ∈ (N.link p).space := by
      rw [a2e]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyx := hinj (bc1 hy) x.property hxy
        simpa only [hyx] using hy
      · exact fun hx => mem_image_of_mem f hx
    exact hfx.symm.trans (m1q (u x))
  have hnormal (x : N.space) : (G x : C3).2 = 0 ↔ (f x).2 = 0 :=
    (ahw true (u x)).1
  have m1r (x : N.space) : 0 ≤ (G x : C3).2 ↔ 0 ≤ (f x).2 :=
    (ahw true (u x)).2
  have iW2 (x : N.space) : (G x : C3).1.1 = 0 ↔ (f x).1.1 = 0 :=
    (ahw false (u x)).1
  have gbt (x : N.space) : 0 ≤ (G x : C3).1.1 ↔ 0 ≤ (f x).1.1 :=
    (ahw false (u x)).2
  have m1s : boundary = true ↔
      (p : T.index → ℝ × V3) ∈ (T.marked 1).space := by
    have h := fq p (N.vertices_subset_space hpN)
    simpa only [hfp, Prod.zero_eq_mk, and_true] using h.symm
  refine ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, m1s, ace, ?_, ?_, ?_, ?_⟩
  · intro x
    have h0 := hnormal x
    have hpos := m1r x
    rw [ju] at h0 hpos
    exact ⟨h0, hpos⟩
  · intro x
    rw [wD x x.property, gbt x]
  · intro x
    rw [aj9 x x.property, gbt x, hnormal x]
  · intro x
    rw [fq x x.property, iW2 x]
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V0" => (Fin 0 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
theorem aex.i0e
    {E κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {Y Z : E → X0} (hY : e5 d Y K.space)
    (hZ : e5 d Z K.space)
    (w : E → V3) (hw : Qf w K.space)
    (bWy : ∀ x ∈ K.space,
      aOP (w x, Y x) = Z x) :
    fF w K.space := by
  apply K.duf hK
  intro x
  obtain ⟨i, J, O, hJ, hJK, hO, xQ, hOJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a, ha⟩ := hd.cMT i
  let v : E → V0 × V3 := a ∘ (d i) ∘ Y
  have hv : fF v J.space :=
    aae.postcomp a.toContinuousAffineMap
  have r8 (y : E) (hy : y ∈ J.space) :
      ((v y).1, QuotientAddGroup.mk (v y).2) = Y y := by
    change ((a (d i (Y y))).1, QuotientAddGroup.mk (a (d i (Y y))).2) = Y y
    rw [← ha _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  let v' : E → V0 × V3 := fun y => ((v y).1, (v y).2 + w y)
  have hv' : fF v' J.space := by
    apply hd.a4T J hJ Z (hZ.restrict_finite J hJ hJK) v'
      (hv.continuousOn.fst.prodMk (hv.continuousOn.snd.add (hw.mono hJK)))
    intro y hy
    change ((v y).1, QuotientAddGroup.mk ((v y).2 + w y)) = Z y
    rw [← ndk, r8 y hy]
    exact bWy y (hJK hy)
  have hlocal : fF w J.space := by
    let hs := (ContinuousLinearMap.snd ℝ V0 V3).toContinuousAffineMap
    apply ((hv'.postcomp hs).sub (hv.postcomp hs)).congr
    intro y hy
    change (v y).2 + w y - (v y).2 = w y
    abel
  obtain ⟨P, hP, hPJ, hPL⟩ := hlocal
  refine ⟨P, O, hP, hO, xQ, ?_, hPL⟩
  rw [hPJ]
  exact hOJ
end PoincareMT.aY
end
section
open Set Metric Geometry Topology wZ
open PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
theorem ab2k
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (c : Ann ≃ₜ T) (hc : c.f8)
    (j : V2 → E) (hj : fF j D2) (hi : InjOn j D2)
    (rim : C(Q2, T)) (hjb : ∀ x : Q2, j x = (rim x : E))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map rim.continuous)) ≠ 1)
    (ahb : ∀ x : Q2,
      depth 1 (c.symm (rim x)) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8 : ℝ)) :
    ∃ (n : ℕ) (P : Polygon P2 (n + 3)), P.vH ∧
      Function.Injective P ∧
      P.boundary ℝ = (fun x : Q2 ↦ (c.symm (rim x) : P2)) '' univ ∧
      b7U c (P.boundary ℝ) = j '' Q2 ∧
      _root_.dO.aeD 1 (1 / 8 : ℝ) ⊆ P.inside ∧
      closure P.inside ⊆ interior (_root_.dO.aeD 1 (-(1 / 8 : ℝ))) := by
  have mSo := hj
  obtain ⟨K, hK, hKs, _⟩ := mSo
  let QK := K.aVZ D2
  have hQK : QK.faces.Finite := K.a8i D2 hK
  have iR7 : QK.space = Q2 := by
    change (K.aVZ D2).space = Q2
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs,
      frontier_closedBall _ one_ne_zero]
  have hjQ : fF j Q2 := by
    rw [← iR7]
    apply hj.restrict QK hQK
    exact iR7.subset.trans sphere_subset_closedBall
  have hjT : MapsTo j Q2 T := by
    intro x hx
    rw [hjb ⟨x, hx⟩]
    exact (rim ⟨x, hx⟩).property
  obtain ⟨k, hk, hkv⟩ := hc.symm
  have hki : InjOn k T := by
    intro x hx y hy hxy
    have hh : c.symm ⟨x, hx⟩ = c.symm ⟨y, hy⟩ := Subtype.ext
      ((hkv ⟨x, hx⟩).trans (hxy.trans (hkv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.symm.injective hh)
  have hcomp := hk.comp hjQ hjT
  have iR8 : InjOn (k ∘ j) Q2 := hki.comp (hi.mono sphere_subset_closedBall) hjT
  have hval (x : Q2) : (k ∘ j) x = (c.symm (rim x) : P2) := by
    change k (j x) = _
    rw [hjb x]
    exact (hkv (rim x)).symm
  obtain ⟨n, P, hPi, hP, hPb⟩ := aK2.brO
    a7i fvl hcomp
    (by rw [bD9])
    (by simpa only [bD9] using iR8)
  rw [bD9] at hPb
  have aZv : P.boundary ℝ =
      (fun x : Q2 ↦ (c.symm (rim x) : P2)) '' univ := by
    rw [hPb]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, mem_univ _, (hval ⟨x, hx⟩).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, x.property, hval x⟩
  have aeF : b7U c (P.boundary ℝ) = j '' Q2 := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, hxp⟩ := hPb.subset hp
      have heq : p = c.symm (rim ⟨x, hx⟩) :=
        Subtype.ext (hxp.symm.trans (hval ⟨x, hx⟩))
      refine ⟨x, hx, ?_⟩
      change j x = (c p : E)
      rw [heq, c.apply_symm_apply]
      exact hjb ⟨x, hx⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c.symm (rim ⟨x, hx⟩), ?_, ?_⟩
      · exact aZv.symm ▸ mem_image_of_mem _ (mem_univ (⟨x, hx⟩ : Q2))
      · change (c (c.symm (rim ⟨x, hx⟩)) : E) = j x
        rw [c.apply_symm_apply]
        exact (hjb ⟨x, hx⟩).symm
  let gamma : C(Q2, Ann) := ⟨fun x ↦ c.symm (rim x), c.symm.continuous.comp rim.continuous⟩
  have kN : ∀ x : Q2, (gamma x : P2) ∈ P.boundary ℝ := by
    intro x
    rw [aZv]
    exact ⟨x, mem_univ _, rfl⟩
  have iR9 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1 := by
    intro h
    apply anv
    apply (c.symm.kis (acZ.map rim.continuous)).mp
    exact h
  have hstrict : ∀ p ∈ P.boundary ℝ,
      -(1 / 8 : ℝ) < depth 1 p ∧ depth 1 p < (1 / 8 : ℝ) := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := aZv.subset hp
    exact ahb x
  obtain ⟨hinner, o9⟩ := kit
    P hP hPi hstrict gamma kN iR9
  exact ⟨n, P, hP, hPi, aZv, aeF, hinner, o9⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem duR {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    T.ad3 s ∩ (T.marked 2).space = {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  rw [T.eEc]
  apply (T.marked 2).e12 hs
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hcard]
    exact T.cE2 ht)).symm
theorem ei5 {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    s ∉ (T.marked 1).faces := by
  intro hsB
  have hbound := T.i0k ((T.gX4 hs).mp hsB)
  omega
theorem duT {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 2)
    (hsB : s ∈ (T.marked 1).faces) :
    (T.ad3 s ∩ (T.marked 2).space) ∩ (T.marked 1).space =
      {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  rw [T.eEc, T.kpJ]
  apply (T.marked 3).e12
    ((T.gX4 hs).mp hsB)
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hcard]
    exact T.i0k ht)).symm
open Classical in
theorem eiS {s t : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hst : s ⊂ t) :
    T.ad3 t ⊆ T.ak6 s := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.ambient.m6 s
  let M := T.ambient.m6 t
  have hMN : M ≤ N := T.ambient.a04 hst.subset
  have hML : M ≤ N.link (s.centroid ℝ id) := by
    intro a ha
    have haN := hMN ha
    have dDE : a ∈ (N.jZ (s.centroid ℝ id)).faces :=
      (T.ambient.bpt (T.arG 2 hs)).symm ▸ haN
    refine ⟨haN, ?_, dDE.2⟩
    intro hcs
    obtain ⟨u, hu, htu, he⟩ := ha.2 _ hcs
    have heq : (⟨u, hu⟩ : T.ambient.faces) = ⟨s, T.arG 2 hs⟩ :=
      T.ambient.aGt he
    have hus : u = s := congrArg Subtype.val heq
    exact hst.not_subset (hus ▸ htu)
  intro x hx
  exact Or.inl ⟨SimplicialComplex.zV hML hx.1, hx.2⟩
open Classical in
theorem duU (s t : Finset (T.index → ℝ × V3)) :
    T.ad3 s ∩ T.ad3 t = T.ad3 (s ∪ t) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have h := T.ambient.bYL s t
  ext x
  constructor
  · exact fun hx => ⟨h.subset ⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  · intro hx
    have hxt := h.symm.subset hx.1
    exact ⟨⟨hxt.1, hx.2⟩, hxt.2, hx.2⟩
theorem gbY {s : Finset (T.index → ℝ × V3)}
    (hne : s.Nonempty) (am4 : (s : Set (T.index → ℝ × V3)) ⊆ (T.marked 2).vertices)
    (hs : s ∉ (T.marked 2).faces) : T.ad3 s = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have hsA : s ∉ T.ambient.faces := fun h => hs (T.cWv 2 s h (fun _ hv => am4 hv))
  have he := T.ambient.bh1 hne hsA
  change (T.ambient.m6 s).space ∩ (T.marked 0).space = ∅
  rw [he, empty_inter]
open Classical in
theorem iWI [T2Space X] (s : Finset (T.index → ℝ × V3)) :
    let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
    T.ad3 s ∩ (T.marked 1).space = ((T.marked 1).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  change ((T.ambient.m6 s).space ∩ (T.marked 0).space) ∩
    (T.marked 1).space = _
  rw [inter_assoc, inter_eq_right.mpr T.m9h]
  exact T.ambient.aQO
    (T.marked 1) (T.arG 1) s
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem roA (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
    (u : E → X)
    (hvalue : ∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X))
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    (hcover : P.wR ∪ P.vY = R) :
    P.b78 a p u '' (D ×ˢ Icc 0 p) = R := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hlo : z.2 ≤ a / 2
    · rw [P.d0g a p u hlo]
      have hc := fx7 ha ⟨hz.1, hz.2.1, hlo⟩
      exact P.inside ⟨hc.1, by linarith [hc.2.1], by linarith [hc.2.2]⟩
    · by_cases hup : p - a / 2 ≤ z.2
      · rw [P.d0h o8 u hup]
        have hc := fx8 ha ⟨hz.1, hup, hz.2.2⟩
        exact P.inside ⟨hc.1, by linarith [hc.2.1], by linarith [hc.2.2]⟩
      · have hm : z ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
          ⟨hz.1, (not_le.mp hlo).le, (not_le.mp hup).le⟩
        rw [P.dJ5 ha o8 u jG j4 hm, hvalue ⟨z, hm⟩]
        exact (H ⟨z, hm⟩).property.1
  · intro hx
    rcases hcover.symm.subset hx with aa9 | j8
    · obtain ⟨z, hz, rfl⟩ := aa9
      by_cases hnonneg : 0 ≤ z.2
      · have ht : a * z.2 ∈ Icc (0 : ℝ) (a / 2) :=
          ⟨mul_nonneg ha.le hnonneg, by nlinarith [hz.2.2]⟩
        refine ⟨(z.1, a * z.2), ⟨hz.1, ht.1, by linarith [ht.2]⟩, ?_⟩
        rw [P.d0g a p u ht.2, ab00 ha.ne']
      · have ht : p + a * z.2 ∈ Icc (p - a / 2) p :=
          ⟨by nlinarith [hz.2.1], by nlinarith [lt_of_not_ge hnonneg]⟩
        refine ⟨(z.1, p + a * z.2), ⟨hz.1, by linarith [ht.1], ht.2⟩, ?_⟩
        rw [P.d0h o8 u ht.1, ab01 ha.ne']
    · let z := H.symm ⟨x, j8⟩
      have hz : (z : E) ∈ D ×ˢ Icc (a / 2) (p - a / 2) := z.property
      refine ⟨z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, ?_⟩
      rw [P.dJ5 ha o8 u jG j4 hz, hvalue z]
      exact congrArg Subtype.val (H.apply_symm_apply ⟨x, j8⟩)
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem ab0F {α : Type*}
    {e : α → Qa X V3} {j : V2 → X}
    (P : uY e R j) {a : ℝ}
    (ha : 0 < a) (o8 : a / 2 < p - a / 2) (u : E → X)
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (ahi : ∀ z ∈ Q, ∀ t ∈ Icc (a / 2) (p - a / 2),
      u (z, t) = aFE (z, t))
    {z : E} (hz : z ∈ Q ×ˢ Icc 0 p) :
    P.b78 a p u z = aFE z := by
  have hzD : z.1 ∈ D := sphere_subset_closedBall hz.1
  by_cases hlo : z.2 ≤ a / 2
  · have hb := @fx7 a ha z ⟨hzD, hz.2.1, hlo⟩
    rw [dJ3] at hb
    have ht : z.2 / a ∈ I := ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
    rw [P.d0g a p u hlo, dJ3,
      hmark z.1 hz.1 _ ht, mul_div_cancel₀ _ ha.ne']
  · by_cases hup : p - a / 2 ≤ z.2
    · have hb := @fx8 a p ha z ⟨hzD, hup, hz.2.2⟩
      rw [dJ4] at hb
      have ht : (z.2 - p) / a ∈ I :=
        ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
      rw [P.d0h o8 u hup, dJ4,
        hmark z.1 hz.1 _ ht, mul_div_cancel₀ _ ha.ne']
      have p8 := congrArg (fun x : R => (x : X))
        (rp2 z.1 (z.2 - p))
      have hleft := i0i
        (z.1, z.2 - p + p) hzD
      have hright := i0i
        (z.1, z.2 - p) hzD
      calc
        aFE (z.1, z.2 - p) =
            (bHj (z.1, z.2 - p) : X) := hright.symm
        _ = (bHj (z.1, z.2 - p + p) : X) := p8.symm
        _ = aFE (z.1, z.2 - p + p) := hleft
        _ = aFE z := by rw [sub_add_cancel]
    · have hmid : z.2 ∈ Icc (a / 2) (p - a / 2) :=
        ⟨(not_le.mp hlo).le, (not_le.mp hup).le⟩
      rw [P.dJ5 ha o8 u jG j4 ⟨hzD, hmid⟩]
      exact ahi z.1 hz.1 z.2 hmid
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem roz (P : uY e R j)
    (he : j3 e R) {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (u : E → X) (hu : e5 e u (D ×ˢ Icc (a / 2) (p - a / 2)))
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2))) :
    e5 e (P.b78 a p u) (D ×ˢ Icc 0 p) := by
  let v := P.b78 a p u
  let C0 : Set E := D ×ˢ Icc 0 (a / 2)
  let C1 : Set E := D ×ˢ Icc (a / 2) (p - a / 2)
  let C2 : Set E := D ×ˢ Icc (p - a / 2) p
  obtain ⟨K, hK, hKW⟩ := dhU (by linarith : 0 < p)
  obtain ⟨J0, hJ0, dvi⟩ := dhU (half_pos ha)
  obtain ⟨J1, hJ1, ejo⟩ := dhU o8
  obtain ⟨J2, hJ2, ejp⟩ :=
    dhU (by linarith : p - a / 2 < p)
  have h0 : e5 e v C0 := by
    have hA : fF (cMZ a) J0.space :=
      ⟨J0, hJ0, rfl, J0.wY (cMZ a)⟩
    have hmap : MapsTo (cMZ a) J0.space (D ×ˢ I) := by
      intro z hz
      have hc := fx7 ha (dvi.subset hz)
      exact ⟨hc.1, by linarith [hc.2.1], by linarith [hc.2.2]⟩
    have hp := (P.polyhedral.afH J0 hJ0 hA hmap).congr
      (fun z hz => (P.d0g a p u (dvi.subset hz).2.2).symm)
    change e5 e v (D ×ˢ Icc 0 (a / 2))
    exact dvi ▸ hp
  have h1 : e5 e v C1 :=
    hu.congr (fun z hz => (P.dJ5 ha o8 u jG j4 hz).symm)
  have h2 : e5 e v C2 := by
    have hA : fF (cM0 a p) J2.space :=
      ⟨J2, hJ2, rfl, J2.wY (cM0 a p)⟩
    have hmap : MapsTo (cM0 a p) J2.space (D ×ˢ I) := by
      intro z hz
      have hc := fx8 ha (ejp.subset hz)
      exact ⟨hc.1, by linarith [hc.2.1], by linarith [hc.2.2]⟩
    have hp := (P.polyhedral.afH J2 hJ2 hA hmap).congr
      (fun z hz => (P.d0h o8 u (ejp.subset hz).2.1).symm)
    change e5 e v (D ×ˢ Icc (p - a / 2) p)
    exact ejp ▸ hp
  have aiE : D ×ˢ Icc (0 : ℝ) p = C0 ∪ (C1 ∪ C2) := by
    ext z
    constructor
    · intro hz
      by_cases hlo : z.2 ≤ a / 2
      · exact Or.inl ⟨hz.1, hz.2.1, hlo⟩
      · by_cases hup : p - a / 2 ≤ z.2
        · exact Or.inr (Or.inr ⟨hz.1, hup, hz.2.2⟩)
        · exact Or.inr (Or.inl ⟨hz.1, (not_le.mp hlo).le, (not_le.mp hup).le⟩)
    · rintro (hz | hz | hz)
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have hc : Qf v (D ×ˢ Icc (0 : ℝ) p) := by
    rw [aiE]
    exact h0.continuousOn.union_of_isClosed
      (h1.continuousOn.union_of_isClosed h2.continuousOn
        (isClosed_closedBall.prod isClosed_Icc) (isClosed_closedBall.prod isClosed_Icc))
      (isClosed_closedBall.prod isClosed_Icc)
      ((isClosed_closedBall.prod isClosed_Icc).union (isClosed_closedBall.prod isClosed_Icc))
  let J : Option Bool → SimplicialComplex ℝ E
    | none => J0
    | some false => J1
    | some true => J2
  have hJ (i : Option Bool) : (J i).faces.Finite := by
    rcases i with _ | b
    · exact hJ0
    · cases b
      · exact hJ1
      · exact hJ2
  have hPL (i : Option Bool) : e5 e v (J i).space := by
    rcases i with _ | b
    · exact dvi.symm ▸ h0
    · cases b
      · exact ejo.symm ▸ h1
      · exact ejp.symm ▸ h2
  have hcover : K.space ⊆ ⋃ i, (J i).space := by
    intro z hz
    rcases aiE.subset (hKW.subset hz) with hlo | hmid | hup
    · exact mem_iUnion.mpr ⟨none, dvi.symm.subset hlo⟩
    · exact mem_iUnion.mpr ⟨some false, ejo.symm.subset hmid⟩
    · exact mem_iUnion.mpr ⟨some true, ejp.symm.subset hup⟩
  have h := dJD he.cover he.compatible K hK J hJ
    (hKW.symm ▸ hc) hPL hcover
  exact hKW ▸ h
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem m1o (p : (T.marked 2).vertices) (w : ℝ) (hw : w ≠ 0) :
    let N := T.aiQ p
    let Z : Set (T.index → ℝ × V3) :=
      {x | 0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2}
    let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
    let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
    c8 C3 ((N.space ∩ (T.marked 0).space) ∩ Z) (O ∪ C) ∧
      c8 (ℝ × ℝ) O (O ∩ C) ∧ (O \ C).Nonempty := by
  classical
  let N := T.aiQ p
  let Z : Set (T.index → ℝ × V3) :=
    {x | 0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2}
  let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
  let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
  change c8 C3 ((N.space ∩ (T.marked 0).space) ∩ Z) (O ∪ C) ∧
    c8 (ℝ × ℝ) O (O ∩ C) ∧ (O \ C).Nonempty
  obtain ⟨hN, hpN, ab8, _, _⟩ := T.dhH p
  obtain ⟨boundary, g, hg, hgi, hgp, hgint, hnormal, wD, aj9, cW⟩ :=
    T.gbs p w hw
  let c : C3 ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  obtain ⟨kF, hcap⟩ :=
    hg.m1p hN hgi hpN ab8 hgp hgint c boundary
  have bc1 : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (show N.link p ≤ N from fun _ hs => hs.1)
  have hbody : SimplicialComplex.dhC N.space g boundary =
      (N.space ∩ (T.marked 0).space) ∩ Z := by
    ext x
    change (x ∈ N.space ∧ (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ N.space ∧ x ∈ (T.marked 0).space) ∧
        0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2)
    by_cases hxN : x ∈ N.space
    · rw [← wD x hxN, hnormal]
      tauto
    · tauto
  have hout : SimplicialComplex.cWx (N.link p).space g boundary = O := by
    ext x
    change (x ∈ (N.link p).space ∧
        (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ (N.link p).space ∧ x ∈ (T.marked 0).space) ∧
        0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2)
    by_cases hxL : x ∈ (N.link p).space
    · rw [← wD x (bc1 hxL), hnormal]
      tauto
    · tauto
  have aaD : SimplicialComplex.duW N.space g boundary = C := by
    ext x
    constructor
    · rintro ⟨hxN, hr, hn, hF | hD⟩
      · have hn' : x ∈ Z := by
          change 0 ≤ w * (T.chart (T.aS5 p) (T.inverse x)).2
          rwa [hnormal x] at hn
        exact Or.inl ⟨⟨hxN, (cW x hxN).mpr hF⟩, hn'⟩
      · exact Or.inr ⟨hxN, (aj9 x hxN).mpr ⟨hr, hD⟩⟩
    · rintro (⟨⟨hxN, hxF⟩, hn⟩ | ⟨hxN, hxD⟩)
      · have hxG := (cW x hxN).mp hxF
        refine ⟨hxN, ?_, (hnormal x).symm ▸ hn, Or.inl hxG⟩
        intro _
        exact hxG.2.ge
      · obtain ⟨hr, hz⟩ := (aj9 x hxN).mp hxD
        exact ⟨hxN, hr, hz.ge, Or.inr hz⟩
  rw [hbody, hout, aaD] at kF
  rw [hout, aaD] at hcap
  obtain ⟨x, hx, hnot⟩ := hcap.sdiff_nonempty
  exact ⟨kF, hcap, x, hx, fun hC => hnot ⟨hx, hC⟩⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry Topology Poincare.Topology
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab2U
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (phi : C(H0, H0)) {R : Set X0}
    {K0 : Set E} {K1 : Set F} (hK0 : IsCompact K0) (hK1 : IsCompact K1)
    (hne : K0.Nonempty ∨ K1.Nonempty) {r : ℝ} (hr : 0 < r)
    (c0 : E × ℝ → X0) (c1 : F × ℝ → X0)
    (hi0 : IsEmbedding (fun z : (K0 ×ˢ Icc (-r) r : Set (E × ℝ)) => c0 z))
    (hi1 : IsEmbedding (fun z : (K1 ×ˢ Icc (-r) r : Set (F × ℝ)) => c1 z))
    (hdis : Disjoint (c0 '' (K0 ×ˢ Icc (-r) r)) (c1 '' (K1 ×ˢ Icc (-r) r)))
    (ho0 : IsOpen (c0 '' (K0 ×ˢ Ioo (-r) r)))
    (ho1 : IsOpen (c1 '' (K1 ×ˢ Ioo (-r) r)))
    (hzero : (c0 '' (K0 ×ˢ ({0} : Set ℝ))) ∪ (c1 '' (K1 ×ˢ ({0} : Set ℝ))) = frontier R)
    (j9Y : ∀ z ∈ K0 ×ˢ Icc (-r) r, c0 z ∈ R ↔ 0 ≤ z.2)
    (j9Z : ∀ z ∈ K1 ×ˢ Icc (-r) r, c1 z ∈ R ↔ 0 ≤ z.2)
    (g0 : C(K0, C0 × C0)) (hg0 : IsCoveringMap g0)
    (g1 : C(K1, C0 × C0)) (hg1 : IsCoveringMap g1)
    (ab78 : ∀ x : K0, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c0 (x, t)))).1 = g0 x)
    (ab79 : ∀ x : K1, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c1 (x, t)))).1 = g1 x) :
    let K := Sum.inl '' K0 ∪ Sum.inr '' K1
    let c := gYg c0 c1
    ∃ g : C(K, C0 × C0), IsCompact K ∧ K.Nonempty ∧
      ContinuousOn c (K ×ˢ Icc (-r) r) ∧
      IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set ((E ⊕ F) × ℝ)) => c z) ∧
      IsOpen (c '' (K ×ˢ Ioo (-r) r)) ∧
      c '' (K ×ˢ ({0} : Set ℝ)) = frontier R ∧
      (∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2) ∧
      IsCoveringMap g ∧
      ∀ x : K, ∀ t ∈ Icc (-r) r,
        (Q0 (q5 phi (c (x, t)))).1 = g x := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let K : Set (E ⊕ F) := Sum.inl '' K0 ∪ Sum.inr '' K1
  let c := gYg c0 c1
  have hK : IsCompact K := (hK0.image continuous_inl).union (hK1.image continuous_inr)
  have hKne : K.Nonempty := by
    rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩⟩
    · exact ⟨Sum.inr x, Or.inr ⟨x, hx, rfl⟩⟩
  have hi : IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set ((E ⊕ F) × ℝ)) => c z) :=
    ab8a hK0 hK1 isCompact_Icc c0 c1 hi0 hi1 hdis
  have hz : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hiK0 : IsEmbedding (fun x : K0 => c0 (x, 0)) :=
    hi0.comp ((Homeomorph.Set.prod K0 (Icc (-r) r)).symm.isEmbedding.comp
      (isEmbedding_prodMkLeft (⟨0, hz⟩ : Icc (-r) r)))
  have hiK1 : IsEmbedding (fun x : K1 => c1 (x, 0)) :=
    hi1.comp ((Homeomorph.Set.prod K1 (Icc (-r) r)).symm.isEmbedding.comp
      (isEmbedding_prodMkLeft (⟨0, hz⟩ : Icc (-r) r)))
  let : T2Space K0 := hiK0.t2Space
  let : T2Space K1 := hiK1.t2Space
  let : CompactSpace K0 := isCompact_iff_compactSpace.mp hK0
  let : CompactSpace K1 := isCompact_iff_compactSpace.mp hK1
  let H : K0 ⊕ K1 ≃ₜ K := nbp K0 K1
  let g : C(K, C0 × C0) :=
    ⟨(Sum.elim g0 g1) ∘ H.symm, (g0.continuous.sumElim g1.continuous).comp H.symm.continuous⟩
  have hg : IsCoveringMap g :=
    (ab8d hg0 hg1).comp_homeomorph H.symm
  refine ⟨g, hK, hKne, ?_, hi, ?_, ?_, ?_, hg, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.mpr hi.continuous
  · change IsOpen (gYg c0 c1 '' ((Sum.inl '' K0 ∪ Sum.inr '' K1) ×ˢ Ioo (-r) r))
    rw [rtg]
    exact ho0.union ho1
  · exact (rtg c0 c1 K0 K1 {0}).trans hzero
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact j9Y (x, t) ⟨hx, ht⟩
    · exact j9Z (x, t) ⟨hx, ht⟩
  · intro x t ht
    obtain ⟨w, rfl⟩ := H.surjective x
    change (Q0 (q5 phi (c (H w, t)))).1 = Sum.elim g0 g1 (H.symm (H w))
    rw [H.symm_apply_apply]
    cases w with
    | inl x => exact ab78 x t ht
    | inr x => exact ab79 x t ht
end PoincareMT.aY
end
section
open Set Topology
namespace Poincare.Topology
def ab8M {Y Z : Type*} [Qb Y] [Qb Z]
    (theta : Z) : {z : Y × Z | z.2 = theta} ≃ₜ Y where
  toFun z := z.1.1
  invFun y := ⟨(y, theta), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _
theorem ab8N
    {A Y Z : Type*} [Qb A] [Qb Y] [Qb Z]
    {g : A → Y × Z} (hg : Qj g) (theta : Z) :
    Qj (fun x : {x : A | (g x).2 = theta} => (g x).1) :=
  (hg.restrictPreimage {z : Y × Z | z.2 = theta}).homeomorph_comp (ab8M theta)
end Poincare.Topology
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab8O
    {E : Type*} [Qb E] {K : Set E} (hK : Qd K)
    (phi : C(H0, H0)) {R : Set X0}
    (c0 : K → X0) (hc0 : Qg c0) (hi0 : Function.Injective c0)
    (hzero : range c0 = frontier R)
    (g : C(K, C0 × C0)) (hg : Qj g)
    (ad7 : ∀ x : K, (Q0 (q5 phi (c0 x))).1 = g x)
    (theta : C0) :
    Qj (bnJ phi (frontier R) theta) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : Set K := {x | (g x).2 = theta}
  let S := frontier R ∩ wM phi ⁻¹' {theta}
  have hT : Qd T := (isClosed_eq g.continuous.snd continuous_const).isCompact
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have zW (x : K) : wM phi (c0 x) = (g x).2 := by
    rw [bnI, ad7]
  let f : T → S := fun x => ⟨c0 x,
    ⟨hzero.subset ⟨x, rfl⟩, (zW x).trans x.property⟩⟩
  have hf : Qg f := (hc0.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact hi0 (congrArg Subtype.val hxy)
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hzero.symm.subset y.property.1
    have hxT : x ∈ T := by
      change (g x).2 = theta
      rw [← zW, hx]
      exact y.property.2
    exact ⟨⟨x, hxT⟩, Subtype.ext hx⟩
  let H : T ≃ₜ S := hf.isClosedEmbedding hfi |>.isEmbedding.toHomeomorphOfSurjective hfs
  have hcover := (Poincare.Topology.ab8N hg theta).comp_homeomorph H.symm
  convert hcover using 1
  funext y
  obtain ⟨x, rfl⟩ := H.surjective y
  change bnJ phi (frontier R) theta (H x) =
    (g (H.symm (H x))).1
  rw [H.symm_apply_apply, i1h]
  exact congrArg Prod.fst (ad7 x)
theorem ab7p
    {E : Type*} [Qb E] {K : Set E} (hK : Qd K)
    (phi : C(H0, H0)) {R : Set X0} {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hi : IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (g : C(K, C0 × C0)) (hg : Qj g)
    (ad7 : ∀ x : K, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c (x, t)))).1 = g x)
    (theta : C0) :
    Qj (bnJ phi (frontier R) theta) := by
  have hz : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hic : IsEmbedding (fun x : K => c (x, 0)) :=
    hi.comp ((Homeomorph.Set.prod K (Icc (-r) r)).symm.isEmbedding.comp
      (isEmbedding_prodMkLeft (⟨0, hz⟩ : Icc (-r) r)))
  have hrange : range (fun x : K => c (x, 0)) = frontier R := by
    rw [← hzero]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      exact ⟨⟨x, hx⟩, by rw [ht0]⟩
  exact ab8O hK phi (fun x => c (x, 0))
    hic.continuous hic.injective hrange g hg (fun x => ad7 x 0 hz) theta
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
local notation "I" => Icc (0 : ℝ) 1
theorem dO.fyv (b : Bool) :
    fF (fun s : ℝ =>
      (dO.ab3 b ((32 * s : ℝ) : Circle) : ℝ × ℝ)) I := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  let a : ℝ →ᴬ[ℝ] (ℝ × ℝ) :=
    ((32 : ℝ) • ContinuousAffineMap.id ℝ ℝ).prod
      (ContinuousAffineMap.const ℝ ℝ (if b then 1 else -1))
  have ha : fF a I := ⟨K, hK, hKI, K.wY a⟩
  have h := (cpr
    (L := 8) (d := 1) (by norm_num) (by norm_num)).comp ha (by
      intro s hs
      change (32 * s, (if b then 1 else -1 : ℝ)) ∈ rectangle (4 * 8) 1
      refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      cases b <;> norm_num)
  apply h.congr
  intro s hs
  exact (bBr (L := 8) (t := if b then 1 else -1) (s := 32 * s)
    (by norm_num) (by cases b <;> norm_num)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
private theorem rtm (z : Circle) :
    ∃ s ∈ I, ((32 * s : ℝ) : Circle) = z := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let t : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have ht : t ∈ Ico 0 32 := by
    have ht := (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property
    change 0 ≤ t ∧ t < 0 + 4 * 8 at ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨t / 32, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rw [show 32 * (t / 32) = t by ring]
  exact AddCircle.coe_equivIco
theorem ab8V
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j : (ℝ × ℝ) → X0} (hj : e5 e j Ann)
    {theta : C0} {alpha : ℝ}
    (zW : ∀ z : Ann, (Q0 (q5 phi (j z))).1.2 = theta)
    (jG : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false z)))).2 =
        (alpha : C0))
    (hcover : Qj (fun z : Circle =>
      (Q0 (q5 phi (j (dO.ab3 false z)))).1.1))
    (H : Circle ≃ₜ Circle)
    (hlift : ∀ z : Circle,
      (Q0 (q5 phi (j (dO.ab3 false (H z))))).1.1 =
        (Q0 (q5 phi (j (dO.ab3 true z)))).1.1) :
    ∀ b : Bool, fF (fun s : ℝ =>
      aen 8 (by norm_num) (H ((32 * s : ℝ) : Circle), if b then 1 else -1)) I := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let rim : Circle → ℝ × ℝ := fun z => dO.ab3 false z
  let Y : (ℝ × ℝ) → X0 := fun z => q5 phi (j z)
  let g : Circle → C0 := fun z => (Q0 (Y (rim z))).1.1
  obtain ⟨P, hP, hPs⟩ := (dO.fyv false).a9z
  have eP9 : P.space = range rim := by
    rw [hPs]
    ext x
    constructor
    · rintro ⟨s, _, rfl⟩
      exact ⟨((32 * s : ℝ) : Circle), rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨s, hs, hsz⟩ := rtm z
      exact ⟨s, hs, by simp only [hsz]; rfl⟩
  have hPr : MapsTo rim univ P.space := fun z _ => eP9.symm.subset ⟨z, rfl⟩
  have f69 : P.space ⊆ Ann := by
    rw [eP9]
    rintro _ ⟨z, rfl⟩
    exact (dO.ab3 false z).property
  have kqm : Qg rim := continuous_subtype_val.comp (dO.b3t false)
  have eEA : Function.Injective rim := by
    intro z w heq
    exact dO.fvv false (Subtype.ext heq)
  let r : Circle ≃ₜ P.space :=
    (kqm.isClosedEmbedding eEA).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr eP9.symm)
  have hr (z : Circle) : (r z : ℝ × ℝ) = rim z := rfl
  have hri (x : P.space) : rim (r.symm x) = x := by
    rw [← hr, r.apply_symm_apply]
  have hYi : IsLocallyInjective (fun x : P.space => Y x) := by
    intro x
    obtain ⟨U, hU, hxU, hgU⟩ := hcover.isLocalHomeomorph.isLocallyInjective (r.symm x)
    refine ⟨r.symm ⁻¹' U, hU.preimage r.symm.continuous, hxU, ?_⟩
    intro y hy z hz heq
    apply r.symm.injective
    apply hgU hy hz
    change g (r.symm y) = g (r.symm z)
    dsimp only [g]
    rw [hri, hri]
    exact congrArg (fun y => (Q0 y).1.1) heq
  have hYP : e5 d Y P.space :=
    jw.cWY P hP (hj.restrict_finite P hP f69)
  obtain ⟨K, hK, hKI, _⟩ := dO.fyv true
  let upper : ℝ → ℝ × ℝ := fun s => dO.ab3 true ((32 * s : ℝ) : Circle)
  have j4 : fF upper K.space := by
    rw [hKI]
    exact dO.fyv true
  have ab8Z : MapsTo upper K.space Ann := fun s _ =>
    (dO.ab3 true ((32 * s : ℝ) : Circle)).property
  have hYU := jw.cWY K hK
    (hj.afH K hK j4 ab8Z)
  let q : ℝ → ℝ × ℝ := fun s => rim (H ((32 * s : ℝ) : Circle))
  have hq : Qg q := kqm.comp (H.continuous.comp
    ((AddCircle.continuous_mk' (4 * (8 : ℝ))).comp (continuous_const.mul continuous_id)))
  have hqP : MapsTo q K.space P.space := fun s _ => hPr (mem_univ _)
  have hYq : e5 d (Y ∘ q) K.space := by
    apply (hd.kpI alpha hYU).congr
    intro s hs
    apply (Q0).injective
    rw [Function.comp_apply, gdb]
    apply Prod.ext
    · apply Prod.ext
      · exact (hlift ((32 * s : ℝ) : Circle)).symm
      · exact (zW (dO.ab3 true _)).trans
          (zW (dO.ab3 false _)).symm
    · exact (jG (H ((32 * s : ℝ) : Circle))).symm
  have akv : fF q I := by
    rw [← hKI]
    exact hYP.na4
      jw.ciT.compatible P hP hYi K hK hq.continuousOn hqP hYq
  intro b
  cases b
  · exact akv
  · obtain ⟨R, ⟨f, hf, hfv⟩, _, hR⟩ :=
      _root_.dO.gUj (L := 8) (d := 1)
        (by norm_num) (by norm_num)
    have rtn : MapsTo q I Ann := fun s _ =>
      (dO.ab3 false (H ((32 * s : ℝ) : Circle))).property
    apply (hf.comp akv rtn).congr
    intro s hs
    obtain ⟨t, ht, htz⟩ := rtm (H ((32 * s : ℝ) : Circle))
    have m9f : 32 * t ∈ Icc 0 (4 * (8 : ℝ)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hval := hR (32 * t) m9f ⟨-1, by norm_num⟩
    rw [htz] at hval
    have hfv' := hfv (dO.ab3 false (H ((32 * s : ℝ) : Circle)))
    exact hfv'.symm.trans (by simpa [dO.ab3] using hval)
end PoincareMT.aY
end
section
open Set
namespace IsCoveringMap
set_option backward.isDefEq.respectTransparency.types false in
theorem ab7h
    {E X : Type*} [Qb E] [Qb X]
    {p : E → X} (hp : Qj p) (e : E)
    [Finite (p ⁻¹' {p e})] :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.FiniteIndex := by
  classical
  let rho := hp.monodromyPerm (p e)
  have hker : rho.ker ≤ (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range := by
    intro gamma kN
    have hfix : hp.monodromy gamma ⟨e, rfl⟩ = ⟨e, rfl⟩ := by
      exact congrArg (fun f : Equiv.Perm (p ⁻¹' {p e}) => f ⟨e, rfl⟩) kN
    let delta : FundamentalGroup E e :=
      (hp.liftPathQuotient gamma ⟨e, rfl⟩).cast rfl (congrArg Subtype.val hfix).symm
    refine ⟨delta, ?_⟩
    change Path.Homotopic.Quotient.map delta ⟨p, hp.continuous⟩ = gamma
    simp only [delta, Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient,
      Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Subgroup.finiteIndex_of_le hker
theorem ab28
    {E X : Type*} [Qb E] [Qb X]
    [CompactSpace E] [T1Space X]
    {p : E → X} (hp : Qj p) (e : E) :
    (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range.FiniteIndex := by
  let : CompactSpace (p ⁻¹' {p e}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hp.continuous).isCompact
  let : Qh (p ⁻¹' {p e}) := (hp (p e)).discreteTopology_fiber
  let : Finite (p ⁻¹' {p e}) := finite_of_compact_of_discrete
  exact hp.ab7h e
end IsCoveringMap
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem nax {f g : V3 → ℝ} {U : Set V3}
    (hf : k7 f U) (hg : Qf g U)
    (ao3 : ∀ x ∈ U, g x = 0 ∨ g x = f x) : k7 g U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hLK, hgL⟩ := (hfK.afb hK).nay
    (hg.mono hKU) (fun y hy => ao3 y (hKU hy))
  exact ⟨L, hL, hLK.symm ▸ hxK, hLK ▸ hKU, hgL⟩
theorem ab7f
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (heR : j3 e R) {cut alpha beta : ℝ}
    (aal : cut < alpha) (hab : alpha ≤ beta) (aam : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (W : C(X0, V3))
    (cU5 : ∀ i, k7 (W ∘ (e i).symm) (e i).target)
    (hW1 : ∀ x, W x 1 = 0) (aRb : ∀ x ∉ interior R, W x = 0) :
    let n := (AddCircle.openPartialHomeomorphCoe p cut).symm ∘ rG phi
    ∃ V : C(X0, V3),
      (∀ i, k7 (V ∘ (e i).symm) (e i).target) ∧
      (∀ x, V x 0 = W x 0) ∧ (∀ x, V x 1 = 0) ∧
      (∀ x ∈ R, V x 2 = max alpha (min beta (n x + W x 2)) - n x) ∧
      (∀ x ∉ interior R, V x = 0) ∧ (∀ x, W x = 0 → V x = 0) ∧
      (∀ x ∈ R, n x + W x 2 ∈ Icc alpha beta → V x = W x) ∧
      ∀ x ∈ R, ∀ t : unitInterval,
        (Q0 (aOP
          ((t : ℝ) • V x, q5 phi x))).2 ∈
            AddCircle.nV p alpha beta := by
  classical
  intro n
  let J := AddCircle.openPartialHomeomorphCoe p cut
  let U := rG phi ⁻¹' J.target
  have hU : IsOpen U := J.open_target.preimage (rG phi).continuous
  have hsource (s : ℝ) (hs : s ∈ Icc alpha beta) : s ∈ J.source :=
    ⟨aal.trans_le hs.1, hs.2.trans_lt aam⟩
  have hn (x : X0) (hx : x ∈ R) :
      n x ∈ Icc alpha beta ∧ ((n x : ℝ) : C0) = rG phi x := by
    obtain ⟨s, hs, hsq⟩ := hR hx
    have heq : n x = s := by
      change J.symm (rG phi x) = s
      rw [← hsq]
      exact J.left_inv (hsource s hs)
    rw [heq]
    exact ⟨hs, hsq⟩
  have hRU : R ⊆ U := by
    intro x hx
    change rG phi x ∈ J.target
    rw [show rG phi x = ((n x : ℝ) : C0) from (hn x hx).2.symm]
    exact J.map_source (hsource (n x) (hn x hx).1)
  have hnc : ContinuousOn n U := J.continuousOn_symm.comp
    (rG phi).continuous.continuousOn (fun _ hx => hx)
  let k : X0 → ℝ := fun x => max alpha (min beta (n x + W x 2)) - n x
  have hkR : ContinuousOn k R :=
    (continuousOn_const.sup (continuousOn_const.inf
      ((hnc.mono hRU).add ((continuous_apply 2).comp W.continuous).continuousOn))).sub
      (hnc.mono hRU)
  have bIa (x : X0) (hx : x ∈ R) (hWx : W x = 0) : k x = 0 := by
    dsimp only [k]
    rw [hWx]
    simp only [Pi.zero_apply, add_zero, min_eq_right (hn x hx).1.2,
      max_eq_right (hn x hx).1.1, sub_self]
  have bbt (x : X0) (hx : x ∈ frontier R) : k x = 0 :=
    bIa x (heR.closed.frontier_subset hx) (aRb x hx.2)
  let v : C(X0, ℝ) := ⟨R.piecewise k (fun _ => 0), continuous_piecewise bbt
    (by simpa only [heR.closed.closure_eq] using hkR) continuousOn_const⟩
  have hvR (x : X0) (hx : x ∈ R) : v x = k x := piecewise_eq_of_mem R k (fun _ => 0) hx
  have ejP (x : X0) (hx : x ∉ R) : v x = 0 := piecewise_eq_of_notMem R k (fun _ => 0) hx
  have naz (x : X0) : v x = 0 ∨ v x = k x := by
    by_cases hx : x ∈ R
    · exact Or.inr (hvR x hx)
    · exact Or.inl (ejP x hx)
  have dEW (i : ι) (a : Fin 3) :
      k7 (fun z => W ((e i).symm z) a) (e i).target := by
    have h := (adV
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).toContinuousAffineMap
      isOpen_univ).comp (cU5 i)
    rw [preimage_univ, inter_univ] at h
    exact h.congr (fun _ _ => rfl)
  have bY1 (i : ι) : k7 (v ∘ (e i).symm) (e i).target := by
    let B := (e i).target ∩ (e i).symm ⁻¹' U
    have hB : IsOpen B := (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    have i0O : k7 (n ∘ (e i).symm) B :=
      jw.i0N hd cut i
    have bhZ : k7 (k ∘ (e i).symm) B := by
      have a3w := adV (ContinuousAffineMap.const ℝ V3 alpha) hB
      have coX := adV (ContinuousAffineMap.const ℝ V3 beta) hB
      exact ((a3w.max (coX.min (i0O.add ((dEW i 2).mono hB inter_subset_left)))).add
        i0O.neg).congr (fun _ _ => by dsimp [k]; ring)
    have hvB := nax bhZ
      ((v.continuous.comp_continuousOn (e i).continuousOn_symm).mono inter_subset_left)
      (fun z _ => naz ((e i).symm z))
    apply k7.locality
    intro z hz
    by_cases hxR : (e i).symm z ∈ R
    · exact ⟨B, ⟨hz, hRU hxR⟩, hvB.mono ((e i).open_target.inter hB) inter_subset_right⟩
    · let O := (e i).target ∩ (e i).symm ⁻¹' Rᶜ
      have hO : IsOpen O := (e i).symm.continuousOn.isOpen_inter_preimage
        (e i).open_target heR.closed.isOpen_compl
      have gdt : k7 (v ∘ (e i).symm) O :=
        (adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ)) hO).congr
          (fun y hy => (ejP _ hy.2).symm)
      exact ⟨O, ⟨hz, hxR⟩, gdt.mono ((e i).open_target.inter hO) inter_subset_right⟩
  let V : C(X0, V3) := ⟨fun x => ![W x 0, W x 1, v x], by
    apply continuous_pi
    intro a
    fin_cases a
    · change Continuous (fun x => W x 0)
      exact (continuous_apply 0).comp W.continuous
    · change Continuous (fun x => W x 1)
      exact (continuous_apply 1).comp W.continuous
    · exact v.continuous⟩
  have bWj (x : X0) (hx : W x = 0) : V x = 0 := by
    have hvx : v x = 0 := by
      by_cases hxR : x ∈ R
      · rw [hvR x hxR, bIa x hxR hx]
      · exact ejP x hxR
    change ![W x 0, W x 1, v x] = 0
    rw [hx, hvx]
    ext a
    fin_cases a <;> rfl
  refine ⟨V, ?_, fun _ => rfl, hW1, ?_, fun x hx => bWj x (aRb x hx), bWj, ?_, ?_⟩
  · intro i
    apply k7.pi (e i).open_target
    intro a
    fin_cases a
    · exact dEW i 0
    · exact dEW i 1
    · exact bY1 i
  · intro x hx
    exact hvR x hx
  · intro x hx hbound
    have hvx : v x = W x 2 := by
      rw [hvR x hx]
      dsimp only [k]
      rw [min_eq_right hbound.2, max_eq_right hbound.1]
      ring
    ext a
    fin_cases a
    · rfl
    · rfl
    · exact hvx
  · intro x hx t
    rw [c5Y]
    change (Q0 (q5 phi x)).2 + (((t : ℝ) * v x : ℝ) : C0) ∈ _
    have hnormal : (Q0 (q5 phi x)).2 = (n x : C0) := (hn x hx).2.symm
    rw [hnormal, ← AddCircle.coe_add]
    refine ⟨n x + (t : ℝ) * v x, ?_, rfl⟩
    rw [hvR x hx]
    have hc : max alpha (min beta (n x + W x 2)) ∈ Icc alpha beta :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hh := (convex_Icc alpha beta) (hn x hx).1 hc
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    convert hh using 1
    dsimp only [k]
    ring
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem ab3k
    {X : Type*} [Qb X] {R R' D : Set X}
    (hD : IsClosed D) (cW : frontier R' = frontier R \ D) :
    IsClopen ((Subtype.val : frontier R → X) ⁻¹' frontier R') := by
  have heq : (Subtype.val : frontier R → X) ⁻¹' frontier R' =
      (Subtype.val : frontier R → X) ⁻¹' Dᶜ := by
    ext x
    simp only [mem_preimage, cW, mem_sdiff, x.property, true_and, mem_compl_iff]
  exact ⟨isClosed_frontier.preimage continuous_subtype_val,
    heq ▸ hD.isOpen_compl.preimage continuous_subtype_val⟩
theorem ab25
    {X : Type*} [Qb X] {R R' D : Set X}
    (hD : IsClosed D) (cW : frontier R' = frontier R \ D)
    (hinj : ∀ x : frontier R, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) :
    ∀ x : frontier R', Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier R')) x) := by
  have hsub : frontier R' ⊆ frontier R := cW ▸ sdiff_subset
  let inc := ContinuousMap.inclusion hsub
  intro x
  have hinc := FundamentalGroup.m8U hsub
    (ab3k hD cW) x
  have heq : VanKampen.inclusion (frontier R') =
      (VanKampen.inclusion (frontier R)).comp inc := rfl
  rw [heq, FundamentalGroup.map_comp]
  exact (hinj (inc x)).comp hinc
theorem j3.ab26
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) (hR : Qd R) (aec : Qd (interior R)ᶜ)
    (hne : (interior R).Nonempty) (bzw : (interior (interior R)ᶜ).Nonempty)
    (hinj : ∀ x : frontier R, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) :
    ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X)), ∀ x : T,
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x) := by
  apply he.rqR hR aec hne bzw
  intro T hT
  have hFT : frontier R ⊆ T := by
    simp only [mem_insert_iff, mem_singleton_iff] at hT
    rcases hT with rfl | rfl
    · exact he.closed.frontier_subset
    · exact fun _ hx => hx.2
  refine ⟨hFT, ?_⟩
  intro x
  have hh := hinj x
  have heq : VanKampen.inclusion (frontier R) =
      (VanKampen.inclusion T).comp (ContinuousMap.inclusion hFT) := rfl
  rw [heq, FundamentalGroup.map_comp] at hh
  intro a b hab
  apply hh
  exact congrArg (FundamentalGroup.map (VanKampen.inclusion T)
    ((ContinuousMap.inclusion hFT) x)) hab
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
noncomputable def aau (phi : C(H0, H0)) : C(X0, C0) :=
  ⟨fun x => (ahg (phi (afz x))).1.1,
    (ahg.continuous.comp
      (phi.continuous.comp afz.continuous)).fst.fst⟩
theorem ab3F
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {S : Set X0} {c alpha beta d a b : ℝ}
    (aal : c < alpha) (aam : beta < c + p)
    (ha : d < a) (hb : b < d + p)
    (fO : S ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : S ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : C0) (apq : S ⊆ aau phi ⁻¹' {theta})
    (x : S)
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    Subsingleton (FundamentalGroup S x) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let inc : C(S, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let ambient : C(X0, H0) := afz
  let coords : C(H0, (C0 × C0) × C0) := ahg
  let f := coords.comp (phi.comp (ambient.comp inc))
  have hf : Function.Injective (FundamentalGroup.map f x) := by
    change Function.Injective (FundamentalGroup.map (coords.comp (phi.comp (ambient.comp inc))) x)
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    exact (ahg.bjn
      (phi (ambient (inc x)))).injective.comp
      ((F.eji (ambient (inc x))).1.comp
        ((afz.bjn (inc x)).injective.comp hinj))
  let J := AddCircle.openPartialHomeomorphCoe p c
  let K := AddCircle.openPartialHomeomorphCoe p d
  have hJ (y : S) : (f y).2 ∈ J.target := by
    obtain ⟨u, hu, he⟩ := fO y.property
    have hs : u ∈ J.source := ⟨aal.trans_le hu.1, hu.2.trans_lt aam⟩
    change rG phi y ∈ J.target
    rw [← he]
    exact J.map_source hs
  have hK (y : S) : (f y).1.2 ∈ K.target := by
    obtain ⟨u, hu, he⟩ := kJ y.property
    have hs : u ∈ K.source := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
    change wM phi y ∈ K.target
    rw [← he]
    exact K.map_source hs
  let lift : C(S, ℝ × ℝ) :=
    ⟨fun y => (J.symm (f y).2, K.symm (f y).1.2),
      (J.continuousOn_symm.comp_continuous f.continuous.snd hJ).prodMk
        (K.continuousOn_symm.comp_continuous f.continuous.fst.snd hK)⟩
  let bwC : C(ℝ × ℝ, (C0 × C0) × C0) :=
    ⟨fun z => ((theta, (z.2 : C0)), (z.1 : C0)),
      (continuous_const.prodMk ((AddCircle.continuous_mk' p).comp continuous_snd)).prodMk
        ((AddCircle.continuous_mk' p).comp continuous_fst)⟩
  have xg : bwC.comp lift = f := by
    apply ContinuousMap.ext
    intro y
    apply Prod.ext
    · apply Prod.ext
      · exact (apq y.property).symm
      · exact K.right_inv (hK y)
    · exact J.right_inv (hJ y)
  rw [← xg, FundamentalGroup.map_comp] at hf
  have hg : Function.Injective (FundamentalGroup.map lift x) :=
    Function.Injective.of_comp hf
  exact hg.subsingleton
theorem rre
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {S : Set X0} {c alpha beta d a b : ℝ}
    (aal : c < alpha) (aam : beta < c + p)
    (ha : d < a) (hb : b < d + p)
    (fO : S ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : S ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : C0) (apq : S ⊆ aau phi ⁻¹' {theta})
    (hconn : IsPathConnected S)
    (hinj : ∀ x : S, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X0)) x)) :
    IsSimplyConnected S := by
  let : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hconn
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x q => ?_⟩
  have hs := ab3F phi F
    aal aam ha hb fO kJ theta apq x (hinj x)
  exact Path.Homotopic.Quotient.eq.mp
    (hs.elim (Path.Homotopic.Quotient.mk q) (Path.Homotopic.Quotient.mk (Path.refl x)))
end PoincareMT.aY
end
section
open Set Geometry amA
namespace PoincareMT.aY.acr
theorem abVA
    {X : Type*} [Qb X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0) :
    frontier S = S ∩ O ∧ O = (interior S)ᶜ := by
  have hcomp : Oᶜ ⊆ S := by
    intro x hx
    exact ((Set.ext_iff.mp hcover x).mpr (mem_univ x)).resolve_right hx
  have cW : frontier S = S ∩ O := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨hS.frontier_subset hx, ?_⟩
      by_contra xQ
      have aga : x ∈ interior S :=
        interior_mono hcomp (hO.isOpen_compl.interior_eq.symm ▸ xQ)
      exact hx.2 aga
    · intro x hx
      obtain ⟨T, hxT, hTS, hTO⟩ := hlocal ⟨x, hx⟩
      let ell := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
      have hell : ell.toAffineMap.linear ≠ 0 := by
        intro h
        have hv := ell.toAffineMap.linearMap_vsub (0, 1) 0
        rw [h] at hv
        norm_num [ell] at hv
      have hz : (T x).2 = 0 := le_antisymm ((hTO x hxT).mp hx.2)
        ((hTS x hxT).mp hx.1)
      exact ((T.aN7 ell hell hTS).apply_mem_iff hxT).mp hz
  refine ⟨cW, ?_⟩
  ext x
  constructor
  · intro xQ aga
    have ag8 : x ∈ frontier S := cW.symm.subset ⟨interior_subset aga, xQ⟩
    exact ag8.2 aga
  · intro hx
    by_contra xQ
    exact hx (interior_mono hcomp (hO.isOpen_compl.interior_eq.symm ▸ xQ))
theorem m8e
    {X : Type*} [Qk X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hcompact : Qd (S ∩ O)) (hne : (S ∩ O).Nonempty)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0) :
    frontier S = S ∩ O ∧ O = (interior S)ᶜ ∧
      ∃ C : cMM (frontier S), C.positive = S ∧ C.negative = O := by
  obtain ⟨cW, abZ⟩ := abVA hS hO hcover hlocal
  have hFc : Qd (frontier S) := cW.symm ▸ hcompact
  have hFne : (frontier S).Nonempty := cW.symm ▸ hne
  let : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp hFc
  let : Nonempty (frontier S) := hFne.to_subtype
  have hFS : frontier S ⊆ S := hS.frontier_subset
  have hFO : frontier S ⊆ O := cW.subset.trans inter_subset_right
  have abp (x : frontier S) :
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ frontier S ↔ (T y).2 = 0) ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0 := by
    obtain ⟨T, hxT, hTS, hTO⟩ := hlocal ⟨x, cW.subset x.property⟩
    refine ⟨T, hxT, ?_, hTS, hTO⟩
    intro y hy
    rw [cW, mem_inter_iff, hTS y hy, hTO y hy]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  have hpos (x : frontier S) :
      ∃ c : Qa (frontier S × Ico (0 : ℝ) 1) S,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hFS a := by
    obtain ⟨T, hxT, hpair, hTS, _⟩ := abp x
    exact gWb T hFS hpair hTS x hxT
  have hneg (x : frontier S) :
      ∃ c : Qa (frontier S × Ico (0 : ℝ) 1) O,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion hFO a := by
    obtain ⟨T, hxT, hpair, _, hTO⟩ := abp x
    exact mZ4 T hFO hpair hTO x hxT
  obtain ⟨Up, hUp, _, cp, hcp⟩ := e3L
    (Set.inclusion hFS) (Set.inclusion_injective hFS) hpos
  obtain ⟨Um, hUm, _, cm, hcm⟩ := e3L
    (Set.inclusion hFO) (Set.inclusion_injective hFO) hneg
  let C : cMM (frontier S) :=
    { neighborhood := univ
      positive := S
      negative := O
      iVV := isOpen_univ
      base_subset := subset_univ _
      union_eq := hcover
      inter_eq := cW.symm
      gWf := hS.preimage continuous_subtype_val
      gWg := hO.preimage continuous_subtype_val
      dhw := Up
      eiK := Um
      dZI := hUp
      eDS := hUm
      dZH := cp
      fwD := cm
      fwC := fun s => congrArg (Subtype.val : S → X) (hcp s)
      gWe := fun s => congrArg (Subtype.val : O → X) (hcm s) }
  exact ⟨cW, abZ, C, rfl, rfl⟩
theorem mLH
    {X : Type*} [Qk X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hcompact : Qd (S ∩ O)) (hne : (S ∩ O).Nonempty)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0) :
    frontier S = S ∩ O ∧ O = (interior S)ᶜ ∧
      ∃ U : Set X, IsOpen U ∧ frontier S ⊆ U ∧
        ∃ H : (frontier S × Ioo (-1 : ℝ) 1) ≃ₜ U,
          (∀ x, (H (aT1 x) : X) = (x : X)) ∧
          (∀ z, (H z : X) ∈ S ↔ 0 ≤ (z.2 : ℝ)) ∧
          (∀ z, (H z : X) ∈ O ↔ (z.2 : ℝ) ≤ 0) ∧
          ∀ z, (H z : X) ∈ frontier S ↔ (z.2 : ℝ) = 0 := by
  obtain ⟨cW, abZ, C, hpos, hneg⟩ :=
    m8e hS hO hcover hcompact hne hlocal
  refine ⟨cW, abZ, C.cxb, C.klF,
    C.iVT.trans subset_union_left,
    C.cMN, C.ga5, ?_, ?_, C.iWn⟩
  · intro z
    simpa only [hpos] using C.kl9 z
  · intro z
    simpa only [hneg] using C.rea z
theorem rnJ
    {X : Type*} [Qb X] [T2Space X] {S U : Set X}
    (hS : IsClosed S) (hcompact : Qd (frontier S))
    (hne : (frontier S).Nonempty) (hU : IsOpen U)
    (H : (frontier S × Ioo (-1 : ℝ) 1) ≃ₜ U)
    (hbase : ∀ x, (H (aT1 x) : X) = (x : X))
    (hpos : ∀ z, (H z : X) ∈ S ↔ 0 ≤ (z.2 : ℝ))
    (hneg : ∀ z, (H z : X) ∈ (interior S)ᶜ ↔ (z.2 : ℝ) ≤ 0)
    (hzero : ∀ z, (H z : X) ∈ frontier S ↔ (z.2 : ℝ) = 0) :
    Nonempty (dvf S) := by
  classical
  let E := ↥(frontier S)
  let : CompactSpace E := isCompact_iff_compactSpace.mp hcompact
  let : Zero E := ⟨hne.to_subtype.some⟩
  let tau : ℝ → ℝ := fun t => min (1 / 2) (max (-(1 / 2)) (t / 2))
  have kB (t : ℝ) : tau t ∈ Ioo (-1 : ℝ) 1 := by
    have hm : -(1 / 2 : ℝ) ≤ tau t := le_min (by norm_num) (le_max_left _ _)
    have hp : tau t ≤ (1 / 2 : ℝ) := min_le_left _ _
    constructor <;> linarith
  have eOd : Qg tau := continuous_const.min
    (continuous_const.max (continuous_id.div_const 2))
  have e4K (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : tau t = t / 2 := by
    dsimp only [tau]
    rw [max_eq_right (by linarith [ht.1]), min_eq_right (by linarith [ht.2])]
  let c : E × ℝ → X := fun z => H (z.1, ⟨tau z.2, kB z.2⟩)
  have hc : Qg c := continuous_subtype_val.comp (H.continuous.comp
    (continuous_fst.prodMk ((eOd.comp continuous_snd).subtype_mk _)))
  have hvalue (z : E × ℝ) (hz : z.2 ∈ Icc (-1 : ℝ) 1) :
      c z = (H (z.1, ⟨z.2 / 2, by constructor <;> linarith [hz.1, hz.2]⟩) : X) := by
    dsimp only [c]
    apply congrArg Subtype.val
    apply congrArg H
    exact Prod.ext rfl (Subtype.ext (e4K z.2 hz))
  have hi : Topology.IsEmbedding
      (fun z : (univ ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z) := by
    let : CompactSpace (univ ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    refine ((hc.comp continuous_subtype_val).isClosedEmbedding ?_).isEmbedding
    intro z w heq
    change c z = c w at heq
    rw [hvalue z z.property.2, hvalue w w.property.2] at heq
    have heq' := H.injective (Subtype.ext heq)
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : E × Ioo (-1 : ℝ) 1 => z.1) heq'
    · have ht := congrArg (fun z : E × Ioo (-1 : ℝ) 1 => (z.2 : ℝ)) heq'
      dsimp at ht
      linarith
  have hopen (eps : ℝ) (oQ : 0 < eps) (afAv : eps ≤ 1) :
      IsOpen (c '' (univ ×ˢ Ioo (-eps) eps)) := by
    let f : E × Ioo (-1 : ℝ) 1 → X := fun z => H z
    let V : Set (E × Ioo (-1 : ℝ) 1) :=
      {z | -(eps / 2) < (z.2 : ℝ) ∧ (z.2 : ℝ) < eps / 2}
    have hV : IsOpen V := (isOpen_lt continuous_const
      (continuous_subtype_val.comp continuous_snd)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hf : Topology.IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
    have himage : c '' (univ ×ˢ Ioo (-eps) eps) = f '' V := by
      apply Subset.antisymm
      · rintro y ⟨z, hz, rfl⟩
        have hzI : z.2 ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [hz.2.1, hz.2.2]
        refine ⟨(z.1, ⟨z.2 / 2, by constructor <;> linarith [hzI.1, hzI.2]⟩),
          ⟨by dsimp; linarith [hz.2.1], by dsimp; linarith [hz.2.2]⟩, ?_⟩
        exact (hvalue z hzI).symm
      · rintro y ⟨z, hz, rfl⟩
        have hzI : 2 * (z.2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
          constructor <;> linarith [hz.1, hz.2]
        refine ⟨(z.1, 2 * (z.2 : ℝ)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · dsimp; linarith [hz.1]
        · dsimp; linarith [hz.2]
        · rw [hvalue _ hzI]
          change (H (z.1, _) : X) = H z
          congr 2
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            dsimp
            ring
    rw [himage]
    exact hf.isOpenMap V hV
  apply rnO hS
    (isCompact_univ : Qd (univ : Set E)) (Homeomorph.Set.univ E) c
    hc.continuousOn hi ?_ ?_ (show (0 : ℝ) < 1 by norm_num) le_rfl hopen
  · intro x
    rw [hvalue _ (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)]
    change (H ((x : E), ⟨(0 : ℝ) / 2, _⟩) : X) = ((x : E) : X)
    simpa only [aT1, zero_div] using hbase x.val
  · intro z
    rw [hvalue z z.property.2]
    rw [hzero, hpos, hneg]
    dsimp
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> constructor <;> intro h <;> linarith
theorem abVB
    {X : Type*} [Qk X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hcompact : Qd (S ∩ O)) (hne : (S ∩ O).Nonempty)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0) :
    frontier S = S ∩ O ∧ O = (interior S)ᶜ ∧ Nonempty (dvf S) := by
  obtain ⟨cW, abZ, U, hU, _, H, hbase, hpos, hneg, hzero⟩ :=
    mLH hS hO hcover hcompact hne hlocal
  refine ⟨cW, abZ, rnJ hS
    (cW.symm ▸ hcompact) (cW.symm ▸ hne) hU H hbase hpos ?_ hzero⟩
  simpa only [abZ] using hneg
theorem abVr
    {X : Type*} [Qk X] {S O : Set X}
    (hS : IsClosed S) (hO : IsClosed O) (hcover : S ∪ O = univ)
    (hcompact : Qd (S ∩ O)) (hne : (S ∩ O).Nonempty)
    (hlocal : ∀ x : ↥(S ∩ O),
      ∃ T : Qa X (ℝ × ℝ), (x : X) ∈ T.source ∧
        (∀ y ∈ T.source, y ∈ S ↔ 0 ≤ (T y).2) ∧
        ∀ y ∈ T.source, y ∈ O ↔ (T y).2 ≤ 0)
    (hpi : ∀ x : ↥(S ∩ O), Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (S ∩ O)) x)) :
    ∀ T ∈ ({S, O} : Set (Set X)), ∀ x : T,
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x) := by
  obtain ⟨cW, abZ, ⟨C⟩⟩ :=
    abVB hS hO hcover hcompact hne hlocal
  have hFpi : ∀ x : frontier S, Function.Injective
      (FundamentalGroup.map (VanKampen.inclusion (frontier S)) x) := by
    rw [cW]
    exact hpi
  have ao6 : ∀ T ∈ ({S, (interior S)ᶜ} : Set (Set X)),
      ∃ hFT : frontier S ⊆ T, ∀ x : frontier S,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hFT) x) := by
    intro T hT
    have hFT : frontier S ⊆ T := by
      rcases hT with rfl | rfl
      · exact hS.frontier_subset
      · exact fun _ hx => hx.2
    refine ⟨hFT, ?_⟩
    intro x a b hab
    apply hFpi x
    have h := congrArg (FundamentalGroup.map (VanKampen.inclusion T)
      (ContinuousMap.inclusion hFT x)) hab
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply] at h
    exact h
  simpa only [abZ] using C.m71 hS ao6
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {N : Set X} {j : V2 → X}
noncomputable def cxj (P : uY e N j)
    (q : W → X) (l u : ℝ) (z : W) : X := by
  classical
  exact if z.2 = l then P.map (z.1, (1 / 2 : ℝ)) else
    if z.2 = u then P.map (z.1, -(1 / 2 : ℝ)) else q z
theorem ejl (P : uY e N j)
    (q : W → X) (l u : ℝ) (z : V2) :
    P.cxj q l u (z, l) = P.map (z, (1 / 2 : ℝ)) := by
  simp [cxj]
theorem ejm (P : uY e N j)
    (q : W → X) {l u : ℝ} (hlu : l < u) (z : V2) :
    P.cxj q l u (z, u) = P.map (z, -(1 / 2 : ℝ)) := by
  simp [cxj, ne_of_gt hlu]
theorem fx2 (P : uY e N j)
    (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (z : W) (hz : z.1 ∈ Q) : P.cxj q l u z = q z := by
  classical
  by_cases hl : z.2 = l
  · have heq : z = (z.1, l) := Prod.ext rfl hl
    rw [heq, P.ejl]
    exact (jG _ hz).symm
  · by_cases hu : z.2 = u
    · have heq : z = (z.1, u) := Prod.ext rfl hu
      rw [heq, P.ejm q hlu]
      exact (j4 _ hz).symm
    · simp [cxj, hl, hu]
theorem ko7 (P : uY e N j)
    (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (hqN : MapsTo q (Q ×ˢ Icc l u) (frontier N))
    (z : W) (hz : z ∈ aWM l u) :
    P.cxj q l u z ∈ frontier N ↔ z.1 ∈ Q := by
  rcases hz with ayS | hcap
  · rw [P.fx2 q hlu jG j4 z ayS.1]
    exact iff_of_true (hqN ayS) ayS.1
  · rcases hcap.2 with hl | hu
    · have heq : z = (z.1, l) := Prod.ext rfl hl
      rw [heq, P.ejl]
      exact P.proper (z.1, (1 / 2 : ℝ)) ⟨hcap.1, by norm_num⟩
    · have heq : z = (z.1, u) := Prod.ext rfl hu
      rw [heq, P.ejm q hlu]
      exact P.proper (z.1, -(1 / 2 : ℝ)) ⟨hcap.1, by norm_num⟩
private theorem abVS (P : uY e N j)
    (q : W → X) {l u : ℝ} (hlu : l < u) :
    InjOn (P.cxj q l u) (D ×ˢ ({l, u} : Set ℝ)) := by
  intro z hz w hw heq
  have eVD : (z.1, (1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hz.1, by norm_num⟩
  have gcS : (z.1, -(1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hz.1, by norm_num⟩
  have iZG : (w.1, (1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hw.1, by norm_num⟩
  have gcT : (w.1, -(1 / 2 : ℝ)) ∈ D ×ˢ I := ⟨hw.1, by norm_num⟩
  rcases hz.2 with hz' | hz' <;> rcases hw.2 with hw' | hw'
  · have hzz : z = (z.1, l) := Prod.ext rfl hz'
    have hww : w = (w.1, l) := Prod.ext rfl hw'
    rw [hzz, hww, P.ejl, P.ejl] at heq
    have fO := congrArg Prod.fst (P.injective eVD iZG heq)
    exact Prod.ext fO (hz'.trans hw'.symm)
  · have hzz : z = (z.1, l) := Prod.ext rfl hz'
    have hww : w = (w.1, u) := Prod.ext rfl hw'
    rw [hzz, hww, P.ejl, P.ejm q hlu] at heq
    have hh := congrArg Prod.snd (P.injective eVD gcT heq)
    norm_num at hh
  · have hzz : z = (z.1, u) := Prod.ext rfl hz'
    have hww : w = (w.1, l) := Prod.ext rfl hw'
    rw [hzz, hww, P.ejm q hlu, P.ejl] at heq
    have hh := congrArg Prod.snd (P.injective gcS iZG heq)
    norm_num at hh
  · have hzz : z = (z.1, u) := Prod.ext rfl hz'
    have hww : w = (w.1, u) := Prod.ext rfl hw'
    rw [hzz, hww, P.ejm q hlu,
      P.ejm q hlu] at heq
    have fO := congrArg Prod.fst (P.injective gcS gcT heq)
    exact Prod.ext fO (hz'.trans hw'.symm)
theorem abVT (P : uY e N j)
    (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ)))
    (hqN : MapsTo q (Q ×ˢ Icc l u) (frontier N))
    (hqi : InjOn q (Q ×ˢ Icc l u)) :
    InjOn (P.cxj q l u) (aWM l u) := by
  have htime (z : W) (hz : z ∈ aWM l u) : z.2 ∈ Icc l u := by
    rcases hz with ayS | hcap
    · exact ayS.2
    · rcases hcap.2 with hl | hu <;> rw [show z.2 = _ from ‹_›] <;>
        exact ⟨by linarith, by linarith⟩
  intro z hz w hw heq
  by_cases hzQ : z.1 ∈ Q
  · have hwQ : w.1 ∈ Q := (P.ko7 q hlu
      jG j4 hqN w hw).mp (heq ▸
        (P.ko7 q hlu jG j4 hqN z hz).mpr hzQ)
    rw [P.fx2 q hlu jG j4 z hzQ,
      P.fx2 q hlu jG j4 w hwQ] at heq
    exact hqi ⟨hzQ, htime z hz⟩ ⟨hwQ, htime w hw⟩ heq
  · have hwQ : w.1 ∉ Q := by
      intro hwQ
      apply hzQ
      exact (P.ko7 q hlu jG j4 hqN z hz).mp
        (heq.symm ▸ (P.ko7 q hlu jG j4 hqN w hw).mpr hwQ)
    exact P.abVS q hlu
      (hz.elim (fun h => (hzQ h.1).elim) id)
      (hw.elim (fun h => (hwQ h.1).elim) id) heq
theorem abVU (P : uY e N j)
    (q : W → X) {l u : ℝ} (hlu : l < u)
    (jG : ∀ z ∈ Q, q (z, l) = P.map (z, (1 / 2 : ℝ)))
    (j4 : ∀ z ∈ Q, q (z, u) = P.map (z, -(1 / 2 : ℝ))) :
    P.cxj q l u '' aWM l u =
      (q '' (Q ×ˢ Icc l u)) ∪ P.agy := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ayS | hcap
    · exact Or.inl ⟨z, ayS, (P.fx2 q hlu jG j4 z ayS.1).symm⟩
    · apply Or.inr
      rcases hcap.2 with hl | hu
      · refine ⟨(z.1, (1 / 2 : ℝ)), ⟨hcap.1, by simp⟩, ?_⟩
        rw [show z = (z.1, l) from Prod.ext rfl hl, P.ejl]
      · refine ⟨(z.1, -(1 / 2 : ℝ)), ⟨hcap.1, by simp⟩, ?_⟩
        rw [show z = (z.1, u) from Prod.ext rfl hu, P.ejm q hlu]
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, Or.inl hz, P.fx2 q hlu jG j4 z hz.1⟩
    · rcases hz.2 with hm | hp
      · refine ⟨(z.1, u), Or.inr ⟨hz.1, by simp⟩, ?_⟩
        rw [P.ejm q hlu]
        exact congrArg P.map (Prod.ext rfl hm.symm)
      · refine ⟨(z.1, l), Or.inr ⟨hz.1, by simp⟩, ?_⟩
        rw [P.ejl]
        exact congrArg P.map (Prod.ext rfl hp.symm)
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abUw {Z : Set C} (hZ : Z.Finite)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ p) (hlt : lo < hi) :
    ∃ t ∈ Ioo lo hi, (t : C) ∉ Z := by
  have hinj : InjOn (fun t : ℝ => (t : C)) (Ioo lo hi) := by
    intro x hx y hy hxy
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (show x ∈ Ico 0 (0 + p) by constructor <;> linarith [hx.1, hx.2])
      (show y ∈ Ico 0 (0 + p) by constructor <;> linarith [hy.1, hy.2])).mp
    exact hxy
  obtain ⟨c, ⟨t, ht, rfl⟩, hc⟩ := ((Ioo_infinite hlt).image hinj).exists_notMem_finite hZ
  exact ⟨t, ht, hc⟩
theorem rno
    {α β : Type*} (e : α → OpenPartialHomeomorph X V3)
    (d : β → OpenPartialHomeomorph X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ p) (hlt : lo < hi) :
    let q : C(R, C) := (aZi phi).comp
      ⟨aoO (Fin 1) (Fin 2) L,
        (aoO (Fin 1) (Fin 2) L).continuous⟩
    ∃ t ∈ Ioo lo hi,
      IsCompact (q ⁻¹' {(t : C)}) ∧ (q ⁻¹' {(t : C)}).Nonempty ∧
      (∀ x : R, q x = (t : C) →
        ∃ (a : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
          (T : OpenPartialHomeomorph X V3),
          (a : C) = (t : C) ∧ ell.contLinear v = 1 ∧
          (x : X) ∈ T.source ∧ ell (T x) = 0 ∧
          (∀ i, (e i).symm.trans T ∈ jz V3) ∧
          (∀ (y : R), (y : X) ∈ T.source → q y = ((ell (T y) + a : ℝ) : C)) ∧
          ∀ (y : R), (y : X) ∈ T.source → (q y = (t : C) ↔ ell (T y) = 0)) ∧
      ∀ x : R, (x : X) ∈ frontier R → q x = (t : C) →
        ∃ (a : ℝ) (psi ell : V3 →ᴬ[ℝ] ℝ) (u v : V3)
          (T : OpenPartialHomeomorph X V3),
          (a : C) = (t : C) ∧ psi.contLinear u = 1 ∧
          ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (x : X) ∈ T.source ∧ ell (T x) = 0 ∧ psi (T x) = 0 ∧
          (∀ i, (e i).symm.trans T ∈ jz V3) ∧
          (∀ y ∈ T.source, y ∈ R ↔ 0 ≤ psi (T y)) ∧
          (∀ y ∈ T.source, y ∈ frontier R ↔ psi (T y) = 0) ∧
          (∀ (y : R), (y : X) ∈ T.source → q y = ((ell (T y) + a : ℝ) : C)) ∧
          ∀ (y : R), (y : X) ∈ T.source → (q y = (t : C) ↔ ell (T y) = 0) := by
  classical
  intro q
  obtain ⟨s, i, K, w, hK, _, hw, hlift, hcover⟩ :=
    abUx e d hd phi jw
  obtain ⟨sB, G, psi, u, KB, wB, hu, hKB, _, hwB, aRQ, hG, hGR, fx0, fru⟩ :=
    abUy e d hd phi jw
  let Z : Set C := (⋃ j : s, (fun z => (w j z : C)) '' (K j).vertices) ∪
    (⋃ j : sB, (fun z => (wB j z : C)) '' (KB j).vertices)
  have hZ : Z.Finite :=
    (finite_iUnion fun j => ((K j).asy (hK j)).image _).union
      (finite_iUnion fun j => ((KB j).asy (hKB j)).image _)
  obtain ⟨t, ht, htZ⟩ := abUw hZ hlo hhi hlt
  let b : closedBall (0 : V1) 1 := ⟨fun _ => 1, by simp⟩
  have hb : ‖(b : V1)‖ = 1 := by simp [b]
  obtain ⟨x0, _, _, hx0⟩ := rnm phi F b hb (t : C)
  let E := aoO (Fin 1) (Fin 2) L
  have hq0 : q (E.symm x0) = (t : C) := by
    change aZi phi (E (E.symm x0)) = (t : C)
    rw [E.apply_symm_apply]; exact hx0
  let : CompactSpace R := isCompact_iff_compactSpace.mp
    (bDR (Fin 1) (Fin 2) L)
  refine ⟨t, ht, (isClosed_singleton.preimage q.continuous).isCompact,
    ⟨E.symm x0, hq0⟩, ?_, ?_⟩
  · intro x hxt
    obtain ⟨j, hxG, hxK⟩ := hcover x x.property
    have hvalue : (w j (e (i j) x) : C) = (t : C) :=
      (hlift j x hxG (interior_subset hxK)).symm.trans hxt
    have hreg : ∀ z ∈ (K j).vertices, w j z ≠ w j (e (i j) x) := by
      intro z hz heq
      apply htZ
      exact Or.inl (mem_iUnion.mpr ⟨j, z, hz, (congrArg (fun r : ℝ => (r : C)) heq).trans hvalue⟩)
    obtain ⟨a, ell, v, T, ha, hv, hxT, hzero, hT, oA, oW⟩ :=
      m7I e p q (e (i j))
        (fun k => jw.bh2.compatible k (i j)) (K j) (hK j)
        (w j) (hw j) (hlift j) x hxG hxK hreg
    refine ⟨a, ell, v, T, ha.trans hxt, hv, hxT, hzero, hT, oA, ?_⟩
    intro y hy
    simpa only [hxt] using oW y hy
  · intro x hx hxt
    obtain ⟨j, hxG, hxK⟩ := fru x hx
    have hvalue : (wB j (G j x) : C) = (t : C) :=
      (fx0 j x hxG (interior_subset hxK)).symm.trans hxt
    have hreg : ∀ z ∈ (KB j).vertices, wB j z ≠ wB j (G j x) := by
      intro z hz heq
      apply htZ
      exact Or.inr (mem_iUnion.mpr ⟨j, z, hz, (congrArg (fun r : ℝ => (r : C)) heq).trans hvalue⟩)
    obtain ⟨a, ell, v, T, ha, hv, hpv, hxT, hzero, aad, hT, hTR, hTB, oA, oW⟩ :=
      m7J e p q (G j) (hG j) (psi j) (u j) (hu j)
        (hGR j) (KB j) (hKB j) (aRQ j) (wB j) (hwB j) (fx0 j) x hx hxG hxK hreg
    refine ⟨a, psi j, ell, u j, v, T, ha.trans hxt, hu j, hv, hpv, hxT,
      hzero, aad, hT, hTR, hTB, oA, ?_⟩
    intro y hy
    simpa only [hxt] using oW y hy
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
namespace uY
theorem ab9r (P : uY e R j)
    (hR : Qd R) (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hout : b ≤ -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) ≤ a) :
    P.map '' (ball (0 : V2) 1 ×ˢ Ioo a b) ⊆ interior P.vY := by
  rw [(P.a9y hR hopen).2.1]
  rintro _ ⟨z, hz, rfl⟩
  have aP5 : z ∈ D ×ˢ I :=
    ⟨ball_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hzint : P.map z ∈ interior R := by
    apply (mem_interior_iff_notMem_frontier (P.inside aP5)).mpr
    intro cW
    have hq := (P.proper z aP5).mp cW
    have hnorm := mem_sphere_zero_iff_norm.mp hq
    have afAI := mem_ball_zero_iff.mp hz.1
    linarith
  refine ⟨hzint, ?_⟩
  rintro ⟨w, hw, hwz⟩
  have bYA : w ∈ D ×ˢ I :=
    ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have ht := congrArg (fun x : E => x.2) (P.injective bYA aP5 hwz)
  rcases hout with h | h
  · linarith [hw.2.1, hz.2.2]
  · linarith [hw.2.2, hz.2.1]
theorem rtt (P : uY e R j)
    (hR : Qd R) (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hout : b ≤ -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) ≤ a) :
    P.map '' (D ×ˢ Icc a b) ⊆ closure (interior P.vY) := by
  have hclosure : closure (ball (0 : V2) 1 ×ˢ Ioo a b) = D ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_ball _ one_ne_zero, closure_Ioo hab.ne]
  have hc : Qf P.map (closure (ball (0 : V2) 1 ×ˢ Ioo a b)) := by
    rw [hclosure]
    apply P.polyhedral.continuousOn.mono
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h := hc.image_closure.trans
    (closure_mono (P.ab9r hR hopen ha hb hout))
  rwa [hclosure] at h
theorem ab9n (P : uY e R j)
    (hR : Qd R) (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    P.agy ⊆ closure (interior P.vY) := by
  have hneg := P.rtt hR hopen
    (a := -(3 / 4 : ℝ)) (b := -(1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl)
  have hpos := P.rtt hR hopen
    (a := (1 / 2 : ℝ)) (b := (3 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (Or.inr le_rfl)
  rintro _ ⟨z, hz, rfl⟩
  have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := hz.2
  rcases ht with ht | ht
  · apply hneg
    exact ⟨z, ⟨hz.1, by rw [ht]; norm_num⟩, rfl⟩
  · apply hpos
    exact ⟨z, ⟨hz.1, by rw [ht]; norm_num⟩, rfl⟩
end uY
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem ab9q (P : uY e R j) :
    IsConnected P.acw := by
  apply ((isConnected_closedBall (x := (0 : V2)) zero_le_one).prod
    (isConnected_Ioo (show -(1 / 2 : ℝ) < 1 / 2 by norm_num))).image P.map
  apply P.polyhedral.continuousOn.mono
  intro z hz
  exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
theorem rts (P : uY e R j) :
    (P.acw ∩ frontier R).Nonempty ∧ (P.agy ∩ frontier R).Nonempty := by
  let z : V2 := fun _ => 1
  have hzQ : z ∈ Q := by simp [z]
  have hzD : z ∈ D := sphere_subset_closedBall hzQ
  constructor
  · refine ⟨P.map (z, 0), ⟨(z, 0), ⟨hzD, by norm_num⟩, rfl⟩, ?_⟩
    exact (P.proper (z, 0) ⟨hzD, by norm_num⟩).mpr hzQ
  · refine ⟨P.map (z, 1 / 2), ⟨(z, 1 / 2), ⟨hzD, by simp⟩, rfl⟩, ?_⟩
    exact (P.proper (z, 1 / 2) ⟨hzD, by norm_num⟩).mpr hzQ
theorem rqv [T2Space X] (P : uY e R j)
    {B S : Set X} (b : adW e B S) (hBR : B ⊆ R)
    (hSK : S ⊆ interior P.vY) : B ⊆ P.vY := by
  have hKR : P.vY ⊆ R := sdiff_subset
  have hBint : B ⊆ interior R := b.subset_interior hBR (hSK.trans (interior_mono hKR))
  have kO : Disjoint P.acw (frontier B) := by
    rw [b.frontier_eq]
    exact disjoint_left.mpr (fun x hxW hxS => (interior_subset (hSK hxS)).2 hxW)
  obtain ⟨x, hxW, hxR⟩ := P.rts.1
  have hxB : x ∉ B := fun h => hxR.2 (hBint h)
  intro y hyB
  refine ⟨hBR hyB, ?_⟩
  intro hyW
  exact hxB ((P.ab9q.isPreconnected.e1s
    kO hxW hyW).mpr hyB)
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem rtr (P : uY e R j)
    {z : E} (hz : z ∈ D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    P.map z ∈ P.vY ↔ z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
  have hzI : z ∈ D ×ˢ I :=
    ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  constructor
  · intro hx
    by_contra hn
    push Not at hn
    apply hx.2
    exact ⟨z, ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm hn.1),
      lt_of_le_of_ne hz.2.2 hn.2⟩, rfl⟩
  · intro ht
    refine ⟨P.inside hzI, ?_⟩
    rintro ⟨w, hw, heq⟩
    have hwI : w ∈ D ×ˢ I :=
      ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have htime : w.2 = z.2 := congrArg Prod.snd (P.injective hwI hzI heq)
    rcases ht with ht | ht <;> linarith [hw.2.1, hw.2.2]
theorem ab9o (P : uY e R j)
    {a : ℝ} (ha : 0 < a) {z : E} (hz : z ∈ D ×ˢ Icc 0 (a / 2)) :
    P.map (cMZ a z) ∈ P.vY ↔ z.2 = a / 2 := by
  have hc := fx7 ha hz
  have cQ : cMZ a z ∈ D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    ⟨hc.1, by linarith [hc.2.1], hc.2.2⟩
  rw [P.rtr cQ, dJ3]
  change z.2 / a = -(1 / 2 : ℝ) ∨ z.2 / a = 1 / 2 ↔ z.2 = a / 2
  have hnonneg : 0 ≤ z.2 / a := div_nonneg hz.2.1 ha.le
  constructor
  · rintro (ht | ht)
    · linarith
    · have h := (div_eq_iff ha.ne').mp ht
      linarith
  · intro ht
    right
    rw [ht, div_right_comm, div_self ha.ne']
theorem ab9p (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) {z : E} (hz : z ∈ D ×ˢ Icc (p - a / 2) p) :
    P.map (cM0 a p z) ∈ P.vY ↔ z.2 = p - a / 2 := by
  have hc := fx8 ha hz
  have cQ : cM0 a p z ∈ D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    ⟨hc.1, hc.2.1, by linarith [hc.2.2]⟩
  rw [P.rtr cQ, dJ4]
  change (z.2 - p) / a = -(1 / 2 : ℝ) ∨ (z.2 - p) / a = 1 / 2 ↔
    z.2 = p - a / 2
  have atw : (z.2 - p) / a ≤ 0 :=
    (div_le_iff₀ ha).mpr (by linarith [hz.2.2])
  constructor
  · rintro (ht | ht)
    · have h := (div_eq_iff ha.ne').mp ht
      linarith
    · linarith
  · intro ht
    left
    apply (div_eq_iff ha.ne').mpr
    rw [ht]
    ring
end PoincareMT.aY.uY
end
section
open Set Metric Geometry SignType
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem acaZ
    (p q : (T.marked 2).vertices) {s t : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 3)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s)
    (ht : t ∈ T.ambient.faces) (htcard : t.card = 4) (hst : s ⊆ t) :
    ∃ x ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)),
      0 < T.height p x * T.height q x := by
  classical
  obtain ⟨v, _, hvt, hvD⟩ := T.rt5 hs hscard ht htcard hst
  have cc5 : (p : T.index → ℝ × V3) ∈ convexHull ℝ (t : Set _) :=
    subset_convexHull ℝ _ (hst hps)
  have eEa : v ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)) :=
    subset_convexHull ℝ _ (hvt ▸ Finset.mem_insert_self v s)
  have htp : t ∈ (T.ambient.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
  have htq : t ∈ (T.ambient.jZ q).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hqs)] using ht⟩
  have i1r := (T.ambient.jZ p).convexHull_subset_space htp
  have nbN := (T.ambient.jZ q).convexHull_subset_space htq
  have htR := T.kpF hs hscard ht hst
  have gYu := (T.marked 0).convexHull_subset_space htR
  have kg4 := (T.marked 2).vertices_subset_space p.property
  have hpzero : T.height p p = 0 :=
    (T.height_eq_zero_iff p (i1r cc5) (gYu cc5)).mpr kg4
  have kqv : T.height p v ≠ 0 :=
    fun h => hvD ((T.height_eq_zero_iff p (i1r eEa) (gYu eEa)).mp h)
  obtain ⟨nbO, hjp⟩ := T.i0m kg4
  let z : D := ⟨T.parameter p, nbO⟩
  have hjz : j z = (T.inverse p : X) := hjp
  have hsource : j z ∈ (T.chart (T.aS5 p)).source ∩
      (T.chart (T.aS5 q)).source := by
    rw [hjz]
    exact ⟨T.bKr p (i1r cc5), T.bKr q (nbN cc5)⟩
  obtain ⟨V, hV, hzV, _, hsign⟩ :=
    T.overlap (T.aS5 p) (T.aS5 q) z hsource
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hzU : j z ∈ U := by
    change (⟨j z, T.dKe z.property⟩ : R) ∈
      (Subtype.val : R → X) ⁻¹' U
    rwa [hUV]
  have hpU : (T.inverse p : X) ∈ U := hjz ▸ hzU
  have hg : Qf (fun x => (T.inverse x : X))
      (convexHull ℝ (t : Set (T.index → ℝ × V3))) :=
    (continuous_subtype_val.comp_continuousOn T.b6b).mono
      (T.ambient.convexHull_subset_space ht)
  obtain ⟨r, hr, hrU⟩ := hg.aca0
    (convex_convexHull ℝ _) cc5 eEa hU hpU
  let x := AffineMap.lineMap (p : T.index → ℝ × V3) v r
  have gYv : x ∈ convexHull ℝ (t : Set (T.index → ℝ × V3)) :=
    (convex_convexHull ℝ _).segment_subset cc5 eEa
      (lineMap_mem_segment ℝ _ _ ⟨hr.1.le, hr.2.le⟩)
  have hxK := T.ambient.convexHull_subset_space ht gYv
  have hxR : (T.inverse x : X) ∈ R :=
    (T.ejJ hxK).mpr (gYu gYv)
  have hxV : (⟨T.inverse x, hxR⟩ : R) ∈ V := by
    rw [← hUV]
    exact hrU
  have rt6 : sign (T.height p x) = sign (T.height q x) := hsign hxV
  obtain ⟨a, ha⟩ := T.iXn p t htp
  have a7N : T.height p x = r * T.height p v := by
    rw [ha gYv]
    change a.toAffineMap (AffineMap.lineMap (p : T.index → ℝ × V3) v r) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    change (1 - r) * a p + r * a v = r * T.height p v
    rw [← ha cc5, ← ha eEa, hpzero, mul_zero, zero_add]
  have aca1 : T.height p x ≠ 0 := by
    rw [a7N]
    exact mul_ne_zero hr.1.ne' kqv
  refine ⟨x, gYv, ?_⟩
  rcases lt_or_gt_of_ne aca1 with hneg | hpos
  · exact mul_pos_of_neg_of_neg hneg
      (sign_eq_neg_one_iff.mp (rt6.symm.trans (sign_neg hneg)))
  · exact mul_pos hpos (sign_eq_one_iff.mp (rt6.symm.trans (sign_pos hpos)))
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBx {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∀ U : Set X0, IsOpen U → S ⊆ U →
          ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
            (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
            L.faces.Finite ∧
            e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
            Topology.IsEmbedding
              (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
            (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
            (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
              (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
              (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
              (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
              MapsTo c (L.space ×ˢ Icc (-delta) delta) U ∧
              (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
              ∀ r : ℝ, 0 < r → 2 * r < delta →
                ∃ D : C(unitInterval × X0, X0),
                  (∀ y : X0, D (0, y) = y) ∧
                  (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                    z ∈ L.space ×ˢ Icc (-delta) delta →
                    D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                  (∀ (t : unitInterval) (y : X0),
                    y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                  (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                  (∀ (t : unitInterval) (y : X0), y ∉ U → D (t, y) = y) ∧
                  (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                    D (t, c (x, 0)) = c (x, 0)) ∧
                  (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                    z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                  ∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                    D (1, c z) = c (z.1, 0) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, ad7⟩ :=
    acBB e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, ?_⟩
  intro U hU hSU
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hopen⟩ := ad7 U hU hSU
  refine ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hopen, ?_⟩
  intro r hr oT
  have b9Q : delta ≤ 1 := by linarith
  have hsub : L.space ×ˢ Icc (-delta) delta ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, (neg_le_neg b9Q).trans hz.2.1, hz.2.2.trans b9Q⟩
  have cQ : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-delta) delta : Set ((s → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.inclusion hsub)
  obtain ⟨D, asP, cFk, b2u, b7F, cXc, bIX⟩ :=
    aH4.rtS (L.adC hL)
      hr oT c (hc.continuousOn.mono hsub) cQ (hopen delta hdelta le_rfl)
  refine ⟨D, asP, cFk, b2u, ?_, ?_, b7F, cXc, bIX⟩
  · intro t y hy
    have auv := cW.symm.subset hy
    let x : L.space := HB.symm ⟨y, auv⟩
    have hcy : c ((x : s → ℝ × V3), 0) = y :=
      (hbase x).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨y, auv⟩))
    rw [← hcy]
    exact b7F t x x.property
  · intro t y hy
    apply b2u t y
    rintro ⟨z, hz, hzy⟩
    apply hy
    rw [← hzy]
    exact hcU ⟨hz.1, (neg_le_neg oT.le).trans hz.2.1.le,
      hz.2.2.le.trans oT.le⟩
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.aaU.bbC
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {j : P2 → t.Carrier} {R wS : Set M}
  {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
  (A : bbC step j R wS a b W ε)
theorem acx5
    (hj : e5 t.charts j Ann)
    (z : V3) (hz : z ∈ A.source.space) (hzJ : z ∈ interior A.support.space) :
    A.parameter z ∈ closure (interior (A.parameter '' A.source.space)) := by
  let T := A.window.right.trans A.chart
  let V := T.source ∩ T ⁻¹' interior A.support.space
  have hV : IsOpen V := T.isOpen_inter_preimage isOpen_interior
  have hpre : IsOpen ((fun x : Ann => j x) ⁻¹' V) :=
    hV.preimage hj.continuousOn.domRestrict
  obtain ⟨O, hO, ehj⟩ := isOpen_induced_iff.mp hpre
  have hpoint : A.parameter z ∈ O := by
    have hxV : (⟨A.parameter z, A.i2L hz⟩ : Ann) ∈
        (fun x : Ann => j x) ⁻¹' V := by
      change j (A.parameter z) ∈ V
      refine ⟨(A.fuN z hz).1, ?_⟩
      change T (j (A.parameter z)) ∈ interior A.support.space
      rw [(A.fuN z hz).2]
      exact hzJ
    exact ehj.symm.subset hxV
  have hcover : Ann ∩ O ⊆ A.parameter '' A.source.space := by
    intro x hx
    have hxV : j x ∈ V :=
      ehj.subset (show (⟨x, hx.1⟩ : Ann) ∈ Subtype.val ⁻¹' O from hx.2)
    have jU : T (j x) ∈ A.source.space := A.ayU.symm.subset
      ⟨⟨j x, ⟨mem_image_of_mem j hx.1, hxV.1⟩, rfl⟩, interior_subset hxV.2⟩
    exact ⟨T (j x), jU, A.f8j x hx.1 hxV.1 (interior_subset hxV.2)⟩
  have hlocal : interior Ann ∩ O ⊆ interior (A.parameter '' A.source.space) :=
    interior_maximal (fun x hx => hcover ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter hO)
  apply closure_mono hlocal
  apply hO.closure_inter
  exact ⟨PoincareMT.aY.dO.Annuli.acx8
    (A.i2L hz), hpoint⟩
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qe ℝ U]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
namespace aLz
variable (D : aLz step K₀ A₀ j R wS)
omit [FiniteDimensional ℝ V] in
theorem iTT : MapsTo D.projected D.K.space (s.projection ⁻¹' R) := by
  intro x hx
  have h := (D.states D.length).region hx
  change t.projection (D.endpoint x) ∈ R at h
  change s.projection (step.projection (step.inclusion (D.endpoint x))) ∈ R
  rwa [← step.bKi]
omit [FiniteDimensional ℝ V] in
theorem e3c : ∀ x ∈ D.K.space,
    D.projected x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ A₀.space := by
  intro x hx
  have h := (D.states D.length).proper x hx
  rw [step.frontier_preimage R] at h
  exact h
theorem rBD
    {x y : V} (hx : x ∈ D.K.space) (hy : y ∈ D.K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) (hex : D.projected x ∉ D.cw7) :
    D.projected x ∈ interior (s.projection ⁻¹' R) := by
  obtain ⟨i, x', y', old, a, b, hswap, aGG, _, _, _, _, _, _, _, hi3, _⟩ :=
    D.kj9 hx hy hne hxy hex
  have hbase : D.projected x' = D.projected x := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hxy.symm
  have hxK := D.K.convexHull_subset_space (D.order i).property (intrinsicInterior_subset aGG)
  by_contra hn
  have cW : D.projected x' ∈ frontier (s.projection ⁻¹' R) :=
    hbase.symm ▸ ⟨subset_closure (D.iTT hx), hn⟩
  have hxA := D.bh4.symm.subset ((D.e3c x' hxK).mp cW)
  obtain ⟨c, hc, hxc⟩ := D.A.mem_space_iff.mp hxA
  have hsub := D.K.aIr (D.order i).property
    (D.iQ1 hc) aGG hxc
  have hcard := (Finset.card_le_card hsub).trans (D.nfT c hc)
  omega
omit [FiniteDimensional ℝ V] in
theorem rBE (z : s.Carrier) :
    (D.K.space ∩ D.projected ⁻¹' {z}).Finite := by
  apply (step.cc7 z).1.of_injOn (f := D.endpoint) (fun _ hx => hx.2)
  intro a ha b hb hab
  exact congrArg Subtype.val ((D.states D.length).embedding.injective
    (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩) hab)
omit [FiniteDimensional ℝ V] in
theorem acxp :
    {z : V × V | z.1 ∈ D.K.space ∧ z.2 ∈ D.K.space ∧
      D.projected z.1 = D.projected z.2 ∧ D.projected z.1 ∈ D.cw7}.Finite := by
  have hfinite : (⋃ q ∈ D.cw7,
      (D.K.space ∩ D.projected ⁻¹' {q}) ×ˢ (D.K.space ∩ D.projected ⁻¹' {q})).Finite :=
    D.mWc.biUnion fun q _ =>
      (D.rBE q).prod (D.rBE q)
  apply hfinite.subset
  intro z hz
  exact mem_iUnion₂.mpr ⟨D.projected z.1, hz.2.2.2,
    ⟨hz.1, rfl⟩, hz.2.1, hz.2.2.1.symm⟩
end aLz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {U V M ι : Type*} [Qc U] [Qe ℝ U]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
namespace aLz
variable (D : aLz step K₀ A₀ j R wS)
theorem mWF
    {x y : V} (hx : x ∈ D.K.space) (hy : y ∈ D.K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) (hex : D.projected x ∉ D.cw7) :
    ∃ (i : Fin D.length) (x' y' : V) (old : (D.previous i.val).faces)
      (H : Qa V3 C3),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((D.order i).val : Set V)) ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V)) ∧
      (D.order i).val.card = 3 ∧ old.val.card = 3 ∧
      D.endpoint x' ∈ (D.b3o i).source ∧
      D.projected y' ∈ (D.bYW i).source ∧
      D.b3o i (D.endpoint x') = D.bYW i (D.projected y') ∧
      D.b3o i (D.endpoint x') ∈ H.source ∧
      H.source ⊆ (D.bYW i).target ∧
      H (D.b3o i (D.endpoint x')) = 0 ∧
      k7 H H.source ∧ k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ (D.bYW i) ''
        (D.projected '' convexHull ℝ ((D.order i).val : Set V) ∩ (D.bYW i).source) ↔
          (H z).2 = 0) ∧
      ∀ z ∈ H.source, z ∈ (D.bYW i) ''
        (D.projected '' convexHull ℝ (old.val : Set V) ∩ (D.bYW i).source) ↔
          (H z).1.1 = 0 := by
  obtain ⟨i, x', y', old, a, b, hswap, aGG, ajL, bzl,
    ha, ha0, hb, ha3, hb3, dgV, e3d, _, hpa, hpb, hspan⟩ :=
    D.kj9 hx hy hne hxy hex
  have hpair : D.projected x' = D.projected y' := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  have hret (k : ℕ) : MapsTo (D.states k).map
      (convexHull ℝ ((D.order i).val : Set V)) (D.b3o i).source :=
    fun z hz => D.bwm i ((D.states k).retained (D.order i) hz)
  have hxQ : D.endpoint x' ∈ (D.b3o i).source :=
    hret D.length (intrinsicInterior_subset aGG)
  have hyB : D.projected y' ∈ (D.bYW i).source :=
    hpair ▸ D.gTJ i hxQ
  have agh : D.b3o i (D.endpoint x') = D.bYW i (D.projected y') :=
    (D.f8m i (D.endpoint x')).trans (congrArg (D.bYW i) hpair)
  have f65 : D.b3o i (D.endpoint x') ∈
      intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) := agh.symm ▸ hpb
  have hinj : InjOn (D.states i.val).map D.K.space := by
    intro z hz v hv hzv
    exact congrArg Subtype.val ((D.states i.val).embedding.injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨v, hv⟩) hzv)
  have hnext := D.mWN i
  have hpO := (D.motions i).acxD
    (D.eCL i.val).1 (D.eCL (i.val + 1)).1 hinj hnext
    ((D.gTG i).symm.subset (Or.inr (intrinsicInterior_subset aGG)))
    ajL (hret i.val (intrinsicInterior_subset aGG))
  obtain ⟨H, hpH, hHO, hH0, apQ, dgK, hHA, hHB⟩ :=
    (D.motions i).mWC D.a9B D.fyN
      (D.eCL i.val).1 (D.order i).property (D.gTG i)
      (D.states i.val).bnz (D.fuQ i) old ha ha0 hb ha3 hb3
      hspan hpa f65 (D.motions i).mWG hpO
  refine ⟨i, x', y', old, H, hswap, aGG, bzl, dgV, e3d,
    hxQ, hyB, agh, hpH, ?_, hH0, apQ, dgK, ?_, ?_⟩
  · intro z hz
    exact (D.motions i).gac (interior_subset (hHO hz).1)
  · intro z hz
    exact ((D.motions i).mWH (D.gTG i) hnext
      (hret i.val) (hret D.length) (D.f8m i) (D.gTJ i) (hHO hz)).symm.trans
        (hHA z hz)
  · intro z hz
    exact ((D.motions i).mWI
      (D.stable i.val D.length i.isLt.le le_rfl) old (hHO hz)).symm.trans (hHB z hz)
end aLz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "stripSource" => aef.source
theorem aH5.neD
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : E → X}
    {S Q : Set E} {R W : Set X}
    (old : aH5 e f S Q R) (hf : e5 e f S)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ Q))
    (hin : MapsTo f S R) (cW : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ Q)
    (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ (c : Bool → P2 → E) (τ : C3 → X),
      (∀ j, fF (c j) stripSource ∧
        IsEmbedding (fun p : stripSource => c j p) ∧ MapsTo (c j) stripSource S) ∧
      Disjoint (c false '' stripSource) (c true '' stripSource) ∧
      e5 e τ iG ∧ IsEmbedding (fun z : iG => τ z) ∧
      MapsTo τ iG R ∧ MapsTo τ iG W ∧
      (∀ j p, p ∈ stripSource → f (c j p) = τ (aIu j p)) ∧
      S ∩ f ⁻¹' (τ '' iG) = c false '' stripSource ∪ c true '' stripSource ∧
      (∀ j, c j '' arm 0 = old.pieces (if j then old.mate i else i)) ∧
      (∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
      ∀ j p, p ∈ stripSource → (c j p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) := by
  classical
  obtain ⟨D, hD⟩ := old.mSh hf he i hball hin cW
  let _ : ∀ j, Fintype (D.marks j).faces := fun j => (D.bh6 j).2.1.fintype
  obtain ⟨a, b, sigma, τ, _ha, _hb, atC, d3Q, oO, e2B, _, b3r,
    e2C, e2D, _, f82, _, hτR, _, mSi, _, _, a4U, _, _, _⟩ := hD
  have acyn (t : I01) : τ ((0, 0), t) ∈ W := by
    rw [mSi]
    exact hAW ⟨a t, (a t).property, rfl⟩
  obtain ⟨ε, hε, hε1, hεW⟩ := q25
    f82.continuousOn hW acyn
  let sigma' := sigma ∘ bus ε
  have hc := f83 hε.le hε1
  have fLb : fF sigma' iG :=
    q26 oO hε.le hε1
  have mSj : InjOn sigma' iG := by
    intro x hx y hy hxy
    exact mSk hε.ne' (e2B (hc hx) (hc hy) hxy)
  have mSl : MapsTo sigma' iG D.complex.space := fun z hz => b3r (hc hz)
  have aer (j : Fin 2) (z : C3) (hz : z ∈ iG) :
      sigma' z ∈ (D.marks (.inr j.castSucc)).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 :=
    (e2D j _ (hc hz)).trans (q27 hε.ne' j z)
  let physical : C3 → X := fun z => (D.inverse (sigma' z) : X)
  have a5u (z : C3) : physical z = (τ ∘ bus ε) z := by
    rw [d3Q]
    rfl
  have mSm : MapsTo physical iG R := by
    intro z hz
    rw [a5u]
    exact hτR (hc hz)
  have acyo : MapsTo physical iG W := by
    intro z hz
    rw [a5u]
    exact hεW hz
  have iR3 (z : C3) (hz : z ∈ iG) :
      physical z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [a5u]
    exact a4U _ (hc hz)
  let selected : Fin 2 → old.Index := fun j => Fin.cases i (fun _ => old.mate i) j
  let d := old.ae4.aqz (old.c6a i)
    (old.c6a (old.mate i)) (old.bU3 i)
  let alpha : ∀ j : Fin 2, I01 ≃ₜ old.pieces (selected j) :=
    fun j => Fin.cases a (fun _ => a.trans d) j
  have mJ (j : Fin 2) (t : I01) : sigma' ((0, 0), t) = D.graph (f (alpha j t)) := by
    change sigma (bus ε ((0, 0), t)) = _
    rw [q28, e2C, atC]
    fin_cases j
    · rfl
    · exact congrArg D.graph (old.value ⟨a t, old.c6a i (a t).property⟩).symm
  have hinj (j : Fin 2) : InjOn f (D.source j.castSucc).space := by
    have hem : IsEmbedding (fun x : (D.source j.castSucc).space => f x) := by
      fin_cases j
      · exact D.brY
      · exact D.brZ
    intro x hx y hy hxy
    exact congrArg Subtype.val (hem.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hAP (j : Fin 2) : old.pieces (selected j) ⊆ (D.source j.castSucc).space := by
    fin_cases j
    · exact D.eC7
    · exact D.eC8
  obtain ⟨c, hcs, hdis, hPL, hem, hval, kL, _haxis, hcenter, lW⟩ :=
    mYN e D.core D.complex
      D.graph D.homeomorph D.inverse D.bnB D.aU4 D.bbs
      D.bgq (fun j : Fin 2 => D.source j.castSucc)
      (fun j : Fin 2 => D.clips j.castSucc) (fun j : Fin 2 => D.marks (.inr j.castSucc)) f
      hinj (fun j => (D.bbw j.castSucc).2.1)
      (fun j => (D.bbw j.castSucc).2.2.1)
      (fun j => (D.bbw j.castSucc).2.2.2)
      (fun j => (D.bh6 (.inr j.castSucc)).1)
      (fun j => D.ayI j.castSucc) D.disjoint
      (fun x hx => D.b3s x hx.1 (D.bem hx.2))
      sigma' fLb mSj mSl aer (fun j => old.pieces (selected j))
      alpha hAP mJ
  refine ⟨c, physical, hcs, hdis, hPL, hem, mSm, acyo, hval, kL, ?_,
    iR3, lW (frontier R) Q cW iR3⟩
  intro j
  cases j
  · exact hcenter false
  · exact hcenter true
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY.aqa
local notation "I" => unitInterval
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem aGT.actV
    {E X ι : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X}
    (he : j3 e R) (hR : Qd R) (hconn : IsConnected R)
    (hSB : S ⊆ frontier R) (hS : IsClopen ((Subtype.val : frontier R → X) ⁻¹' S))
    {p : ℝ} [Fact (0 < p)] {A : SimplicialComplex ℝ E}
    (model : aGT p A) (hA : A.faces.Finite)
    (F : E → X) (hF : e5 e F A.space)
    (H : A.space ≃ₜ S) (aos : ∀ x : A.space, F x = (H x : X))
    (h : (AddCircle p × AddCircle p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (model.map z)) (v : P2) :
    ∃ M : I → R ≃ₜ R,
      Qg (fun z : I × R => M z.1 z.2) ∧
      Qg (fun z : I × R => (M z.1).symm z.2) ∧
      M 0 = Homeomorph.refl R ∧
      (∀ t, bbz e e (M t)) ∧
      (∀ t (x : S),
        (M t ⟨x, he.closed.frontier_subset (hSB x.property)⟩ : X) =
          h (h.symm x + (((t : ℝ) * v.1 : AddCircle p), ((t : ℝ) * v.2 : AddCircle p)))) ∧
      (∀ t (x : R), (x : X) ∈ frontier R → (x : X) ∉ S → M t x = x) ∧
      (∀ t (x : R), (M t x : X) ∈ frontier R ↔ (x : X) ∈ frontier R) ∧
      ∀ t (x : R), (M t x : X) ∈ S ↔ (x : X) ∈ S := by
  obtain ⟨G, track, hG, hGi, hG0, bnK, actW, aXZ⟩ :=
    model.actK he.compatible hA H F hF aos h hvalue v
  obtain ⟨M, hM, hMi, hM0, cEZ, c0r, hout, cW⟩ :=
    he.actX hR hconn hSB hS A hA F hF H aos
      G hG hGi hG0 track bnK actW
  refine ⟨M, hM, hMi, hM0, cEZ, ?_, hout, cW, ?_⟩
  · intro t x
    obtain ⟨z, rfl⟩ := H.surjective x
    rw [c0r]
    exact congrArg Subtype.val (aXZ t z)
  · intro t x
    constructor
    · intro hx
      let z : A.space := (G t).symm (H.symm ⟨M t x, hx⟩)
      have hMx : (M t ⟨H z, he.closed.frontier_subset (hSB (H z).property)⟩ : X) = M t x := by
        rw [c0r]
        change (H (G t ((G t).symm (H.symm ⟨M t x, hx⟩))) : X) = M t x
        rw [(G t).apply_symm_apply, H.apply_symm_apply]
      have hxval := congrArg Subtype.val ((M t).injective (Subtype.ext hMx))
      exact hxval ▸ (H z).property
    · intro hx
      let z : A.space := H.symm ⟨x, hx⟩
      have aB0 : (H z : X) = x := congrArg Subtype.val (H.apply_symm_apply ⟨x, hx⟩)
      have anc : (⟨H z, he.closed.frontier_subset (hSB (H z).property)⟩ : R) = x :=
        Subtype.ext aB0
      rw [← anc, c0r]
      exact (H (G t z)).property
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acsv
    {D X ι : Type*} [Qc D] [Qe ℝ D] [FiniteDimensional ℝ D]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S T R U W : Set X}
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {g : D → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hT : g '' K.space ⊆ T)
    (P Q : Set D) (hP : IsClosed P) (hPK : P ⊆ K.space) (hQK : Q ⊆ K.space)
    (hfinite : (P ∩ g ⁻¹' S).Finite)
    (j8 : ∀ x ∈ P, g x ∈ S → Nonempty (aes e S T (g x) false))
    (hU : IsOpen U) (hUR : U ⊆ interior R) (hPU : g '' (P ∩ g ⁻¹' S) ⊆ U)
    (hW : IsOpen W) (hQW : g '' Q ⊆ W)
    (abp : ∀ y ∈ S, y ∈ T → y ∈ U ∪ g '' Q →
      (y ∈ interior R ∧ Nonempty (aes e S T y false)) ∨
      ∃ C : aes e S T y true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) :
    ∃ (N : SimplicialComplex ℝ D) (H : X ≃ₜ X) (B : Set X),
      N.faces.Finite ∧ N.aqi K ∧ Qd B ∧ B ⊆ U ∪ W ∧ EqOn H id Bᶜ ∧
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧ H ⁻¹' T = T ∧ H ⁻¹' R = R ∧
      Disjoint (H '' S) (g '' (N.vertices ∩ Q)) ∧
      ∀ a ∈ N.faces, a.card = 2 → convexHull ℝ (a : Set D) ⊆ P →
        (H '' S ∩ (g '' convexHull ℝ (a : Set D))).Finite ∧
          apP e (H '' S) N g a := by
  classical
  obtain ⟨N, F, A, hN, hNK, hA, hAU, bQx, akw, auc, hFT, hFV, alO⟩ :=
    acsM hcover he K hK hg hgi P hPK hfinite j8 hU hPU
  have hFR : F ⁻¹' R = R :=
    F.injective.fwc
      (fun y hy => bQx (fun h => hy (interior_subset (hUR (hAU h)))))
  have cPS : Qd P := (K.adC hK).of_isClosed_subset hP hPK
  have acte : IsClosed (g '' P) :=
    (cPS.image_of_continuousOn (hg.continuousOn.mono hPK)).isClosed
  have rAm := ((N.asy hN).inter_of_left Q).image g
  let V := rAm.toFinset
  have hV : (V : Set X) = g '' (N.vertices ∩ Q) := rAm.coe_toFinset
  have hVW : (V : Set X) ⊆ W ∪ g '' P := by
    rw [hV]
    exact (image_mono inter_subset_right).trans (hQW.trans subset_union_left)
  have auI : Disjoint (F '' S) ((V : Set X) ∩ g '' P) := by
    apply hFV.mono_right
    rw [hV]
    exact inter_subset_inter_left _ (image_mono inter_subset_left)
  have b9Z : ∀ p ∈ V, p ∉ g '' P → p ∈ F '' S →
      (p ∈ interior R ∧ Nonempty (aes e (F '' S) T p false)) ∨
      ∃ C : aes e (F '' S) T p true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
    intro p hp _ hpS
    have hpQ : p ∈ g '' Q := image_mono inter_subset_right (hV.subset hp)
    have hpT : p ∈ T := hT (image_mono hQK hpQ)
    obtain ⟨y, hyS, rfl⟩ := hpS
    have hyT : y ∈ T := by
      change y ∈ F ⁻¹' T at hpT
      rwa [hFT] at hpT
    have caS : y ∈ U ∪ g '' Q := by
      by_cases hyA : y ∈ A
      · exact Or.inl (hAU hyA)
      · exact Or.inr (by simpa only [bQx hyA, id_eq] using hpQ)
    exact rAi hcover F auc hFT hFR
      (abp y hyS hyT caS)
  obtain ⟨G, C, hC, hCW, hCP, dfn, anu, apS, hGT, hGR, hGV⟩ :=
    actf hcover he V hW acte hVW auI b9Z
  have himage : (F.trans G) '' S = G '' (F '' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨F z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  refine ⟨N, F.trans G, A ∪ C, hN, hNK, hA.union hC,
    union_subset (hAU.trans subset_union_left) (hCW.trans subset_union_right), ?_,
    b3b e hcover F G akw anu,
    b3b e hcover G.symm F.symm apS auc, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change G (F y) = y
    rw [bQx (fun h => hy (Or.inl h))]
    exact dfn (fun h => hy (Or.inr h))
  · change F ⁻¹' (G ⁻¹' T) = T
    rw [hGT, hFT]
  · change F ⁻¹' (G ⁻¹' R) = R
    rw [hGR, hFR]
  · rw [himage, ← hV]
    exact hGV
  · intro a ha hcard haP
    obtain ⟨hfa, hca⟩ := alO a ha hcard haP
    have ana := actg G hC hCP dfn
      (image_mono haP) hfa hca
    rw [himage]
    exact ana
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem acrg
    {X : Type*} [Qb X]
    (I B Q : Qa X V3)
    (hB : I.symm.trans B ∈ jz V3)
    (hQ : I.symm.trans Q ∈ jz V3)
    {y : X} (hyI : y ∈ I.source) (hyB : y ∈ B.source) (hyQ : y ∈ Q.source)
    (D : Set X) {z : V3} {r : ℝ} (hzy : z ≠ B y) (hr : 0 < r)
    (adi : (B '' (D ∩ B.source)) ∩ Metric.ball (B y) r =
      AffineMap.lineMap (B y) z '' Ico (0 : ℝ) (r / dist (B y) z))
    (hemb : Topology.IsEmbedding (AffineMap.lineMap (B y) z : ℝ → V3)) :
    ∃ u : V3, u ≠ Q y ∧ ∀ᶠ x in 𝓝 (Q y),
      x ∈ Q '' (D ∩ Q.source) ↔ x ∈ segment ℝ (Q y) u := by
  classical
  let C := (I.symm.trans B).symm.trans (I.symm.trans Q)
  have hC : C ∈ jz V3 :=
    (jz V3).trans ((jz V3).symm hB) hQ
  have hyC : B y ∈ C.source := by
    change (B y ∈ B.target ∧ B.symm (B y) ∈ I.source) ∧
      (I (B.symm (B y)) ∈ I.target ∧ I.symm (I (B.symm (B y))) ∈ Q.source)
    simpa only [B.left_inv hyB, I.left_inv hyI] using
      And.intro (And.intro (B.map_source hyB) hyI) (And.intro (I.map_source hyI) hyQ)
  have hCy : C (B y) = Q y := by
    change Q (I.symm (I (B.symm (B y)))) = Q y
    rw [B.left_inv hyB, I.left_inv hyI]
  have bB9 (x : V3) (hx : x ∈ C.target) : C.symm x = B (Q.symm x) := by
    change B (I.symm (I (Q.symm x))) = B (Q.symm x)
    rw [I.left_inv hx.1.2]
  have i2C (x : V3) (hx : x ∈ C.target) : Q.symm x ∈ B.source := by
    have hh := hx.2.2
    change I.symm (I (Q.symm x)) ∈ B.source at hh
    rwa [I.left_inv hx.1.2] at hh
  have lC (x : V3) (hx : x ∈ C.target) :
      x ∈ Q '' (D ∩ Q.source) ↔ C.symm x ∈ B '' (D ∩ B.source) := by
    constructor
    · rintro ⟨v, ⟨hvD, hvQ⟩, rfl⟩
      have hvB : v ∈ B.source := by simpa only [Q.left_inv hvQ] using i2C (Q v) hx
      exact ⟨v, ⟨hvD, hvB⟩, by rw [bB9 _ hx, Q.left_inv hvQ]⟩
    · rintro ⟨v, ⟨hvD, hvB⟩, hvx⟩
      have hv : v = Q.symm x := B.injOn hvB (i2C x hx) (hvx.trans (bB9 x hx))
      exact ⟨Q.symm x, ⟨hv ▸ hvD, Q.map_target hx.1.1⟩, Q.right_inv hx.1.1⟩
  obtain ⟨R, hR, hyR, bAm, hfR⟩ :=
    ((aTW V3 C).mp hC).1 (B y) hyC
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hyR)
  have hd : 0 < dist (B y) z := dist_pos.mpr hzy.symm
  let c := min (r / dist (B y) z) (δ / dist (B y) z) / 2
  have hm : 0 < min (r / dist (B y) z) (δ / dist (B y) z) :=
    lt_min (div_pos hr hd) (div_pos hδ hd)
  have hc : 0 < c := half_pos hm
  have hcr : c < r / dist (B y) z := (half_lt_self hm).trans_le (min_le_left _ _)
  have hcδ : c < δ / dist (B y) z := (half_lt_self hm).trans_le (min_le_right _ _)
  let f : ℝ →ᴬ[ℝ] V3 := ContinuousAffineMap.lineMap (B y) z
  have hf (t : ℝ) : f t = AffineMap.lineMap (B y) z t := rfl
  have hf0 : f 0 = B y := by rw [hf, AffineMap.lineMap_apply_zero]
  have hdist (t : ℝ) (ht : 0 ≤ t) : dist (f t) (B y) = t * dist (B y) z := by
    simp only [hf, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht]
  have hIR : f '' Icc 0 c ⊆ R.space := by
    rintro _ ⟨t, ht, rfl⟩
    apply interior_subset
    apply hδR
    rw [Metric.mem_ball, hdist t ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 hd.le).trans_lt ((lt_div_iff₀ hd).mp hcδ)
  have hI := bNe hc f hemb.injective.injOn
  have hCI : c8 ℝ (C '' (f '' Icc 0 c)) (C '' {f 0, f c}) :=
    hI.aqT (hfR.afb hR) hIR (C.injOn.mono bAm)
  let V := Metric.ball (B y) (c * dist (B y) z)
  let U := C.target ∩ C.symm ⁻¹' V
  have hU : IsOpen U := C.symm.isOpen_inter_preimage Metric.isOpen_ball
  have hyU : Q y ∈ U := by
    refine ⟨hCy ▸ C.map_source hyC, ?_⟩
    change C.symm (Q y) ∈ V
    rw [← hCy, C.left_inv hyC]
    exact Metric.mem_ball_self (mul_pos hc hd)
  have hVr : V ⊆ Metric.ball (B y) r :=
    Metric.ball_subset_ball ((lt_div_iff₀ hd).mp hcr).le
  have kL (x : V3) (hx : x ∈ U) :
      x ∈ Q '' (D ∩ Q.source) ↔ x ∈ C '' (f '' Icc 0 c) := by
    rw [lC x hx.1]
    constructor
    · intro hxD
      obtain ⟨t, ht, htx⟩ := adi.subset ⟨hxD, hVr hx.2⟩
      have ht' : t < c := by
        have hh : dist (f t) (B y) < c * dist (B y) z := by
          rw [hf, htx]
          exact hx.2
        rw [hdist t ht.1] at hh
        exact (mul_lt_mul_iff_left₀ hd).mp hh
      exact ⟨C.symm x, ⟨t, ⟨ht.1, ht'.le⟩, htx⟩, C.right_inv hx.1⟩
    · rintro ⟨w, ⟨t, ht, rfl⟩, htx⟩
      have htα : t < r / dist (B y) z := ht.2.trans_lt hcr
      have wL : C.symm x = f t := by rw [← htx, C.left_inv (bAm (hIR ⟨t, ht, rfl⟩))]
      rw [wL]
      exact (adi.symm.subset ⟨t, ⟨ht.1, htα⟩, rfl⟩).1
  have cRA : Q y ∈ C '' {f 0, f c} := ⟨f 0, Or.inl rfl, by rw [hf0, hCy]⟩
  obtain ⟨u, hu, hlocal⟩ := hCI.gSE cRA
  refine ⟨u, hu, ?_⟩
  filter_upwards [hU.mem_nhds hyU, hlocal] with x hx f6G
  exact (kL x hx).trans f6G
theorem apP.acrh
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hyQ : y ∈ Q.source) :
    ∃ u : V3, u ≠ Q y ∧ ∀ᶠ x in 𝓝 (Q y),
      x ∈ Q '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ Q.source) ↔
        x ∈ segment ℝ (Q y) u := by
  obtain ⟨B, z, r, hB, hyB, hzy, hr, _, _, adi, hemb, _⟩ :=
    h.mCL hgi hSV hpq hwp hwq ht hy
  obtain ⟨i, hye⟩ := cW5 y hy.1
  exact acrg (e i) B Q (hB i) (hQ i) hye hyB hyQ
    (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E))) hzy hr adi hemb
theorem apP.acri
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (h : apP e S K g a)
    (cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E)))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ u : V3, u ≠ Q y ∧ ∀ᶠ x in 𝓝 (Q y),
      x ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) ↔
        x ∈ segment ℝ (Q y) u := by
  have hyQ : y ∈ Q.source := by
    obtain ⟨x, hx, rfl⟩ := hy.2
    exact hmap (convexHull_mono has hx)
  have aar : ∃ u : V3, u ≠ Q y ∧ ∀ᶠ x in 𝓝 (Q y),
      x ∈ Q '' (S ∩ (g '' convexHull ℝ (s : Set E)) ∩ Q.source) ↔
        x ∈ segment ℝ (Q y) u := by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ha2
    obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨has, by rw [Finset.card_pair hpq, hs3]⟩
    have hwp : w ≠ p := fun he => hw (he.symm ▸ Finset.mem_insert_self _ _)
    have hwq : w ≠ q := fun he => hw (he.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))
    have hy' : y ∈ S ∩ (g '' segment ℝ p q) := by
      simpa only [Finset.coe_pair, convexHull_pair] using hy
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      h.acrh cW5 hgi hSV hpq hwp hwq hs hy' Q hQ hyQ
  have himage : convexHull ℝ (A '' (s : Set E)) = (Q ∘ g) '' convexHull ℝ (s : Set E) :=
    (A.toAffineMap.image_convexHull _).symm.trans (image_congr hA).symm
  have kL : Q '' (S ∩ (g '' convexHull ℝ (s : Set E)) ∩ Q.source) =
      Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) := by
    ext x
    constructor
    · rintro ⟨z, ⟨⟨hzS, v, hv, hvz⟩, hzQ⟩, hzx⟩
      exact ⟨⟨z, ⟨hzS, hzQ⟩, hzx⟩, himage.symm.subset
        ⟨v, hv, by change Q (g v) = x; rw [hvz, hzx]⟩⟩
    · rintro ⟨⟨z, ⟨hzS, hzQ⟩, hzx⟩, hxt⟩
      obtain ⟨v, hv, hvx⟩ := himage.subset hxt
      have hvz : g v = z := Q.injOn (hmap hv) hzQ (hvx.trans hzx.symm)
      exact ⟨z, ⟨⟨hzS, v, hv, hvz⟩, hzQ⟩, hzx⟩
  simpa only [kL] using aar
theorem apP.qQr
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (h : apP e S K g a)
    (cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E)))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite) (hyG : Q y ∈ G.vertices)
    (hlocal : ∀ᶠ x in 𝓝 (Q y), x ∈ G.space ↔
      x ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E))) :
    (G.lJ.pZ.neighborSet ⟨Q y, hyG⟩).ncard = 1 := by
  obtain ⟨u, hu, acP⟩ := h.acri
    cW5 hs hs3 has ha2 hgi hSV hy Q hQ A hmap hA
  apply G.qUV hG hyG hu
  filter_upwards [hlocal, acP] with x hx hxg
  exact hx.trans hxg
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem acq4
    {X : Type*} [Qb X]
    (I B Q : Qa X V3)
    (hB : I.symm.trans B ∈ jz V3)
    (hQ : I.symm.trans Q ∈ jz V3)
    {y : X} (hyI : y ∈ I.source) (hyB : y ∈ B.source) (hyQ : y ∈ Q.source)
    (D : Set X) {z : V3} {r : ℝ} (hzy : z ≠ B y) (hr : 0 < r)
    (adi : (B '' (D ∩ B.source)) ∩ Metric.ball (B y) r =
      AffineMap.lineMap (B y) z '' Ico (0 : ℝ) (r / dist (B y) z))
    (hemb : Topology.IsEmbedding (AffineMap.lineMap (B y) z : ℝ → V3)) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (D ∩ Q.source)) ∩ U, x ≠ Q y →
        ∃ u v : V3, u ≠ x ∧ v ≠ x ∧
          segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ a in 𝓝 x, a ∈ Q '' (D ∩ Q.source) ↔
            a ∈ segment ℝ x u ∪ segment ℝ x v := by
  classical
  let C := (I.symm.trans B).symm.trans (I.symm.trans Q)
  have hC : C ∈ jz V3 :=
    (jz V3).trans ((jz V3).symm hB) hQ
  have hyC : B y ∈ C.source := by
    change (B y ∈ B.target ∧ B.symm (B y) ∈ I.source) ∧
      (I (B.symm (B y)) ∈ I.target ∧ I.symm (I (B.symm (B y))) ∈ Q.source)
    simpa only [B.left_inv hyB, I.left_inv hyI] using
      And.intro (And.intro (B.map_source hyB) hyI) (And.intro (I.map_source hyI) hyQ)
  have hCy : C (B y) = Q y := by
    change Q (I.symm (I (B.symm (B y)))) = Q y
    rw [B.left_inv hyB, I.left_inv hyI]
  have bB9 (x : V3) (hx : x ∈ C.target) : C.symm x = B (Q.symm x) := by
    change B (I.symm (I (Q.symm x))) = B (Q.symm x)
    rw [I.left_inv hx.1.2]
  have i2C (x : V3) (hx : x ∈ C.target) : Q.symm x ∈ B.source := by
    have hh := hx.2.2
    change I.symm (I (Q.symm x)) ∈ B.source at hh
    rwa [I.left_inv hx.1.2] at hh
  have lC (x : V3) (hx : x ∈ C.target) :
      x ∈ Q '' (D ∩ Q.source) ↔ C.symm x ∈ B '' (D ∩ B.source) := by
    constructor
    · rintro ⟨v, ⟨hvD, hvQ⟩, rfl⟩
      have hvB : v ∈ B.source := by simpa only [Q.left_inv hvQ] using i2C (Q v) hx
      exact ⟨v, ⟨hvD, hvB⟩, by rw [bB9 _ hx, Q.left_inv hvQ]⟩
    · rintro ⟨v, ⟨hvD, hvB⟩, hvx⟩
      have hv : v = Q.symm x := B.injOn hvB (i2C x hx) (hvx.trans (bB9 x hx))
      exact ⟨Q.symm x, ⟨hv ▸ hvD, Q.map_target hx.1.1⟩, Q.right_inv hx.1.1⟩
  obtain ⟨R, hR, hyR, bAm, hfR⟩ :=
    ((aTW V3 C).mp hC).1 (B y) hyC
  obtain ⟨δ, hδ, hδR⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hyR)
  have hd : 0 < dist (B y) z := dist_pos.mpr hzy.symm
  let c := min (r / dist (B y) z) (δ / dist (B y) z) / 2
  have hm : 0 < min (r / dist (B y) z) (δ / dist (B y) z) :=
    lt_min (div_pos hr hd) (div_pos hδ hd)
  have hc : 0 < c := half_pos hm
  have hcr : c < r / dist (B y) z := (half_lt_self hm).trans_le (min_le_left _ _)
  have hcδ : c < δ / dist (B y) z := (half_lt_self hm).trans_le (min_le_right _ _)
  let f : ℝ →ᴬ[ℝ] V3 := ContinuousAffineMap.lineMap (B y) z
  have hf (t : ℝ) : f t = AffineMap.lineMap (B y) z t := rfl
  have hf0 : f 0 = B y := by rw [hf, AffineMap.lineMap_apply_zero]
  have hdist (t : ℝ) (ht : 0 ≤ t) : dist (f t) (B y) = t * dist (B y) z := by
    simp only [hf, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht]
  have hIR : f '' Icc 0 c ⊆ R.space := by
    rintro _ ⟨t, ht, rfl⟩
    apply interior_subset
    apply hδR
    rw [Metric.mem_ball, hdist t ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 hd.le).trans_lt ((lt_div_iff₀ hd).mp hcδ)
  have hI := bNe hc f hemb.injective.injOn
  have hCI : c8 ℝ (C '' (f '' Icc 0 c)) (C '' {f 0, f c}) :=
    hI.aqT (hfR.afb hR) hIR (C.injOn.mono bAm)
  let V := Metric.ball (B y) (c * dist (B y) z)
  let U := C.target ∩ C.symm ⁻¹' V
  have hU : IsOpen U := C.symm.isOpen_inter_preimage Metric.isOpen_ball
  have hyU : Q y ∈ U := by
    refine ⟨hCy ▸ C.map_source hyC, ?_⟩
    change C.symm (Q y) ∈ V
    rw [← hCy, C.left_inv hyC]
    exact Metric.mem_ball_self (mul_pos hc hd)
  have hVr : V ⊆ Metric.ball (B y) r :=
    Metric.ball_subset_ball ((lt_div_iff₀ hd).mp hcr).le
  have kL (x : V3) (hx : x ∈ U) :
      x ∈ Q '' (D ∩ Q.source) ↔ x ∈ C '' (f '' Icc 0 c) := by
    rw [lC x hx.1]
    constructor
    · intro hxD
      obtain ⟨t, ht, htx⟩ := adi.subset ⟨hxD, hVr hx.2⟩
      have ht' : t < c := by
        have hh : dist (f t) (B y) < c * dist (B y) z := by
          rw [hf, htx]
          exact hx.2
        rw [hdist t ht.1] at hh
        exact (mul_lt_mul_iff_left₀ hd).mp hh
      exact ⟨C.symm x, ⟨t, ⟨ht.1, ht'.le⟩, htx⟩, C.right_inv hx.1⟩
    · rintro ⟨w, ⟨t, ht, rfl⟩, htx⟩
      have htα : t < r / dist (B y) z := ht.2.trans_lt hcr
      have wL : C.symm x = f t := by rw [← htx, C.left_inv (bAm (hIR ⟨t, ht, rfl⟩))]
      rw [wL]
      exact (adi.symm.subset ⟨t, ⟨ht.1, htα⟩, rfl⟩).1
  refine ⟨U, hU, hyU, fun _ hx => hx.1.1.1, ?_⟩
  intro x hx hxy
  have hxI : x ∈ C '' (f '' Icc 0 c) \ C '' {f 0, f c} := by
    refine ⟨(kL x hx.2).mp hx.1, ?_⟩
    rintro ⟨w, hw, hwx⟩
    rcases hw with rfl | rfl
    · exact hxy (hwx.symm.trans (by rw [hf0, hCy]))
    · have hh := hx.2.2
      change dist (C.symm x) (B y) < c * dist (B y) z at hh
      rw [← hwx, C.left_inv (bAm (hIR ⟨c, ⟨hc.le, le_rfl⟩, rfl⟩)),
        hdist c hc.le] at hh
      exact lt_irrefl _ hh
  obtain ⟨u, v, hu, hv, hinter, hlocal⟩ :=
    c8.kfp hCI hxI
  refine ⟨u, v, hu, hv, hinter, ?_⟩
  filter_upwards [hU.mem_nhds hx.2, hlocal] with a ha cC4
  exact (kL a ha).trans cC4
theorem apP.acq5
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hcover : ∀ y ∈ S, ∃ i, y ∈ (e i).source)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hyQ : y ∈ Q.source) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ Q.source)) ∩ U,
        x ≠ Q y → ∃ u v : V3, u ≠ x ∧ v ≠ x ∧
          segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ a in 𝓝 x,
            a ∈ Q '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ Q.source) ↔
              a ∈ segment ℝ x u ∪ segment ℝ x v := by
  obtain ⟨B, z, r, hB, hyB, hzy, hr, _, _, adi, hemb, _⟩ :=
    h.mCL hgi hSV hpq hwp hwq ht hy
  obtain ⟨i, hye⟩ := hcover y hy.1
  exact acq4 (e i) B Q (hB i) (hQ i) hye hyB hyQ
    (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E))) hzy hr adi hemb
theorem apP.acq6
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hcover : ∀ y ∈ S, ∃ i, y ∈ (e i).source)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ ({w, p, q} : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' ({w, p, q} : Set E))) ∩ U,
        x ≠ Q y → ∃ u v : V3, u ≠ x ∧ v ≠ x ∧
          segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ a in 𝓝 x,
            a ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' ({w, p, q} : Set E)) ↔
              a ∈ segment ℝ x u ∪ segment ℝ x v := by
  have acW : segment ℝ p q ⊆ convexHull ℝ ({w, p, q} : Set E) := by
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; exact Or.inr hx)
  have hyQ : y ∈ Q.source := by
    obtain ⟨x, hx, rfl⟩ := hy.2
    exact hmap (acW hx)
  obtain ⟨U, hU, hyU, hUQ, acP⟩ :=
    h.acq5 hcover hgi hSV hpq hwp hwq ht hy Q hQ hyQ
  have himage : convexHull ℝ (A '' ({w, p, q} : Set E)) =
      (Q ∘ g) '' convexHull ℝ ({w, p, q} : Set E) :=
    (A.toAffineMap.image_convexHull _).symm.trans (image_congr hA).symm
  have kL : Q '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ Q.source) =
      Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' ({w, p, q} : Set E)) := by
    ext x
    constructor
    · rintro ⟨z, ⟨⟨hzS, u, hu, huz⟩, hzQ⟩, hzx⟩
      exact ⟨⟨z, ⟨hzS, hzQ⟩, hzx⟩, himage.symm.subset
        ⟨u, hu, by change Q (g u) = x; rw [huz, hzx]⟩⟩
    · rintro ⟨⟨z, ⟨hzS, hzQ⟩, hzx⟩, hxt⟩
      obtain ⟨u, hu, hux⟩ := himage.subset hxt
      have huz : g u = z := Q.injOn (hmap hu) hzQ (hux.trans hzx.symm)
      exact ⟨z, ⟨⟨hzS, u, hu, huz⟩, hzQ⟩, hzx⟩
  exact ⟨U, hU, hyU, hUQ, by simpa only [kL] using acP⟩
private theorem acq7
    {E X : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (hgi : InjOn g K.space) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ g '' segment ℝ p q)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ ({w, p, q} : Set E))) :
    Q y ∉ intrinsicInterior ℝ (convexHull ℝ (A '' ({w, p, q} : Set E))) := by
  classical
  let s : Finset E := {w, p, q}
  let K₀ : SimplicialComplex ℝ E :=
    { faces := {a | a ∈ K.faces ∧ a ⊆ s}
      indep := fun ha => K.indep ha.1
      isRelLowerSet_faces := by
        intro a ha
        exact ⟨K.nonempty_of_mem_faces ha.1, fun b hba hb =>
          ⟨K.down_closed ha.1 hba hb, hba.trans ha.2⟩⟩
      inter_subset_convexHull := fun ha hb => K.inter_subset_convexHull ha.1 hb.1 }
  have hs : s ∈ K₀.faces := ⟨ht, Finset.Subset.rfl⟩
  have hKs : K₀.space = convexHull ℝ ({w, p, q} : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
      simpa only [s, Finset.coe_insert, Finset.coe_singleton] using convexHull_mono ha.2 hxa
    · simpa only [s, Finset.coe_insert, Finset.coe_singleton] using K₀.convexHull_subset_space hs
  have hK : convexHull ℝ ({w, p, q} : Set E) ⊆ K.space := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using K.convexHull_subset_space ht
  have hai : InjOn A K₀.space := by
    intro x hx z hz heq
    have hx' := hKs.subset hx
    have hz' := hKs.subset hz
    apply hgi (hK hx') (hK hz')
    exact Q.injOn (hmap hx') (hmap hz') ((hA hx').trans (heq.trans (hA hz').symm))
  have hf : K₀.n9 A := K₀.wY A
  let T := hf.afc hai
  have hsT : s.image A ∈ T.faces :=
    (hf.aNm hai (K₀.subset_space hs)).mpr hs
  have ha : ({p, q} : Finset E) ∈ K₀.faces :=
    K₀.down_closed hs (by simp [s]) (Finset.insert_nonempty _ _)
  have haT : ({p, q} : Finset E).image A ∈ T.faces :=
    (hf.aNm hai (K₀.subset_space ha)).mpr ha
  have hyA : Q y ∈ convexHull ℝ (({p, q} : Finset E).image A : Set V3) := by
    obtain ⟨z, hz, rfl⟩ := hy
    have hzK : z ∈ convexHull ℝ (({p, q} : Finset E) : Set E) := by
      simpa only [Finset.coe_pair, convexHull_pair] using hz
    rw [show Q (g z) = A z from hA (hKs.subset (K₀.convexHull_subset_space ha hzK)),
      Finset.coe_image, ← hf.image_convexHull ha]
    exact mem_image_of_mem A hzK
  intro aB5
  have acq8 : Q y ∈ intrinsicInterior ℝ (convexHull ℝ (s.image A : Set V3)) := by
    simpa only [Finset.coe_image, s, Finset.coe_insert, Finset.coe_singleton] using aB5
  have hsub := T.aIr hsT haT acq8 hyA
  have mVa : A w ∈ s.image A := Finset.mem_image.mpr ⟨w, by simp [s], rfl⟩
  obtain ⟨v, hv, hvw⟩ := Finset.mem_image.mp (hsub mVa)
  have hvw' : v = w := hai (K₀.subset_space ha hv) (K₀.subset_space hs (by simp [s])) hvw
  have gqp : w ∈ ({p, q} : Finset E) := hvw' ▸ hv
  simp only [Finset.mem_insert, Finset.mem_singleton, hwp, hwq, or_self] at gqp
theorem apP.qQs
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hcover : ∀ y ∈ S, ∃ i, y ∈ (e i).source)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ ({w, p, q} : Set E))) :
    ∃ U : Set V3, IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
          intrinsicInterior ℝ (convexHull ℝ (A '' ({w, p, q} : Set E)))) ∩ U,
        ∃ u v : V3, u ≠ x ∧ v ≠ x ∧ segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
          ∀ᶠ a in 𝓝 x,
            a ∈ Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' ({w, p, q} : Set E)) ↔
              a ∈ segment ℝ x u ∪ segment ℝ x v := by
  obtain ⟨U, hU, hyU, hUQ, acP⟩ :=
    h.acq6 hcover hgi hSV
      hpq hwp hwq ht hy Q hQ A hmap hA
  refine ⟨U, hU, hyU, hUQ, ?_⟩
  intro x hx
  apply acP x ⟨⟨hx.1.1, intrinsicInterior_subset hx.1.2⟩, hx.2⟩
  intro hxy
  exact acq7 hgi hwp hwq ht hy.2
    Q A hmap hA (hxy ▸ hx.1.2)
end PoincareMT.aY
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem acrf
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {s a : Finset E}
    (cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source) (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (h : apP e S K g a)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {y : X} (hy : y ∈ S ∩ (g '' convexHull ℝ (a : Set E))) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧
      (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E))) ∩ U,
        ∃ B ∈ L, x ∈ B := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ha2
  obtain ⟨w, hw, rfl⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨has, by rw [Finset.card_pair hpq, hs3]⟩
  have hwp : w ≠ p := fun he => hw (he.symm ▸ Finset.mem_insert_self _ _)
  have hwq : w ≠ q := fun he => hw (he.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  simp only [Finset.coe_insert, Finset.coe_singleton] at hmap hA ⊢
  have hy' : y ∈ S ∩ (g '' segment ℝ p q) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hy
  obtain ⟨U, L, hU, hyU, _, hL, hcover⟩ :=
    h.qQA cW5 hgi hSV hpq hwp hwq
      hs hy' Q hQ A hmap hA
  exact ⟨U, L, hU, hyU, hL, hcover⟩
theorem acre
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qi E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf₀ : e5 e f Source.space)
    (hfS : f '' Source.space = S) (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      (S ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e S K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (t : Finset V3) (T J P : SimplicialComplex ℝ V3) (Z : Set V3),
      t = s.image A ∧ t.card = 3 ∧ T.faces.Finite ∧ t ∈ T.faces ∧
      T.space = convexHull ℝ (t : Set V3) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ T.space ⊆ interior J.space ∧
      J.space ⊆ Q.target ∧ P.faces.Finite ∧
      P.space = Q '' (S ∩ Q.source) ∩ J.space ∧
      (∀ a ∈ P.faces, a.card ≤ 3) ∧ Disjoint P.space T.vertices ∧
      (∀ a ∈ T.faces, a.card = 2 → (P.space ∩ convexHull ℝ (a : Set V3)).Finite) ∧
      Z = (⋃ a ∈ T.faces, ⋃ (_ : a.card = 2), convexHull ℝ (a : Set V3)) ∪
        frontier J.space ∧ IsClosed Z ∧ frontier J.space ⊆ Z ∧
      (∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set V3),
        ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
          ∃ L : Finset (AffineSubspace ℝ V3),
            (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
            ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ B ∈ L, y ∈ B) := by
  classical
  have cW5 : ∀ y ∈ S, ∃ i, y ∈ (e i).source := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hfS.symm.subset hy
    obtain ⟨i, P, V, _, _, _, hxV, hVP, hPe, _⟩ := hf₀.coordinates ⟨x, hx⟩
    exact ⟨i, hPe (hVP (mem_image_of_mem Subtype.val hxV))⟩
  let K₀ : SimplicialComplex ℝ E :=
    { faces := {a | a ∈ K.faces ∧ a ⊆ s}
      indep := fun ha => K.indep ha.1
      isRelLowerSet_faces := by
        intro a ha
        exact ⟨K.nonempty_of_mem_faces ha.1, fun b hba hb =>
          ⟨K.down_closed ha.1 hba hb, hba.trans ha.2⟩⟩
      inter_subset_convexHull := fun ha hb => K.inter_subset_convexHull ha.1 hb.1 }
  have hK₀ : K₀.faces.Finite := s.powerset.finite_toSet.subset
    (fun _ ha => Finset.mem_powerset.mpr ha.2)
  have hs₀ : s ∈ K₀.faces := ⟨hs, Finset.Subset.rfl⟩
  have aw5 : K₀.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono ha.2 hxa
    · exact K₀.convexHull_subset_space hs₀
  have hAi : InjOn A K₀.space := by
    intro x hx y hy hxy
    have hx' := aw5.subset hx
    have hy' := aw5.subset hy
    apply hgi (K.convexHull_subset_space hs hx') (K.convexHull_subset_space hs hy')
    exact Q.injOn (hmap hx') (hmap hy') ((hA hx').trans (hxy.trans (hA hy').symm))
  have hf : K₀.n9 A := K₀.wY A
  let T := hf.afc hAi
  let t := s.image A
  have hT : T.faces.Finite := hf.apx hAi hK₀
  have ht : t ∈ T.faces := (hf.aNm hAi (K₀.subset_space hs₀)).mpr hs₀
  have ht3 : t.card = 3 := (Finset.card_image_iff.mpr (hAi.mono (K₀.subset_space hs₀))).trans hs3
  have hTs : T.space = convexHull ℝ (t : Set V3) := by
    rw [hf.akX hAi, aw5]
    dsimp only [t]
    rw [Finset.coe_image]
    exact hf.image_convexHull hs₀
  have hTQ : T.space ⊆ Q.target := by
    rw [hf.akX hAi, aw5]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hA hx]
    exact Q.map_source (hmap hx)
  obtain ⟨J, hJ, hcv, hTJ, hJQ⟩ :=
    (T.adC hT).qPa
      (hTs.symm ▸ convex_convexHull ℝ (t : Set V3)) Q.open_target hTQ
  obtain ⟨P, hP, dun, _, hPc, _⟩ := hf₀.ne8 (by simp)
    Source axH Q hQ J hJ hJQ
  have hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space := by
    simpa only [hfS] using dun
  have aar (a : Finset E) (ha : a ∈ K₀.faces) :
      Q '' (S ∩ Q.source) ∩ convexHull ℝ (a.image A : Set V3) =
        Q '' (S ∩ (g '' convexHull ℝ (a : Set E))) := by
    have has : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (s : Set E) := convexHull_mono ha.2
    rw [Finset.coe_image, ← hf.image_convexHull ha]
    ext x
    constructor
    · rintro ⟨⟨y, ⟨hyS, hyQ⟩, hyx⟩, u, hu, hux⟩
      have huy : g u = y := Q.injOn (hmap (has hu)) hyQ
        ((hA (has hu)).trans (hux.trans hyx.symm))
      exact ⟨y, ⟨hyS, u, hu, huy⟩, hyx⟩
    · rintro ⟨y, ⟨hyS, u, hu, huy⟩, hyx⟩
      exact ⟨⟨y, ⟨hyS, huy ▸ hmap (has hu)⟩, hyx⟩,
        u, hu, (hA (has hu)).symm.trans (by change Q (g u) = x; rw [huy, hyx])⟩
  have hPv : Disjoint P.space T.vertices := by
    apply disjoint_left.mpr
    intro x hxP hxT
    rw [hf.aTS hAi] at hxT
    obtain ⟨v, hv, rfl⟩ := hxT
    have hvK : v ∈ K.vertices := hv.1
    have f4l : v ∈ convexHull ℝ (s : Set E) :=
      aw5.subset (K₀.vertices_subset_space hv)
    obtain ⟨y, ⟨hyS, hyQ⟩, hyA⟩ := (hPs.subset hxP).1
    have iNw : y = g v := Q.injOn hyQ (hmap f4l)
      (hyA.trans (hA f4l).symm)
    exact disjoint_left.mp hSV (iNw ▸ hyS) (mem_image_of_mem g hvK)
  have mFW (a : Finset V3) (ha : a ∈ T.faces) (ha2 : a.card = 2) :
      (P.space ∩ convexHull ℝ (a : Set V3)).Finite := by
    rw [hf.aq0 hAi] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hb2 : b.card = 2 := by
      rwa [Finset.card_image_iff.mpr (hAi.mono (K₀.subset_space hb))] at ha2
    apply ((alO b hb.1 hb.2 hb2).image Q).subset
    intro x hx
    exact (aar b hb).subset ⟨(hPs.subset hx.1).1, hx.2⟩
  let B : Set V3 := ⋃ a ∈ T.faces, ⋃ (_ : a.card = 2), convexHull ℝ (a : Set V3)
  have hBc : IsClosed B := by
    apply hT.isClosed_biUnion
    intro a _
    exact isClosed_iUnion_of_finite (fun _ => (a.finite_toSet.isCompact_convexHull ℝ).isClosed)
  let Z := B ∪ frontier J.space
  refine ⟨t, T, J, P, Z, rfl, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
    hP, hPs, hPc, hPv, mFW, rfl, hBc.union isClosed_frontier, subset_union_right, ?_⟩
  rintro x ⟨⟨hxP, hxZ⟩, hxt⟩
  have hxB : x ∈ B := hxZ.resolve_right (fun ag8 => ag8.2 (hTJ (hTs.symm.subset hxt)))
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxB
  obtain ⟨ha2, hxa⟩ := mem_iUnion.mp hxa
  rw [hf.aq0 hAi] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hb2 : b.card = 2 := by
    rwa [Finset.card_image_iff.mpr (hAi.mono (K₀.subset_space hb))] at ha2
  obtain ⟨y, hy, hyx⟩ := (aar b hb).subset ⟨(hPs.subset hxP).1, hxa⟩
  obtain ⟨U, L, hU, hyU, hL, hcover⟩ := acrf
    cW5 hs hs3 hb.2 hb2 (k9 b hb.1 hb.2 hb2) hgi hSV Q hQ A hmap hA hy
  refine ⟨U, hU, hyx ▸ hyU, L, hL, ?_⟩
  rintro z ⟨⟨hzP, hzt⟩, hzU⟩
  apply hcover z ⟨⟨(hPs.subset hzP).1, ?_⟩, hzU⟩
  simpa only [t, Finset.coe_image] using hzt
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.rei (P : uY e R j)
    (he : j3 e R)
    (fwO : ∀ v : ℝ, 0 < v → v ≤ 1 →
      IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))))
    (F : E → X) (hF : e5 e F (Q ×ˢ I))
    (hFi : InjOn F (Q ×ˢ I)) (cW : MapsTo F (Q ×ˢ I) (frontier R))
    (hcenter : ∀ z ∈ Q, F (z, 0) = j z)
    (duP : IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (F '' (Q ×ˢ Ioo (-1 : ℝ) 1)))) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P' : uY e R j,
      P'.map '' (D ×ˢ I) ⊆ P.map '' (D ×ˢ I) ∧
      (∀ z ∈ Q, ∀ t ∈ I, P'.map (z, t) = F (z, a * t)) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P'.map '' (D ×ˢ Ioo (-v) v))) := by
  obtain ⟨a, q, ha, a8q, hq, hqi, hqm, hqc, _, wL, hqo⟩ :=
    P.ab0r he
      (fwO (1 / 2) (by norm_num) (by norm_num)) F hF hFi cW hcenter duP
  obtain ⟨f, hf, hfi, hfm, hfb, hfl, hfc, hfo⟩ :=
    ach3 ha q hq hqi hqm hqc hqo
  have eY2 : MapsTo f (D ×ˢ I) (D ×ˢ I) :=
    fun z hz => ⟨(hfm hz).1, Ioo_subset_Icc_self (hfm hz).2⟩
  obtain ⟨K, hK, hKS⟩ := gYT
  have am5 : e5 e (P.map ∘ f) (D ×ˢ I) := by
    have hfK : fF f K.space := hKS.symm ▸ hf
    have h := P.polyhedral.afH K hK hfK
      (fun z hz => eY2 (hKS.subset hz))
    exact hKS ▸ h
  have hinj : InjOn (P.map ∘ f) (D ×ˢ I) := fun z hz w hw hzw =>
    hfi hz hw (P.injective (eY2 hz) (eY2 hw) hzw)
  let : CompactSpace (D ×ˢ I : Set E) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  let P' : uY e R j := {
    map := P.map ∘ f
    polyhedral := am5
    injective := hinj
    embedding := am5.continuousOn.domRestrict.isClosedEmbedding
      (fun z w hzw => Subtype.ext (hinj z.property w.property hzw))
    inside := P.inside.comp eY2
    central := by
      intro z hz
      change P.map (f (z, 0)) = j z
      rw [hfc z hz]
      exact P.central z hz
    proper := fun z hz => (P.proper (f z) (eY2 hz)).trans (hfb z hz) }
  refine ⟨a, ha, a8q, P', ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f z, eY2 hz, rfl⟩
  · intro z hz t ht
    change P.map (f (z, t)) = F (z, a * t)
    rw [hfl z hz t ht]
    apply wL (z, a * t)
    exact ⟨hz, by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · intro v hv cbM
    have himage : f '' (D ×ˢ Ioo (-v) v) ⊆ D ×ˢ Ioo (-1 : ℝ) 1 := by
      rintro _ ⟨z, hz, rfl⟩
      apply hfm
      exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hopen := P.qLS (fwO 1 zero_lt_one le_rfl)
      himage (hfo v hv cbM)
    change IsOpen ((Subtype.val : R → X) ⁻¹' ((P.map ∘ f) '' (D ×ˢ Ioo (-v) v)))
    rw [Set.image_comp]
    exact hopen
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem ach4 (P : uY e R j)
    {a : ℝ} (ha : 0 < a) :
    InjOn (P.map ∘ cMZ a) (D ×ˢ Icc 0 (a / 2)) := by
  intro z hz w hw heq
  have hzc := fx7 ha hz
  have hwc := fx7 ha hw
  have hzI : cMZ a z ∈ D ×ˢ I :=
    ⟨hzc.1, by linarith [hzc.2.1], by linarith [hzc.2.2]⟩
  have hwI : cMZ a w ∈ D ×ˢ I :=
    ⟨hwc.1, by linarith [hwc.2.1], by linarith [hwc.2.2]⟩
  have hc := P.injective hzI hwI heq
  rw [dJ3, dJ3] at hc
  have hf := congrArg (fun x : E => x.1) hc
  change z.1 = w.1 at hf
  have ht : z.2 / a = w.2 / a := congrArg (fun x : E => x.2) hc
  exact Prod.ext hf ((div_left_inj' ha.ne').mp ht)
theorem ach5 (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) :
    InjOn (P.map ∘ cM0 a p) (D ×ˢ Icc (p - a / 2) p) := by
  intro z hz w hw heq
  have hzc := fx8 ha hz
  have hwc := fx8 ha hw
  have hzI : cM0 a p z ∈ D ×ˢ I :=
    ⟨hzc.1, by linarith [hzc.2.1], by linarith [hzc.2.2]⟩
  have hwI : cM0 a p w ∈ D ×ˢ I :=
    ⟨hwc.1, by linarith [hwc.2.1], by linarith [hwc.2.2]⟩
  have hc := P.injective hzI hwI heq
  rw [dJ4, dJ4] at hc
  have hf := congrArg (fun x : E => x.1) hc
  change z.1 = w.1 at hf
  have ht : (z.2 - p) / a = (w.2 - p) / a := congrArg (fun x : E => x.2) hc
  have htime := (div_left_inj' ha.ne').mp ht
  exact Prod.ext hf (by linarith)
theorem rwN (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) {z w : E}
    (hz : z ∈ D ×ˢ Icc 0 (a / 2)) (hw : w ∈ D ×ˢ Icc (p - a / 2) p) :
    P.map (cMZ a z) = P.map (cM0 a p w) ↔
      z.1 = w.1 ∧ z.2 = 0 ∧ w.2 = p := by
  constructor
  · intro heq
    have hzc := fx7 ha hz
    have hwc := fx8 ha hw
    have hzI : cMZ a z ∈ D ×ˢ I :=
      ⟨hzc.1, by linarith [hzc.2.1], by linarith [hzc.2.2]⟩
    have hwI : cM0 a p w ∈ D ×ˢ I :=
      ⟨hwc.1, by linarith [hwc.2.1], by linarith [hwc.2.2]⟩
    have hc := P.injective hzI hwI heq
    rw [dJ3, dJ4] at hc
    have hf := congrArg (fun x : E => x.1) hc
    change z.1 = w.1 at hf
    have ht : z.2 / a = (w.2 - p) / a := congrArg (fun x : E => x.2) hc
    have htime := (div_left_inj' ha.ne').mp ht
    exact ⟨hf, by linarith [hz.2.1, hw.2.2], by linarith [hz.2.1, hw.2.2]⟩
  · rintro ⟨hf, hz0, hwp⟩
    rw [dJ3, dJ4, hz0, hwp,
      sub_self, zero_div, hf]
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "ends" => ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem gQL (P : uY e R j) :
    Nonempty (adW e P.wR
      ((P.map '' (Q ×ˢ I)) ∪ P.agy)) := by
  let C := D ×ˢ I
  let B := (Q ×ˢ I) ∪ (D ×ˢ ends)
  have hpair : c8 (V2 × ℝ) C B :=
    (arl (ι := Fin 2)).prod
      (aa2 (show -(1 / 2 : ℝ) < 1 / 2 by norm_num))
  let c : (V2 × ℝ) ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨H, hH, fq⟩ := hpair.aXz c
  obtain ⟨f, hf, hfeq⟩ := hH.symm
  have kL : C ⊆ D ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfi (x : closedBall (0 : V3) 1) : f x = (H.symm x : V2 × ℝ) :=
    (hfeq x).symm
  have hmap : MapsTo f (closedBall (0 : V3) 1) C := by
    intro x hx
    rw [hfi ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  obtain ⟨K, hK, hKs, q7⟩ := hf
  have hPL : e5 e (P.map ∘ f) (closedBall (0 : V3) 1) := by
    rw [← hKs]
    exact P.polyhedral.afH K hK
      ⟨K, hK, rfl, q7⟩ (fun x hx => kL (hmap (hKs.subset hx)))
  have hPi : InjOn P.map C := P.injective.mono kL
  let : CompactSpace C := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  let HC : C ≃ₜ P.map '' C := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn P.map C hPi)
    ((P.polyhedral.continuousOn.mono kL).domRestrict.subtype_mk _)
  have a8c : P.map '' B = (P.map '' (Q ×ˢ I)) ∪ P.agy := image_union _ _ _
  refine ⟨{
    aoY := a8c ▸ image_mono hpair.1
    parametrization := H.symm.trans HC
    map := P.map ∘ f
    map_eq := fun x => congrArg P.map (hfi x)
    afd := hPL
    aBy := ?_
  }⟩
  intro x
  change P.map (H.symm x) ∈ (P.map '' (Q ×ˢ I)) ∪ P.agy ↔ (x : V3) ∈ sphere 0 1
  rw [← a8c]
  have hmem : P.map (H.symm x) ∈ P.map '' B ↔ (H.symm x : V2 × ℝ) ∈ B := by
    constructor
    · rintro ⟨y, hy, heq⟩
      exact hPi (hpair.1 hy) (H.symm x).property heq ▸ hy
    · exact fun hx => ⟨H.symm x, hx, rfl⟩
  rw [hmem, fq, H.apply_symm_apply, frontier_closedBall _ one_ne_zero]
omit [T2Space X] in
theorem f5J (P : uY e R j) :
    P.wR ∩ frontier R = P.map '' (Q ×ˢ I) := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, cW⟩
    have aP5 : z ∈ D ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    exact ⟨z, ⟨(P.proper z aP5).mp cW, hz.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzD : z.1 ∈ D := sphere_subset_closedBall hz.1
    refine ⟨⟨z, ⟨hzD, hz.2⟩, rfl⟩, ?_⟩
    exact (P.proper z ⟨hzD, by linarith [hz.2.1], by linarith [hz.2.2]⟩).mpr hz.1
theorem kbV (P : uY e R j) :
    frontier P.wR = (P.map '' (Q ×ˢ I)) ∪ P.agy := by
  obtain ⟨b⟩ := P.gQL
  exact b.frontier_eq
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem cEk (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s) :
    T.ad3 s ⊆ (T.ambient.jZ p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  intro x hx
  obtain ⟨t, ht, hst, hxt⟩ := T.ambient.m1A hx.1
  exact (T.ambient.jZ p).convexHull_subset_space
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩ hxt
open Classical in
theorem m1z (p : (T.marked 2).vertices) :
    Qf (T.height p) (T.ambient.jZ p).space := by
  have ab8 : T.ambient.jZ p ≤ T.ambient := fun _ ht => ht.1
  have hgc : Qf (fun x => (T.inverse x : X))
      (T.ambient.jZ p).space :=
    continuous_subtype_val.comp_continuousOn
      (T.b6b.mono (SimplicialComplex.zV ab8))
  exact continuousOn_const.mul
    (((T.chart (T.aS5 p)).continuousOn.comp hgc (T.bKr p)).snd)
theorem dZP (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s) :
    Qf (T.height p) (T.ad3 s) :=
  (T.m1z p).mono (T.cEk p hps)
theorem cpQ (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s)
    {x : T.index → ℝ × V3} (hx : x ∈ T.ad3 s) :
    T.height p x = 0 ↔ x ∈ (T.marked 2).space :=
  T.height_eq_zero_iff p (T.cEk p hps hx) hx.2
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem e3Y (p : (T.marked 2).vertices)
    {s : Finset (T.index → ℝ × V3)} (hps : (p : T.index → ℝ × V3) ∈ s)
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2) :
    c8 (ℝ × ℝ) (T.ad3 s) (T.ak6 s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  let N := T.ambient.m6 s
  let Q := (N.link (s.centroid ℝ id)).space
  let H := T.chart (T.aS5 p)
  have hpair : c8 (ℝ × ℝ) N.space Q :=
    T.m1y hs hscard
  have hQN : Q ⊆ N.space := hpair.1
  have hNK : N.space ⊆ T.ambient.space :=
    (SimplicialComplex.zV (T.ambient.bbp s)).trans
      T.ambient.azA.aaN.subset
  have acGv : N.space ⊆ (T.aiQ p).space :=
    SimplicialComplex.zV (T.ambient.a04
      (Finset.singleton_subset_iff.mpr hps))
  have hNS : MapsTo (fun x => (T.inverse x : X)) N.space H.source :=
    fun _ hx => (T.dhH p).2.2.2.1 (acGv hx)
  by_cases hsB : s ∈ (T.marked 1).faces
  · let L := (T.marked 1).m6 s
    have hpB : (T.inverse p : X) ∈ frontier R :=
      (T.c50 (T.ambient.subset_space (T.arG 2 hs) hps)).mpr
        ((T.marked 1).subset_space hsB hps)
    have bb5 : s ∈ (T.ambient.jZ p).faces := by
      refine ⟨T.arG 2 hs, ?_⟩
      simpa only [Finset.insert_eq_of_mem hps] using (T.arG 2 hs)
    have hpH : (T.inverse p : X) ∈ H.source :=
      T.bKr p ((T.ambient.jZ p).subset_space bb5 hps)
    have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases T.duS (T.aS5 p) with ⟨lU, _⟩ | ⟨kF, _⟩
      · exact False.elim (hpB.2 (lU hpH))
      · exact kF
    let ell : C3 →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have cW := H.aN7 ell.toContinuousAffineMap hell kF
    obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hW, iXo⟩ :=
      T.rwh hs hsB hscard
    have hne : t.centroid ℝ id ≠ v.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 1).faces) = ⟨v, hv⟩ :=
        (T.marked 1).aGt he
      exact htv (congrArg Subtype.val heq)
    have hNB : N.space ∩ (T.marked 1).space = L.space :=
      T.ambient.aQO (T.marked 1) (T.arG 1) s
    have hzero : N.space ∩ {x | ell (H (T.inverse x)) = 0} = L.space := by
      calc
        N.space ∩ {x | ell (H (T.inverse x)) = 0} = N.space ∩ (T.marked 1).space := by
          ext x
          exact and_congr_right (fun hx => (cW.apply_mem_iff (hNS hx)).trans
            (T.c50 (hNK hx)))
        _ = L.space := hNB
    have ace : (L.link (s.centroid ℝ id)).space = L.space ∩ Q :=
      SimplicialComplex.cEv N L
        (T.ambient.bG0 (T.marked 1) (T.arG 1) s)
        (s.centroid ℝ id) ((T.marked 1).bpt hsB)
    have ajO : Q ∩ {x | ell (H (T.inverse x)) = 0} =
        {t.centroid ℝ id, v.centroid ℝ id} := by
      calc
        Q ∩ {x | ell (H (T.inverse x)) = 0} = L.space ∩ Q := by
          ext x
          exact ⟨fun hx => ⟨hzero.subset ⟨hQN hx.1, hx.2⟩, hx.1⟩,
            fun hx => ⟨hx.2, (hzero.symm.subset hx.1).2⟩⟩
        _ = {t.centroid ℝ id, v.centroid ℝ id} := ace.symm.trans iXo
    have htz : ∀ x ∈ t, ell (H (T.inverse x)) = 0 := by
      intro x hx
      have bcP : t ∈ (T.ambient.jZ p).faces := by
        refine ⟨T.arG 1 ht, ?_⟩
        simpa only [Finset.insert_eq_of_mem (hst hps)] using (T.arG 1 ht)
      have hxH := T.bKr p ((T.ambient.jZ p).subset_space bcP hx)
      exact (cW.apply_mem_iff hxH).mpr
        ((T.c50 (T.ambient.subset_space (T.arG 1 ht) hx)).mpr
          ((T.marked 1).subset_space ht hx))
    obtain ⟨u, _, w, _, _, _, _, _, huQ, hwQ, hun, hwp⟩ :=
      T.gbu p hps hs hscard (T.arG 1 ht) htc hst
        ell.toContinuousAffineMap.toAffineMap hell htz
    have hgc : Qf (fun x => (T.inverse x : X)) N.space :=
      continuous_subtype_val.comp_continuousOn (T.b6b.mono hNK)
    have ahw := hpair.eiy (fun x => ell (H (T.inverse x)))
      (ell.continuous.comp_continuousOn (H.continuousOn.comp hgc hNS))
      hW hne hzero ajO ⟨u.centroid ℝ id, huQ, hun⟩ ⟨w.centroid ℝ id, hwQ, hwp⟩
    have o7 : N.space ∩ {x | 0 ≤ ell (H (T.inverse x))} = T.ad3 s := by
      ext x
      exact and_congr_right (fun hx => (kF _ (hNS hx)).symm.trans
        (T.ejJ (hNK hx)))
    have lW : L.space ∪ (Q ∩ {x | 0 ≤ ell (H (T.inverse x))}) =
        T.ak6 s := by
      change L.space ∪ (Q ∩ {x | 0 ≤ ell (H (T.inverse x))}) =
        (Q ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space)
      rw [hNB]
      have hR (x : T.index → ℝ × V3) (hx : x ∈ Q) :
          0 ≤ ell (H (T.inverse x)) ↔ x ∈ (T.marked 0).space :=
        (kF _ (hNS (hQN hx))).symm.trans (T.ejJ (hNK (hQN hx)))
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · exact Or.inl ⟨hx.1, (hR x hx.1).mp hx.2⟩
      · rintro (hx | hx)
        · exact Or.inr ⟨hx.1, (hR x hx.1).mpr hx.2⟩
        · exact Or.inl hx
    rw [o7, lW] at ahw
    exact ahw.2
  · have bYT := T.acgP hs hsB
    have hNR : N.space ⊆ (T.marked 0).space :=
      fun _ hx => (T.ejJ (hNK hx)).mp (interior_subset (bYT hx))
    have hQR : Q ⊆ (T.marked 0).space := hQN.trans hNR
    have hNB : N.space ∩ (T.marked 1).space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ((T.c50 (hNK hx.1)).mpr hx.2).2 (bYT hx.1)
    have o7 : T.ad3 s = N.space := inter_eq_left.mpr hNR
    have lW : T.ak6 s = Q := by
      change (Q ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) = Q
      rw [inter_eq_left.mpr hQR, hNB, union_empty]
    rw [o7, lW]
    exact hpair
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem rnY (P : uY e R j) :
    frontier R ∩ P.acw =
      P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  have kL : D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ D ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    exact ⟨z, ⟨(P.proper z (kL hz)).mp hy, hz.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzD : z ∈ D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
      ⟨sphere_subset_closedBall hz.1, hz.2⟩
    exact ⟨(P.proper z (kL hzD)).mpr hz.1, z, hzD, rfl⟩
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY.ash
theorem acDX
    {X ι : Type*} [Qb X] [Finite ι]
    {S : Set X} (hS : IsConnected S) (U : ι → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hcover : S ⊆ ⋃ i, U i)
    (kO : ∀ i j, i ≠ j → Disjoint S (U i ∩ U j)) :
    ∃! i, S ⊆ U i := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
  have hSi : S ⊆ U i := by
    intro y hy
    by_contra hyi
    let V : Set X := ⋃ j : {j : ι // j ≠ i}, U j.val
    have hV : IsClosed V := isClosed_iUnion_of_finite (fun j ↦ hclosed j.val)
    have asK : S ⊆ U i ∪ V := by
      intro z hz
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (hcover hz)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hzj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hzj⟩)
    have hyV := (asK hy).resolve_left hyi
    obtain ⟨z, hzS, hzi, hzV⟩ := (isPreconnected_closed_iff.mp hS.isPreconnected)
      (U i) V (hclosed i) hV asK ⟨x, hx, hxi⟩ ⟨y, hy, hyV⟩
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzV
    exact Set.disjoint_left.mp (kO i j.val j.property.symm) hzS ⟨hzi, hzj⟩
  refine ⟨i, hSi, ?_⟩
  intro j hSj
  by_contra hji
  exact Set.disjoint_left.mp (kO j i hji) hx ⟨hSj hx, hSi hx⟩
theorem acDY
    {X Y ι : Type*} [Qb X] [Qb Y] [Finite ι]
    {S : Set X} (hS : IsConnected S) {f : X → Y} (hf : Qf f S)
    (U : ι → Set Y) {q marks : Set Y} (hclosed : ∀ i, IsClosed (U i))
    (hcover : (⋃ i, U i) = q) (himage : f '' S ⊆ q)
    (hinter : ∀ i j, i ≠ j → U i ∩ U j ⊆ marks)
    (kO : Disjoint (f '' S) marks) :
    ∃! i, f '' S ⊆ U i := by
  apply acDX (hS.image f hf) U hclosed
    (himage.trans hcover.symm.subset)
  intro i j hij
  exact kO.mono_right (hinter i j hij)
variable {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
theorem cjz.rC5
    {d q : Set E} {marks : Fin 4 → E} (C : cjz d q marks) :
    (⋃ i, C.rim i) = q := by
  apply Eq.trans ?_ C.rDG
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro ((h | h) | (h | h))
    · exact mem_iUnion.mpr ⟨0, h⟩
    · exact mem_iUnion.mpr ⟨1, h⟩
    · exact mem_iUnion.mpr ⟨2, h⟩
    · exact mem_iUnion.mpr ⟨3, h⟩
theorem cjz.acDZ
    {d q : Set E} {marks : Fin 4 → E} (C : cjz d q marks)
    {i j : Fin 4} (hij : i ≠ j) : C.rim i ∩ C.rim j ⊆ range marks := by
  have hcases : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  intro x hx
  rcases hcases with hnext | a7r | aeH
  · rw [hnext, C.nhL] at hx
    exact ⟨C.order (i + 1), (show x = marks (C.order (i + 1)) from hx).symm⟩
  · exact (Set.disjoint_left.mp (C.ng9 i) hx.1 (a7r ▸ hx.2)).elim
  · have heq := (C.nhL j).subset ⟨hx.2, aeH ▸ hx.1⟩
    exact ⟨C.order (j + 1), (show x = marks (C.order (j + 1)) from heq).symm⟩
theorem cjz.acD0
    {X : Type*} [Qb X] {d q : Set E} {marks : Fin 4 → E}
    (C : cjz d q marks)
    {S : Set X} (hS : IsConnected S) {f : X → E} (hf : Qf f S)
    (himage : f '' S ⊆ q) (kO : Disjoint (f '' S) (range marks)) :
    ∃! i : Fin 4, f '' S ⊆ C.rim i :=
  acDY hS hf C.rim
    (fun i ↦ (C.d0P i).isCompact.isClosed) C.rC5 himage
    (fun _ _ hij ↦ C.acDZ hij) kO
open Classical PreAbstractSimplicialComplex.afK
variable [Qi E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  [Fintype (ayD K P D)]
  (B : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val))
  (h : aDK K P D → E → ℝ)
noncomputable def c6d : Set (E × (aDK K P D → ℝ)) :=
  ⋃ s : ayD K P D, ⋃ j : Fin 2,
    a1b h (s, j) '' buD K (aGU K P k9 s.val)
      ((B s).ends 0) ((B s).ends 1)
theorem acD1
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {S : Set (E × (aDK K P D → ℝ))}
    (hS : S ⊆ bNO K P D hD k9 B h)
    (kO : Disjoint S (c6d K P D k9 B h)) :
    Disjoint (Prod.fst '' S) (ekg K P D k9 B) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p, hp, rfl⟩ hx
  obtain ⟨s, hs⟩ := mem_iUnion.mp hx
  have bix : p.1 ∈ buD K (aGU K P k9 s.val)
      ((B s).ends 0) ((B s).ends 1) := by
    rcases hs with hs | hs
    · have hs' : p.1 = aK5 K (aGU K P k9 s.val)
        ((B s).ends 0) := hs
      rw [hs']
      exact left_mem_segment ℝ _ _
    · have hs' : p.1 = aK5 K (aGU K P k9 s.val)
        ((B s).ends 1) := hs
      rw [hs']
      exact right_mem_segment ℝ _ _
  have hpair := (rC9 K P D hD k9 B h hbound s bix).subset
    ⟨hS hp, rfl⟩
  have hcopy : p ∈ c6d K P D k9 B h := by
    rcases hpair with hp0 | hp1
    · exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨0, p.1, bix, hp0.symm⟩⟩
    · exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨1, p.1, bix, hp1.symm⟩⟩
  exact Set.disjoint_left.mp kO hp hcopy
theorem acD2
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (marks : Fin 4 → E)
    (hmarks : range marks = ekg K P D k9 B)
    (C : cjz
      (K.aaB.aH1 (aT4 K P hP))
      (K.aaB.bez (aT4 K P hP)) marks)
    {S : Set (E × (aDK K P D → ℝ))}
    (hS : IsConnected S) (o7 : S ⊆ bNO K P D hD k9 B h)
    (kO : Disjoint S (c6d K P D k9 B h))
    (himage : Prod.fst '' S ⊆
      K.aaB.bez (aT4 K P hP)) :
    ∃! i : Fin 4, Prod.fst '' S ⊆ C.rim i := by
  apply C.acD0 hS continuous_fst.continuousOn himage
  rw [hmarks]
  exact acD1 K P D hD k9 B h hbound o7 kO
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : P2 → ℝ) ⁻¹' ({0} : Set ℝ))
theorem acfT {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c d : ℝ} (hd : d < 32)
    (hreg : ∀ (x : ℝ) (j : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (j : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (j : ℝ)) = m * (y - x))
    (k : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {u v : P2} (huv : u.1 < v.1) {B : Set P2}
    (aqI : ({u, v} : Set P2) = {aEi r (c + 32 * (k : ℝ)) a,
      aEi r (c + 32 * (k : ℝ)) b})
    (hball : c8 P2 B
      ((aEi r (c + 32 * (k : ℝ)) '' Icc a b) ∪ segment ℝ u v))
    (sW : B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d)
    (cpN : B ∩ Z = segment ℝ u v)
    (oL : B ∩ (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) =
      aEi r (c + 32 * (k : ℝ)) '' Icc a b)
    (hbase : (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) ∩
      segment ℝ u v = {u, v}) :
    let Q (j : ℤ) := aEi r (c + 32 * (j : ℝ))
    ∃ (ε : ℝ) (D D' : Set P2) (H J : I → P2 ≃ₜ P2)
        (F Fi G Gi : (ℝ × P2) → P2),
      0 < ε ∧ d + 2 * ε < 32 ∧
      c8 P2 D (frontier D) ∧ c8 P2 D' (frontier D') ∧
      D ∪ D' ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε) ∧
      H 0 = Homeomorph.refl P2 ∧ J 0 = Homeomorph.refl P2 ∧
      Continuous (fun z : I × P2 => H z.1 z.2) ∧
      Continuous (fun z : I × P2 => (H z.1).symm z.2) ∧
      Continuous (fun z : I × P2 => J z.1 z.2) ∧
      Continuous (fun z : I × P2 => (J z.1).symm z.2) ∧
      (∀ t : I, ∀ x : P2, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ x : P2, x ∉ interior D' → J t x = x) ∧
      (∀ t : I, ∀ (j : ℤ), j ≠ k → ∀ s ∈ Icc (0 : ℝ) 1,
        H t (Q j s) = Q j s ∧ J t (Q j s) = Q j s) ∧
      {x ∈ Icc (0 : ℝ) 1 | (J 1 (H 1 (Q k x))).2 = 0} =
        {x ∈ Icc (0 : ℝ) 1 | (Q k x).2 = 0} \ {a, b} ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (J 1 (H 1 (Q k x))).2 = 0 →
        ∃ η : ℝ, 0 < η ∧ ∀ t : I, ∀ y ∈ Icc (0 : ℝ) 1,
          |y - x| < η → J t (H 1 (Q k y)) = Q k y) ∧
      (∀ t : I, ∀ x : P2, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : P2, Fi ((t : ℝ), x) = (H t).symm x) ∧
      (∀ t : I, ∀ x : P2, G ((t : ℝ), x) = J t x) ∧
      (∀ t : I, ∀ x : P2, Gi ((t : ℝ), x) = (J t).symm x) ∧
      (∀ K : SimplicialComplex ℝ P2, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF G (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Gi (Icc (0 : ℝ) 1 ×ˢ K.space)) ∧
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0} =
        {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)} \ {a, b} ∧
      (∀ j : ℤ, ∀ x ∈ Icc (0 : ℝ) 1, (J 1 (H 1 (Q j x))).2 = 0 →
        ∃ u v m : ℝ, 0 ≤ u ∧ u < x ∧ x < v ∧ v ≤ 1 ∧ m ≠ 0 ∧
          ∀ y ∈ Icc u v, (J 1 (H 1 (Q j y))).2 = m * (y - x)) ∧
      ({x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.Finite →
        {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.Finite ∧
        {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.ncard + 2 =
          {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.ncard ∧
        {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.ncard <
          {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.ncard) := by
  let Q (j : ℤ) := aEi r (c + 32 * (j : ℝ))
  have akv := ncY hr (c + 32 * (k : ℝ))
  have hqi := ncX hi (c + 32 * (k : ℝ))
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have acW : segment ℝ u v = segment ℝ (Q k a) (Q k b) := by
    rw [← convexHull_pair, aqI, convexHull_pair]
  obtain ⟨hqa, hqb, mo⟩ := rvU hqi ha hab hb aqI
    (fun _ hx => hball.1 (Or.inl hx)) (fun _ hx => (sW hx).2.1) cpN
    (fun _ hx => mem_iUnion.mpr ⟨k, hx⟩) hbase
  have j6 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hz : (Q k x).2 = 0) :
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (Q k y).2 = m * (y - x) := by
    exact hreg x k hx (sub_eq_zero.mp hz)
  obtain ⟨ε, D, H, F, Fi, hε, oT, hD, hDU, hzero, hc, hci, hfix, rv5,
    hflat, hF, hFi, hPL⟩ := acga hr hi aXZ hd hreg k
      ha hab hb huv aqI hball sW cpN oL hbase
  let q : ℝ → P2 := fun x => H 1 (Q k x)
  have hq : fF q (Icc 0 1) :=
    acf2 akv H F (fun K hK => (hPL K hK).1) hF 1
  have cMi : InjOn q (Icc 0 1) := fun x hx y hy he => hqi hx hy ((H 1).injective he)
  have nT : ∀ x ∈ Icc (0 : ℝ) 1 \ Ioo a b, q x = Q k x := by
    intro x hx
    apply rv5 1 k x hx.1
    rintro ⟨y, hy, he⟩
    exact hx.2 ((hqi (hsub (Ioo_subset_Icc_self hy)) hx.1 he) ▸ hy)
  have k99 : q '' Icc a b = segment ℝ (Q k a) (Q k b) := by
    rw [← acW]
    simpa only [q, ← image_comp, Function.comp_def] using hflat
  obtain ⟨ε₀, L, R, T, E, hε₀, _, hBU₀, hL, hLa, hbR, hR, _, hTs, _, _,
    ⟨m, n, hm, hn, hmf, hnf⟩, hE, hBE, _, acH, hcover⟩ :=
    rvT hr hi aXZ hd hreg k
      ha hab hb aqI hball sW cpN oL hbase
  let U := (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε₀) (d + ε₀)) ∩
    (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε))
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_Ioo.prod isOpen_Ioo)
  have ddI : segment ℝ (Q k a) (Q k b) ⊆ U := by
    intro x hx
    have hxB := hball.1 (Or.inr (acW.symm ▸ hx))
    have hh := sW hxB
    exact ⟨hBU₀ hxB, hh.1, by linarith [hh.2.1], by linarith [hh.2.2]⟩
  have iba : Disjoint (segment ℝ (Q k a) (Q k b)) E :=
    hBE.mono_left (fun x hx => hball.1 (Or.inr (acW.symm ▸ hx)))
  obtain ⟨D', J, G, Gi, hD', rv6, i1L, jc, jci, c55, jE, blA, hG, hGi,
    anu, l, t, _, _, _, _, _, acP⟩ := acdH
      akv hq cMi hL hLa hab hbR hR mo
      (j6 a ⟨ha, hab.le.trans hb⟩ hqa) (j6 b ⟨ha.trans hab.le, hb⟩ hqb)
      nT k99 hm hn hmf hnf hU ddI hE.isClosed iba acH
  have abZ : ∀ t : I, ∀ j : ℤ, j ≠ k → ∀ s ∈ Icc (0 : ℝ) 1,
      H t (Q j s) = Q j s ∧ J t (Q j s) = Q j s := by
    intro t j hj s hs
    have hdis := ncZ aXZ c hj
    have hout : Q j s ∉ Q k '' Ioo a b := fun hx => disjoint_left.mp hdis
      (mem_image_of_mem (Q j) hs) (image_mono (Ioo_subset_Icc_self.trans hsub) hx)
    refine ⟨rv5 t j s hs hout, ?_⟩
    by_cases hin : Q j s ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε₀) (d + ε₀)
    · have hh := hcover ⟨⟨mem_iUnion.mpr ⟨j, mem_image_of_mem (Q j) hs⟩, hin⟩, hout⟩
      rcases hh with hT | hE
      · rw [hTs] at hT
        have hk : Q j s ∈ Q k '' Icc (0 : ℝ) 1 := by
          rcases hT with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
          · exact ⟨x, ⟨hL.le.trans hx.1, hx.2.trans (hab.le.trans hb)⟩, he⟩
          · exact ⟨x, ⟨(ha.trans hab.le).trans hx.1, hx.2.trans hR.le⟩, he⟩
        exact (disjoint_left.mp hdis (mem_image_of_mem (Q j) hs) hk).elim
      · exact jE t _ hE
    · exact c55 t _ (fun h => hin (rv6 (interior_subset h)).1)
  have bpk : ∀ j : ℤ, j ≠ k → ∀ s ∈ Icc (0 : ℝ) 1,
      J 1 (H 1 (Q j s)) = Q j s := by
    intro j hj s hs
    rw [(abZ 1 j hj s hs).1, (abZ 1 j hj s hs).2]
  refine ⟨ε, D, D', H, J, F, Fi, G, Gi, hε, oT, hD, hD',
    union_subset hDU (fun _ hx => (rv6 hx).2), hzero, i1L, hc, hci, jc, jci, hfix,
    c55, abZ, blA, acP, hF, hFi, hG, hGi, ?_, ?_, ?_, ?_⟩
  · intro K hK
    exact ⟨(hPL K hK).1, (hPL K hK).2, (anu K hK).1, (anu K hK).2⟩
  · exact ruY
      (sub_eq_zero.mp hqa) (sub_eq_zero.mp hqb) bpk blA
  · apply acdF
      (fun x hx j => hreg x j hx) bpk blA
    intro x hx hz
    obtain ⟨η, hη, hlocal⟩ := acP x hx hz
    exact ⟨η, hη, fun y hy iJ => hlocal 1 y hy iJ⟩
  · intro hfinite
    exact acdE hab.ne
      ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩
      (sub_eq_zero.mp hqa) (sub_eq_zero.mp hqb) hfinite bpk blA
end PoincareMT.aY.dO
end
section
open Set Metric
open scoped OnePoint
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
local notation "X3" => OnePoint V3
local notation "S3" => sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
theorem absc {S : Set V3}
    (hS : bh0 S) :
    ∃ D : Set V3, Qd D ∧ frontier D = S ∧ S ⊆ D ∧
      ∃ H : X3 ≃ₜ X3,
        (∀ x, H x ∈ ((↑) : V3 → X3) '' sphere (0 : V3) 1 ↔
          x ∈ ((↑) : V3 → X3) '' S) ∧
        ∀ x, H x ∈ ((↑) : V3 → X3) '' closedBall (0 : V3) 1 ↔
          x ∈ ((↑) : V3 → X3) '' D := by
  obtain ⟨D, hD, cW, hSD, U, V, hU, hV, hUV, hunion, hUD, hVD,
    q, hq, abD, hAU, hBV, hmark, wD, p, _, hpa, hpb⟩ := hS.absi
  let J : X3 ≃ₜ S3 := onePointEquivSphereOfFinrankEq (by simp)
  let : CompactSpace S3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ql ℝ (Fin 4)) 1)
  let q' : C(S3, X3) := ⟨q ∘ J.symm, q.continuous.comp J.symm.continuous⟩
  have hq' : Function.Surjective q' := hq.comp J.symm.surjective
  have bPQ (x y : S3) : q' x = q' y ↔ x = y ∨
      (q' x = ((0 : V3) : X3) ∧ q' y = ((0 : V3) : X3)) ∨
      (q' x = ∞ ∧ q' y = ∞) :=
    (abD (J.symm x) (J.symm y)).trans (or_congr J.symm.injective.eq_iff Iff.rfl)
  have hpa' : q' (J p) ≠ ((0 : V3) : X3) := by
    change q (J.symm (J p)) ≠ ((0 : V3) : X3)
    simpa only [J.symm_apply_apply] using hpa
  have f65 : q' (J p) ≠ ∞ := by
    change q (J.symm (J p)) ≠ ∞
    simpa only [J.symm_apply_apply] using hpb
  have hUV' : Disjoint (J.symm ⁻¹' U) (J.symm ⁻¹' V) :=
    Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hUV hx hy
  have klR : q' ⁻¹' {((0 : V3) : X3)} ⊆ J.symm ⁻¹' U := fun _ hx => hAU hx
  have klS : q' ⁻¹' {∞} ⊆ J.symm ⁻¹' V := fun _ hx => hBV hx
  have gba : J.symm ⁻¹' U ⊆ J.symm ⁻¹' (((↑) : V3 → X3) '' D) := fun _ hx => hUD hx
  have eDW : J.symm ⁻¹' V ⊆ (J.symm ⁻¹' (((↑) : V3 → X3) '' D))ᶜ :=
    fun _ hx => hVD.subset hx
  have hP' : J.symm ⁻¹' (((↑) : V3 → X3) '' S) ⊆
      ((J.symm ⁻¹' U) ∪ (J.symm ⁻¹' V))ᶜ := by
    intro x hx kH
    exact hunion.subset kH hx
  have c7g (x : S3) : q' x ∈ ((↑) : V3 → X3) '' sphere (0 : V3) 1 ↔
      x ∈ J.symm ⁻¹' (((↑) : V3 → X3) '' S) := hmark (J.symm x)
  have klT (x : S3) : q' x ∈ ((↑) : V3 → X3) '' closedBall (0 : V3) 1 ↔
      x ∈ J.symm ⁻¹' (((↑) : V3 → X3) '' D) := wD (J.symm x)
  obtain ⟨F, _, bUO, abtt⟩ := q'.abse
    hq' ((0 : V3) : X3) ∞ (OnePoint.coe_ne_infty (0 : V3)) bPQ (Homeomorph.refl S3) J
    (J p) hpa' f65 (hU.preimage J.symm.continuous) (hV.preimage J.symm.continuous)
    hUV' klR klS gba eDW hP' c7g klT
  refine ⟨D, hD, cW, hSD, J.trans F, ?_, ?_⟩
  · intro x
    have h := bUO (J x)
    change F (J x) ∈ ((↑) : V3 → X3) '' sphere (0 : V3) 1 ↔ _
    simpa only [mem_preimage, J.symm_apply_apply] using h
  · intro x
    have h := abtt (J x)
    change F (J x) ∈ ((↑) : V3 → X3) '' closedBall (0 : V3) 1 ↔ _
    simpa only [mem_preimage, J.symm_apply_apply] using h
end PoincareMT.aY.bh0
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [Qh L]
  {α : Type*}
local notation "X" => lY ι κ L
local notation "R" => p7 ι κ L
local notation "V3" => (Fin 3 → ℝ)
omit [Qh L] in
theorem dgT.interior_nonempty
    {e : α → Qa X V3} {T : Set X}
    (region : dgT ι κ L e T) :
    (interior region.region).Nonempty := by
  let z : X := (0, QuotientAddGroup.mk (0 : κ → ℝ))
  have hzR : z ∈ R := ⟨mem_closedBall_self zero_le_one, mem_univ _⟩
  have abGz : z ∈ bD1 ι κ L 1 :=
    ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩, rfl⟩
  have abGA : z ∈ interior R := by
    rw [p7, interior_prod_eq, interior_univ,
      interior_closedBall _ one_ne_zero]
    exact ⟨mem_ball_self zero_lt_one, mem_univ _⟩
  have afAa : (⟨z, hzR⟩ : R) ∈
      interior ((Subtype.val : R → X) ⁻¹' region.region) :=
    region.mOG abGz
  obtain ⟨O, hO, hrel⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : R → X) ⁻¹' region.region)))
  have hzO : z ∈ O := by
    change (⟨z, hzR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' O
    rwa [hrel]
  have hOD : O ∩ interior R ⊆ region.region := by
    intro x hx
    have iPt : (⟨x, interior_subset hx.2⟩ : R) ∈
        interior ((Subtype.val : R → X) ⁻¹' region.region) := by
      rw [← hrel]
      exact hx.1
    exact (interior_subset iPt :
      (⟨x, interior_subset hx.2⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' region.region)
  exact ⟨z, interior_mono hOD ((hO.inter isOpen_interior).interior_eq.symm ▸ ⟨hzO, abGA⟩)⟩
theorem dgT.riH
    {e : α → Qa X V3} {T : Set X}
    (region : dgT ι κ L e T)
    (he : j3 e R)
    (h : Qa ((ι → ℝ) × (κ → ℝ)) V3)
    (retained : aQR ι κ L e h)
    (hindex : Fintype.card ι = 1 ∨ Fintype.card ι = 2) :
    Nonempty (aiV ι κ L e region.region) := by
  have lC : region.region ⊆ (e retained.index).source := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := region.iQC hy
    exact retained.contains x hx
  obtain ⟨ball⟩ := region.sphere.abGB he.compatible region.compact
    region.interior_nonempty retained.index lC
  refine ⟨{
    ball := ball
    a0c := ?_
    position := Or.inr ⟨hindex, region.bem, region.iQC,
      region.mOF, region.mOG, region.gTx⟩
  }⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := region.iQC hy
  exact ⟨hx.1, mem_univ _⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem abKS
    {X E ι : Type*} [Qb X]
    [Qc E] [Qe ℝ E]
    (c : ι → Qa X E) (d : Qa X E)
    (hd : d.source = univ) (P : ℕ → Set X) (hP0 : P 0 = ∅)
    (n : ℕ) (W : Set X)
    (hstep : ∀ k < n, ∀ d' : Qa X E,
      d'.source = univ → ∀ U : Set X, IsOpen U → P k ⊆ U →
      (∀ i, k7 (d' ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' U)) →
      ∃ (F : X ≃ₜ X) (V S : Set X),
        IsOpen V ∧ Qd S ∧ S ⊆ W ∧ EqOn F id Sᶜ ∧ P (k + 1) ⊆ V ∧
        ∀ i, k7 ((d' ∘ F) ∘ (c i).symm)
          ((c i).target ∩ (c i).symm ⁻¹' V)) :
    ∃ (G : X ≃ₜ X) (U S : Set X),
      IsOpen U ∧ Qd S ∧ S ⊆ W ∧ EqOn G id Sᶜ ∧ P n ⊆ U ∧
      ∀ i, k7 ((d ∘ G) ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' U) := by
  have hrec : ∀ k, k ≤ n →
      ∃ (G : X ≃ₜ X) (U S : Set X),
        IsOpen U ∧ Qd S ∧ S ⊆ W ∧ EqOn G id Sᶜ ∧ P k ⊆ U ∧
        ∀ i, k7 ((d ∘ G) ∘ (c i).symm)
          ((c i).target ∩ (c i).symm ⁻¹' U) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl X, ∅, ∅, isOpen_empty, isCompact_empty,
        empty_subset W, fun _ _ => rfl, hP0.subset, ?_⟩
      intro i x hx
      exact False.elim hx.2
    | succ k ih =>
      intro hk
      obtain ⟨G, U, S, hU, hS, hSW, hG, hPU, hPL⟩ := ih (Nat.le_of_succ_le hk)
      let d' := G.toOpenPartialHomeomorph.trans d
      have hd' : d'.source = univ := by
        change univ ∩ G ⁻¹' d.source = univ
        rw [hd, preimage_univ, inter_self]
      have c4s (i : ι) : k7 (d' ∘ (c i).symm)
          ((c i).target ∩ (c i).symm ⁻¹' U) := hPL i
      obtain ⟨F, V, T, hV, hT, hTW, hF, hPV, abNM⟩ :=
        hstep k (Nat.lt_of_succ_le hk) d' hd' U hU hPU c4s
      refine ⟨F.trans G, V, S ∪ T, hV, hS.union hT,
        union_subset hSW hTW, ?_, hPV, ?_⟩
      · intro x hx
        have hxS : x ∉ S := fun h => hx (Or.inl h)
        have hxT : x ∉ T := fun h => hx (Or.inr h)
        change G (F x) = x
        exact (congrArg G (hF hxT)).trans (hG hxS)
      · exact abNM
  exact hrec n le_rfl
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "V" => ((ℝ × ℝ) × ℝ)
theorem abJg {B C0 K0 C1 K1 : Set W}
    (hK0 : c8 V K0 (frontier K0))
    (hK1 : c8 V K1 (frontier K1))
    (hsource : C0 ∪ K0 = atW)
    (htarget : C1 ∪ K1 = aCJ B)
    (strip : C0 ≃ₜ C1) (aa9 : strip.f8)
    (cut : frontier K0 ≃ₜ frontier K1) (j8 : cut.f8)
    (adq : ∀ x : C0, (x : W) ∈ K0 ↔ (strip x : W) ∈ K1)
    (kS : C0 ∩ K0 ⊆ frontier K0)
    (hagree : ∀ (x : W) (hxC : x ∈ C0) (hxK : x ∈ K0),
      (strip ⟨x, hxC⟩ : W) = cut ⟨x, kS ⟨hxC, hxK⟩⟩)
    (e : frontier atW ≃ₜ frontier (aCJ B))
    (m4W : ∀ (x : frontier atW) (hx : (x : W) ∈ C0),
      (strip ⟨x, hx⟩ : W) = e x)
    (m4X : ∀ (x : frontier atW) (hx : (x : W) ∈ frontier K0),
      (cut ⟨x, hx⟩ : W) = e x) :
    ∃ H : atW ≃ₜ aCJ B, H.f8 ∧
      ∀ (x : frontier atW) (hx : (x : W) ∈ atW),
        (H ⟨x, hx⟩ : W) = e x := by
  obtain ⟨G, hG, rjI, _⟩ := hK0.exists_extension hK1 cut j8
  have lV (x : W) (hxC : x ∈ C0) (hxK : x ∈ K0) :
      (strip ⟨x, hxC⟩ : W) = G ⟨x, hxK⟩ := by
    have h := congrArg Subtype.val (rjI ⟨x, kS ⟨hxC, hxK⟩⟩)
    exact (hagree x hxC hxK).trans h.symm
  obtain ⟨H, hH, hHC, hHK⟩ :=
    Homeomorph.a8h strip G aa9 hG adq lV
  let result := (Homeomorph.setCongr hsource.symm).trans
    (H.trans (Homeomorph.setCongr htarget))
  refine ⟨result, hH.setCongr hsource htarget, ?_⟩
  intro x hx
  have oL : (x : W) ∈ C0 ∪ K0 := hsource.symm.subset hx
  rcases oL with hxC | hxK
  · exact (hHC ⟨x, hxC⟩).trans (m4W x hxC)
  · have hKS : K0 ⊆ atW := subset_union_right.trans hsource.subset
    have hxf : (x : W) ∈ frontier K0 :=
      ⟨subset_closure hxK, fun hi => x.property.2 (interior_mono hKS hi)⟩
    have hGb := congrArg Subtype.val (rjI ⟨x, hxf⟩)
    exact (hHK ⟨x, hxK⟩).trans (hGb.trans (m4X x hxf))
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
structure abMf {B : Set W}
    {e : frontier atW ≃ₜ frontier (aCJ B)}
    (P : dJN e) where
  parametrization : frontier (D2 ×ˢ Icc (P.width / 2) (14 - P.width / 2)) ≃ₜ
    frontier P.vY
  afd : parametrization.f8
  side : ∀ x : Q2 ×ˢ Icc (P.width / 2) (14 - P.width / 2),
    ∀ hx : (x : V2 × ℝ) ∈ frontier (D2 ×ˢ Icc (P.width / 2) (14 - P.width / 2)),
    ∀ hs : aK4 x ∈ frontier atW,
      (parametrization ⟨x, hx⟩ : W) = e ⟨aK4 x, hs⟩
  lower : ∀ x : D2,
    ∀ hx : ((x : V2), P.width / 2) ∈
      frontier (D2 ×ˢ Icc (P.width / 2) (14 - P.width / 2)),
      (parametrization ⟨((x : V2), P.width / 2), hx⟩ : W) =
        P.map ((x : V2), P.width / 2)
  upper : ∀ x : D2,
    ∀ hx : ((x : V2), 14 - P.width / 2) ∈
      frontier (D2 ×ˢ Icc (P.width / 2) (14 - P.width / 2)),
      (parametrization ⟨((x : V2), 14 - P.width / 2), hx⟩ : W) =
        P.map ((x : V2), -(P.width / 2))
  ball : c8 ((ℝ × ℝ) × ℝ) P.vY (frontier P.vY)
namespace dJN
variable {B : Set W}
  {e : frontier atW ≃ₜ frontier (aCJ B)}
  (P : dJN e)
private theorem rkM (x : frontier atW) :
    (e x : W) ∈ P.acw ↔ (x : W) ∈
      aK4 '' (Q2 ×ˢ Ioo (-(P.width / 2)) (P.width / 2)) := by
  have kF : P.width / 2 ≤ P.width := (half_lt_self P.anr).le
  have hmap (y : V2 × ℝ) (hy : y ∈ Q2 ×ˢ Ioo (-(P.width / 2)) (P.width / 2)) :
      aK4 y ∈ frontier atW := by
    apply knP.2.2.1
    exact ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2, P.dXv]⟩
  constructor
  · rintro ⟨y, hy, heq⟩
    have eEe : y ∈ D2 ×ˢ Icc (-P.width) P.width :=
      ⟨hy.1, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
    have hyQ : y.1 ∈ Q2 := (P.proper y eEe).mp (heq.symm ▸ (e x).property)
    have hyq : y ∈ Q2 ×ˢ Ioo (-(P.width / 2)) (P.width / 2) := ⟨hyQ, hy.2⟩
    have he := P.arn ⟨y.1, hyQ⟩ y.2 eEe.2 (hmap y hyq)
    have hval : (⟨aK4 y, hmap y hyq⟩ : frontier atW) = x :=
      e.injective (Subtype.ext (he.symm.trans heq))
    exact ⟨y, hyq, congrArg Subtype.val hval⟩
  · rintro ⟨y, hy, hxy⟩
    have eEe : y.2 ∈ Icc (-P.width) P.width := by
      constructor <;> linarith [hy.2.1, hy.2.2]
    have hx : (⟨aK4 y, hmap y hy⟩ : frontier atW) = x :=
      Subtype.ext hxy
    exact ⟨y, ⟨sphere_subset_closedBall hy.1, hy.2⟩,
      (P.arn ⟨y.1, hy.1⟩ y.2 eEe (hmap y hy)).trans (congrArg (fun z => (e z : W)) hx)⟩
private theorem abMg :
    ∃ caps : (D2 ×ˢ ({P.width / 2, 14 - P.width / 2} : Set ℝ)) ≃ₜ P.agy,
      caps.f8 ∧
      (∀ (x : D2) (hx : ((x : V2), P.width / 2) ∈
          D2 ×ˢ ({P.width / 2, 14 - P.width / 2} : Set ℝ)),
        (caps ⟨((x : V2), P.width / 2), hx⟩ : W) = P.map ((x : V2), P.width / 2)) ∧
      ∀ (x : D2) (hx : ((x : V2), 14 - P.width / 2) ∈
          D2 ×ˢ ({P.width / 2, 14 - P.width / 2} : Set ℝ)),
        (caps ⟨((x : V2), 14 - P.width / 2), hx⟩ : W) =
          P.map ((x : V2), -(P.width / 2)) := by
  let delta := P.width / 2
  let beta := 14 - delta
  have hd : 0 < delta := half_pos P.anr
  have aZL : delta ≤ (1 / 4 : ℝ) := by dsimp [delta]; linarith [P.dXv]
  have hden : 0 < 7 - delta := by linarith
  have hlt : delta < beta := by dsimp [beta]; linarith
  let R := D2 ×ˢ ({delta, beta} : Set ℝ)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := aa2 hlt
  let T := J.aVZ (Icc delta beta)
  have hT : T.faces.Finite := J.a8i _ hJ
  have hTs : T.space = ({delta, beta} : Set ℝ) := by
    rw [J.a8j isClosed_Icc (convex_Icc _ _)
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr hlt) hJs, frontier_Icc hlt.le]
  obtain ⟨L, hL, hLs, _⟩ := K.bwJ T hK hT
  have hLR : L.space = R := by rw [hLs, hKs, hTs]
  let c : V2 × ℝ →ᴬ[ℝ] V2 × ℝ :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      ((delta / (7 - delta)) • (ContinuousAffineMap.const ℝ (V2 × ℝ) 7 -
        (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap))
  have hc (x : V2 × ℝ) : c x = (x.1, delta / (7 - delta) * (7 - x.2)) := rfl
  have hlo (x : V2) : c (x, delta) = (x, delta) := by
    rw [hc, div_mul_cancel₀ _ hden.ne']
  have hhi (x : V2) : c (x, beta) = (x, -delta) := by
    rw [hc]
    apply Prod.ext
    · rfl
    · dsimp [beta]
      field_simp [hden.ne']
      ring
  have cHM : c '' R = D2 ×ˢ ({-delta, delta} : Set ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have ht : y.2 = delta ∨ y.2 = beta := hy.2
      rcases ht with ht | ht
      · have he : y = (y.1, delta) := Prod.ext rfl ht
        rw [he, hlo]
        exact ⟨hy.1, Or.inr rfl⟩
      · have he : y = (y.1, beta) := Prod.ext rfl ht
        rw [he, hhi]
        exact ⟨hy.1, Or.inl rfl⟩
    · rintro ⟨hx, ht⟩
      rcases ht with ht | ht
      · refine ⟨(x.1, beta), ⟨hx, Or.inr rfl⟩, ?_⟩
        rw [hhi]
        exact Prod.ext rfl ht.symm
      · refine ⟨(x.1, delta), ⟨hx, Or.inl rfl⟩, ?_⟩
        rw [hlo]
        exact Prod.ext rfl ht.symm
  have m5R : MapsTo c R (D2 ×ˢ Icc (-P.width) P.width) := by
    intro x hx
    have h := cHM.subset (mem_image_of_mem c hx)
    refine ⟨h.1, ?_⟩
    rcases h.2 with ht | ht <;> rw [ht] <;>
      constructor <;> dsimp [delta] <;> linarith [P.anr]
  have bbZ : Function.Injective c := by
    intro x y hxy
    have hx := congrArg Prod.fst hxy
    have ht := congrArg Prod.snd hxy
    change delta / (7 - delta) * (7 - x.2) = delta / (7 - delta) * (7 - y.2) at ht
    have hxy' := mul_left_cancel₀ (div_pos hd hden).ne' ht
    exact Prod.ext hx (by linarith)
  have apZ : fF c R :=
    ⟨L, hL, hLR, L.wY c⟩
  have hf := P.afd.comp apZ m5R
  have hfinj : InjOn (P.map ∘ c) R := fun x hx y hy hxy =>
    bbZ (P.injective (m5R hx) (m5R hy) hxy)
  have himage : (P.map ∘ c) '' R = P.agy := by
    rw [image_comp, cHM]
    rfl
  obtain ⟨q, hq, abR⟩ := hf.akI hfinj
  let caps := q.trans (Homeomorph.setCongr himage)
  refine ⟨caps, hq.setCongr rfl himage, ?_, ?_⟩
  · intro x hx
    change (q ⟨((x : V2), delta), hx⟩ : W) = _
    rw [abR]
    change P.map (c ((x : V2), delta)) = _
    rw [hlo]
  · intro x hx
    change (q ⟨((x : V2), beta), hx⟩ : W) = _
    rw [abR]
    change P.map (c ((x : V2), beta)) = _
    rw [hhi]
theorem rky (he : e.f8)
    (hR : Qd (aCJ B)) : Nonempty (abMf P) := by
  let delta := P.width / 2
  let beta := 14 - delta
  have hd : 0 < delta := half_pos P.anr
  have cQ : delta ≤ (1 / 4 : ℝ) := by dsimp [delta]; linarith [P.dXv]
  have oEB : delta ≤ P.width := (half_lt_self P.anr).le
  have hlt : delta < beta := by dsimp [beta]; linarith
  let R0 := frontier atW \
    (aK4 '' (Q2 ×ˢ Ioo (-delta) delta))
  let R1 := frontier (aCJ B) \ P.acw
  obtain ⟨a, ha, axv, _, _⟩ := rkA hd cQ
  have rkN (x : frontier atW) :
      (x : W) ∈ R0 ↔ (e x : W) ∈ R1 := by
    change ((x : W) ∈ frontier atW ∧ (x : W) ∉
        aK4 '' (Q2 ×ˢ Ioo (-delta) delta)) ↔
      ((e x : W) ∈ frontier (aCJ B) ∧ (e x : W) ∉ P.acw)
    exact ⟨fun hx => ⟨(e x).property, fun h => hx.2 ((P.rkM x).mp h)⟩,
      fun hx => ⟨x.property, fun h => hx.2 ((P.rkM x).mpr h)⟩⟩
  let r : R0 ≃ₜ R1 := e.aqz sdiff_subset sdiff_subset rkN
  have hr : r.f8 := by
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := ha.symm
    exact he.aqz sdiff_subset sdiff_subset rkN K hK hKs
  let side : (Q2 ×ˢ Icc delta beta) ≃ₜ R1 := a.trans r
  have kH : side.f8 := ha.trans hr
  have hstd (x : Q2 ×ˢ Icc delta beta) : aK4 x ∈ frontier atW := by
    rw [← axv x]
    exact (a x).property.1
  have m5S (x : Q2 ×ˢ Icc delta beta)
      (hx : aK4 x ∈ frontier atW) :
      (side x : W) = e ⟨aK4 x, hx⟩ := by
    change (e ⟨(a x : W), (a x).property.1⟩ : W) = _
    exact congrArg (fun y : frontier atW => (e y : W)) (Subtype.ext (axv x))
  have m5T (t : ℝ) (ht : t ∈ Icc (-delta) delta) :
      t ∈ Icc (-P.width) P.width :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have sW (x : Q2) (t : ℝ) (ht : t ∈ Icc (-delta) delta) :
      aK4 ((x : V2), t) ∈ frontier atW := by
    apply knP.2.2.1
    exact ⟨x.property, by constructor <;> linarith [ht.1, ht.2]⟩
  have m5U : delta ∈ Icc (-delta) delta := ⟨by linarith, le_rfl⟩
  have m5V : -delta ∈ Icc (-delta) delta := ⟨le_rfl, by linarith⟩
  have m5W (x : Q2) (hx : ((x : V2), delta) ∈ Q2 ×ˢ Icc delta beta) :
      (side ⟨((x : V2), delta), hx⟩ : W) = P.map ((x : V2), delta) := by
    rw [m5S _ (sW x delta m5U)]
    exact (P.arn x delta (m5T delta m5U) (sW x delta m5U)).symm
  have m5X (x : Q2) (hx : ((x : V2), beta) ∈ Q2 ×ˢ Icc delta beta) :
      (side ⟨((x : V2), beta), hx⟩ : W) = P.map ((x : V2), -delta) := by
    rw [m5S _ (hstd ⟨((x : V2), beta), hx⟩)]
    have p8 : aK4 ((x : V2), beta) =
        aK4 ((x : V2), -delta) :=
      rkO x delta
    have hp := congrArg (fun y : frontier atW => (e y : W))
      (show (⟨aK4 ((x : V2), beta), hstd ⟨((x : V2), beta), hx⟩⟩ :
        frontier atW) = ⟨aK4 ((x : V2), -delta),
          sW x (-delta) m5V⟩ from Subtype.ext p8)
    exact hp.trans (P.arn x (-delta) (m5T (-delta) m5V)
      (sW x (-delta) m5V)).symm
  obtain ⟨caps, adJ, rkP, rkQ⟩ := P.abMg
  have adq (x : Q2 ×ˢ Icc delta beta) :
      (x : V2 × ℝ).2 ∈ ({delta, beta} : Set ℝ) ↔ (side x : W) ∈ P.agy := by
    rcases x with ⟨⟨y, t⟩, hy, ht⟩
    constructor
    · intro he
      change t = delta ∨ t = beta at he
      rcases he with he | he
      · subst t
        exact ⟨(y, delta), ⟨sphere_subset_closedBall hy, Or.inr rfl⟩,
          (m5W ⟨y, hy⟩ ⟨hy, ht⟩).symm⟩
      · subst t
        exact ⟨(y, -delta), ⟨sphere_subset_closedBall hy, Or.inl rfl⟩,
          (m5X ⟨y, hy⟩ ⟨hy, ht⟩).symm⟩
    · rintro ⟨⟨v, s⟩, hv, hvs⟩
      have iY6 : s = -delta ∨ s = delta := hv.2
      have hst : s ∈ Icc (-delta) delta := by
        rcases iY6 with hs | hs <;> rw [hs] <;> constructor <;> linarith
      have hvQ : v ∈ Q2 := (P.proper (v, s) ⟨hv.1, m5T s hst⟩).mp
        (hvs.symm ▸ (side ⟨(y, t), hy, ht⟩).property.1)
      rcases iY6 with hs | hs
      · subst s
        have hbmem : (v, beta) ∈ Q2 ×ˢ Icc delta beta := ⟨hvQ, hlt.le, le_rfl⟩
        have hh := side.injective (Subtype.ext
          ((m5X ⟨v, hvQ⟩ hbmem).trans hvs))
        have ht' : beta = t := congrArg (fun z : Q2 ×ˢ Icc delta beta => (z : V2 × ℝ).2) hh
        exact Or.inr ht'.symm
      · subst s
        have cJu : (v, delta) ∈ Q2 ×ˢ Icc delta beta := ⟨hvQ, le_rfl, hlt.le⟩
        have hh := side.injective (Subtype.ext
          ((m5W ⟨v, hvQ⟩ cJu).trans hvs))
        have ht' : delta = t := congrArg (fun z : Q2 ×ˢ Icc delta beta => (z : V2 × ℝ).2) hh
        exact Or.inl ht'.symm
  have hagree (x : V2 × ℝ) (hs : x ∈ Q2 ×ˢ Icc delta beta)
      (hc : x ∈ D2 ×ˢ ({delta, beta} : Set ℝ)) :
      (side ⟨x, hs⟩ : W) = caps ⟨x, hc⟩ := by
    rcases x with ⟨x, t⟩
    have htends : t = delta ∨ t = beta := hc.2
    rcases htends with ht | ht
    · subst t
      exact (m5W ⟨x, hs.1⟩ hs).trans (rkP ⟨x, hc.1⟩ hc).symm
    · subst t
      exact (m5X ⟨x, hs.1⟩ hs).trans (rkQ ⟨x, hc.1⟩ hc).symm
  obtain ⟨j8, _, cW, _, _, hne⟩ := P.a9y hR
  obtain ⟨H, hH, eg4, gTq⟩ :=
    rkR hlt side caps kH adJ adq hagree
  let F := H.trans (Homeomorph.setCongr cW.symm)
  have hF : F.f8 := hH.setCongr rfl cW.symm
  have hball := abMh
    (by simp [Module.finrank_prod] : Module.finrank ℝ W = 3)
    j8 hne cW hlt side caps kH adJ adq hagree
  refine ⟨⟨F, hF, ?_, ?_, ?_, hball⟩⟩
  · intro x hx hs
    exact (eg4 x hx).trans (m5S x hs)
  · intro x hx
    have hp : ((x : V2), delta) ∈ D2 ×ˢ ({delta, beta} : Set ℝ) :=
      ⟨x.property, Or.inl rfl⟩
    exact (gTq ⟨((x : V2), delta), hp⟩ hx).trans (rkP x hp)
  · intro x hx
    have hp : ((x : V2), beta) ∈ D2 ×ˢ ({delta, beta} : Set ℝ) :=
      ⟨x.property, Or.inr rfl⟩
    exact (gTq ⟨((x : V2), beta), hp⟩ hx).trans (rkQ x hp)
end dJN
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
structure gXf (ι : Type*) [Fintype ι] where
  lower : ι → ℝ
  upper : ι → ℝ
  side : Set (ι → ℝ)
  outer : Bool → Set (ι → ℝ)
  rim : Bool → Set (ι → ℝ)
  rjD : c8 ((ℝ × ℝ) × ℝ) (Icc lower upper)
    (frontier (Icc lower upper))
  gXg : ∀ j, c8 (ℝ × ℝ) (outer j) (rim j)
  rjE : Disjoint (outer false) (outer true)
  frontier_eq : frontier (Icc lower upper) = (side ∪ outer false) ∪ outer true
  rjF : (rim true).Nonempty
  rjG : fF (id : (ι → ℝ) → (ι → ℝ)) side
structure ei9 {ι : Type*} [Fintype ι]
    (F : gXf ι) where
  carrier : Set (ι → ℝ)
  disk : Bool → Set (ι → ℝ)
  ball : c8 ((ℝ × ℝ) × ℝ) carrier
    ((F.side ∪ disk false) ∪ disk true)
  cMQ : carrier ⊆ Icc F.lower F.upper
  gXn : ∀ j, c8 (ℝ × ℝ) (disk j) (F.rim j)
  gXo : ∀ j, disk j ∩ F.outer j = F.rim j
  du6 : ∀ j, disk j ∩ F.side = F.rim j
  knV : Disjoint (disk false) (disk true)
  iY2 : ∀ j, ((F.side ∪ disk false) ∪ disk true) ∩ F.outer j = F.rim j
section Boundary
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem rkX {s t p q : Set E}
    (hp : fF (id : E → E) p)
    (hs : s ∩ p = q) (ht : t ∩ p = q)
    (e : s ≃ₜ t) (he : e.f8)
    (hfix : ∀ x : s, (x : E) ∈ q → (e x : E) = x) :
    ∃ H : (p ∪ s : Set E) ≃ₜ (p ∪ t : Set E), H.f8 ∧
      (∀ x : p, (H ⟨x, Or.inl x.property⟩ : E) = x) ∧
      ∀ x : s, (H ⟨x, Or.inr x.property⟩ : E) = e x := by
  have hid : (Homeomorph.refl p).f8 := ⟨id, hp, fun _ => rfl⟩
  have adq (x : p) : (x : E) ∈ s ↔ (Homeomorph.refl p x : E) ∈ t := by
    change (x : E) ∈ s ↔ (x : E) ∈ t
    exact ⟨fun hx => (ht.symm.subset (hs.subset ⟨hx, x.property⟩)).1,
      fun hx => (hs.symm.subset (ht.subset ⟨hx, x.property⟩)).1⟩
  have hagree (x : E) (hxp : x ∈ p) (hxs : x ∈ s) :
      (Homeomorph.refl p ⟨x, hxp⟩ : E) = e ⟨x, hxs⟩ :=
    (hfix ⟨x, hxs⟩ (hs.subset ⟨hxs, hxp⟩)).symm
  obtain ⟨H, hH, hHp, hHs⟩ := Homeomorph.a8h
    (Homeomorph.refl p) e hid he adq hagree
  exact ⟨H, hH, hHp, hHs⟩
end Boundary
theorem abMt
    {ι : Type*} [Fintype ι] (F : gXf ι)
    (S T : ei9 F)
    (e : ∀ j, S.disk j ≃ₜ T.disk j) (he : ∀ j, (e j).f8)
    (hfix : ∀ j (x : S.disk j), (x : ι → ℝ) ∈ F.rim j → (e j x : ι → ℝ) = x) :
    ∃ H : ((F.side ∪ S.disk false) ∪ S.disk true : Set (ι → ℝ)) ≃ₜ
        ((F.side ∪ T.disk false) ∪ T.disk true : Set (ι → ℝ)),
      H.f8 ∧
      (∀ x : F.side, (H ⟨x, Or.inl (Or.inl x.property)⟩ : ι → ℝ) = x) ∧
      (∀ x : S.disk false, (H ⟨x, Or.inl (Or.inr x.property)⟩ : ι → ℝ) = e false x) ∧
      ∀ x : S.disk true, (H ⟨x, Or.inr x.property⟩ : ι → ℝ) = e true x := by
  obtain ⟨f, hf, bKu, abMu⟩ := rkX F.rjG
    (S.du6 false) (T.du6 false) (e false) (he false) (hfix false)
  have kH (R : ei9 F) (j : Bool) : F.rim j ⊆ F.side :=
    fun _ hx => ((R.du6 j).symm.subset hx).2
  have hinter (R : ei9 F) :
      (F.side ∪ R.disk false) ∩ R.disk true = F.rim true := by
    ext x
    constructor
    · rintro ⟨hx | hx, hy⟩
      · exact (R.du6 true).subset ⟨hy, hx⟩
      · exact (Set.disjoint_left.mp R.knV hx hy).elim
    · intro hx
      exact ⟨Or.inl (kH R true hx), (R.gXn true).1 hx⟩
  have hmem := f.aH0 (Homeomorph.refl (F.rim true))
    (fun _ hx => Or.inl (kH S true hx))
    (fun _ hx => Or.inl (kH T true hx))
    (fun x => Subtype.ext (bKu ⟨x, kH S true x.property⟩))
  have adq (x : (F.side ∪ S.disk false : Set (ι → ℝ))) :
      (x : ι → ℝ) ∈ S.disk true ↔ (f x : ι → ℝ) ∈ T.disk true := by
    have hx : (x : ι → ℝ) ∈ S.disk true ↔ (x : ι → ℝ) ∈ F.rim true := by
      rw [← hinter S]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (f x : ι → ℝ) ∈ F.rim true ↔ (f x : ι → ℝ) ∈ T.disk true := by
      rw [← hinter T]
      simp only [mem_inter_iff, (f x).property, true_and]
    exact hx.trans ((hmem x).trans hy)
  have hagree (x : ι → ℝ) (hxf : x ∈ F.side ∪ S.disk false)
      (hxe : x ∈ S.disk true) : (f ⟨x, hxf⟩ : ι → ℝ) = e true ⟨x, hxe⟩ := by
    have hxq : x ∈ F.rim true := (hinter S).subset ⟨hxf, hxe⟩
    exact (bKu ⟨x, kH S true hxq⟩).trans (hfix true ⟨x, hxe⟩ hxq).symm
  obtain ⟨H, hH, hHf, hHe⟩ := Homeomorph.a8h f (e true) hf (he true)
    adq hagree
  refine ⟨H, hH, ?_, ?_, hHe⟩
  · intro x
    exact (hHf ⟨x, Or.inl x.property⟩).trans (bKu x)
  · intro x
    exact (hHf ⟨x, Or.inr x.property⟩).trans (abMu x)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ (afI κ)
local notation "V3" => (Fin 3 → ℝ)
theorem dJR.rjl
    (I : dJR κ)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (h : Qa V V3)
    (hsource : closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ h.source)
    {N : Set V} (hN : IsOpen N)
    (fq : sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (wall : ∀ (U : TopologicalSpace.Opens W)
      (charts : Set (Qa U V3)),
      b2X (fun c : charts => (c : Qa U V3)))
    (brown : dhy) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∃ (d : V → Qa W V3)
        (charts : Set (Qa W V3)),
        aex ι κ (afI κ) d ∧
        j3 (fun c : charts => (c : Qa W V3))
          (p7 ι κ (afI κ)) ∧
        Nonempty (aQR ι κ (afI κ)
          (fun c : charts => (c : Qa W V3)) h) ∧
        ∀ l, (d l).restrOpen {x : W | r < ‖x.1‖}
          (isOpen_lt continuous_const continuous_fst.norm) ∈ charts := by
  classical
  obtain ⟨a, b, ha, ha1, hb, U, hUeq, hU, d, rjm, c, K, S, c0, D,
    hd, he, hc, hK, hKR, heK, aVG, hs, hdis, aHS, bkK,
    alI, lP, ad6, hc0, iYL, hD, blO, bhB, hDc0,
    bJd, hcover, nZ, hball⟩ :=
    I.abIL hdim h hsource hN fq hPL wall brown
  let : Nonempty U := hU
  let H := p7 ι κ (afI κ)
  let R : Set U := (Subtype.val : U → W) ⁻¹' H
  let e : rjm → Qa U V3 := fun i => i
  have mbN (x : W) (hx : x ∈ D) : ‖x.1‖ < 1 := by
    have hi := blO hx
    rw [p7, interior_prod_eq, interior_univ,
      interior_closedBall _ one_ne_zero] at hi
    exact mem_ball_zero_iff.mp hi.1
  obtain ⟨phi, _⟩ := hball.2
  let xD : D := phi.symm ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨xmax, hxmax, hmax⟩ := hD.exists_isMaxOn
    ⟨xD, xD.property⟩ continuous_fst.norm.continuousOn
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt ha1 (mbN xmax hxmax))
  have har : a < r := (le_max_left _ _).trans_lt hr
  have hr0 : 0 < r := ha.trans har
  let cfm : Set W := {x | ‖x.1‖ < r}
  let O : Set W := {x | r < ‖x.1‖}
  have dlP : IsOpen cfm := isOpen_lt continuous_fst.norm continuous_const
  have hO : IsOpen O := isOpen_lt continuous_const continuous_fst.norm
  have hDV : D ⊆ cfm := by
    intro x hx
    exact (hmax hx).trans_lt ((le_max_right _ _).trans_lt hr)
  have hVO : Disjoint cfm O := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change ‖x.1‖ < r at hx
    change r < ‖x.1‖ at hy
    exact lt_asymm hx hy
  have abIM : frontier H ⊆ O := by
    intro x hx
    have hf : frontier H = sphere (0 : ι → ℝ) 1 ×ˢ univ := by
      simp only [H, p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    have hn : ‖x.1‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using (hf.subset hx).1
    change r < ‖x.1‖
    rw [hn]
    exact hr1
  have o9 : Hᶜ ⊆ O := by
    intro x hx
    have hn : 1 < ‖x.1‖ := lt_of_not_ge (fun hn =>
      hx ⟨mem_closedBall_zero_iff.mpr hn, mem_univ _⟩)
    exact hr1.trans hn
  have m4M : H \ D ⊆ (U : Set W) := by
    rintro x ⟨hxH, hxD⟩
    by_contra hxU
    apply hxD
    rw [iYL]
    refine ⟨hxH, ?_⟩
    rintro ⟨y, _, rfl⟩
    exact hxU y.property
  let j : Qa U W :=
    U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → W)
  have hjs : j.source = univ := rfl
  have hj (y : U) : y ∈ j.source := by rw [hjs]; exact mem_univ y
  let B : Set U := {z | a < ‖(z : W).1‖ ∧ ‖(z : W).1‖ < b}
  have hB : IsOpen B :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val).norm).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val).norm continuous_const)
  have mD (i : rjm) (l : V) :
      (j.symm.trans (e i)).symm.trans ((d l).restrOpen O hO) ∈
        jz V3 := by
    let dU := ((d l).subtypeRestr hU).restr B
    have hT : (e i).symm.trans dU ∈ jz V3 := by
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using
          (jz V3).symm (ad6 i l)
    let T := (j.symm.trans (e i)).symm.trans ((d l).restrOpen O hO)
    have hsub : T.source ⊆ ((e i).symm.trans dU).source := by
      intro p hp
      refine ⟨hp.1.1, ?_⟩
      rw [OpenPartialHomeomorph.restr_source' _ _ hB]
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact hp.2.1
      · have hu := ((e i).symm p).property
        change ((e i).symm p : W) ∈ (U : Set W) at hu
        rw [hUeq] at hu
        have j4 : ‖((e i).symm p : W).1‖ < b := by
          rcases hu with hu | hu
          · exact mem_ball_zero_iff.mp hu.1
          · exact hu.1.2
        have jG : r < ‖((e i).symm p : W).1‖ := hp.2.2
        exact ⟨har.trans jG, j4⟩
    apply (amL _).mpr
    apply (((amL _).mp hT).mono T.open_source hsub).congr
    intro p _
    rfl
  obtain ⟨s⟩ := hs
  have hSK : S ⊆ frontier K := fun _ hy => aHS.symm.subset (Or.inr hy)
  obtain ⟨charts, abp, bVI, aPF⟩ :=
    rjn U.isOpen e heK s d hd.domain hD.isClosed bhB
      hSK isOpen_interior aVG bJd hball dlP hO hDV hVO abIM
      m4M o9 mD
  let aCO := (j.symm.trans c).restrOpen Dᶜ hD.isClosed.isOpen_compl
  have abIN : aCO ∈ charts := bVI ⟨c, hc⟩
  have rjo (x : V) (hx : x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ
      closedBall (0 : κ → ℝ) 2) :
      awr ι κ (afI κ) x ∈ aCO.source ∧
      aCO (awr ι κ (afI κ) x) = h x := by
    obtain ⟨z, hzR, iYm, hzc, aB0, hzint⟩ := lP x hx
    have bi6 : (z : W) ∉ D := by
      intro hzD
      rw [iYL] at hzD
      exact hzD.2 ⟨z, ⟨(⟨z, hzR⟩ : R), hzint, rfl⟩, rfl⟩
    have fui : (z : W) ∈ aCO.source := by
      refine ⟨⟨j.map_source (hj z), ?_⟩, bi6⟩
      change j.symm (j z) ∈ c.source
      rw [j.left_inv (hj z)]
      exact hzc
    have abIO : aCO (z : W) = h x := by
      change c (j.symm (j z)) = h x
      rw [j.left_inv (hj z)]
      exact aB0
    change (x.1, QuotientAddGroup.mk x.2) ∈ aCO.source ∧
      aCO (x.1, QuotientAddGroup.mk x.2) = h x
    rw [← iYm]
    exact ⟨fui, abIO⟩
  have hquot : InjOn (awr ι κ (afI κ))
      (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2) := by
    intro x hx y hy hxy
    have hx3 : ‖x.2‖ ≤ 3 := (mem_closedBall_zero_iff.mp hx.2).trans (by norm_num)
    have hy3 : ‖y.2‖ ≤ 3 := (mem_closedBall_zero_iff.mp hy.2).trans (by norm_num)
    apply Prod.ext
    · have hfst := congrArg Prod.fst hxy
      change x.1 = y.1 at hfst
      exact hfst
    · exact (I.core x.2 hx3).2.symm.trans
        ((congrArg I.map (congrArg Prod.snd hxy)).trans (I.core y.2 hy3).2)
  let retained : aQR ι κ (afI κ)
      (fun c : charts => (c : Qa W V3)) h := {
    cEw := hquot
    index := ⟨aCO, abIN⟩
    contains := fun x hx => (rjo x hx).1
    formula := fun x hx => (rjo x hx).2 }
  exact ⟨r, hr0, hr1, d, charts, hd, abp, ⟨retained⟩, aPF⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Io" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
private theorem abJx {E : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {R D : Set E} {b : D2 ≃ₜ D} (P : bRe R b)
    (hb : b.f8) (F : (V2 × ℝ) → E)
    (hF : fF F (Q2 ×ˢ I)) (hFi : InjOn F (Q2 ×ˢ I))
    (hFm : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    (hopen : IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))))
    {w : ℝ} (hw : 0 < w) (hws : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w) (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)))
    (hpos : MapsTo F (Q2 ×ˢ Icc 0 w) (P.map '' (Q2 ×ˢ Ico (0 : ℝ) 1)))
    (hneg : MapsTo (F ∘ a9F) (Q2 ×ˢ Icc 0 w)
      (P.reflected.map '' (Q2 ×ˢ Ico (0 : ℝ) 1))) :
    ∃ g : (V2 × ℝ) → E,
      fF g (D2 ×ˢ Icc (-w) w) ∧
      InjOn g (D2 ×ˢ Icc (-w) w) ∧ MapsTo g (D2 ×ˢ Icc (-w) w) R ∧
      (∀ p ∈ D2 ×ˢ Icc (-w) w, g p ∈ frontier R ↔ p.1 ∈ Q2) ∧
      (∀ x ∈ Q2, ∀ t ∈ Icc (-w) w, g (x, t) = F (x, t)) ∧
      ∀ x : D2, g ((x : V2), 0) = b x := by
  obtain ⟨fp, hpp, hpi, hpm, hpc, hpl, hpb⟩ :=
    knM P hb F hF hFi hFm hcenter hw hws sW hpos
  obtain ⟨hFn, m4Z, m40, hnc, _, m41⟩ :=
    rjV P F hF hFi hFm hcenter hopen sW
  obtain ⟨fn, hnp, hni, hnm, m42, hnl, hnb⟩ :=
    knM P.reflected hb (F ∘ a9F)
      hFn m4Z m40 hnc hw hws m41 hneg
  rw [P.rjW] at hnm
  exact rjO P F fp fn hw hpp hnp hpi hni hpm hnm
    hpc m42 hpb hnb hpl hnl
theorem abIR
    {B D : Set W} {b : D2 ≃ₜ D}
    (P : bRe (aCJ B) b)
    (a : W ≃ᴬ[ℝ] V3)
    (hR : j3
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph)
      (a '' aCJ B))
    (hb : b.f8)
    (e : frontier atW ≃ₜ frontier (aCJ B)) (he : e.f8)
    (fq : ∀ (x : Q2) (hx : bVe x ∈ frontier atW),
      (b ⟨x, sphere_subset_closedBall x.property⟩ : W) =
        e ⟨bVe x, hx⟩) :
    Nonempty (dJN e) := by
  obtain ⟨F, hF, hFi, hFm, hcenter, hopen, hvalue⟩ :=
    abJy P e he fq
  obtain ⟨w, hw, hws, sW⟩ := m5a P a hR F hF hFm hcenter
  have biW : w ≤ 1 / 4 := by linarith
  have ax8 (Q : bRe (aCJ B) b)
      (hc : ∀ x ∈ Q2, F (x, 0) = Q.map (x, 0))
      (aq1 : MapsTo F (Q2 ×ˢ Icc (-w) w) (Q.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)))
      (hp : MapsTo F (Q2 ×ˢ Icc 0 w) (Q.map '' (Q2 ×ˢ Ico (0 : ℝ) 1)))
      (hn : MapsTo (F ∘ a9F) (Q2 ×ˢ Icc 0 w)
        (Q.reflected.map '' (Q2 ×ˢ Ico (0 : ℝ) 1))) :
      Nonempty (dJN e) := by
    obtain ⟨g, hg, hgi, hgm, hgb, hgl, _⟩ :=
      abJx Q hb F hF hFi hFm hc hopen hw biW aq1 hp hn
    refine ⟨{
      width := w
      anr := hw
      dXv := biW
      map := g
      afd := hg
      injective := hgi
      inside := hgm
      proper := hgb
      arn := ?_
      m3v := m5b a hR hw g hg hgi hgm hgb }⟩
    intro x t ht hs
    have hpI : ((x : V2), t) ∈ Q2 ×ˢ I :=
      ⟨x.property, by constructor <;> linarith [ht.1, ht.2]⟩
    exact (hgl x x.property t ht).trans (hvalue ((x : V2), t) hpI hs)
  rcases rjX P F hF hFi hFm hcenter hopen hw biW sW with
    ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact ax8 P hcenter sW hp hn
  · have hc : ∀ x ∈ Q2, F (x, 0) = P.reflected.map (x, 0) := by
      intro x hx
      change F (x, 0) = P.map (x, -(0 : ℝ))
      rw [neg_zero]
      exact hcenter x hx
    have aq1 : MapsTo F (Q2 ×ˢ Icc (-w) w)
        (P.reflected.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)) := by
      rw [P.rjY]
      exact sW
    have aEM : P.reflected.reflected.map = P.map := by
      funext p
      change P.map (p.1, - -p.2) = P.map p
      simp only [neg_neg, Prod.eta]
    apply ax8 P.reflected hc aq1 hp
    rwa [aEM]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [Qh L]
  {α : Type*}
  {d : α → Qa (lY ι κ L) (Fin 3 → ℝ)}
  {S : Set (lY ι κ L)}
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ L
local notation "pi" => (fun x : V =>
  (Prod.fst x, (QuotientAddGroup.mk (Prod.snd x) : (κ → ℝ) ⧸ L.toAddSubgroup)))
theorem oG.abOJ
    (s : oG d S) (hd : aex ι κ L d)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ p7 ι κ L) :
    ∃ D : Set W, D ⊆ p7 ι κ L ∧ Nonempty (adW d D S) := by
  obtain ⟨B, T, hB, hinj, hTS, hBR⟩ :=
    s.abOK ι κ L hd hdim hSR
  let D : Set W := pi '' B
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  let q0 : B → D := fun x => ⟨pi x, mem_image_of_mem pi x.property⟩
  have aVd : Qg q0 :=
    ((continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd)).comp
      continuous_subtype_val).subtype_mk _
  have bMZ : Function.Injective q0 := by
    intro x y hxy
    exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))
  have bTD : Function.Surjective q0 := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let q : B ≃ₜ D :=
    (aVd.isClosedEmbedding bMZ).isEmbedding.toHomeomorphOfSurjective bTD
  let c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨b, hb, fq⟩ := hB.aXz c
  obtain ⟨f, hf, hfeq⟩ := hb.symm
  have fxS (y : B) : pi y ∈ S ↔ (y : V) ∈ T := by
    rw [← hTS]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact hinj (hB.1 hz) y.property hzy ▸ hz
    · intro hy
      exact mem_image_of_mem pi hy
  have hPL : e5 d (pi ∘ f) (closedBall (0 : Fin 3 → ℝ) 1) := by
    let abOL := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
      (fun _ => ℝ)).symm.toContinuousAffineEquiv
    exact hd.cxg (hf.postcomp abOL.toContinuousAffineMap)
  refine ⟨D, ?_, ⟨{
    aoY := ?_
    parametrization := b.symm.trans q
    map := pi ∘ f
    map_eq := ?_
    afd := hPL
    aBy := ?_
  }⟩⟩
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨(hBR hx).1, mem_univ _⟩
  · rw [← hTS]
    exact image_mono hB.1
  · intro x
    change pi (f x) = pi (b.symm x)
    exact congrArg pi (hfeq x).symm
  · intro x
    change pi (b.symm x) ∈ S ↔ (x : Fin 3 → ℝ) ∈ sphere (0 : Fin 3 → ℝ) 1
    rw [fxS, fq, b.apply_symm_apply, frontier_closedBall _ one_ne_zero]
theorem aex.abK8
    (hd : aex ι κ L d)
    (hdim : Fintype.card ι + Fintype.card κ = 3) :
    alo d (p7 ι κ L) := by
  refine ⟨hd.domain, ?_⟩
  intro S hS ⟨s⟩
  exact s.abOJ ι κ L hd hdim (hS.trans interior_subset)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "T" => ((bjR.Circle × bjR.Circle) × bjR.Circle)
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "V3" => (Fin 3 → ℝ)
noncomputable def e4r : W ≃ₜ T :=
  (Homeomorph.uniqueProd (Fin 0 → ℝ) _).trans e4s
def c4n : W :=
  (0, QuotientAddGroup.mk (fun _ : Fin 3 => (32 : ℝ)))
noncomputable def m5v :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    ({c4n}ᶜ : Set W) ≃ₜ
      ({AddCircle.bRf (4 * (16 : ℝ)) 0}ᶜ : Set T) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  have hp : e4r c4n =
      AddCircle.bRf (4 * (16 : ℝ)) 0 :=
    abI2
  apply e4r.subtype
  intro x
  simp only [mem_compl_iff, mem_singleton_iff]
  rw [← hp]
  exact (not_congr e4r.injective.eq_iff).symm
theorem abK6
    (h : OpenPartialHomeomorph ayp.Ambient V3) (hsource : h.source = univ) :
    let Y := ({c4n}ᶜ : Set W)
    ∃ (f : W → ayp.Ambient) (e : Y → OpenPartialHomeomorph Y V3),
      IsLocalHomeomorphOn f Y ∧ j3 e univ ∧
      IsConnected (univ : Set Y) ∧ bKn (univ : Set Y) ∧
      (∀ i, EqOn (e i) (fun x : Y => h (f x)) (e i).source) ∧
      ∃ (r : ℝ) (i : Y), 0 < r ∧ r ≤ 1 / 64 ∧
        ∀ x : V3, ‖x‖ ≤ r →
          ∃ z : Y, (z : W) = (0, QuotientAddGroup.mk x) ∧
            z ∈ (e i).source ∧ e i z = h (ayp.vector x) := by
  classical
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let Q := AddCircle.bRf (4 * (16 : ℝ))
  let YT : Set T := {Q 0}ᶜ
  let Y : Set W := {c4n}ᶜ
  let a : W ≃ₜ T := e4r
  let b : Y ≃ₜ YT := m5v
  obtain ⟨f, e, hf, he, heq, r, i, hr, dsP, ana⟩ :=
    abI6 h hsource
  let e' : Y → OpenPartialHomeomorph Y V3 := fun j =>
    b.transOpenPartialHomeomorph (e (b j))
  have heq' (j : Y) : EqOn (e' j) (fun x : Y => h (f (a x))) (e' j).source := by
    intro x hx
    exact heq (b j) hx
  have hdomain : j3 e' univ := {
    cover := by
      intro x
      obtain ⟨j, hj⟩ := he.cover (b x)
      refine ⟨b.symm j, ?_⟩
      change b x ∈ (e (b (b.symm j))).source
      simpa only [b.apply_symm_apply] using hj
    compatible := by
      intro j k
      apply (amL _).mpr
      apply (adV (ContinuousAffineMap.id ℝ V3)
        ((e' j).symm.trans (e' k)).open_source).congr
      intro v hv
      change v = e' k ((e' j).symm v)
      have hkv : (e' j).symm v ∈ (e' k).source := hv.2
      have hjv : (e' j).symm v ∈ (e' j).source := (e' j).symm.map_source hv.1
      rw [heq' k hkv, ← heq' j hjv]
      exact ((e' j).right_inv hv.1).symm
    closed := isClosed_univ
    halfspace := by intro x hx; simp only [frontier_univ, mem_empty_iff_false] at hx
  }
  have hconn : IsConnected (univ : Set Y) := by
    have abNq : IsConnected (univ : Set YT) := abKd
    simpa only [preimage_univ] using b.isConnected_preimage.mpr abNq
  have j6 : bKn (univ : Set Y) := by
    have h0 : (0 : ayp.Ambient) ∈ Q.source := by
      rw [AddCircle.e4t]
      norm_num
    apply abNo Q h0
      (by norm_num [ayp.Ambient, Module.finrank_prod])
      (fun x : (univ : Set Y) => (b (x : Y) : T))
      (Topology.IsEmbedding.subtypeVal.comp
        (b.isEmbedding.comp Topology.IsEmbedding.subtypeVal))
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact (b (x : Y)).property
    · intro ht
      let tY : YT := ⟨t, ht⟩
      exact ⟨⟨b.symm tY, mem_univ _⟩,
        congrArg Subtype.val (b.apply_symm_apply tY)⟩
  refine ⟨f ∘ a, e', hf.comp a.isLocalHomeomorph.isLocalHomeomorphOn
    (fun x hx => (b ⟨x, hx⟩).property), hdomain, hconn, j6, heq',
    r, b.symm i, hr, dsP, ?_⟩
  intro x hx
  have hv : ‖ayp.vector x‖ ≤ r := by
    apply (ayp.norm_le_iff _ _).mpr
    intro j
    rw [ayp.f7Z]
    have hnorm : |x j| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
    exact hnorm.trans hx
  obtain ⟨z, hz, hzi, m5w⟩ := ana (ayp.vector x) hv
  refine ⟨b.symm z, ?_, ?_, ?_⟩
  · apply a.injective
    have hb : a (b.symm z : W) = (z : T) :=
      congrArg Subtype.val (b.apply_symm_apply z)
    rw [hb, hz]
    exact (rjy x).symm
  · change b (b.symm z) ∈ (e (b (b.symm i))).source
    simpa only [b.apply_symm_apply] using hzi
  · change e (b (b.symm i)) (b (b.symm z)) = h (ayp.vector x)
    simpa only [b.apply_symm_apply] using m5w
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abKX
    {X ι : Type*} [Qb X] [T2Space X]
    (c : ι → Qa X (Fin 3 → ℝ))
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz (Fin 3 → ℝ))
    (hcover : ∀ x : X, ∃ i, x ∈ (c i).source)
    (d : Qa X (Fin 3 → ℝ))
    (e4w : ∀ J : Finset (Fin 3), bwH (Fin 3 → ℝ) J)
    (i0 : ι) (s : Finset (Fin 3 → ℝ)) (hs : s.Nonempty)
    (hindep : AffineIndependent ℝ ((↑) : s → (Fin 3 → ℝ)))
    (koy : convexHull ℝ (s : Set (Fin 3 → ℝ)) ⊆ (c i0).target)
    {U W P : Set X} (hU : IsOpen U) (hW : IsOpen W) (hP : IsClosed P)
    (hPU : P ⊆ U)
    (hsW : (c i0).symm '' convexHull ℝ (s : Set (Fin 3 → ℝ)) ⊆ W ∩ d.source)
    (cW : (c i0).symm '' intrinsicFrontier ℝ (convexHull ℝ (s : Set (Fin 3 → ℝ))) ⊆ U)
    (hdis : Disjoint ((c i0).symm ''
      intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin 3 → ℝ)))) P)
    (fxI : ∀ i, k7 (d ∘ (c i).symm)
      ((c i).target ∩ (c i).symm ⁻¹' U)) :
    ∃ (F : X ≃ₜ X) (V S : Set X),
      IsOpen V ∧ Qd S ∧ S ⊆ W ∧ Disjoint S P ∧ EqOn F id Sᶜ ∧
      P ∪ ((c i0).symm '' convexHull ℝ (s : Set (Fin 3 → ℝ))) ⊆ V ∧
      ∀ i, k7 ((d ∘ F) ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' V) := by
  classical
  let C := convexHull ℝ (s : Set (Fin 3 → ℝ))
  let U0 := (c i0).target ∩ (c i0).symm ⁻¹' U
  let V0 := (c i0).target ∩ (c i0).symm ⁻¹' (W ∩ d.source)
  let P0 := ((c i0).target ∩ (c i0).symm ⁻¹' Pᶜ)ᶜ
  have hU0 : IsOpen U0 := (c i0).isOpen_inter_preimage_symm hU
  have hV0 : IsOpen V0 := (c i0).isOpen_inter_preimage_symm (hW.inter d.open_source)
  have hP0 : IsClosed P0 :=
    ((c i0).isOpen_inter_preimage_symm hP.isOpen_compl).isClosed_compl
  obtain ⟨J, dQ, D, h, _, _, _, _, hh, o7, hinterior, fq⟩ :=
    abQo s hs hindep
  have hpoint (x : J → ℝ) (hx : x ∈ D) : dQ (x, 0) ∈ C := by
    apply o7.subset
    exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
  have hDV (x : J → ℝ) (hx : x ∈ D) : dQ (x, 0) ∈ V0 :=
    ⟨koy (hpoint x hx), hsW (mem_image_of_mem _ (hpoint x hx))⟩
  have hDP (x : J → ℝ) (hx : x ∈ interior D) : dQ (x, 0) ∉ P0 := by
    change ¬ dQ (x, 0) ∉ (c i0).target ∩ (c i0).symm ⁻¹' Pᶜ
    apply not_not.mpr
    refine ⟨koy (hpoint x (interior_subset hx)), ?_⟩
    exact fun hxp => Set.disjoint_left.mp hdis
      (mem_image_of_mem _ ((hinterior x).mpr hx)) hxp
  have gcp (x : closedBall (0 : J → ℝ) 1) (hx : ‖(x : J → ℝ)‖ = 1) :
      dQ ((h x : J → ℝ), 0) ∈ U0 :=
    ⟨koy (hpoint _ (h x).property),
      cW (mem_image_of_mem _ ((fq x).mpr hx))⟩
  obtain ⟨p0, N0, hp0, m5p, m5q, rmh, hN0, m6S, boM, aR7⟩ :=
    abQb J h hh dQ hU0 hV0 hP0 hDV hDP gcp
  have m6T : p0.target ⊆ (c i0).target := fun _ hx => (rmh hx).1.1
  let p := p0.trans (c i0).symm
  have fuy : p.source = p0.source := by
    apply inter_eq_left.mpr
    exact fun x hx => m6T (p0.map_source hx)
  have bGc (x : Fin 3 → ℝ) : p x = (c i0).symm (p0 x) := rfl
  have jyl : p.target ⊆ (W ∩ d.source) \ P := by
    intro x hx
    have hc0 : x ∈ (c i0).source := hx.1
    have hx0 : (c i0) x ∈ p0.target := hx.2
    have adX := rmh hx0
    have hWD : x ∈ W ∩ d.source := by
      have h := adX.1.2
      change (c i0).symm ((c i0) x) ∈ W ∩ d.source at h
      rwa [(c i0).left_inv hc0] at h
    have abQp : x ∉ P := by
      have h := not_not.mp adX.2
      have hxP := h.2
      change (c i0).symm ((c i0) x) ∉ P at hxP
      rwa [(c i0).left_inv hc0] at hxP
    exact ⟨hWD, abQp⟩
  have hp : ap1 J ⊆ p.source := fuy.symm ▸ hp0
  have hpd : p.target ⊆ d.source := fun _ hx => (jyl hx).1.2
  have abQq : p0 ∈ jz (Fin 3 → ℝ) := ⟨m5p, m5q⟩
  have abp (i : ι) : p.trans (c i) ∈ jz (Fin 3 → ℝ) := by
    change (p0.trans (c i0).symm).trans (c i) ∈ _
    rw [OpenPartialHomeomorph.trans_assoc]
    exact (jz (Fin 3 → ℝ)).trans abQq (lV i0 i)
  have abQr (i : ι) : k7 (p.trans (c i)) (p.trans (c i)).source :=
    ((aTW _ _).mp (abp i)).1
  have abQs (i : ι) : k7 ((c i).symm.trans p.symm)
      ((c i).symm.trans p.symm).source :=
    ((aTW _ _).mp (abp i)).2
  let N := p.source ∩ p ⁻¹' U
  have hN : IsOpen N := p.isOpen_inter_preimage hU
  have iOW : N0 = N := by
    rw [m6S]
    ext x
    constructor
    · rintro ⟨hx, hxc, hxU⟩
      exact ⟨fuy.symm ▸ hx, hxU⟩
    · rintro ⟨hx, hxU⟩
      have hx0 : x ∈ p0.source := fuy ▸ hx
      exact ⟨hx0, m6T (p0.map_source hx0), hxU⟩
  have aXc : frontier (ap1 J) ⊆ N := iOW ▸ boM
  have m5A := abLj c hcover p d abQr hU fxI
  have gyt : (p.trans d).source = p.source := by
    apply inter_eq_left.mpr
    exact fun x hx => hpd (p.map_source hx)
  have hNN : (p.trans d).source ∩ N = N := by
    rw [gyt]
    exact inter_eq_right.mpr inter_subset_left
  obtain ⟨F, V, S, hV, hS, hSp, arE, gSr, rmi, hVpl⟩ :=
    abLk c J (e4w J) p d hp hpd abQs hU fxI
      hN aXc (hNN.symm ▸ m5A)
  have rmj : S ⊆ (W ∩ d.source) \ P := hSp.trans jyl
  have hSP : Disjoint S P := Set.disjoint_left.mpr fun _ hx => (rmj hx).2
  have hPV : P ⊆ V := by
    intro x hx
    rw [rmi]
    exact Or.inl ⟨hPU hx, fun hxS => Set.disjoint_left.mp hSP hxS hx⟩
  have hCV : (c i0).symm '' C ⊆ V := by
    rintro _ ⟨y, hy, rfl⟩
    have hyc : y ∈ (c i0).target := koy hy
    have abQu := aR7 (o7.symm.subset hy)
    rw [rmi, hNN]
    rcases abQu with hold | hnew
    · apply Or.inl
      refine ⟨hold.1.2, ?_⟩
      rw [gSr]
      rintro ⟨x, hx, hxy⟩
      have hx0 : x ∈ p0.source := hp0 hx.1
      have hpxc : p0 x ∈ (c i0).target := m6T (p0.map_source hx0)
      have heq : p0 x = y := by
        have he := congrArg (c i0) hxy
        change (c i0) ((c i0).symm (p0 x)) = (c i0) ((c i0).symm y) at he
        rwa [(c i0).right_inv hpxc, (c i0).right_inv hyc] at he
      exact hold.2 ⟨x, hx, heq⟩
    · obtain ⟨x, hx, hxy⟩ := hnew
      refine Or.inr ⟨x, ?_, ?_⟩
      · rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨iOW ▸ hx.1, hx.2⟩
      · change (c i0).symm (p0 x) = (c i0).symm y
        exact congrArg (c i0).symm hxy
  exact ⟨F, V, S, hV, hS, fun _ hx => (rmj hx).1.1,
    hSP, arE, union_subset hPV hCV, hVpl⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
  (i : Fin (F.event T hT).w6) (hi : i ∉ S)
include hi in
theorem z9f
    (aap : ConnectedComponents.mk ((aMa F T hT P S i false).map 0) =
      ConnectedComponents.mk ((aMa F T hT P S i true).map 0)) :
    ∃ beta : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
      Nonempty (a66 (aN5 F T hT P (insert i S))
        (bwE.{u} beta) (aN5 F T hT P S)) := by
  classical
  let A := aN5 F T hT P (insert i S)
  let X := aN5 F T hT P S
  let B₀ := aMa F T hT P S i false
  let B₁ := aMa F T hT P S i true
  obtain ⟨C, hC⟩ := aagF F T hT P S i aap
  have hB₀ : B₀.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1 :=
    fun _ hx => hC (Or.inl hx)
  have hB₁ : B₁.map '' Metric.closedBall 0 (5 / 4) ⊆ C.map '' Metric.ball 0 1 :=
    fun _ hx => hC (Or.inr hx)
  let p : aqG.{u}.carrier := ULift.up
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  let a : ℝ := 1 / 8
  have ha : 0 < a := by norm_num [a]
  have ha8 : a ≤ 1 / 8 := le_rfl
  let D₀ := bNa B₀ C p ha ha8 hB₀
  let D₁ := bNa B₁ C p ha ha8 hB₁
  have hdis : Disjoint (D₀.map '' Metric.ball 0 2) (D₁.map '' Metric.ball 0 2) :=
    aagG C p ha ha8 B₀ B₁ hB₀ hB₁
      (qJE F T hT P S i)
  obtain ⟨H, bP7, azj, k, eta, hk, hk2, jh, iLA, jG, j4⟩ :=
    aab9 D₀ D₁ hdis
  let b : ℝ := a * eta / 2
  have hb : 0 < b := div_pos (mul_pos ha jh) (by norm_num)
  have hba : b < a := by
    dsimp only [b]
    have h := mul_le_mul_of_nonneg_left iLA ha.le
    nlinarith
  have aam : b / a < eta := by
    dsimp only [b]
    rw [div_lt_iff₀ ha]
    nlinarith [mul_pos ha jh]
  let beta := iLB bP7 azj
    (Diffeomorph.refl (𝓡 2) aZ ∞)
  let DB := f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta
  let c := bQF F T hT P S i hi
  let V : Set X.carrier := eZU F T hT P S i C ∪ brF c
  obtain ⟨Q, hV, hQ⟩ := aagH F T hT P S i hi C p ha ha8
    hb hba hk hk2 iLA aam hB₀ hB₁ H bP7 azj jG j4
  let D := eZK C ha ha8
  let U := f5r F T hT P S i C ha ha8
  let E₀ := aagI F T hT P S i hi C ha ha8 hB₀ hB₁
  let E₁ := bYu Q
  let d := gQq F T hT P S i C ha ha8
  have hd : d.source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    aagJ F T hT P S i hi C ha ha8 hB₀ hB₁
  have agO : d '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      kbh F T hT P S i C :=
    aagK F T hT P S i C ha ha8
  have hneg : ∀ z : aZ, ∀ s ∈ Set.Ioo (-1 : ℝ) 0,
      d (z, s) = E₀.map (D.map ((1 - s) • z.val)) := by
    intro z s hs
    exact aagL F T hT P S i C ha ha8 z hs
  have hpos : ∀ z : aZ, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      d (z, s) = E₁.map (DB.map
        ((1 + s) • ((dHu p).symm z).val)) := by
    intro z s hs
    change d (z, s) = Q.inverse
      (DB.map ((1 + s) • ((dHu p).symm z).val))
    rw [aagM]
    rw [hQ _ (aagN F T hT P S i C ha ha8
      hB₀ hB₁ p z hs)]
    exact (aagO F T hT P S i C ha ha8 p z hs).symm
  refine ⟨beta, qFS D DB
    (aagP F T hT P S i hi C ha ha8 hB₀ hB₁) hV E₀ E₁
    (aagQ F T hT P S i hi C ha ha8 hB₀ hB₁)
    (dHu p).symm d hd hneg hpos ?_ ?_ (by norm_num)⟩
  · rw [agO]
    exact aagR F T hT P S i hi C ha ha8 hB₀ hB₁
  · rw [agO]
    exact aagS F T hT P S i hi C ha ha8 hB₀ hB₁
end PoincareMT.M38
end
