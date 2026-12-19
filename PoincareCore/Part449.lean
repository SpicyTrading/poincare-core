/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Complex.Angle
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import PoincareCore.Part448
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => IsCompact
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => IsManifold
local notation:max "Qj" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qf (Qc ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem ovu
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary) (time : ℝ)
    (ad9 : ℝ → P.charts.Point)
    (axj : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 ad9)
    (hp0 : Function.Periodic ad9 c9)
    (a5p : aKM P ad9 time) (q0 : Q.circle.Point)
    {e : Q.charts.Point → E}
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    {axK : E →L[ℝ] aW}
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1) e axK
      (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) degree)
    (hA : ContinuousOn A.annulus.map S) (hc1 : Continuous (e ∘ c1))
    (hp1 : Function.Periodic c1 c9)
    (hH0 : ∀ y, H0 (y + c9) = H0 y + degree)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + degree)
    (hquot : ∀ y, P.circle.quotient (H0 y) = (ad9 y).2)
    (hdegree : lO ((c9 / circumference) * degree) = lO 0)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point) (LC : aO g)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : Q.charts.Point) (v : E),
      v ∈ range (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (hmod : 0 < modulus)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ W : ah9 (n := (n + 1) + 1) e axK
          (anB Q q0 ∘ ad9) c1 H0 H1 (c9 / circumference) degree,
        A.annulus.anI B modulus ≤ W.annulus.anI B s)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (0 : ℝ) c9) :
    let dQ := aOu (g8 x0 0)
      (Real.sqrt modulus) (Real.sqrt_pos.mpr hmod).ne'
    ∃ r : ℝ, 0 < r ∧ ∃ U : aW → Q.charts.Point,
      ContMDiffOn (𝓡 2) (𝓡 ((n + 1) + 1)) 1 U
        (closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}) ∧
      EqOn U (A.annulus.map ∘ dQ) (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      ∀ z ∈ closedBall (0 : aW) r, z 1 = 0 →
        U z = anB Q q0
          (ad9 (A.arz (x0 + Real.sqrt modulus * z 0))) := by
  have hsm := fKf P Q e (he.of_le (by simp))
    hei.isEmbedding yA axK bb9 A g B hB hb hdiag hmod (ai4 modulus hmod) hA
  have hc0 : Continuous (e ∘ (anB Q q0 ∘ ad9)) :=
    he.continuous.comp ((csI Q q0).continuous.comp
      axj.continuous)
  have hp0' : Function.Periodic (anB Q q0 ∘ ad9) c9 :=
    fun x => congrArg (anB Q q0) (hp0 x)
  have abP := ovz P Q e (he.of_le (by simp)) hei
    yA axK bb9 A hc0 hc1 hp0' hp1 hH0 hH1 hdegree g B hB hb hpos hdiag
    hmod ai4 hA
  obtain ⟨C0, hC0, boc⟩ := uhi
    P Q e he hei.isEmbedding yA axK bb9 A g LC B hB hb hdiag hmod
    (ai4 modulus hmod) hA
  obtain ⟨rho, jD, hsub, beta, aam, K, hK, zQ⟩ :=
    ugX P Q time ad9 axj a5p q0
      he hei yA bb9 A (hsm.of_le (by simp)) hc1 hH0 hH1 hquot
      B hB hb hpos hC atg hmod (ai4 modulus hmod) hx0
  obtain ⟨aak, l7⟩ := juJ
    P Q time ad9 axj a5p q0 (A.arz x0)
  exact A.uhj he hei.isEmbedding yA hsm hc0 hc1
    hH0 hH1 jD aak (l7 0) hsub hK aam zQ
    g B hB hb hsymm hpos hC atg hdiag hmod abP hC0 boc
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
local notation "ClosedStrip" => Set.preimage (fun p : Plane => p 1) (Icc (0 : ℝ) 1)
theorem ukw (g : RiemannianMetric 2 Plane) :
    ∃ r : ℝ, 0 < r ∧ ∃ (K : ℝ≥0) (F : Plane → Plane)
      (aie ajd : aZI),
      LipschitzWith K F ∧ ContDiffOn ℝ ∞ F Strip ∧
      MapsTo F Strip aaP ∧
      MapsTo F ClosedStrip (closure aaP) ∧
      InjOn F bqA ∧ F '' bqA = aaP ∧
      (∀ x s : ℝ, s ∈ Icc (0 : ℝ) 1 →
        F (g8 (x + c9) s) = F (g8 x s)) ∧
      ContDiff ℝ 1 aie.map ∧ ContDiff ℝ 1 ajd.map ∧
      StrictMono aie.map ∧ StrictMono ajd.map ∧
      (∀ x : ℝ, 0 < deriv aie.map x) ∧ (∀ x : ℝ, 0 < deriv ajd.map x) ∧
      (∀ x : ℝ, F (g8 x 0) = afM (1, aie.map x / c9)) ∧
      (∀ x : ℝ, F (g8 x 1) = afM (2, ajd.map x / c9)) ∧
      (∀ p ∈ Strip,
        r * xZ g F p 0 0 = r⁻¹ * xZ g F p 1 1 ∧
          xZ g F p 0 1 = 0) ∧
      IntegrableOn (abV g F) bqA ∧
      (∫ p in bqA, abV g F p) =
        ∫ x in aaP, abV g id x := by
  obtain ⟨D⟩ := enN g
  obtain ⟨H, V, P, e, hHc, hHs, ab7, hinner, o9, hP, -, -, hdV,
    hsource, htarget, he, hes, hei, av3⟩ := ujy D
  obtain ⟨K, F, hF, hFeq, hmaps, -, p8, -, -⟩ :=
    uiw D hHc hHs ab7 hinner o9 hdV hP.ne'
      e hsource htarget he hes hei av3
  obtain ⟨aie, ajd, hs0, hs1, hm0, hm1, hd0, hd1, hb0, hb1⟩ :=
    ukk D hHc hHs ab7 hinner o9 hdV hP
      e hsource he av3 hF.continuous hFeq
  let G : Plane → Plane := F ∘ bAf
  have hGc := hF.comp bAf.lipschitz
  have aQ4 : EqOn G (czW e) Strip := by
    intro p hp
    exact hFeq (htarget ▸ hp)
  have hGs : ContDiffOn ℝ ∞ G Strip :=
    (k8o e htarget hei).congr (fun _ hp => aQ4 hp)
  have jsd {p : Plane} (hp : p ∈ Strip) : G =ᶠ[𝓝 p] czW e := by
    filter_upwards [((EuclideanSpace.proj (1 : Fin 2)).continuous.isOpen_preimage
      _ isOpen_Ioo).mem_nhds hp] with q hq
    exact aQ4 hq
  have owZ {p : Plane} (hp : p ∈ ClosedStrip) :
      bAf p ∈ closure e.target := by
    rw [htarget, k7T]
    exact hp
  have ukx : 0 < c9 := by unfold c9; positivity
  have hA : IntegrableOn (abV g id) aaP := by
    apply ((fDR g contMDiff_id).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Plane) 2)).mono_set
    intro p hp
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.le
  have hAE : abV g G =ᵐ[volume.restrict bqA]
      abV g (czW e) := by
    filter_upwards [ae_restrict_mem csO] with p hp
    exact cOx g (jsd hp.1)
  refine ⟨c9 / P, div_pos ukx hP, _, G, aie, ajd, hGc, hGs,
    ?_, fun _ hp => hmaps (owZ hp), ?_, ?_, ?_, hs0, hs1, hm0, hm1, hd0, hd1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [aQ4 hp]
    exact bWw (hsource ▸ e.map_target (htarget ▸ hp))
  · intro p hp q hq hpq
    apply k8p e hsource htarget av3 hp hq
    rw [← aQ4 hp.1, ← aQ4 hq.1]
    exact hpq
  · rw [← k8q e hsource htarget av3]
    exact (show EqOn G (czW e) bqA from
      fun _ hp => aQ4 hp.1).image_eq
  · intro x s hs
    change F (bAf (g8 (x + c9) s)) = _
    rw [ukn]
    exact p8 _ (owZ hs)
  · intro x
    change F (0, c9⁻¹ * x) = _
    simpa only [div_eq_mul_inv, mul_comm] using hb0 x
  · intro x
    change F (1, c9⁻¹ * x) = _
    simpa only [div_eq_mul_inv, mul_comm] using hb1 x
  · intro p hp
    have acN (i j : Fin 2) : xZ g G p i j =
        xZ g (czW e) p i j := by
      unfold xZ
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, aQ4 hp, (jsd hp).fderiv_eq]
    rw [acN, acN, acN]
    exact uj0 D hHs hdV hP e
      hsource htarget he hes hei hp
  · exact (uky g contMDiffOn_id hA e
      hsource htarget hei av3).congr hAE.symm
  · calc
      _ = ∫ p in bqA, abV g (czW e) p :=
        integral_congr_ae hAE
      _ = _ := ukz g contMDiffOn_id e hsource htarget hei av3
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
variable {F : Qa d6 d6}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
theorem uPz
    (right : Bool) (p : Fin B.interface.count × Bool)
    (hp : p ≠ if right then (B.agp, false) else (B.agr, true)) :
    ((B.ajE right).map '' Icc (0 : ℝ) 1) ∩ (B.face p).carrier ⊆
      range (fun k : Fin 3 => B.adI p (B.aa5 p k)) := by
  rintro x hx
  have heq := mem_singleton_iff.mp (lgZ B right p hp hx)
  have htip : (B.ajE right).map (if right then 1 else 0) =
      B.vertex (if right then (Fin.last B.interface.count, true) else (0, false)) := by
    cases right
    · rw [B.bSf]
      change B.coordinates (m8.symm (0, 0 * B.height 0)) = _
      simp only [ajc.vertex, Bool.false_eq_true, ↓reduceIte,
        B.aJ7, zero_mul]
    · rw [B.bSf]
      change B.coordinates (m8.symm (1, 1 * B.height 1)) = _
      simp only [ajc.vertex, ↓reduceIte, B.aId,
        B.interface.cGM, B.crF, one_mul]
  have hxv := heq.trans htip
  obtain ⟨k, hk⟩ := (B.kRX p _).mp (hxv ▸ hx.2)
  exact ⟨k, hk.trans hxv.symm⟩
theorem oIw
    (right : Bool) (p : Fin B.interface.count × Bool) (k : Fin 3)
    (hnot : ¬(p = (if right then (B.agp, false) else (B.agr, true)) ∧
      k = (if right then 0 else 2))) :
    (((B.face p).boundary k).map '' Icc (0 : ℝ) 1) ∩
        ((B.ajE right).map '' Icc (0 : ℝ) 1) ⊆
      range (fun j : Fin 3 => B.adI p (B.aa5 p j)) := by
  rintro x hx
  by_cases hp : p = if right then (B.agp, false) else (B.agr, true)
  · have hk : k ≠ if right then 0 else 2 := fun h => hnot ⟨hp, h⟩
    have u6 : ((B.face p).boundary (if right then 0 else 2)).map '' Icc (0 : ℝ) 1 =
        (B.ajE right).map '' Icc (0 : ℝ) 1 := by
      subst p
      cases right <;> rfl
    have hboth : x ∈
        ((B.adI p ∘ adz
          (B.aa5 p (k.succAbove 0)) (B.aa5 p (k.succAbove 1))) '' Icc (0 : ℝ) 1) ∩
        ((B.adI p ∘ adz
          (B.aa5 p ((if right then (0 : Fin 3) else 2).succAbove 0))
          (B.aa5 p ((if right then (0 : Fin 3) else 2).succAbove 1))) '' Icc (0 : ℝ) 1) := by
      simpa only [← B.ckQ p k, ← B.ckQ p (if right then 0 else 2),
        u6] using hx
    have hv := Euler.h9j (B.adI p) (B.aa5 p)
      (B.bdy p) k (if right then 0 else 2) hk hboth
    rcases hv with hv | hv
    · exact ⟨k.succAbove 0, hv.symm⟩
    · exact ⟨k.succAbove 1, (mem_singleton_iff.mp hv).symm⟩
  · apply uPz B right p hp
    exact ⟨hx.2, (B.face p).aoL.frontier_subset
      ((B.face p).aPE k hx.1)⟩
theorem uMv
    (p : Fin B.interface.count × Bool) (k : Fin 3)
    (hnot : ∀ right : Bool,
      ¬(p = (if right then (B.agp, false) else (B.agr, true)) ∧
        k = (if right then 0 else 2))) :
    (((B.face p).boundary k).map '' Icc (0 : ℝ) 1) ∩ (B.akV ∪ B.ajW) ⊆
      range (fun j : Fin 3 => B.adI p (B.aa5 p j)) := by
  rintro x ⟨byb, bIB⟩
  rcases bIB with dA2 | lg0
  · apply oIw B false p k (hnot false)
    exact ⟨byb, by
      simpa only [B.aVu, Bool.false_eq_true, ↓reduceIte] using dA2⟩
  · apply oIw B true p k (hnot true)
    exact ⟨byb, by simpa only [B.aVu, ↓reduceIte] using lg0⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oII
    {F G : Qa d6 d6}
    {lo lo' : ℝ → ℝ} {a b ua wa ub wb ra rb a' b' ua' wa' ub' wb' ra' rb' : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (B' : ajc G lo' a' b' ua' wa' ub' wb' ra' rb')
    (i : Fin B.interface.count × Bool) (j : Fin B'.interface.count × Bool)
    (hinter : (∃ k l : Fin 3, (B.face i).carrier ∩ (B'.face j).carrier =
        ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
      ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 =
        ((B'.face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ q : d6, (B.face i).carrier ∩ (B'.face j).carrier ⊆ {q}) :
    aqX (B.adI i) (B'.adI j)
      (B.aa5 i) (B'.aa5 j) := by
  rcases hinter with ⟨k, l, hk, hl⟩ | ⟨q, hq⟩
  · apply aqX.dAT k l 0 1 0 1
      (by simp) (by simp) (by simp) (by simp)
    · simpa only [uIcc_of_le zero_le_one, ← B.aLP i,
        ← B'.aLP j] using hk.trans (B.ckQ i k)
    · simpa only [uIcc_of_le zero_le_one, ← B.aLP i,
        ← B'.aLP j] using
        hk.trans (hl.trans (B'.ckQ j l))
  · by_cases hne : ((B.face i).carrier ∩ (B'.face j).carrier).Nonempty
    · have hdisjoint : Disjoint (interior (B.face i).carrier) (interior (B'.face j).carrier) := by
        apply disjoint_left.mpr
        intro z hi hj
        have hzi : z ∈ interior ((B.face i).carrier ∩ (B'.face j).carrier) := by
          rw [interior_inter]
          exact ⟨hi, hj⟩
        have h := interior_mono hq hzi
        simp only [interior_singleton, notMem_empty] at h
      have hreg : closure (interior (B.face i).carrier) = (B.face i).carrier := by
        rw [B.aLP]
        exact ckN (B.adI i) (B.aa5 i)
          (B.bdy i)
      have a2v : closure (interior (B'.face j).carrier) = (B'.face j).carrier := by
        rw [B'.aLP]
        exact ckN (B'.adI j) (B'.aa5 j)
          (B'.bdy j)
      have hleft := hdisjoint.closure_right isOpen_interior
      have hright := hdisjoint.symm.closure_right isOpen_interior
      rw [a2v] at hleft
      rw [hreg] at hright
      obtain ⟨z, hz⟩ := hne
      have hzq : z = q := mem_singleton_iff.mp (hq hz)
      have aCe : q ∈ frontier (B.face i).carrier ∩ frontier (B'.face j).carrier := by
        rw [← hzq]
        exact ⟨⟨subset_closure hz.1, fun hi => disjoint_left.mp hleft hi hz.2⟩,
          ⟨subset_closure hz.2, fun hj => disjoint_left.mp hright hj hz.1⟩⟩
      apply aqX.point q
      · rw [← B.c0p]
        exact aCe.1
      · rw [← B'.c0p]
        exact aCe.2
      · rwa [← B.aLP, ← B'.aLP]
    · apply aqX.disjoint
      rw [← B.aLP, ← B'.aLP]
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne)
theorem lfr
    {F : Qa d6 d6}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (i j : Fin B.interface.count × Bool) (hij : i ≠ j) :
    aqX (B.adI i) (B.adI j)
      (B.aa5 i) (B.aa5 j) := by
  apply oII B B i j
  rcases B.kRV i j hij with ⟨k, l, u6, hinter⟩ | ⟨v, hv⟩
  · exact Or.inl ⟨k, l, hinter, congrArg (fun e => e.map '' Icc (0 : ℝ) 1) u6⟩
  · exact Or.inr ⟨B.vertex v, hv⟩
theorem lfq
    {F G : Qa d6 d6}
    {lo lo' : ℝ → ℝ} {a b ua wa ub wb ra rb a' b' ua' wa' ub' wb' ra' rb' : ℝ}
    (B : ajc F lo a b ua wa ub wb ra rb)
    (B' : ajc G lo' a' b' ua' wa' ub' wb' ra' rb')
    (right right' : Bool)
    (hinter : B.carrier ∩ B'.carrier = (B.ajE right).map '' Icc (0 : ℝ) 1)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 =
      (B'.ajE right').map '' Icc (0 : ℝ) 1)
    (i : Fin B.interface.count × Bool) (j : Fin B'.interface.count × Bool) :
    aqX (B.adI i) (B'.adI j)
      (B.aa5 i) (B'.aa5 j) := by
  have hsub : (B.face i).carrier ∩ (B'.face j).carrier ⊆
      (B.ajE right).map '' Icc (0 : ℝ) 1 := by
    rw [← hinter]
    exact fun z hz => ⟨mem_iUnion.mpr ⟨i, hz.1⟩, mem_iUnion.mpr ⟨j, hz.2⟩⟩
  apply oII B B' i j
  by_cases hi : i = if right then (B.agp, false) else (B.agr, true)
  · by_cases hj : j = if right' then (B'.agp, false) else (B'.agr, true)
    · subst i
      subst j
      have u6 :
          ((B.face (if right then (B.agp, false) else (B.agr, true))).boundary
            (if right then 0 else 2)).map '' Icc (0 : ℝ) 1 =
              (B.ajE right).map '' Icc (0 : ℝ) 1 := by cases right <;> rfl
      have gwg :
          ((B'.face (if right' then (B'.agp, false) else (B'.agr, true))).boundary
            (if right' then 0 else 2)).map '' Icc (0 : ℝ) 1 =
              (B'.ajE right').map '' Icc (0 : ℝ) 1 := by cases right' <;> rfl
      refine Or.inl ⟨if right then 0 else 2, if right' then 0 else 2, ?_,
        u6.trans (aLO.trans gwg.symm)⟩
      rw [u6]
      apply Subset.antisymm hsub
      exact fun z hz => ⟨oIx B right hz,
        oIx B' right' (aLO ▸ hz)⟩
    · refine Or.inr ⟨(B'.ajE right').map (if right' then 1 else 0), ?_⟩
      intro z hz
      exact lgZ B' right' j hj
        ⟨aLO ▸ hsub hz, hz.2⟩
  · refine Or.inr ⟨(B.ajE right).map (if right then 1 else 0), ?_⟩
    intro z hz
    exact lgZ B right i hi ⟨hsub hz, hz.1⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uK8
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T a b : ℝ}
    (ha : 0 < a) (hb : b < T) (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qe K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (E : bWG gamma a b U) (terminal : Bool)
    {F : Qa d6 d6}
    {f : ℝ → ℝ} {a0 a1 ua wa ub wb ra rb : ℝ}
    (P : ajc F f a0 a1 ua wa ub wb ra rb)
    (hbase : (P.ajE terminal).map 0 = gamma (if terminal then a else b))
    (j8 : (if terminal then P.ajW else P.akV) =
      segment ℝ (gamma (if terminal then a else b))
        (gamma (if terminal then a else b) + E.length • E.direction (if terminal then a else b)))
    (kS : ∀ i, P.carrier ∩ (E.rE i).carrier =
      (if terminal then (if E.cut i.castSucc = a then (E.rE i).akV else ∅)
        else (if E.cut i.succ = b then (E.rE i).ajW else ∅)))
    (jG : P.akz ⊆ gamma '' Icc 0 T) (hsub : P.carrier ⊆ closure U) :
    ∃ W : Set d6, IsOpen W ∧ gamma (if terminal then a else b) ∈ W ∧
      W ∩ closure U ⊆ (⋃ i, (E.rE i).carrier) ∪ P.carrier := by
  have hn := E.count_pos
  have hab : a < b := by
    have hlt : (0 : Fin (E.count + 1)) < Fin.last E.count := hn
    simpa only [E.gvE, E.gvF] using E.aof hlt
  have hpoint : (if terminal then a else b) ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨ha.trans hab, hb⟩
    · exact ⟨ha, hab.trans hb⟩
  let i : Fin E.count := ⟨if terminal then 0 else E.count - 1, by
    cases terminal
    · change E.count - 1 < E.count
      omega
    · exact hn⟩
  have hi : E.cut (if terminal then i.castSucc else i.succ) =
      (if terminal then a else b) := by
    cases terminal
    · have hlast : i.succ = Fin.last E.count := by
        apply Fin.ext
        change (E.count - 1) + 1 = E.count
        omega
      change E.cut i.succ = b
      rw [hlast]
      exact E.gvF
    · have fO : i.castSucc = 0 := by apply Fin.ext; rfl
      change E.cut i.castSucc = a
      rw [fO]
      exact E.gvE
  have iba : ((E.rE i).ajE (!terminal)).map 0 =
      gamma (if terminal then a else b) := by
    rw [E.eJh]
    apply congrArg gamma
    cases terminal <;> exact hi
  have uPM : (if !terminal then (E.rE i).ajW else (E.rE i).akV) =
      segment ℝ (gamma (if terminal then a else b))
        (gamma (if terminal then a else b) +
          E.length • E.direction (if terminal then a else b)) := by
    cases terminal
    · change (E.rE i).ajW = segment ℝ (gamma b) (gamma b + E.length • E.direction b)
      change E.cut i.succ = b at hi
      rw [E.eNM, hi]
    · change (E.rE i).akV = segment ℝ (gamma a) (gamma a + E.length • E.direction a)
      change E.cut i.castSucc = a at hi
      rw [E.eNL, hi]
  have ahw : ((E.rE i).ajE (!terminal)).map '' Icc (0 : ℝ) 1 =
      (P.ajE terminal).map '' Icc (0 : ℝ) 1 := by
    rw [(E.rE i).aVu, P.aVu, uPM, j8]
  have hinter : (E.rE i).carrier ∩ P.carrier ⊆ frontier (E.rE i).carrier := by
    have heq : (E.rE i).carrier ∩ P.carrier =
        (if !terminal then (E.rE i).ajW else (E.rE i).akV) := by
      rw [inter_comm, kS]
      cases terminal
      · change (if E.cut i.succ = b then (E.rE i).ajW else ∅) = (E.rE i).ajW
        exact if_pos hi
      · change (if E.cut i.castSucc = a then (E.rE i).akV else ∅) = (E.rE i).akV
        exact if_pos hi
    rw [heq, ← (E.rE i).aVu (!terminal)]
    exact (E.rE i).cPt (!terminal)
  obtain ⟨W, hW, hpW, hcover⟩ := uHX hg hinj
    l7 hpoint hK (kO _ hpoint) hU hV hUV cW hfV (E.rE i) P
    (!terminal) terminal iba hbase ahw hinter
    ((E.gv3 i).trans (image_mono (Icc_subset_Icc ha.le hb.le)))
    jG (E.occupied i) hsub
  refine ⟨W, hW, hpW, hcover.trans ?_⟩
  exact union_subset_union (fun p hp => mem_iUnion.mpr ⟨i, hp⟩) Subset.rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory InnerProductGeometry
open scoped ENNReal Topology
namespace PoincareMT
theorem uEd
    {R a : ℝ} (hR : 0 < R) (ha : a ∈ Ioo (0 : ℝ) Real.pi) :
    volume {z : ℂ | ‖z‖ < R ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      z = (s : ℂ) + (t : ℂ) * ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I)} =
        ENNReal.ofReal (R ^ 2 / 2) * ENNReal.ofReal a := by
  have hnorm (z : ℂ) : ‖z‖ < R ↔ z.re ^ 2 + z.im ^ 2 < R ^ 2 := by
    have aek : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa only [Complex.normSq_apply, pow_two] using (Complex.normSq_eq_norm_sq z).symm
    constructor <;> intro h
    · rw [← aek]
      nlinarith [norm_nonneg z]
    · rw [← aek] at h
      nlinarith [norm_nonneg z]
  have hcone (z : ℂ) :
      (∃ s t : ℝ, 0 < s ∧ 0 < t ∧
        z = (s : ℂ) + (t : ℂ) * ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I)) ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
        (z.re, z.im) = (s + t * Real.cos a, t * Real.sin a) := by
    constructor
    · rintro ⟨s, t, hs, ht, rfl⟩
      refine ⟨s, t, hs, ht, ?_⟩
      apply Prod.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
    · rintro ⟨s, t, hs, ht, heq⟩
      refine ⟨s, t, hs, ht, ?_⟩
      apply Complex.ext
      · simpa only [Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero] using
          congrArg Prod.fst heq
      · simpa only [Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero] using
          congrArg Prod.snd heq
  have hset : {z : ℂ | ‖z‖ < R ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      z = (s : ℂ) + (t : ℂ) * ((Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I)} =
      Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
        ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ p = (s + t * Real.cos a, t * Real.sin a)} := by
    ext z
    change (_ ∧ _) ↔ (z.re ^ 2 + z.im ^ 2 < R ^ 2 ∧ _)
    rw [hnorm, hcone]
    rfl
  rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  exact uPw hR ha
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem lgu
    {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
    {U V K Z : Set d6}
    (C : cHK alpha beta A B U)
    (corner : Bool → J) (aCa : corner false ≠ corner true) (vertical : Bool → Bool)
    {sigma : ℝ → d6} {T : ℝ}
    (hs : ContDiff ℝ ∞ sigma) (hinj : InjOn sigma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv sigma t ≠ 0)
    (hK : IsCompact K) (kO : ∀ t ∈ Ioo (0 : ℝ) T, sigma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = sigma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (hZ : IsClosed Z) (ldI : Disjoint (sigma '' Icc 0 T) Z)
    (aSD : ∀ e, C.radius (corner e) ≤ T / 3)
    (mJ : ∀ (e : Bool) (s : ℝ),
      C.chart (corner e) (if vertical e then (0, s) else (s, 0)) =
        sigma (if e then T - s else s))
    (cQ4 : ∀ e : Bool, C.carrier (corner e) ∩ frontier U ⊆
      (fun s => sigma (if e then T - s else s)) '' Icc 0 (C.radius (corner e)) ∪ K) :
    ∃ reversed : Bool,
      let g : ℝ → d6 := fun t => sigma (if reversed then T - t else t)
      let r' (e : Bool) := C.radius (corner (if reversed then !e else e))
      ∃ E : bWG g (r' false) (T - r' true) U,
        (∀ i, Disjoint (E.rE i).carrier Z) ∧
        (∀ i, Disjoint (E.rE i).carrier K) ∧
        (∀ i, (C.carrier (corner false) ∪ C.carrier (corner true)) ∩ (E.rE i).carrier =
          (if E.cut i.castSucc = r' false then (E.rE i).akV else ∅) ∪
            (if E.cut i.succ = T - r' true then (E.rE i).ajW else ∅)) ∧
        ∀ p ∈ Icc (0 : ℝ) T, ∃ W : Set d6, IsOpen W ∧ sigma p ∈ W ∧
          W ∩ closure U ⊆ (C.carrier (corner false) ∪ C.carrier (corner true)) ∪
            ⋃ i, (E.rE i).carrier := by
  have htip (e : Bool) : (if vertical e then ((0 : ℝ), C.radius (corner e))
      else (C.radius (corner e), 0)) ∈ (C.chart (corner e)).source := by
    have hh := C.d7g (corner e) (true, true) (C.radius (corner e))
      ⟨(C.radius_pos (corner e)).le, le_rfl⟩
    simp only [awP, if_true, Prod.fst_zero, Prod.snd_zero, add_zero] at hh
    cases vertical e
    · exact hh.1
    · exact hh.2
  have aij (e : Bool) : ∃ W : Set d6, IsOpen W ∧
      sigma (if e then T else 0) ∈ W ∧ W ∩ closure U ⊆ C.carrier (corner e) := by
    have hp : sigma (if e then T else 0) = alpha (corner e) 0 := by
      have h := mJ e 0
      have hz : (if vertical e then ((0 : ℝ), 0) else (0, 0)) = (0 : ℝ × ℝ) := by simp
      rw [hz, C.base] at h
      simpa only [sub_zero] using h.symm
    exact ⟨C.neighborhood (corner e), C.a5x (corner e),
      hp.symm ▸ C.aKG (corner e), C.gv1 (corner e)⟩
  obtain ⟨reversed, d, n, c, L, G, f, ell, hn, hmono, fO, hlast, hell,
      bands, h9K, apj, hsep, hadj, kS, hcover⟩ :=
    jxl hs hinj l7 hK kO
      hU hV hUV cW hfV (fun e => C.radius (corner e))
      (fun e => C.radius_pos (corner e)) aSD (fun e => C.chart (corner e))
      (fun e => C.cap (corner e)) (fun e => C.positive (corner e)) vertical
      (fun e => C.erR (corner e)) (fun e => C.erS (corner e))
      (fun e => C.cHO (corner e)) (fun e => C.dQv (corner e))
      (fun e => C.dQw (corner e)) (fun e => C.erT (corner e))
      (fun e => C.erU (corner e)) mJ htip hZ.isOpen_compl
      (fun _ hp => disjoint_left.mp ldI hp) (fun e => C.occupied (corner e))
      (C.separated aCa) cQ4 aij
  let g : ℝ → d6 := fun t => sigma (if reversed then T - t else t)
  let r' (e : Bool) := C.radius (corner (if reversed then !e else e))
  let E : bWG g (r' false) (T - r' true) U :=
    { count := n
      count_pos := hn
      cut := c
      aof := hmono
      gvE := fO
      gvF := hlast
      direction := d
      frame := L
      parameter := G
      graph := f
      length := ell
      length_pos := hell
      rE := bands
      dAN := fun i => (apj i).1
      eNL := fun i => (apj i).2.1
      eNM := fun i => (apj i).2.2.1
      occupied := fun i => (apj i).2.2.2.1
      cQP := fun i => (apj i).2.2.2.2
      separated := hsep
      adjacent := hadj }
  have jG (i : Fin E.count) : (E.rE i).akz ⊆ sigma '' Ioo 0 T := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := E.gv3 i hp
    refine ⟨if reversed then T - t else t, ?_, rfl⟩
    have h0 : 0 < r' false := C.radius_pos _
    have h1 : 0 < r' true := C.radius_pos _
    cases reversed
    · change t ∈ Ioo 0 T
      exact ⟨h0.trans_le ht.1, by linarith only [h1, ht.2]⟩
    · change T - t ∈ Ioo 0 T
      constructor <;> linarith only [h0, h1, ht.1, ht.2]
  have bqC : Disjoint (sigma '' Ioo 0 T) K := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩
    exact kO t ht
  have hrest := (leJ
    (fun i => (E.rE i).carrier) (fun i => (E.rE i).akz)
    (fun i => (E.rE i).aoL) hU cW bqC jG E.cQP).2
  refine ⟨reversed, E, fun i => disjoint_left.mpr (fun _ hp => h9K i hp),
    ?_, kS, ?_⟩
  · intro i
    exact disjoint_left.mpr (fun p hp hpk => hrest hpk (mem_iUnion.mpr ⟨i, hp⟩))
  · intro p hp
    have u7 : (if reversed then T - p else p) ∈ Icc (0 : ℝ) T := by
      cases reversed
      · exact hp
      · change T - p ∈ Icc 0 T
        constructor <;> linarith only [hp.1, hp.2]
    obtain ⟨W, hW, hpW, hcov⟩ := hcover _ u7
    refine ⟨W, hW, ?_, hcov⟩
    cases reversed
    · exact hpW
    · simpa only [if_true, sub_sub_cancel] using hpW
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uGY
    {gamma : Bool → ℝ → d6} {T b : Bool → ℝ}
    {U C : Set d6} (P Q : daz gamma T b U)
    (e : Bool) {a d : ℝ} (E : bWG (gamma e) a d U)
    (hell : E.length ≤ 1) (aph : b e = if e then a else d)
    (hdir : E.direction (if e then a else d) =
      (if e then P.cfW else P.cfV) • P.direction)
    (ldQ : Q.direction = P.direction)
    (uGZ : (if e then Q.cfW else Q.cfV) =
      E.length * (if e then P.cfW else P.cfV))
    (abf : ∀ z ∈ Icc (0 : ℝ) 1, gamma e (if e then d else a) +
      z • E.direction (if e then d else a) ∈ C)
    (hC : Disjoint C ((P.rE e).carrier ∪ (P.rE (!e)).carrier))
    (hnew : ∀ j, (Q.rE j).carrier ⊆ (P.rE j).carrier)
    (o9 : (Q.rE e).carrier ∩
      (if e then (P.rE e).ajW else (P.rE e).akV) =
        (if e then (Q.rE e).ajW else (Q.rE e).akV))
    (kS : ∀ i, (C ∪ ((P.rE e).carrier ∪ (P.rE (!e)).carrier)) ∩
      (E.rE i).carrier = (if E.cut i.castSucc = a then (E.rE i).akV else ∅) ∪
        (if E.cut i.succ = d then (E.rE i).ajW else ∅)) :
    (if e then (Q.rE e).ajW else (Q.rE e).akV) =
      segment ℝ (gamma e (if e then a else d))
        (gamma e (if e then a else d) + E.length • E.direction (if e then a else d)) ∧
    ∀ i,
      C ∩ (E.rE i).carrier =
        (if e then (if E.cut i.succ = d then (E.rE i).ajW else ∅)
          else (if E.cut i.castSucc = a then (E.rE i).akV else ∅)) ∧
      (Q.rE e).carrier ∩ (E.rE i).carrier =
        (if e then (if E.cut i.castSucc = a then (E.rE i).akV else ∅)
          else (if E.cut i.succ = d then (E.rE i).ajW else ∅)) ∧
      Disjoint (Q.rE (!e)).carrier (E.rE i).carrier := by
  have j8 : (if e then (Q.rE e).ajW else (Q.rE e).akV) =
      segment ℝ (gamma e (if e then a else d))
        (gamma e (if e then a else d) + E.length • E.direction (if e then a else d)) := by
    rw [Q.uG0, aph, ldQ, uGZ, hdir, smul_smul]
  have hBZ : (P.rE e).carrier ∩ (P.rE (!e)).carrier ⊆
      if e then (P.rE e).akV else (P.rE e).ajW := by
    cases e
    · exact (P.intersection.trans (P.h9N false).symm).subset
    · exact ((inter_comm _ _).trans (P.intersection.trans (P.h9N true).symm)).subset
  have uG1 : (if e then (Q.rE e).ajW else (Q.rE e).akV) ⊆
      if e then (P.rE e).ajW else (P.rE e).akV :=
    fun _ hp => (o9.symm.subset hp).2
  have fK8 : (if e then (Q.rE e).ajW else (Q.rE e).akV) ⊆
      (Q.rE e).carrier := by
    rw [← (Q.rE e).aVu e]
    exact ((Q.rE e).cPt e).trans
      (Q.rE e).aoL.frontier_subset
  have oFg : segment ℝ (gamma e (if e then d else a))
      (gamma e (if e then d else a) + E.length • E.direction (if e then d else a)) ⊆ C := by
    rw [← d66 _ _ E.length_pos.le]
    rintro p ⟨z, hz, rfl⟩
    exact abf z ⟨hz.1, hz.2.trans hell⟩
  refine ⟨j8, ?_⟩
  intro i
  let S := if e then (if E.cut i.succ = d then (E.rE i).ajW else ∅)
    else (if E.cut i.castSucc = a then (E.rE i).akV else ∅)
  let R := if e then (if E.cut i.castSucc = a then (E.rE i).akV else ∅)
    else (if E.cut i.succ = d then (E.rE i).ajW else ∅)
  have hS : S ⊆ C := by
    intro p hp
    cases e
    · change p ∈ (if E.cut i.castSucc = a then (E.rE i).akV else ∅) at hp
      split_ifs at hp with he
      · rw [E.eNL, he] at hp
        exact oFg hp
      · exact hp.elim
    · change p ∈ (if E.cut i.succ = d then (E.rE i).ajW else ∅) at hp
      split_ifs at hp with he
      · rw [E.eNM, he] at hp
        exact oFg hp
      · exact hp.elim
  have eNP : R ⊆ (if e then (Q.rE e).ajW else (Q.rE e).akV) := by
    intro p hp
    rw [j8]
    cases e
    · change p ∈ (if E.cut i.succ = d then (E.rE i).ajW else ∅) at hp
      split_ifs at hp with he
      · rw [E.eNM, he] at hp
        exact hp
      · exact hp.elim
    · change p ∈ (if E.cut i.castSucc = a then (E.rE i).akV else ∅) at hp
      split_ifs at hp with he
      · rw [E.eNL, he] at hp
        exact hp
      · exact hp.elim
  have hR : R ⊆ (if e then (P.rE e).ajW else (P.rE e).akV) ∩
      (Q.rE e).carrier := subset_inter (eNP.trans uG1) (eNP.trans fK8)
  have bcj : (C ∪ ((P.rE e).carrier ∪ (P.rE (!e)).carrier)) ∩
      (E.rE i).carrier = S ∪ R := by
    rw [kS]
    cases e
    · rfl
    · exact union_comm _ _
  exact uGj (P.rE e) e hBZ hC
    (hnew e) (hnew (!e)) hS hR bcj
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uKI
    (gamma : Bool → ℝ → d6) (T r b : Bool → ℝ)
    (hg : ∀ e, ContDiff ℝ ∞ (gamma e)) (hr : ∀ e, 0 < r e) (hrT : ∀ e, r e < T e)
    (hb : ∀ e, b e ∈ Ioo (0 : ℝ) (T e))
    (o8 : ∀ e : Bool, (if e then b e else r e) < if e then T e - r e else b e)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e)))
    (l7 : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e),
      gamma e t ∉ gamma (!e) '' Icc 0 (T (!e)) ∪ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : ∀ e, frontier U = gamma e '' Icc 0 (T e) ∪
      (gamma (!e) '' Icc 0 (T (!e)) ∪ K))
    (hfV : frontier V = frontier U)
    (acX : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma e t + z • ajJ (deriv (gamma e) t) ∈ U)
    (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive : Bool → Bool)
    (hcap : ∀ e i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
      ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
      ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
      (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
      (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
      (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
        (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆
        H e '' ((H e).source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ (e : Bool) (s : ℝ), H e (s, 0) = gamma e (if e then T e - s else s))
    (htip : ∀ e, (r e, (0 : ℝ)) ∈ (H e).source)
    (L : Bool → (ℝ × ℝ) ≃L[ℝ] d6) (f : Bool → ℝ → ℝ)
    (a0 a1 ua wa ub wb ra rb : Bool → ℝ) (ha01 : ∀ e, a0 e < a1 e)
    (P : ∀ e, ajc
      (m8.trans (L e)).toHomeomorph.toOpenPartialHomeomorph
      (f e) (a0 e) (a1 e) (ua e) (wa e) (ub e) (wb e) (ra e) (rb e))
    (hbase : ∀ e : Bool,
      L e (if e then a1 e else a0 e, f e (if e then a1 e else a0 e)) = gamma e (b e))
    (azZ : ∀ e : Bool, ∃ speed : ℝ, 0 < speed ∧
      deriv (gamma e) (b e) = speed • L e (1, deriv (f e) (if e then a1 e else a0 e)))
    (adx : ∀ e : Bool, 0 < inner ℝ (ajJ (deriv (gamma e) (b e)))
      (if e then L e (ub e, wb e) else L e (ua e, wa e)))
    (jG : ∀ e : Bool,
      (P e).akz = if e then gamma e '' Icc 0 (b e) else gamma e '' Icc (b e) (T e))
    (hopen : ∀ e, (P e).carrier \ (P e).akz ⊆ U)
    {delta : ℝ} (hdelta : 0 < delta) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) →
    (∀ e, Disjoint (C e) ((P false).carrier ∪ (P true).carrier)) →
    (∀ e, Disjoint (C e) (gamma (!e) '' Icc 0 (T (!e)))) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma e (if e then T e - s else s)) '' Icc 0 (r e) ∪
        (gamma (!e) '' Icc 0 (T (!e)) ∪ K)) →
    (∀ e : Bool, ∃ W : Set d6, IsOpen W ∧
      gamma e (if e then T e else 0) ∈ W ∧ W ∩ closure U ⊆ C e) →
    ∃ E : ∀ e : Bool, bWG (gamma e)
        (if e then b e else r e) (if e then T e - r e else b e) U,
      (∀ e : Bool,
        (E e).length ≤ 1 ∧ (E e).length * (if e then rb e else ra e) < delta ∧
        (E e).direction (if e then T e - r e else r e) =
          F e (true, positive e) (0, r e) - F e (true, positive e) (r e, 0) ∧
        (E e).direction (b e) = (if e then rb e else ra e) •
          (if e then L e (ub e, wb e) else L e (ua e, wa e)) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, gamma e (if e then T e - r e else r e) +
          z • (E e).direction (if e then T e - r e else r e) ∈ C e) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, gamma e (b e) + z • (E e).direction (b e) ∈
          (P e).carrier ∪ (P (!e)).carrier) ∧
        (∀ i, ((E e).rE i).carrier ⊆ (C (!e))ᶜ) ∧
        (∀ i, (C e ∪ ((P e).carrier ∪ (P (!e)).carrier)) ∩ ((E e).rE i).carrier =
          (if (E e).cut i.castSucc = (if e then b e else r e)
            then ((E e).rE i).akV else ∅) ∪
          (if (E e).cut i.succ = (if e then T e - r e else b e)
            then ((E e).rE i).ajW else ∅)) ∧
        ∀ p ∈ (if e then Ioc (b e) (T e) else Ico 0 (b e)),
          ∃ W : Set d6, IsOpen W ∧ gamma e p ∈ W ∧
            W ∩ closure U ⊆ C e ∪ ⋃ i, ((E e).rE i).carrier) ∧
      (∀ i j, Disjoint ((E false).rE i).carrier ((E true).rE j).carrier) ∧
      IsOpen ((⋃ i, ((E false).rE i).carrier) ∪ (⋃ i, ((E true).rE i).carrier))ᶜ ∧
      K ⊆ ((⋃ i, ((E false).rE i).carrier) ∪ (⋃ i, ((E true).rE i).carrier))ᶜ := by
  classical
  intro C aBf hCP fLL bao aij
  have bSD (e : Bool) : IsClosed (C e) := by
    apply IsCompact.isClosed
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    exact d6Y (F e i) (hcap e i).1
  have uQj (e : Bool) : (P e).akz ⊆ gamma e '' Icc 0 (T e) := by
    rw [jG]
    cases e
    · exact image_mono (Icc_subset_Icc (hb false).1.le le_rfl)
    · exact image_mono (Icc_subset_Icc le_rfl (hb true).2.le)
  have cAi (e : Bool) : (P (!e)).carrier ∩ frontier U ⊆
      gamma (!e) '' Icc 0 (T (!e)) ∪ K := by
    rintro p ⟨hp, hpf⟩
    by_cases hl : p ∈ (P (!e)).akz
    · exact Or.inl (uQj (!e) hl)
    · exact ((disjoint_frontier_iff_isOpen.mpr hU).le_bot
        ⟨hpf, hopen (!e) ⟨hp, hl⟩⟩).elim
  have oL (e : Bool) : (P e).carrier ∪ (P (!e)).carrier =
      (P false).carrier ∪ (P true).carrier := by
    cases e
    · rfl
    · exact union_comm _ _
  have uQk (e : Bool) :
      IsCompact (gamma (!e) '' Icc 0 (T (!e)) ∪ K) :=
    (isCompact_Icc.image (hg (!e)).continuous).union hK
  have uQl (e : Bool) : Disjoint (gamma e '' Ioo 0 (T e))
      (gamma (!e) '' Icc 0 (T (!e)) ∪ K) := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ hp
    exact kO e t ht hp
  have aIF (e : Bool) : Icc (if e then b e else r e) (if e then T e - r e else b e) ⊆
      Ioo (0 : ℝ) (T e) := by
    intro t ht
    cases e
    · exact ⟨(hr false).trans_le ht.1, ht.2.trans_lt (hb false).2⟩
    · exact ⟨(hb true).1.trans_le ht.1, ht.2.trans_lt (sub_lt_self _ (hr true))⟩
  have c7f (e : Bool) (O : Set d6) (hO : IsOpen O)
      (d6Z : gamma e '' Icc (if e then b e else r e)
        (if e then T e - r e else b e) ⊆ O) :=
    uQm (hg e) (hr e) (hrT e) (hb e) hdelta e
      (o8 e) (hinj e) (l7 e) (uQk e) (kO e)
      hU hV hUV (cW e) hfV (acX e) (H e) (F e) (positive e) false
      (fun i => (hcap e i).1) (fun i => (hcap e i).2.1) (fun i => (hcap e i).2.2.1)
      (fun i => (hcap e i).2.2.2.1) (fun i => (hcap e i).2.2.2.2.1)
      (fun i => (hcap e i).2.2.2.2.2.1) (fun i => (hcap e i).2.2.2.2.2.2)
      (mJ e) (htip e) (L e) (ha01 e) (P e) (hbase e) (azZ e) (adx e)
      (jG e) (hopen e) (P (!e)).aoL (cAi e) hO d6Z
      (aBf e) (by rw [oL]; exact hCP e) (bao e) (aij e)
  obtain ⟨E0, hE0⟩ := c7f false (C true)ᶜ (bSD true).isOpen_compl (by
    intro p hp
    exact fun hpC => disjoint_left.mp (fLL true) hpC
      (image_mono (fun _ ht => Ioo_subset_Icc_self (aIF false ht)) hp))
  have oIS (e : Bool)
      (E : bWG (gamma e)
        (if e then b e else r e) (if e then T e - r e else b e) U) :
      IsOpen (⋃ i, (E.rE i).carrier)ᶜ ∧
        gamma (!e) '' Icc 0 (T (!e)) ∪ K ⊆ (⋃ i, (E.rE i).carrier)ᶜ :=
    leJ
      (fun i => (E.rE i).carrier) (fun i => (E.rE i).akz)
      (fun i => (E.rE i).aoL) hU (cW e) (uQl e)
      (fun i => (E.gv3 i).trans (image_mono (aIF e))) E.cQP
  have ctg := oIS false E0
  let O1 := (C false ∪ ⋃ i, (E0.rE i).carrier)ᶜ
  have hO1 : IsOpen O1 :=
    ((bSD false).union
      (isClosed_iUnion_of_finite (fun i => (E0.rE i).aoL))).isOpen_compl
  obtain ⟨E1, hE1⟩ := c7f true O1 hO1 (by
    intro p hp
    have eOa := image_mono (fun _ ht => Ioo_subset_Icc_self (aIF true ht)) hp
    rintro (hpC | hpE)
    · exact disjoint_left.mp (fLL false) hpC eOa
    · exact ctg.2 (Or.inl eOa) hpE)
  let E (e : Bool) : bWG (gamma e)
      (if e then b e else r e) (if e then T e - r e else b e) U :=
    Bool.rec E0 E1 e
  have c0o := oIS true E1
  have oIT := hE1.2.2.2.2.2.2.1
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro e
    cases e
    · exact hE0
    · refine ⟨hE1.1, hE1.2.1, hE1.2.2.1, hE1.2.2.2.1,
        hE1.2.2.2.2.1, hE1.2.2.2.2.2.1, ?_, hE1.2.2.2.2.2.2.2⟩
      intro i p hp hpC
      exact oIT i hp (Or.inl hpC)
  · intro i j
    exact disjoint_left.mpr (fun p h0 h1 => oIT j h1 (Or.inr (mem_iUnion.mpr ⟨i, h0⟩)))
  · exact ((isClosed_iUnion_of_finite (fun i => (E0.rE i).aoL)).union
      (isClosed_iUnion_of_finite (fun i => (E1.rE i).aoL))).isOpen_compl
  · intro p hp
    rintro (h0 | h1)
    · exact ctg.2 (Or.inr hp) h0
    · exact c0o.2 (Or.inr hp) h1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
open Poincare.Topology.Plane.anf PoincareMT.Topology.Surface
namespace PoincareMT
private theorem uLr
    {X : Type*} (f : Fin 3 → X → ℝ) (K : Set X)
    (horder : ∀ i j, (∀ x ∈ K, f i x ≤ f j x) ∨ (∀ x ∈ K, f j x ≤ f i x)) :
    ∃ i, ∀ j x, x ∈ K → f i x ≤ f j x := by
  rcases horder 0 1 with h01 | h10
  · rcases horder 0 2 with h02 | h20
    · refine ⟨0, ?_⟩
      intro j x hx
      fin_cases j
      · exact le_rfl
      · exact h01 x hx
      · exact h02 x hx
    · refine ⟨2, ?_⟩
      intro j x hx
      fin_cases j
      · exact h20 x hx
      · exact (h20 x hx).trans (h01 x hx)
      · exact le_rfl
  · rcases horder 1 2 with h12 | h21
    · refine ⟨1, ?_⟩
      intro j x hx
      fin_cases j
      · exact h10 x hx
      · exact le_rfl
      · exact h12 x hx
    · refine ⟨2, ?_⟩
      intro j x hx
      fin_cases j
      · exact (h21 x hx).trans (h10 x hx)
      · exact h21 x hx
      · exact le_rfl
private theorem uLs
    (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) :
    convexHull ℝ (range b) ∩ {z | b.coord i z = 0} =
      affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  rw [fLW (range b) (b.coord i)
    (by rintro z ⟨j, rfl⟩; rw [b.coord_apply]; split_ifs <;> norm_num)]
  rw [affineSegment_eq_segment, ← convexHull_pair]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨j, rfl⟩, hj⟩
    have hji : j ≠ i := by intro h; subst j; simp at hj
    fin_cases i <;> fin_cases j <;> simp_all [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  · rintro (rfl | rfl)
    · refine ⟨mem_range_self _, ?_⟩
      fin_cases i <;> simp [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
    · refine ⟨mem_range_self _, ?_⟩
      fin_cases i <;> simp [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
theorem uLt
    (b : AffineBasis (Fin 3) ℝ Plane) {K : Set Plane}
    (hK : K ⊆ convexHull ℝ (range b))
    (horder : ∀ i j, (∀ x ∈ K, b.coord i x ≤ b.coord j x) ∨
      (∀ x ∈ K, b.coord j x ≤ b.coord i x)) :
    ∃ i : Fin 3, K ∩ frontier (convexHull ℝ (range b)) ⊆
      affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1)) := by
  obtain ⟨i, hi⟩ := uLr (fun j x => b.coord j x) K horder
  refine ⟨i, ?_⟩
  rintro x ⟨hxK, ag8⟩
  have daD := hK hxK
  have hnonneg : ∀ j, 0 ≤ b.coord j x := by
    simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using daD
  have hnot : ¬ ∀ j, 0 < b.coord j x := by
    simpa only [b.interior_convexHull, mem_ofPred_eq] using ag8.2
  obtain ⟨j, hj⟩ := not_forall.mp hnot
  have hzero : b.coord i x = 0 :=
    le_antisymm ((hi j x hxK).trans (not_lt.mp hj)) (hnonneg i)
  rw [← uLs b i]
  exact ⟨daD, hzero⟩
theorem uLu
    (b : AffineBasis (Fin 3) ℝ Plane) {K : Set Plane}
    (horder : ∀ i j, (∀ x ∈ K, b.coord i x ≤ b.coord j x) ∨
      (∀ x ∈ K, b.coord j x ≤ b.coord i x))
    (i j : Fin 3) (hi : b i ∈ K) (hj : b j ∈ K) : i = j := by
  by_contra hij
  rcases horder i j with hle | hge
  · have h := hle (b i) hi
    norm_num [b.coord_apply, Ne.symm hij] at h
  · have h := hge (b j) hj
    norm_num [b.coord_apply, hij] at h
theorem uLv
    (b : AffineBasis (Fin 3) ℝ Plane) :
    ∃ M : vE,
      M.tobzA.support = convexHull ℝ (range b) ∧
      M.tobzA.caI (vE.single b b.ind).tobzA ∧
      (∀ t : M.Triangle, ∃ i : Fin 3,
        M.azs t.1 ∩ frontier (convexHull ℝ (range b)) ⊆
          affineSegment ℝ (b (i.succAbove 0)) (b (i.succAbove 1))) ∧
      (∀ (t : M.Triangle) (i j : Fin 3),
        b i ∈ M.azs t.1 → b j ∈ M.azs t.1 → i = j) := by
  classical
  let lines := (Finset.univ : Finset (Fin 3 × Fin 3)).toList.map
    (fun p => b.coord p.1 - b.coord p.2)
  let M := (vE.single b b.ind).ac7 lines
  have hsupport : M.tobzA.support = convexHull ℝ (range b) := by
    rw [vE.bxH, vE.bH4]
  have horder (t : M.Triangle) (i j : Fin 3) :
      (∀ x ∈ M.azs t.1, b.coord i x ≤ b.coord j x) ∨
        (∀ x ∈ M.azs t.1, b.coord j x ≤ b.coord i x) := by
    have hmem : b.coord i - b.coord j ∈ lines := by
      apply List.mem_map.mpr
      exact ⟨(i, j), by simp, rfl⟩
    have hmono := (vE.single b b.ind).dNG
      lines hmem
    rcases hmono.d4w M t with hnonneg | atw
    · right
      intro x hx
      exact sub_nonneg.mp (hnonneg x hx)
    · left
      intro x hx
      exact sub_nonpos.mp (atw x hx)
  refine ⟨M, hsupport, (vE.single b b.ind).dQy lines, ?_, ?_⟩
  · intro t
    apply uLt b ?_ (horder t)
    intro x hx
    rw [← hsupport, vE.toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨t.1, t.2, hx⟩
  · intro t i j hi hj
    exact uLu b (horder t) i j hi hj
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uLF
    {alpha beta : ℝ → d6} (ha : ContDiff ℝ ∞ alpha)
    (hb : ContDiff ℝ ∞ beta) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (bfC : ∀ t ∈ Ioo (0 : ℝ) A, deriv alpha t ≠ 0)
    (bi5 : ∀ t ∈ Ioo (0 : ℝ) B, deriv beta t ≠ 0)
    (hinter : (alpha '' Icc 0 A) ∩ (beta '' Icc 0 B) ⊆ {alpha 0, alpha A})
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (bAl : LinearIndependent ℝ
      (![deriv alpha 0, deriv beta 0] : Fin 2 → d6))
    (bAk : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = alpha '' Icc 0 A ∪ beta '' Icc 0 B)
    (hfV : frontier V = frontier U) :
    ∃ (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6) (r : Bool → ℝ)
      (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (W : Bool → Set d6) (positive : Bool → Bool),
      let C (e : Bool) (i : Bool × Bool) :=
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
      let D (e : Bool) := ⋃ i,
        ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)), C e i
      (∀ e : Bool,
        0 < r e ∧ r e ≤ min A B / 3 ∧ (0 : ℝ × ℝ) ∈ (H e).source ∧
        H e 0 = alpha (if e then A else 0) ∧
        ContDiffOn ℝ ∞ (H e) (H e).source ∧ ContDiffOn ℝ ∞ (H e).symm (H e).target ∧
        (∀ s : ℝ, H e (s, 0) = alpha (if e then A - s else s)) ∧
        (∀ s : ℝ, H e (0, s) = beta (if e then B - s else s)) ∧
        (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) (r e),
          aey 0 i (s, 0) ∈ (H e).source ∧
          aey 0 i (0, s) ∈ (H e).source) ∧
        (∀ q ∈ (H e).source, H e q ∈ frontier U ↔
          (q.1 = 0 ∧ 0 ≤ q.2) ∨ (0 ≤ q.1 ∧ q.2 = 0)) ∧
        (∀ q ∈ (H e).source, H e q ∈ closure U ↔
          if positive e then 0 ≤ q.1 ∧ 0 ≤ q.2 else q.1 ≤ 0 ∨ q.2 ≤ 0) ∧
        (∀ i,
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source ∧
          (F e i).target ⊆ (H e).target ∧
          ContDiffOn ℝ ∞ (F e i) (F e i).source ∧
          ContDiffOn ℝ ∞ (F e i).symm (F e i).target ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (s, 0) = H e (aey 0 i (s, 0))) ∧
          (∀ s ∈ Icc (0 : ℝ) (r e), F e i (0, s) = H e (aey 0 i (0, s))) ∧
          (∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
            (1 - t) • F e i (r e, 0) + t • F e i (0, r e)) ∧
          C e i ⊆ H e '' ((H e).source ∩ (aey 0 i) ''
            {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
          C e i ∩ H e '' ((H e).source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
            H e '' ((aey 0 i) ''
              ((Icc (0 : ℝ) (r e) ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) (r e))))) ∧
        IsOpen (W e) ∧ alpha (if e then A else 0) ∈ W e ∧
        IsCompact (D e) ∧ D e ⊆ closure U ∧ W e ∩ closure U ⊆ D e ∧
        D e ∩ frontier U =
          (fun s => alpha (if e then A - s else s)) '' Icc 0 (r e) ∪
          (fun s => beta (if e then B - s else s)) '' Icc 0 (r e)) ∧
      Disjoint (D false) (D true) ∧
    ∃ ctd : Bool,
      let g0 : ℝ → d6 := fun t => alpha (if ctd then A - t else t)
      let r0 (e : Bool) := r (if ctd then !e else e)
      ∃ (d0 : ℝ → d6) (n0 : ℕ) (c0 : Fin (n0 + 1) → ℝ)
        (L0 : Fin n0 → d6 ≃L[ℝ] (ℝ × ℝ))
        (G0 : Fin n0 → OpenPartialHomeomorph ℝ ℝ) (f0 : Fin n0 → ℝ → ℝ) (a0C : ℝ),
        0 < n0 ∧ StrictMono c0 ∧ c0 0 = r0 false ∧ c0 (Fin.last n0) = A - r0 true ∧ 0 < a0C ∧
        ∃ B0 : ∀ i : Fin n0,
          ajc
            (m8.trans (L0 i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f0 i) (G0 i (c0 i.castSucc)) (G0 i (c0 i.succ))
            (L0 i (d0 (c0 i.castSucc))).1 (L0 i (d0 (c0 i.castSucc))).2
            (L0 i (d0 (c0 i.succ))).1 (L0 i (d0 (c0 i.succ))).2 a0C a0C,
          (∀ i, (B0 i).akz = g0 '' Icc (c0 i.castSucc) (c0 i.succ) ∧
            (B0 i).akV = segment ℝ (g0 (c0 i.castSucc))
              (g0 (c0 i.castSucc) + a0C • d0 (c0 i.castSucc)) ∧
            (B0 i).ajW = segment ℝ (g0 (c0 i.succ))
              (g0 (c0 i.succ) + a0C • d0 (c0 i.succ)) ∧
            (B0 i).carrier ⊆ closure U ∧ (B0 i).carrier \ (B0 i).akz ⊆ U) ∧
          (∀ i j : Fin n0, i.succ < j.castSucc → Disjoint (B0 i).carrier (B0 j).carrier) ∧
          (∀ i j : Fin n0, i.succ = j.castSucc →
            (B0 i).carrier ∩ (B0 j).carrier = segment ℝ (g0 (c0 i.succ))
              (g0 (c0 i.succ) + a0C • d0 (c0 i.succ))) ∧
          (∀ i, (D false ∪ D true) ∩ (B0 i).carrier =
            (if c0 i.castSucc = r0 false then (B0 i).akV else ∅) ∪
              (if c0 i.succ = A - r0 true then (B0 i).ajW else ∅)) ∧
          (∀ p ∈ Icc (0 : ℝ) A, ∃ W : Set d6,
            IsOpen W ∧ g0 p ∈ W ∧
              W ∩ closure U ⊆ (D false ∪ D true) ∪ ⋃ i, (B0 i).carrier) ∧
    ∃ c0n : Bool,
      let g1 : ℝ → d6 := fun t => beta (if c0n then B - t else t)
      let r1 (e : Bool) := r (if c0n then !e else e)
      ∃ (d1 : ℝ → d6) (n1 : ℕ) (c1 : Fin (n1 + 1) → ℝ)
        (L1 : Fin n1 → d6 ≃L[ℝ] (ℝ × ℝ))
        (G1 : Fin n1 → OpenPartialHomeomorph ℝ ℝ) (f1 : Fin n1 → ℝ → ℝ) (bPa : ℝ),
        0 < n1 ∧ StrictMono c1 ∧ c1 0 = r1 false ∧ c1 (Fin.last n1) = B - r1 true ∧ 0 < bPa ∧
        ∃ B1 : ∀ i : Fin n1,
          ajc
            (m8.trans (L1 i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f1 i) (G1 i (c1 i.castSucc)) (G1 i (c1 i.succ))
            (L1 i (d1 (c1 i.castSucc))).1 (L1 i (d1 (c1 i.castSucc))).2
            (L1 i (d1 (c1 i.succ))).1 (L1 i (d1 (c1 i.succ))).2 bPa bPa,
          (∀ i, (B1 i).akz = g1 '' Icc (c1 i.castSucc) (c1 i.succ) ∧
            (B1 i).akV = segment ℝ (g1 (c1 i.castSucc))
              (g1 (c1 i.castSucc) + bPa • d1 (c1 i.castSucc)) ∧
            (B1 i).ajW = segment ℝ (g1 (c1 i.succ))
              (g1 (c1 i.succ) + bPa • d1 (c1 i.succ)) ∧
            (B1 i).carrier ⊆ closure U ∧ (B1 i).carrier \ (B1 i).akz ⊆ U) ∧
          (∀ i j : Fin n1, i.succ < j.castSucc → Disjoint (B1 i).carrier (B1 j).carrier) ∧
          (∀ i j : Fin n1, i.succ = j.castSucc →
            (B1 i).carrier ∩ (B1 j).carrier = segment ℝ (g1 (c1 i.succ))
              (g1 (c1 i.succ) + bPa • d1 (c1 i.succ))) ∧
          (∀ i, (D false ∪ D true) ∩ (B1 i).carrier =
            (if c1 i.castSucc = r1 false then (B1 i).akV else ∅) ∪
              (if c1 i.succ = B - r1 true then (B1 i).ajW else ∅)) ∧
          (∀ p ∈ Icc (0 : ℝ) B, ∃ W : Set d6,
            IsOpen W ∧ g1 p ∈ W ∧
              W ∩ closure U ⊆ (D false ∪ D true) ∪ ⋃ i, (B1 i).carrier)
          ∧ ∀ i j, Disjoint (B0 i).carrier (B1 j).carrier := by
  classical
  obtain ⟨H, r, F, W, positive, z4, hCC⟩ :=
    uLG ha hb hA hB hai hbi hbase j6
      bAl bAk hU hV hdisj hfU hfV
  let D (e : Bool) := ⋃ i,
    ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
  have hr (e : Bool) := (z4 e).1
  have aSD (e : Bool) := (z4 e).2.1
  have dAU (e : Bool) := (z4 e).2.2.2.2.2.2.1
  have d7k (e : Bool) := (z4 e).2.2.2.2.2.2.2.1
  have cQ (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.1
  have bhc (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.1
  have hW (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpW (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcover (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have kS (e : Bool) := (z4 e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hrA (e : Bool) : r e ≤ A / 3 :=
    (aSD e).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hrB (e : Bool) : r e ≤ B / 3 :=
    (aSD e).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have eN3 (e : Bool) :
      (fun s => alpha (if e then A - s else s)) '' Icc 0 (r e) ⊆ alpha '' Icc 0 A := by
    rintro z ⟨s, hs, rfl⟩
    refine ⟨if e then A - s else s, ?_, rfl⟩
    cases e
    · change s ∈ Icc (0 : ℝ) A
      exact ⟨hs.1, by linarith [hs.2, hrA false]⟩
    · change A - s ∈ Icc (0 : ℝ) A
      constructor <;> linarith [hs.1, hs.2, hrA true]
  have fLY (e : Bool) :
      (fun s => beta (if e then B - s else s)) '' Icc 0 (r e) ⊆ beta '' Icc 0 B := by
    rintro z ⟨s, hs, rfl⟩
    refine ⟨if e then B - s else s, ?_, rfl⟩
    cases e
    · change s ∈ Icc (0 : ℝ) B
      exact ⟨hs.1, by linarith [hs.2, hrB false]⟩
    · change B - s ∈ Icc (0 : ℝ) B
      constructor <;> linarith [hs.1, hs.2, hrB true]
  have ctg := jxU hai hinter
  have bSM : (beta '' Icc 0 B) ∩ (alpha '' Icc 0 A) ⊆ {beta 0, beta B} := by
    rw [hbase, j6, inter_comm]
    exact hinter
  have c0o := jxU hbi bSM
  have kF1 : IsCompact (alpha '' Icc 0 A) := isCompact_Icc.image ha.continuous
  have lfV : IsCompact (beta '' Icc 0 B) := isCompact_Icc.image hb.continuous
  have uLH (e : Bool) : (r e, (0 : ℝ)) ∈ (H e).source := by
    simpa [awP] using
      (cQ e (true, true) (r e) ⟨(hr e).le, le_rfl⟩).1
  have uLI (e : Bool) : ((0 : ℝ), r e) ∈ (H e).source := by
    simpa [awP] using
      (cQ e (true, true) (r e) ⟨(hr e).le, le_rfl⟩).2
  have cQX (e : Bool) : D e ∩ frontier U ⊆
      (fun s => alpha (if e then A - s else s)) '' Icc 0 (r e) ∪ beta '' Icc 0 B := by
    rw [kS e]
    exact union_subset_union_right _ (fLY e)
  have cQY (e : Bool) : D e ∩ frontier U ⊆
      (fun s => beta (if e then B - s else s)) '' Icc 0 (r e) ∪ alpha '' Icc 0 A := by
    rw [kS e]
    exact union_subset (fun z hz => Or.inr (eN3 e hz)) (fun _ hz => Or.inl hz)
  have h93 (e : Bool) : ∃ Q : Set d6, IsOpen Q ∧
      alpha (if e then A else 0) ∈ Q ∧ Q ∩ closure U ⊆ D e :=
    ⟨W e, hW e, hpW e, hcover e⟩
  have h95 (e : Bool) : ∃ Q : Set d6, IsOpen Q ∧
      beta (if e then B else 0) ∈ Q ∧ Q ∩ closure U ⊆ D e := by
    refine ⟨W e, hW e, ?_, hcover e⟩
    cases e
    · simpa only [Bool.false_eq_true, if_false, hbase] using hpW false
    · simpa only [if_true, j6] using hpW true
  obtain ⟨ctd, d0, n0, c0, L0, G0, f0, a0C, hn0, hc0, b5c, d7j, ceA,
    B0, _, hB0, cHy, fLX, csc, cQL⟩ :=
    jxl ha hai bfC lfV
      (fun t ht => disjoint_left.mp ctg ⟨t, ht, rfl⟩)
      hU hV hdisj hfU hfV r hr hrA H F positive (fun _ => false)
      (fun e i => (bhc e i).1) (fun e i => (bhc e i).2.2.1)
      (fun e i => (bhc e i).2.2.2.1) (fun e i => (bhc e i).2.2.2.2.1)
      (fun e i => (bhc e i).2.2.2.2.2.1)
      (fun e i => (bhc e i).2.2.2.2.2.2.1)
      (fun e i => (bhc e i).2.2.2.2.2.2.2.1)
      dAU uLH isOpen_univ (subset_univ _) hsub hCC cQX h93
  let g0 : ℝ → d6 := fun t => alpha (if ctd then A - t else t)
  let r0 (e : Bool) := r (if ctd then !e else e)
  have hr0 (e : Bool) : 0 < r0 e := hr _
  have eNO (k : Fin (n0 + 1)) : c0 k ∈ Icc (r0 false) (A - r0 true) :=
    ⟨by simpa only [b5c] using hc0.monotone (Fin.zero_le k),
      by simpa only [d7j] using hc0.monotone (Fin.le_last k)⟩
  have cAd (i : Fin n0) : (B0 i).akz ⊆ alpha '' Ioo 0 A := by
    rw [(hB0 i).1]
    rintro z ⟨t, ht, rfl⟩
    have ht0 : 0 < t := (hr0 false).trans_le ((eNO i.castSucc).1.trans ht.1)
    have htA : t < A := (ht.2.trans (eNO i.succ).2).trans_lt (sub_lt_self A (hr0 true))
    refine ⟨if ctd then A - t else t, ?_, rfl⟩
    cases ctd
    · exact ⟨ht0, htA⟩
    · change A - t ∈ Ioo (0 : ℝ) A
      constructor <;> linarith
  let O := (⋃ i, (B0 i).carrier)ᶜ
  obtain ⟨hO, erM⟩ := leJ
    (fun i => (B0 i).carrier) (fun i => (B0 i).akz)
      (fun i => (B0 i).aoL) hU hfU ctg cAd
      (fun i => (hB0 i).2.2.2.2)
  have bLD : frontier U = beta '' Icc 0 B ∪ alpha '' Icc 0 A := hfU.trans (union_comm _ _)
  obtain ⟨c0n, d1, n1, c1, L1, G1, f1, bPa, hn1, hc1, gv4, gv5, dQh,
    B1, hO1, hB1, czM, hadj1, cj8, dQn⟩ :=
    jxl hb hbi bi5 kF1
      (fun t ht => disjoint_left.mp c0o ⟨t, ht, rfl⟩)
      hU hV hdisj bLD hfV r hr hrB H F positive (fun _ => true)
      (fun e i => (bhc e i).1) (fun e i => (bhc e i).2.2.1)
      (fun e i => (bhc e i).2.2.2.1) (fun e i => (bhc e i).2.2.2.2.1)
      (fun e i => (bhc e i).2.2.2.2.2.1)
      (fun e i => (bhc e i).2.2.2.2.2.2.1)
      (fun e i => (bhc e i).2.2.2.2.2.2.2.1)
      d7k uLI hO erM hsub hCC cQY h95
  refine ⟨H, r, F, W, positive, z4, hCC,
    ctd, d0, n0, c0, L0, G0, f0, a0C, hn0, hc0, b5c, d7j, ceA,
    B0, hB0, cHy, fLX, csc, cQL,
    c0n, d1, n1, c1, L1, G1, f1, bPa, hn1, hc1, gv4, gv5, dQh,
    B1, hB1, czM, hadj1, cj8, dQn, ?_⟩
  intro i j
  exact disjoint_left.mpr (fun p hp0 hp1 => hO1 j hp1 (mem_iUnion.mpr ⟨i, hp0⟩))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem tQa
    (ag7 : aVC.{u}) (aoN : aLi.{u})
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qf lQ M] [Qi (𝓡 3) ∞ M]
    {a b : ℝ} {F : bY 3 M (Icc a b)}
    {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
    (compact : Qe (univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (E : dPD V.flow.geometry C)
    (hab : a < b) {eta : ℝ} (jh : 0 < eta) :
    ∃ circumference : ℝ, ∃ h : 0 < circumference, circumference < 1 ∧
      ∀ z : abk,
        ayZ (F.metric b)
            ((C.solutions circumference h).projected ⟨b, hab.le, le_rfl⟩ z) < eta ∨
          als (F.metric b)
              ((C.solutions circumference h).projected ⟨b, hab.le, le_rfl⟩ z) ≤
            aVD F (als (F.metric a) (C.approximation.family z)) b +
              eta := by
  obtain ⟨s, has, hsb, hgrowth, pointwise⟩ :=
    t9h ag7 aoN compact V C E hab jh
  exact t70 aoN compact V C E jh has hsb hgrowth pointwise
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
variable {M : Type u} [Qb M]
  [Qf (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure paK {K : oz 3 M}
    {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
    (G : a9e K S epsilon D R) (C : ℝ) : Prop where
  ahx : ∀ x ∈ G.inside ∪ G.b9.adU.carrier,
    0 < (K.flow.connection 0).aF x
  aPT :
    aog (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) <
      ENNReal.ofReal (C * aem (K.flow.metric 0) (K.flow.connection 0)
        (G.inside ∪ G.b9.adU.carrier) ^ (-1 / 2 : ℝ))
  aKj : ∃ B : ℝ, B < C ∧
    ∀ x ∈ G.inside ∪ G.b9.adU.carrier,
    ∀ y ∈ G.inside ∪ G.b9.adU.carrier,
      (K.flow.connection 0).aF y ≤ B * (K.flow.connection 0).aF x
  aUB :
    m7 (K.flow.metric 0) (G.inside ∪ G.b9.adU.carrier) <
      ENNReal.ofReal C * ENNReal.ofReal
        (aem (K.flow.metric 0) (K.flow.connection 0)
          (G.inside ∪ G.b9.adU.carrier) ^ (-3 / 2 : ℝ))
  gCP : ∃ (radius : M → ℝ) (kappa : ℝ), C⁻¹ < kappa ∧
    ∀ p ∈ interior (G.inside \ G.b9.adU.carrier),
      0 < radius p ∧
      aem (K.flow.metric 0) (K.flow.connection 0)
        ((K.flow.metric 0).ball p (radius p)) = (radius p)⁻¹ ^ 2 ∧
      closure ((K.flow.metric 0).ball p (radius p)) ⊆
        G.inside ∪ G.b9.adU.carrier ∧
      Qe (closure ((K.flow.metric 0).ball p (radius p))) ∧
      ENNReal.ofReal (kappa * radius p ^ 3) ≤
        m7 (K.flow.metric 0) ((K.flow.metric 0).ball p (radius p))
  aND : ∃ B : ℝ, B < C ∧ ∀ x ∈ G.inside ∪ G.b9.adU.carrier,
    aje (K.flow.metric 0) (K.flow.connection 0) x ≤
      B * (K.flow.connection 0).aF x ^ (3 / 2 : ℝ)
  aUC : ∃ B : ℝ, B < C ∧ ∀ x ∈ G.inside ∪ G.b9.adU.carrier,
    |(K.flow.connection 0).laplacian (K.flow.connection 0).aF x +
        2 * (K.flow.connection 0).z6 x| ≤
      B * (K.flow.connection 0).aF x ^ 2
theorem v7w
    (P : a6Q.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qc ℝ (Fin 3)) M]
        [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
        (K : oz 3 M) (S : RiemannianMetric.aHG (K.flow.metric 0))
        {epsilon D : ℝ} (G : a9e K S epsilon D R),
        ¬ Qe (univ : Set M) → epsilon ≤ l8 → paK G C := by
  obtain ⟨l8, imZ, kappa, aIk, cQ, bqH, _, hstrict, ahJ⟩ :=
    v7V P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro R hR
  obtain ⟨im0, v7W, hdiam⟩ :=
    v7X P (zero_lt_one.trans hR)
  obtain ⟨im1, lre, hratio⟩ := pa3 P (zero_lt_one.trans hR)
  obtain ⟨im2, v7Y, hvol⟩ := pa4 P hR
  obtain ⟨Cderiv, d7v, hderiv⟩ := pa1 P
  let C := imZ + im0 + im1 + im2 + Cderiv
  have hC : 0 < C := by dsimp [C]; positivity
  have lC0 : imZ ≤ C := by dsimp [C]; linarith
  have fSC : im0 ≤ C := by dsimp [C]; linarith
  have lC1 : im1 ≤ C := by dsimp [C]; linarith
  have fSD : im2 ≤ C := by dsimp [C]; linarith
  have im3 : Cderiv ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K S epsilon D G amp hepsilon
  obtain ⟨B, _, hB, aKL⟩ := hderiv K
  obtain ⟨lC2, lC3, d5D⟩ := hratio K S G amp
  obtain ⟨radius, aao⟩ := ahJ K S G amp hepsilon
  have hpos := fun x => (aKL x).1
  have hsup : 0 ≤ aem (K.flow.metric 0) (K.flow.connection 0)
      (G.inside ∪ G.b9.adU.carrier) := by
    have hb := G.pa6.image (K.flow.connection 0).ayr
    obtain ⟨A, hA⟩ := hb.bddAbove
    exact (G.gCO hpos (fun x hx => hA ⟨x, subset_closure hx, rfl⟩)).1.le
  refine {
    ahx := fun x _ => hpos x
    aPT := (hdiam K S G amp).trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right fSC (Real.rpow_nonneg hsup _)))
    aKj := ⟨lC2, lC3.trans_le lC1, d5D⟩
    aUB := (hvol K S G amp).trans_le
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal fSD) zero_le)
    gCP := ⟨radius, kappa, (inv_anti₀ bqH lC0).trans_lt hstrict, aao⟩
    aND := ⟨B, hB.trans_le im3, fun x _ => (aKL x).2.1⟩
    aUC := ⟨B, hB.trans_le im3, fun x _ => (aKL x).2.2⟩ }
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aFB.Positive.a9e
variable {M : Type u} [Qb M]
  [Qf (Qc ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
theorem v8s :
    ∃ e : Qa (Qc ℝ (Fin 3)) M,
      e.source = univ ∧ e.target = G.inside ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
  obtain ⟨b, hbs, _, hb, hbi, _, dTd, _⟩ := G.v8t
  let a : Qa (Qc ℝ (Fin 3))
      (Qc ℝ (Fin 3)) := OpenPartialHomeomorph.univUnitBall
  have eRB (x : Qc ℝ (Fin 3)) : a x ∈ Metric.ball 0 1 :=
    a.map_source (mem_univ x)
  have has (x : Qc ℝ (Fin 3)) : a x ∈ b.source :=
    hbs (Metric.ball_subset_closedBall (eRB x))
  have hes : (a.trans b).source = univ := by
    ext x
    exact iff_of_true ⟨mem_univ _, has x⟩ (mem_univ _)
  have het : (a.trans b).target = G.inside := by
    ext x
    constructor
    · rintro ⟨hxb, apn⟩
      rw [← dTd]
      exact ⟨b.symm x, apn, b.right_inv hxb⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := dTd.symm ▸ hx
      have hyb := hbs (Metric.ball_subset_closedBall hy)
      refine ⟨b.map_source hyb, ?_⟩
      change b.symm (b y) ∈ Metric.ball 0 1
      rwa [b.left_inv hyb]
  refine ⟨a.trans b, hes, het, ?_, ?_⟩
  · exact hb.comp OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      (fun x _ => has x)
  · exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn.comp
      (hbi.mono (fun x hx => hx.1)) (fun x hx => hx.2)
theorem v8m (F : Diffeomorph (𝓡 3) (𝓡 3) M M ∞)
    (p : akp) :
    Nonempty (aRl .euclidean p (F '' G.inside)) := by
  obtain ⟨e, hes, het, he, hei⟩ := G.v8s
  refine ⟨{
    model := M
    az6 := inferInstance
    aEV := inferInstance
    aKT := inferInstance
    aXi := S.euclidean.symm.toHomeomorph.trans Homeomorph.ulift.symm
    aZO := ⟨S.euclidean.symm⟩
    forward := fun x => S.euclidean (e.symm (F.symm x))
    inverse := fun y => F (e (S.euclidean.symm y))
    auh := ?_
    tA := ?_
    z7 := ?_
    aa6 := ?_
    yF := ?_ }⟩
  · intro y
    exact mem_image_of_mem F (het ▸ e.map_source (hes ▸ mem_univ _))
  · rintro _ ⟨x, hx, rfl⟩
    rw [F.symm_apply_apply, S.euclidean.symm_apply_apply,
      e.right_inv (het.symm ▸ hx)]
  · intro y
    rw [F.symm_apply_apply, e.left_inv (hes ▸ mem_univ _),
      S.euclidean.apply_symm_apply]
  · apply S.euclidean.contMDiff.comp_contMDiffOn
    apply hei.comp F.symm.contMDiff.contMDiffOn
    rintro _ ⟨x, hx, rfl⟩
    change F.symm (F x) ∈ e.target
    rw [F.symm_apply_apply, het]
    exact hx
  · apply F.contMDiff.comp_contMDiffOn
    exact he.comp S.euclidean.symm.contMDiff.contMDiffOn (fun _ _ => hes ▸ mem_univ _)
end PoincareMT.aFB.Positive.a9e
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
structure aqf {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    (S : a70 E) where
  list : cgz S
  chain : aaz (E.flow.metric E.time) epsilon
  fOP : chain.shape = ae6.finite 0 (list.nodes.length - 1)
  ePW : chain.b9 = ca9 (list.nodes.map Prod.snd)
    (list.nodes.head list.nonempty).2
  source_eq : chain.axq = S.cover.vP
  iG : auu (E.flow.metric E.time) S.cover.X
  aaX : iG.epsilon = epsilon
  oTQ : HEq iG.chain chain
  aCZ : iG.carrier = chain.aeA
theorem vjJ :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
          Nonempty (aqf S) := by
  obtain ⟨l8, hpos, cQ, h⟩ := vjK.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A D₀ D E S hbase hbound
  obtain ⟨L, B, hshape, ach, hsource, T, oQ, hchain, o7⟩ :=
    h E S hbase hbound
  exact ⟨⟨L, B, hshape, ach, hsource, T, oQ, hchain, o7⟩⟩
namespace aqf
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
  {S : a70 E}
def aeb (T : aqf S) : TopologicalSpace.Opens
    (E.flow.slice E.time).carrier := ⟨T.iG.carrier, T.iG.rO⟩
theorem cmc (T : aqf S) :
    MapsTo S.path (Icc S.lower S.upper) T.aeb := by
  intro s hs
  apply T.iG.aCA
  rw [S.cgA]
  exact mem_image_of_mem _ hs
theorem vjL (T : aqf S) :
    ∃ N ∈ S.cover.vP, N.epsilon = epsilon ∧
      N.center = S.path S.lower ∧ N.carrier ⊆ T.aeb := by
  have hlen : 0 < T.list.nodes.length := List.length_pos_iff.mpr T.list.nonempty
  have hzero : (0 : ℤ) ∈ T.list.active := by
    change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (T.list.nodes.length : ℤ) - 1
    constructor <;> omega
  have bx7 : (0 : ℤ) ∈ T.chain.shape.active := by
    rw [T.fOP]
    exact hzero
  have hhead : T.chain.b9 0 = (T.list.nodes.head T.list.nonempty).2 := by
    rw [T.ePW, T.list.etE, T.list.fhr hzero]
    simp only [Int.toNat_zero, List.getElem_zero_eq_head]
  have o7 : (T.list.nodes.head T.list.nonempty).2.carrier ⊆ T.aeb := by
    intro x hx
    change x ∈ T.iG.carrier
    rw [T.aCZ]
    change x ∈ ⋃ i : {i // i ∈ T.chain.shape.active}, (T.chain.b9 i.1).carrier
    exact mem_iUnion.mpr ⟨⟨0, bx7⟩, by simpa only [hhead] using hx⟩
  obtain ⟨_, N, hN, atG, hcenter⟩ :=
    T.list.vertex _ (List.head_mem T.list.nonempty)
  rw [T.list.jC5] at hcenter
  refine ⟨N, hN, (S.cover.aR8 N hN).trans S.byi, ?_, ?_⟩
  · rcases atG with h | h <;>
      simpa only [h, d9.gyD] using hcenter.symm
  · rcases atG with h | h <;>
      simpa only [h, d9.bkQ] using o7
theorem preconnected (T : aqf S) : PreconnectedSpace T.aeb := by
  have hs : IsConnected (Metric.sphere (0 : Qc ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : ConnectedSpace aZ := Subtype.connectedSpace hs
  let : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  exact T.iG.cylinder.homeomorph.surjective.denseRange.preconnectedSpace
    T.iG.cylinder.homeomorph.continuous
end aqf
theorem vjM :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A : ℝ}
        {E : ∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)} (H : adv E),
        epsilon ≤ l8 → Nonempty (∀ k, aqf (H.segment k)) := by
  obtain ⟨l8, hpos, cQ, h⟩ := vjJ.{u}
  refine ⟨l8, hpos, cQ, ?_⟩
  intro epsilon C A E H hbound
  exact ⟨fun k => Classical.choice
    (h (E (k + H.shift)) (H.segment k) (H.aez k) hbound)⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem xEH
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {theta R : ℝ} (lX : theta < 1) (hR : 0 < R) :
    ∃ A0 adu Q0 : ℝ, 0 < A0 ∧ R < A0 ∧ 0 < adu ∧ adu ≤ 1 / 1000 ∧ 0 < Q0 ∧
      ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (t : ℝ) (hT : t ∈ F.lG),
        ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
          (J : Set ℝ)
          (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
            ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
          (initial : asT F t hT i A),
          atT F
            (O.aUS prior.alW).anT A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < F.parameters.h t →
        ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
          ∀ z, S.n5.metric.edist 0 z ≤ ENNReal.ofReal R →
          let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
          let x := e.forward s hs (initial.chart z)
          let Q := (F.connection base).aF x
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
          ajR F base x S.setup.epsilon S.setup.C := by
  classical
  let K : Set (ℝ × cZ) :=
    Icc 0 theta ×ˢ {z | S.n5.metric.edist 0 z ≤ ENNReal.ofReal R}
  have hK : IsCompact K := isCompact_Icc.prod
    (M36.byJ S.n5 hR.le)
  have hlocal (w : K) :=
    xEI P S B p hp
      lX w.property.1 w.val.2
  choose radius accuracy aUR threshold V czB lZo lZp aCi
    hV b0Y transfer using hlocal
  let cover (w : K) : Set (ℝ × cZ) :=
    {s | |s - w.val.1| < aUR w} ×ˢ V w
  have lZq (w : K) : IsOpen (cover w) :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).prod (hV w)
  have dqK : K ⊆ ⋃ w : K, cover w := by
    intro w hw
    refine mem_iUnion.mpr ⟨⟨w, hw⟩, ?_, b0Y ⟨w, hw⟩⟩
    simpa only [sub_self, abs_zero, mem_ofPred_eq] using lZp ⟨w, hw⟩
  obtain ⟨T, bdn⟩ := hK.elim_finite_subcover cover lZq dqK
  have hbounds (T : Finset K) :
      ∃ A0 Q0 adu : ℝ, 0 < A0 ∧ R < A0 ∧ 0 < Q0 ∧ 0 < adu ∧ adu ≤ 1 / 1000 ∧
        ∀ w ∈ T, radius w ≤ A0 ∧ threshold w ≤ Q0 ∧ adu ≤ accuracy w := by
    induction T using Finset.induction with
    | empty =>
        refine ⟨R + 1, 1, 1 / 1000, by linarith, by linarith,
          zero_lt_one, by norm_num, le_rfl, ?_⟩
        simp
    | @insert w T _ ih =>
        obtain ⟨A0, Q0, adu, hA0, eUU, hQ0, aqQ, auU, hbound⟩ := ih
        refine ⟨max (radius w) A0, max (threshold w) Q0, min (accuracy w) adu,
          hA0.trans_le (le_max_right _ _), eUU.trans_le (le_max_right _ _),
          hQ0.trans_le (le_max_right _ _), lt_min (lZo w) aqQ,
          (min_le_right _ _).trans auU, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨le_max_left _ _, le_max_left _ _, min_le_left _ _⟩
        · obtain ⟨ha, hq, he⟩ := hbound z hz
          exact ⟨ha.trans (le_max_right _ _), hq.trans (le_max_right _ _),
            (min_le_right _ _).trans he⟩
  obtain ⟨A0, Q0, adu, hA0, eUU, hQ0, aqQ, auU, hbound⟩ := hbounds T
  refine ⟨A0, adu, Q0, hA0, eUU, aqQ, auU, hQ0, ?_⟩
  intro A hA eta jh fXY nO aqL akr
  have j8 (w : T) := transfer w.val A ((hbound w.val w.property).1.trans hA)
    eta jh (fXY.trans (hbound w.val w.property).2.2) nO aqL akr
  choose cutoff lZr _hCutoffLast control using j8
  have ai4 (Z : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ w ∈ Z, d ≤ cutoff w := by
    induction Z using Finset.induction with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert w Z _ ih =>
        obtain ⟨d, hd, cQ⟩ := ih
        refine ⟨min (cutoff w) d, lt_min (lZr w) hd, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (cQ z hz)
  obtain ⟨d, hd, cQ⟩ := ai4 Finset.univ
  refine ⟨min (p.Delta (Fin.last p.i)) d,
    lt_min (p.cna _) hd, min_le_left _ _, ?_⟩
  intro F O hH prior aGd ab5 next overlap t hT hn i J e initial comparison
    hzero based hh s hs hst hJ z hz
  dsimp only
  intro hBase aAE aN1 auz
  have hsz : (s, z) ∈ K := ⟨hst, hz⟩
  obtain ⟨w, hwT, iwR⟩ := mem_iUnion₂.mp (bdn hsz)
  let wT : T := ⟨w, hwT⟩
  have aix : min (p.Delta (Fin.last p.i)) d ≤ cutoff wT :=
    (min_le_right _ _).trans (cQ wT (Finset.mem_univ _))
  exact control wT F O hH prior aGd ab5 (next.bwg aix)
    (fun b hb => (overlap b hb).trans aix) t hT i J e initial comparison hzero
    based hh s hs hst hJ iwR.1 z iwR.2 hBase
    ((hbound w hwT).2.1.trans aAE) aN1 auz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.je
theorem xqI
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p)
    (A : ℕ → ℝ) (hA : ∀ j, 0 < A j)
    (pointwise : ∀ theta : ℝ, theta < 1 → ∀ v ∈ Icc 0 theta,
      ∀ z : cZ,
      ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
        0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
        ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            O.H ≤ wO (p.i + 1) →
          ∀ prior : apF p F O,
            ayj F → ai7 F →
            aJk p F O nO cutoff →
            (∀ b ∈ abg O ∩ aOG p,
              F.parameters.delta b ≤ cutoff) →
          ∀ (t : ℝ) (hT : t ∈ F.lG),
          ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
            (J : Set ℝ)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
              ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
            (initial : asT F t hT i A),
            atT F
              (O.aUS prior.alW).anT A eta e initial.chart →
          ∀ hzero : (0 : ℝ) ∈ J,
            (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
              HEq (e.forward 0 hzero y) y) →
            0 < F.parameters.h t →
          ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
            |s - v| < aUR → ∀ z' ∈ V,
            let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
            let x := e.forward s hs (initial.chart z')
            let Q := (F.connection base).aF x
            base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            Q * (base - t) ∈ Icc 0 1 →
            ajR F base x S.setup.epsilon S.setup.C)
    (hno : ¬ Nonempty (bMu p (Classical.choice (N.induction p hp)))) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∃ tau K duration : ℕ → ℝ,
      (∀ j, 0 < tau j ∧ tau j ≤ 1 ∧ 0 < K j) ∧
      (∀ m, 0 < duration m ∧ duration m ≤ 1) ∧
      ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
      ∃ (n0 : ℕ) (r delta : ℕ → ℝ) (F : ℕ → kW.{u})
        (O : ∀ n, adG (F n)) (t : ℕ → ℝ)
        (W : ∀ n, al9 (F n))
        (H : ∀ n, apc (W n))
        (ht : ∀ n, t n ∈ (H n).generalized.interval)
        (y : ∀ n, ((H n).generalized.slice (t n)).carrier),
      ∃ (al4 : ∀ n, 0 < ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n)))
        (alf : Tendsto (fun n => ((F n).connection (t n)).aF
          ((H n).history.forward (t n) (ht n) (y n))) atTop atTop),
        Tendsto r atTop (𝓝 0) ∧ Tendsto delta atTop (𝓝 0) ∧
        (∀ n, r n = p.r (Fin.last p.i) / ((n + n0 : ℕ) + 1 : ℝ) ∧
          (W n).interval = Icc 0 (t n) ∧
          0 < r n ∧ r n ≤ p.r (Fin.last p.i) ∧
          0 < delta n ∧ delta n ≤ c (n + n0) ∧
          delta n ≤ (Classical.choice (N.induction p hp)).cutoff (r n) ∧
          bMw p (O n) ∧ apF p (F n) (O n) ∧
          ayj (F n) ∧ ai7 (F n) ∧
          aIo (F n) (abg (O n)) ∧
          aJk p (F n) (O n) (r n) (delta n) ∧
          (∀ s ∈ abg (O n) ∩
            Ico (wO (p.i - 1)) (O n).H, (F n).parameters.delta s ≤ delta n) ∧
          t n ∈ Ico (wO p.i) (O n).H ∧
          t n = sInf (Proofs.je.cCi (F n) (O n) (r n)) ∧
          apl (F n) (Ico 0 (t n)) (r n) ∧
          (r n)⁻¹ ^ 2 ≤ ((F n).connection (t n)).aF
            ((H n).history.forward (t n) (ht n) (y n)) ∧
          ¬ ajR (F n) (t n)
            ((H n).history.forward (t n) (ht n) (y n))
            (F n).parameters.epsilon (F n).parameters.C ∧
          cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) kappa
            (fun _ _ => True)) ∧
        let V := aDa F W H t ht y al4 alf
        (∃ rho v : ℝ, 0 < rho ∧ 0 < v ∧ ∀ᶠ n in atTop,
          ENNReal.ofReal (v / (Real.sqrt (V.scale n)) ^ 3) ≤
            m7 ((V.flow n).metric (V.base n).1) (V.aj2 n rho)) ∧
        (∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∀ k j, j ≤ k →
          ∃ e : rJ (F (sigma k)) ((F (sigma k)).slice (t (sigma k)))
              (t (sigma k)) (V.scale (sigma k)) (Icc (-(tau j)) 0)
              (((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k)))),
            (∀ hs z, z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k))) → HEq (e.forward 0 hs z) z) ∧
            ∀ s hs z, z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (A j / Real.sqrt (V.scale (sigma k))) →
              ((F (sigma k)).connection (t (sigma k) + s / V.scale (sigma k))).iQ
                (e.forward s hs z) ≤ K j * V.scale (sigma k)) ∧
        ∀ (sigma : ℕ → ℕ) (oO : StrictMono sigma) (m : ℕ),
          (∀ a : ℝ, 0 < a → ∀ᶠ k in atTop,
            ∀ z ∈ ((F (sigma k)).metric (t (sigma k))).ball
                ((H (sigma k)).history.forward (t (sigma k)) (ht (sigma k)) (y (sigma k)))
                (a / Real.sqrt (V.scale (sigma k))),
              ((F (sigma k)).connection (t (sigma k))).aF z ≤
                (2 * ((m : ℝ) + 1)) * V.scale (sigma k)) →
          cu5 (bJA V sigma oO)
            (duration m / 2) := by
  classical
  choose duration ddv xqK uniform using fun m : ℕ =>
    xqL P.towI S B p hp
      pointwise (K := (m : ℝ) + 1) (le_add_of_nonneg_left (Nat.cast_nonneg m))
  choose Q0 hQ0 factory using fun m j : ℕ =>
    uniform m ((j : ℝ) + 1) (by positivity)
  let r0 : ℕ → ℝ := fun n => p.r (Fin.last p.i) / ((n : ℝ) + 1)
  have hr0 (n : ℕ) : 0 < r0 n ∧ r0 n ≤ p.r (Fin.last p.i) :=
    Proofs.je.ivg (p.r_pos _) n
  choose d hd _hdLast ivj using fun m j n =>
    factory m j (r0 n) (hr0 n).1 (hr0 n).2
  obtain ⟨kappa, aaS, tau, K, gHr, sequence⟩ :=
    xqM P S B N p hp A hA pointwise hno
  refine ⟨kappa, aaS, tau, K, duration, gHr,
    fun m => ⟨ddv m, xqK m⟩, ?_⟩
  intro c hc
  let stages (n : ℕ) := (Finset.range (n + 1)).product (Finset.range (n + 1))
  have chL (n : ℕ) : (stages n).Nonempty := ⟨(0, 0), by simp [stages]⟩
  let cutoff : ℕ → ℝ := fun n =>
    min (c n) ((stages n).inf' (chL n) (fun ij => d ij.1 ij.2 n))
  have aix (n : ℕ) : 0 < cutoff n := by
    apply lt_min (hc n)
    exact (Finset.lt_inf'_iff (chL n)).mpr (fun ij _ => hd ij.1 ij.2 n)
  have ivi (n m j : ℕ) (hm : m ≤ n) (hj : j ≤ n) : cutoff n ≤ d m j n := by
    exact (min_le_right _ _).trans (Finset.inf'_le (fun ij => d ij.1 ij.2 n)
      (show (m, j) ∈ stages n from Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩))
  obtain ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd, fXe, data, volume, xqN, xqO, hsource⟩ :=
      sequence cutoff aix
  let V := aDa F W H t ht y al4 alf
  have jg (n : ℕ) : ((F n).connection (t n)).aF
      ((H n).history.forward (t n) (ht n) (y n)) = V.scale n :=
    (H n).aBH (t n) (ht n) (y n)
  refine ⟨n0, r, delta, F, O, t, W, H, ht, y, al4, alf,
    fXd, fXe, ?_, volume, ⟨xqN, xqO, hsource⟩, ?_⟩
  · intro n
    rcases data n with ⟨cJS, hW, hr, akr, hdelta, j8, hN,
      hnext, old, aGd, ab5, a5O, scales, overlap,
      hbase, hinf, past, high, bad, vol⟩
    exact ⟨cJS, hW, hr, akr, hdelta, j8.trans (min_le_left _ _), hN,
      hnext, old, aGd, ab5, a5O, scales, overlap,
      hbase, hinf, past, high, bad, vol⟩
  · intro sigma oO m yP
    refine ⟨13 * max (8 * ((m : ℝ) + 1)) 1, by positivity, fun a ha eta jh => ?_⟩
    obtain ⟨j, hj⟩ := exists_nat_ge a
    have haj : a ≤ (j : ℝ) + 1 := by linarith only [hj]
    have hAj : 0 < (j : ℝ) + 1 := by positivity
    have aG4 := V.bts.comp oO.tendsto_atTop
    filter_upwards [yP ((j : ℝ) + 1) hAj,
      aG4.eventually (eventually_ge_atTop (Q0 m j)),
      aG4.eventually (eventually_ge_atTop (bP8
        (8 * ((m : ℝ) + 1)) eta)),
      oO.tendsto_atTop.eventually (eventually_ge_atTop (max m j))]
      with k bGm aAE xqP gHs
    rcases data (sigma k) with ⟨cJS, _hW, _hr, _hrLast, _hdelta, j8, _hN,
      hnext, old, aGd, ab5, _hpolicy, scales, overlap,
      hbase, _hinf, past, high, bad, _vol⟩
    have ecg : r (sigma k) = r0 (sigma k + n0) := cJS
    have hdj : delta (sigma k) ≤ d m j (sigma k + n0) :=
      j8.trans (ivi (sigma k + n0) m j
        (((le_max_left m j).trans gHs).trans (Nat.le_add_right _ _))
        (((le_max_right m j).trans gHs).trans (Nat.le_add_right _ _)))
    have hpost : aJk p (F (sigma k)) (O (sigma k))
        (r0 (sigma k + n0)) (d m j (sigma k + n0)) := by
      rw [← ecg]
      exact scales.bwg hdj
    have hfloor : (r0 (sigma k + n0))⁻¹ ^ 2 ≤ V.scale (sigma k) := by
      simpa only [← ecg, ← jg (sigma k)] using high
    have axr : apl (F (sigma k))
        (abg (O (sigma k)) ∩ Iio (t (sigma k)))
        (r0 (sigma k + n0)) := by
      rw [← ecg]
      exact fun s hs hsF z hz => past s ⟨hs.1.1, hs.2⟩ hsF z hz
    obtain ⟨e, he, hb⟩ := ivj m j (sigma k + n0) (F (sigma k))
      (O (sigma k)) hnext.2 old aGd ab5 hpost
      (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans hdj)
      (W (sigma k)) (H (sigma k)) (ht (sigma k)) hbase aAE hfloor axr
      (y (sigma k)) rfl bad eta jh xqP bGm
    obtain ⟨controlled⟩ := xqQ
      F W H t ht y al4 alf (sigma k) hAj (half_pos (ddv m))
      (by linarith only [ddv m] : -(duration m) < -(duration m / 2))
      e he (fun s hs z hz => (hb s hs z hz).1) (fun s hs z hz => (hb s hs z hz).2)
    exact ⟨pFU oO
      (jTf controlled haj le_rfl le_rfl le_rfl)⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem ych :
    ∀ {M : Type u} [Qb M]
        [Qf (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
        [Qg M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        C.shape = .aD7 → ∀ a : ℤ,
        ∃ D : Diffeomorph CylModel (𝓡 3) e8 C.aeA ∞,
          range (fun q : aZ => (D (q, 0) : M)) =
            (C.b9 a).lK := by
  intro M _ _ _ _ _ _ _ g ε C hε hsep hbi a
  have aaD (i : ℤ) : i ∈ C.shape.active := by rw [hbi]; trivial
  obtain ⟨F, rF, hrF, b0K, d5r⟩ := pWq (C.dVj hbi a)
    hε (fun i _ => hsep i (aaD i)) a rfl
  obtain ⟨B, rB, hrB, bfK, dQA⟩ := pWr (C.dVk hbi a)
    hε a rfl
  obtain ⟨D, _, asP⟩ := aOB.pWt
    (C.b9 a) (hsep a (aaD a))
    (C.dVj hbi a).aeA (C.dVk hbi a).aeA
    (C.pWu hbi a) (C.pWv hbi a)
    F B d5r dQA rF rB hrF hrB b0K bfK
  have hunion : (C.dVj hbi a).aeA ⊔ (C.dVk hbi a).aeA =
      C.aeA := by
    apply SetLike.coe_injective
    exact C.pWw hbi a
  have hout : ∃ D : Diffeomorph CylModel (𝓡 3) e8
      ↥((C.dVj hbi a).aeA ⊔ (C.dVk hbi a).aeA) ∞,
      range (fun q : aZ => (D (q, 0) : M)) = (C.b9 a).lK :=
    ⟨D, asP⟩
  exact hunion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem xZK :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
        [Qg M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ i ∈ C.shape.active, ∀ K : Set M, K ⊆ C.aeA →
          frontier K = (C.b9 i).lK → (interior K).Nonempty → ¬ Qe K := by
  obtain ⟨ε₁, hε₁, cQ, a6w⟩ := pRH.{u}
  obtain ⟨ε₂, hε₂, _, aeF⟩ := pRF.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep i hi K hKU cW hint hK
  obtain ⟨D, j, hj, c, hc, hD⟩ := a6w C (hε.trans (min_le_left _ _)) hsep
  obtain ⟨e, L, _, hLU, a4o, heU, heS⟩ :=
    aeF C (hε.trans (min_le_right _ _)) i hi j hj
  have hc' : c ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using hc
  obtain ⟨r, hr, hrN, hbound⟩ :=
    (C.b9 j).bPw (fun _ => c) continuous_const (fun _ => hc')
  let f := (C.b9 j).bv1 hr hrN (fun _ => c) continuous_const hbound
  have l4y : (C.b9 j).carrier ⊆ (C.aeA : Set M) :=
    fun _ hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  have hfU : f '' (C.aeA : Set M) = C.aeA := by
    apply aEd.fn5
    intro x hx
    exact (C.b9 j).bXx hr hrN (fun _ => c) continuous_const hbound
      (fun h => hx (l4y ((C.b9 j).bAR hrN h)))
  have hfS : f '' (C.b9 j).lK =
      range (fun q : aZ => (D (q, 0) : M)) := by
    rw [hD]
    exact (C.b9 j).b1S hr hrN
      (fun _ => c) continuous_const hbound
  let a := e.trans f
  have haU : a '' (C.aeA : Set M) = C.aeA := by
    change (f ∘ e) '' (C.aeA : Set M) = _
    rw [image_comp, heU, hfU]
  have haS : a '' (C.b9 i).lK =
      (fun z : e8 => (D z : M)) '' (univ ×ˢ {0}) := by
    change (f ∘ e) '' (C.b9 i).lK = _
    rw [image_comp, heS, hfS]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      exact ⟨q, by rw [show t = 0 from ht]⟩
  have haK : a '' K ⊆ (C.aeA : Set M) := by
    rw [← haU]
    exact image_mono hKU
  have exQ : frontier (a '' K) =
      (fun z : e8 => (D z : M)) '' (univ ×ˢ {0}) := by
    rw [← a.image_frontier, cW, haS]
  have l4z : (interior (a '' K)).Nonempty := by
    rw [← a.image_interior]
    exact hint.image a
  exact aEd.pRG D.toHomeomorph
    haK exQ l4z (hK.image a.continuous)
end PoincareMT.aaz
namespace PoincareMT.apt
end PoincareMT.apt
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem eT5 : b6A.{u} := by
  exact lGO aXQ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
private def nte : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 where
  toFun t := ⟨1 - t, by constructor <;> linarith [t.property.1, t.property.2]⟩
  invFun t := ⟨1 - t, by constructor <;> linarith [t.property.1, t.property.2]⟩
  left_inv t := by ext; dsimp; ring
  right_inv t := by ext; dsimp; ring
  continuous_toFun := by
    fun_prop
  continuous_invFun := by
    fun_prop
namespace ae2
variable {M : Type u} [Qb M]
  [Qf (Qc ℝ (Fin 3)) M]
  {U : Set M}
def reversed (T : ae2 U) : ae2 U where
  homeomorph := ((Homeomorph.refl aZ).prodCongr
    nte).trans T.homeomorph
  coordinate z := T.coordinate (z.1, 1 - z.2)
  aLn z := by
    simpa [nte, Prod.map_def] using
      T.aLn (z.1, nte z.2)
  av5 := T.av5.comp
    (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)).contMDiffOn
    (by intro z hz; exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩)
  inverse x := ((T.inverse x).1, 1 - (T.inverse x).2)
  auh x hx := ⟨mem_univ _, by
    have h := (T.auh x hx).2
    constructor <;> linarith [h.1, h.2]⟩
  tA := by
    intro z hz
    have hr : (z.1, 1 - z.2) ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    dsimp only
    rw [T.tA hr]
    simp only [sub_sub_cancel, Prod.eta]
  z7 := by
    intro x hx
    dsimp
    rw [sub_sub_cancel, Prod.eta, T.z7 hx]
  yF := (contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)).comp_contMDiffOn
    T.yF
theorem adte (T : ae2 U) (side : Bool) (a : ℝ) :
    T.reversed.tail side a = T.tail (!side) (1 - a) := by
  cases side <;> ext x <;> constructor
  all_goals
    rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hxt⟩
    refine ⟨(q, 1 - t), ⟨mem_univ _, ?_⟩, ?_⟩
  all_goals first
    | (change 1 - a < 1 - t ∧ 1 - t < 1; constructor <;> linarith [ht.1, ht.2])
    | (change 0 < 1 - t ∧ 1 - t < a; constructor <;> linarith [ht.1, ht.2])
    | (change 0 < 1 - t ∧ 1 - t < 1 - a; constructor <;> linarith [ht.1, ht.2])
    | (change a < 1 - t ∧ 1 - t < 1; constructor <;> linarith [ht.1, ht.2])
    | exact hxt
    | (change T.coordinate (q, 1 - (1 - t)) = x; simpa only [sub_sub_cancel] using hxt)
theorem adtf (T : ae2 U) :
    T.reversed.asu = T.asu := by
  ext x
  constructor <;> rintro ⟨⟨q, t⟩, ⟨_, ht⟩, hxt⟩
  all_goals
    have ht' : t = (1 / 2 : ℝ) := ht
    subst t
    refine ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩, ?_⟩
    simpa only [reversed, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hxt
end ae2
namespace auu
variable {M : Type u} [Qb M]
  [Qf (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qg M] [Qj M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
def in5 (iG : auu g X) : auu g X :=
  { iG with
    cylinder := iG.cylinder.reversed
    bTb := by
      intro i hi
      rw [iG.cylinder.adtf]
      exact iG.bTb i hi }
end auu
namespace baL
variable {M : Type u} [Qb M]
  [Qf (Qc ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qg M] [Qj M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {X : Set M}
  {C : nJ g} {iG : auu g X} {side : Bool}
def in5 (A : baL C iG side) :
    baL C iG.in5 (!side) where
  b1q := A.b1q
  iG_tail := by
    obtain ⟨a, ha, htail⟩ := A.iG_tail
    refine ⟨1 - a, ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    change iG.cylinder.reversed.tail (!side) (1 - a) ⊆ C.carrier
    rw [iG.cylinder.adte, Bool.not_not, sub_sub_cancel]
    exact htail
  cl8 := A.cl8
end baL
namespace nJ
end nJ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem wcj :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qf (Qc ℝ (Fin 3)) M]
        [Qi (𝓡 3) ∞ M] [Qg M] [Qj M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
        (T : cgx g),
        T.as9.epsilon = T.azi.epsilon →
        T.as9.epsilon = T.iG.epsilon → T.as9.epsilon ≤ ε₀ →
        (∃ x : M, T.carrier = connectedComponent x) →
        ∃ kind : bay,
          Nonempty (aDp kind T.carrier) := by
  exact cgx.adsJ
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M25
theorem zt4 : qmY.{u} := by
  classical
  obtain ⟨ε2, h2pos, gtl, hN2⟩ :=
    axp.ac8o.{u}
  obtain ⟨ε1, ac8r, _, hN1⟩ := ac8s.{u}
  obtain ⟨εt, htpos, _, ajU⟩ :=
    aaz.ac8t.{u}
  refine ⟨min ε2 (min ε1 εt), lt_min h2pos (lt_min ac8r htpos),
    (min_le_left _ _).trans gtl, ?_⟩
  intro M _ _ _ _ _ _ g H he akf hwit
  obtain ⟨N0, hN0, rPn, nnN⟩ := hwit
  let K : axp g :=
    { epsilon := H.epsilon
      epsilon_pos := H.epsilon_pos
      bIU := H.bIU
      cgC := H.cgC
      ca8 := H.ca8
      aBZ := H.aBZ
      X := H.X
      bho := H.bho
      vP := {N | N ∈ H.vP ∧ N.center ∈ H.X}
      bCK := by
        intro x hx
        obtain ⟨N, hN, hNx⟩ := akf x hx
        refine ⟨N, ⟨hN, ?_⟩, hNx⟩
        rw [hNx]
        exact hx
      aR8 := by
        intro N hN
        exact H.aR8 N hN.1 }
  have ac8u : ∀ N ∈ K.vP, N.bAz := by
    intro N hN
    exact hN2 K (show K.epsilon ≤ ε2 from he.trans (min_le_left _ _))
      ⟨N0, show N0 ∈ H.vP ∧ N0.center ∈ H.X from ⟨hN0, rPn⟩, rPn, nnN⟩
      N hN hN.2
  rcases hN1 K (show K.epsilon ≤ ε1 from
      he.trans (min_le_of_right_le (min_le_left _ _))) ac8u with
    ⟨C, a, b, hshape, ac8v⟩ | ⟨F, hFε, hFX⟩
  ·
    obtain ⟨T, hTε, -, -⟩ := ajU C H.X hshape
      (show K.epsilon ≤ εt from he.trans (min_le_of_right_le (min_le_right _ _))) ac8v
    refine ⟨{ region := fhY.iG T, compatible := ?_ }⟩
    change T.epsilon = H.epsilon
    exact hTε
  ·
    refine ⟨{ region := fhY.fibration F, compatible := ?_ }⟩
    change F.epsilon = H.epsilon ∧ H.X ⊆ F.carrier
    exact ⟨hFε, hFX⟩
end PoincareMT.M25
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
theorem abwk {a b w : ℝ}
    (ha : -(1 / 2 : ℝ) < a) (hab : a < b) (hb : b < 3 / 2)
    (hw : 0 < w) (biW : w < 1 / 2)
    {g : P2 → P2} (hg : fF g (Icc a b ×ˢ Icc 0 w))
    (hgi : InjOn g (Icc a b ×ˢ Icc 0 w))
    (hmap : MapsTo g (Icc a b ×ˢ Icc 0 w)
      (Ioo (-(1 / 2 : ℝ)) (3 / 2) ×ˢ Ico (0 : ℝ) (1 / 2)))
    (hcenter : ∀ t ∈ Icc a b, g (t, 0) = (t, 0))
    (hzero : ∀ p ∈ Icc a b ×ˢ Icc 0 w, (g p).2 = 0 ↔ p.2 = 0) :
    ∃ H : aPo ≃ₜ aPo, H.f8 ∧
      (∀ p (hp : p ∈ Icc a b ×ˢ Icc 0 w), (H ⟨p, by
        exact ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans hb.le⟩,
          hp.2.1, hp.2.2.trans biW.le⟩⟩ : P2) = g p) ∧
      ∀ p : aPo, (p : P2) ∈ frontier aPo → H p = p := by
  let d : Set P2 := Icc a b ×ˢ Icc 0 w
  let u : Set P2 := Icc a b ×ˢ {(0 : ℝ)}
  have iWr {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
      c8 P2 (Icc a b ×ˢ Icc c d) (frontier (Icc a b ×ˢ Icc c d)) := by
    have h := (aa2 hab).prod (aa2 hcd)
    rwa [← h.aGR rfl] at h
  have hs : c8 P2 aPo (frontier aPo) :=
    iWr (by norm_num) (by norm_num)
  have hd : c8 P2 d (frontier d) := iWr hab hw
  have hds : d ⊆ aPo := fun p hp =>
    ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans hb.le⟩, hp.2.1, hp.2.2.trans biW.le⟩
  have hu : c8 ℝ u {(a, 0), (b, 0)} := by
    let A : ℝ →ᴬ[ℝ] P2 :=
      (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ 0)
    have hA : InjOn A (Icc a b) := fun _ _ _ _ h => congrArg Prod.fst h
    have himage : A '' Icc a b = u := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl⟩
      · rintro ⟨hx, hz⟩; exact ⟨x.1, hx, Prod.ext rfl hz.symm⟩
    have h := bNe hab A hA
    rw [himage] at h
    exact h
  have hub : u ⊆ frontier d := by
    intro p hp
    change p ∈ frontier (Icc a b ×ˢ Icc (0 : ℝ) w)
    rw [cji hab.le hw.le]
    exact Or.inl (Or.inl hp)
  have huq : u ⊆ frontier aPo := by
    intro p hp
    rw [aPo, cji (by norm_num) (by norm_num)]
    exact Or.inl (Or.inl ⟨⟨ha.le.trans hp.1.1, hp.1.2.trans hb.le⟩, hp.2⟩)
  have kS (p : P2) (hp : p ∈ d) : p ∈ frontier aPo ↔ p ∈ u := by
    constructor
    · intro h
      rw [aPo, cji (by norm_num) (by norm_num)] at h
      rcases h with (h | h) | (h | h)
      · exact ⟨hp.1, h.2⟩
      · have he : p.2 = 1 / 2 := h.2
        exfalso; linarith [hp.2.2]
      · have he : p.1 = -(1 / 2 : ℝ) := h.1
        exfalso; linarith [hp.1.1]
      · have he : p.1 = 3 / 2 := h.1
        exfalso; linarith [hp.1.2]
    · exact fun h => huq h
  have iWs (p : P2) (hp : p ∈ d) : g p ∈ frontier aPo ↔ p ∈ u := by
    have hm := hmap hp
    have hz : (g p).2 = 0 ↔ p ∈ u := (hzero p hp).trans
      ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩
    constructor
    · intro h
      rw [aPo, cji (by norm_num) (by norm_num)] at h
      apply hz.mp
      rcases h with (h | h) | (h | h)
      · exact h.2
      · have he : (g p).2 = 1 / 2 := h.2
        exfalso; linarith [hm.2.2]
      · have he : (g p).1 = -(1 / 2 : ℝ) := h.1
        exfalso; linarith [hm.1.1]
      · have he : (g p).1 = 3 / 2 := h.1
        exfalso; linarith [hm.1.2]
    · intro h
      rw [aPo, cji (by norm_num) (by norm_num)]
      exact Or.inl (Or.inl ⟨Ioo_subset_Icc_self hm.1, hz.mpr h⟩)
  obtain ⟨H, hH, amm, nT, _⟩ := rew hs hd hds hu hub huq
    (fun h => hab.ne (congrArg Prod.fst h)) kS hg hgi
    (fun p hp => ⟨Ioo_subset_Icc_self (hmap hp).1, Ico_subset_Icc_self (hmap hp).2⟩)
    (fun p hp => by
      have heq : p = (p.1, 0) := Prod.ext rfl hp.2
      exact (congrArg g heq).trans ((hcenter p.1 hp.1).trans heq.symm)) iWs
  exact ⟨H, hH, fun p hp => amm ⟨p, hp⟩, nT⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem qQ5 {E : Type*} [Qb E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) :
    aU0 H x bYN = bYO H x := by
  unfold aU0 c41 bYO
  apply congrArg H
  apply Subtype.ext
  change ((H.symm x : E × ℝ).1,
    (1-(1/2 : ℝ))*(H.symm x : E × ℝ).2+(1/2 : ℝ)*(1-(H.symm x : E × ℝ).2)) =
      ((H.symm x : E × ℝ).1,(1/2 : ℝ))
  apply Prod.ext
  · rfl
  · ring
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 4000000 in
theorem aaUO
    {E X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ i₁ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (hH : ∀ j, (H j).f8)
    (hzero : ∀ j x, (H j x : E) ∈ F.cut j.1.1 (i₀ j) ↔ (x : E × ℝ).2 = 0)
    (hone : ∀ j x, (H j x : E) ∈ F.cut j.1.1 (i₁ j) ↔ (x : E × ℝ).2 = 1)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hC : ∀ j, (C j).f8)
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S)) :
    ∃ r : E → E,
      fF r (⋃ j, akL (H j)) ∧
      fF r (⋃ j, as0 (C j)) ∧
      (∀ j x, r (C j x) = H j x) ∧
      r '' (⋃ j, as0 (C j)) = ⋃ j, as0 (H j) ∧
      (⋃ j, as0 (H j)) ⊆ K.space ∩ g ⁻¹' S ∧
      (∀ y, ((⋃ j, akL (H j)) ∩ r ⁻¹' {y}).Finite ∧
        ((⋃ j, akL (H j)) ∩ r ⁻¹' {y}).ncard ≤
          Nat.card (auL K g S D F.asI F.ball)) ∧
    ∃ π : C((⋃ j, as0 (C j)), (K.space ∩ g ⁻¹' S : Set E)),
      (∀ x, (π x : E) = r x) ∧
      (∀ j a b, (π (a8m C j a b) : E) = aEG (H j) a b) ∧
      ∀ y, (π ⁻¹' {y}).Finite := by
  classical
  let : Finite (K.acf 4) := K.bwK hK 4
  let (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  let : Finite (auL K g S D F.asI F.ball) := by
    unfold auL
    infer_instance
  obtain ⟨r,hr,_,_,f7V,_⟩ := aaVd K hK g hgi D G hW hZ hL
    axC F i₀ H hH flip oA C hC hCv kO 0 le_rfl (by norm_num)
  have aDn (j) (x) : r (C j x) = H j x := by
    rw [f7V]
    congr 2
    apply Subtype.ext
    simp [cEs]
  have fQQ := aaWf C hC hr
  have himage := aaWg H C r aDn
  have z8 : (⋃ j, as0 (H j)) ⊆ K.space ∩ g ⁻¹' S := by
    intro y hy
    obtain ⟨j,⟨⟨a,b⟩,rfl⟩⟩ := mem_iUnion.mp hy
    have hB := (aEG (H j) a b).property
    have ht := F.b3h j.1.1 j.1.2 hB
    refine ⟨K.convexHull_subset_space j.1.1.2.1 ht,?_⟩
    apply (F.e1Y hgi j.1.1 ht).mp
    cases b
    · exact mem_iUnion.mpr ⟨i₀ j,(hzero j _).mpr rfl⟩
    · exact mem_iUnion.mpr ⟨i₁ j,(hone j _).mpr rfl⟩
  let π : C((⋃ j, as0 (C j)), (K.space ∩ g ⁻¹' S : Set E)) :=
    ⟨fun x => ⟨r x,z8 (himage.subset (mem_image_of_mem r x.property))⟩,
      fQQ.continuousOn.domRestrict.subtype_mk _⟩
  have hfinite := kgu H C r aDn
  refine ⟨r,hr,fQQ,aDn,himage,z8,hfinite,π,fun _ => rfl,?_,?_⟩
  · intro j a b
    exact aDn j _
  · intro y
    have hinj : InjOn (Subtype.val : (⋃ j, as0 (C j) : Set E) → E) (π ⁻¹' {y}) :=
      Subtype.val_injective.injOn
    refine (hfinite (y : E)).1.of_injOn ?_ hinj
    intro x hx
    refine ⟨?_,?_⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
      exact mem_iUnion.mpr ⟨j,eCw (C j) hj⟩
    · change π x = y at hx
      exact congrArg Subtype.val hx
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaVJ
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFg : ∀ x ∈ K.space, F (g x) = x)
    {T N : Set E} (hNK : N ⊆ K.space)
    (Q : sphere (0 : V3) 1 ≃ₜ T) (hQ : Q.f8)
    (H : (T ×ˢ I : Set (E × ℝ)) ≃ₜ N) (hH : H.f8) :
    aE2 e F (g '' N) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  have hI : (Homeomorph.refl I).f8 :=
    ⟨id, ⟨J, hJ, hJs, J.wY (ContinuousAffineMap.id ℝ ℝ)⟩,
      fun _ => rfl⟩
  let QI := (Homeomorph.Set.prod (sphere (0 : V3) 1) I).trans
    ((Q.prodCongr (Homeomorph.refl I)).trans (Homeomorph.Set.prod T I).symm)
  have hQI : QI.f8 := hQ.prod hI
  let P := QI.trans H
  have hP : P.f8 := hQI.trans hH
  have hPc := hP.symm
  obtain ⟨_, hPc, _⟩ := hPc
  let : CompactSpace N := isCompact_iff_compactSpace.mp hPc.isCompact
  let G0 : N ≃ₜ (g '' N) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn g N (hgi.mono hNK))
    ((hg.continuousOn.mono hNK).domRestrict.subtype_mk _)
  have hG0 (x : N) : (G0 x : X) = g x := rfl
  let G := G0.symm
  have hG (x : (g '' N : Set X)) : (G x : E) = F x := by
    have hx : g (G x) = (x : X) := congrArg Subtype.val (G0.apply_symm_apply x)
    exact (hFg (G x) (hNK (G x).property)).symm.trans (congrArg F hx)
  obtain ⟨p, ⟨L, hL, hLs, q7⟩, anH⟩ := hP
  have hp : fF p L.space := ⟨L, hL, rfl, q7⟩
  have hpK : MapsTo p L.space K.space := by
    intro x hx
    rw [← anH ⟨x, hLs.subset hx⟩]
    exact hNK (P ⟨x, hLs.subset hx⟩).property
  have hσ : e5 e (g ∘ p) dYx.carrier :=
    by simpa only [hLs] using hg.afH L hL hp hpK
  let C := G.trans P.symm
  apply aaVK F hF G hG C (g ∘ p) hσ
  intro z
  change g (p z) = (G0 (P z) : X)
  rw [hG0, anH]
theorem aaVL
    {X E ι ν : Type*} [Qb X] [T2Space X] [Finite ν]
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R aXC : Set X}
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFg : ∀ x ∈ K.space, F (g x) = x)
    (hQ : Qe aXC) (hPL : j3 e aXC)
    (hno : ank e F aXC)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier aXC = frontier R ∪ ⋃ i, S i)
    {T N : Set E} (hNK : N ⊆ K.space) (bYT : MapsTo g N (interior R))
    (P : sphere (0 : V3) 1 ≃ₜ T) (hP : P.f8)
    (H : (T ×ˢ I : Set (E × ℝ)) ≃ₜ N) (hH : H.f8)
    {x : X} (hx : x ∈ aXC)
    (aor : connectedComponentIn aXC x ⊆ g '' N) : False := by
  have oq := aaVJ
    K g hg hgi F hF hFg hNK P hP H hH
  have aHg : Disjoint (connectedComponentIn aXC x) (frontier R) := by
    rw [disjoint_left]
    intro y hy hf
    obtain ⟨z, hz, rfl⟩ := aor hy
    exact hf.2 (bYT hz)
  obtain ⟨hDc, bjI, cfZ, hDf⟩ :=
    hPL.mC7 hQ S sS cW hx aHg
  let J := {i : ν // S i ⊆ connectedComponentIn aXC x}
  exact hno x hx (oq.mDG hDc bjI cfZ aor
    (fun i : J => S i) (fun i => sS i)
    (fun i j hij => aP4 (Subtype.val_injective.ne hij)) hDf)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaVf
    {E ι : Type*} [Qb E] [T2Space E] [Finite ι]
    (A B T : ι → Set E) (S : Set E) (hA : ∀j, Qe (A j))
    (H : ∀j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ T j)
    (hcap : ∀j y, (H j y : E) ∈ S ↔ (y : E × ℝ).2 = 0 ∨ (y : E × ℝ).2 = 1)
    (r : E → E) (hr : ContinuousOn r (⋃j,T j))
    (hrv : ∀j y, r (C j y) = H j y)
    (hinj : InjOn r ((⋃j,T j) \ r ⁻¹' S)) :
    ∃ W : ((⋃j,T j) \ ⋃j,as0 (C j) : Set E) ≃ₜ ((⋃j,B j) \ S : Set E),
      (∀x, (W x : E) = r x) ∧
      ∀j (y : B j) (hy : (y : E) ∉ S),
        (W.symm ⟨y,mem_iUnion.mpr ⟨j,y.property⟩,hy⟩ : E) = C j ((H j).symm y) := by
  have hT (j) : Qe (T j) := by
    let : CompactSpace (A j ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((hA j).prod isCompact_Icc)
    let : CompactSpace (T j) := (C j).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have himage : r '' (⋃j,T j) = ⋃j,B j := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have hh := hrv j ((C j).symm ⟨x,hj⟩)
      simp only [(C j).apply_symm_apply] at hh
      exact mem_iUnion.mpr ⟨j,hh ▸ (H j ((C j).symm ⟨x,hj⟩)).property⟩
    · intro hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      refine ⟨C j ((H j).symm ⟨y,hj⟩),mem_iUnion.mpr ⟨j,(C j _).property⟩,?_⟩
      rw [hrv,(H j).apply_symm_apply]
  have heq : ((⋃j,T j) \ ⋃j,as0 (C j)) = (⋃j,T j) \ r ⁻¹' S := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,fun hs => hx.2 ((mM3 A B T S H C hcap r hrv hx.1).mp hs)⟩
    · intro hx
      exact ⟨hx.1,fun hs => hx.2 ((mM3 A B T S H C hcap r hrv hx.1).mpr hs)⟩
  obtain ⟨W,hW⟩ := aaVg (⋃j,T j) (⋃j,B j) S
    (isCompact_iUnion hT) r hr himage hinj
  let W' := (Homeomorph.setCongr heq).trans W
  have hW' (x) : (W' x : E) = r x := hW _
  refine ⟨W',hW',?_⟩
  intro j y hy
  let x := C j ((H j).symm y)
  have hrx : r x = y := by rw [hrv,(H j).apply_symm_apply]
  have hx : (x : E) ∈ (⋃j,T j) \ ⋃j,as0 (C j) := by
    rw [heq]
    exact ⟨mem_iUnion.mpr ⟨j,x.property⟩,by change r x ∉ S; rwa [hrx]⟩
  have hval : W' ⟨x,hx⟩ = ⟨y,mem_iUnion.mpr ⟨j,y.property⟩,hy⟩ :=
    Subtype.ext ((hW' _).trans hrx)
  rw [← hval,W'.symm_apply_apply]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaU5
    {E ι : Type*} [Qb E] [T2Space E] [Finite ι]
    {A B T : ι → Set E} {S : Set E}
    (H : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ B j)
    (C : ∀ j, (A j ×ˢ I : Set (E × ℝ)) ≃ₜ T j)
    (hA : ∀ j, Qe (A j))
    (hagree : ∀ j k (x : E) (hj : x ∈ T j) (hk : x ∈ T k) (t : I),
      (aU0 (C j) ⟨x,hj⟩ t : E) = aU0 (C k) ⟨x,hk⟩ t)
    (hcap : ∀ j x, (H j x : E) ∈ S ↔ (x : E × ℝ).2 = 0 ∨ (x : E × ℝ).2 = 1)
    (r : E → E) (hr : ContinuousOn r (⋃ j,T j))
    (hrv : ∀ j x, r (C j x) = H j x)
    (p : (⋃ j,as0 (C j) : Set E)) :
    ∃ y₀ ∈ (⋃ j,B j) \ S,
      ∃ Θ : C(connectedComponentIn (⋃ j,as0 (C j)) (p : E) × I,(⋃ j,T j)),
        (∀ q, (Θ (q,0) : E) = q) ∧
        (∀ j (a : A j) (b : Bool), p = a8m C j a b →
          y₀ = H j ⟨(a,(1/2 : ℝ)),a.property,by norm_num⟩) ∧
        ∀ q (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
          (Θ (q,t) : E) ∉ ⋃ j,as0 (C j) ∧
          r (Θ (q,t)) ∈ connectedComponentIn ((⋃ j,B j) \ S) y₀ := by
  obtain ⟨L,hL⟩ := mM8 C hA hagree
  let P := connectedComponentIn (⋃ j,as0 (C j)) (p : E)
  let inc : C(P,(⋃ j,as0 (C j))) :=
    ⟨fun q => ⟨q,connectedComponentIn_subset _ _ q.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let Θ : C(P × I,(⋃ j,T j)) :=
    ⟨fun z => bQW C L (inc z.1,z.2),
      (bQW C L).continuous.comp
        ((inc.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have d5Q (q : P) : ∃ (j : ι) (a : A j) (b : Bool), inc q = a8m C j a b := by
    obtain ⟨j,⟨⟨a,b⟩,hq⟩⟩ := mem_iUnion.mp (inc q).property
    exact ⟨j,a,b,Subtype.ext hq.symm⟩
  have hΘ (q : P) (j) (a : A j) (b : Bool)
      (hq : inc q = a8m C j a b) (t : I) :
      (Θ (q,t) : E) = C j ⟨(a,afQ b t),a.property,(afQ b t).property⟩ := by
    change (bQW C L (inc q,t) : E) = _
    rw [hq,fuv C L hL]
  have hzero (q : P) : (Θ (q,0) : E) = q := by
    obtain ⟨j,a,b,hq⟩ := d5Q q
    rw [hΘ q j a b hq]
    have hv := congrArg Subtype.val hq
    change (q : E) = aEG (C j) a b at hv
    rw [hv]
    congr 2
    apply Subtype.ext
    exact Prod.ext rfl (qX8 b)
  have az2 (q : P) (t : I) (ht : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
      r (Θ (q,t)) ∈ (⋃ j,B j) \ S := by
    obtain ⟨j,a,b,hq⟩ := d5Q q
    rw [hΘ q j a b hq,hrv]
    refine ⟨mem_iUnion.mpr ⟨j,(H j _).property⟩,?_⟩
    rw [hcap]
    cases b
    · exact not_or.mpr ⟨ne_of_gt ht,ne_of_lt ht1⟩
    · change ¬ (1 - (t : ℝ) = 0 ∨ 1 - (t : ℝ) = 1)
      exact not_or.mpr ⟨by linarith,by linarith⟩
  let : ConnectedSpace P := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr p.property)
  let Γ : C(P × I,E) := ⟨fun z => r (Θ z),hr.domRestrict.comp Θ.continuous⟩
  let p₀ : P := ⟨p,mem_connectedComponentIn p.property⟩
  let t₀ : I := ⟨1/2,by norm_num,by norm_num⟩
  have hmid (j) (a : A j) (b : Bool) (hp : p = a8m C j a b) :
      Γ (p₀,t₀) = H j ⟨(a,(1/2 : ℝ)),a.property,by norm_num⟩ := by
    change r (Θ (p₀,t₀)) = _
    rw [hΘ p₀ j a b hp,hrv]
    congr 2
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · cases b <;> norm_num [t₀,afQ,unitInterval.symm]
  refine ⟨Γ (p₀,t₀),az2 p₀ t₀ (by norm_num [t₀]) (by norm_num [t₀]),Θ,hzero,hmid,?_⟩
  intro q t ht ht1
  refine ⟨?_,aaU6 Γ az2 p₀ q t ht ht1⟩
  intro rP
  exact (az2 q t ht ht1).2
    ((mM3 A B T S H C hcap r hrv (Θ (q,t)).property).mpr rP)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaVt
    {E X A ι κ η : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    [Qb A] [LocallyPathConnectedSpace A] [Finite κ] [Finite η]
    {e : ι → Qa X V3} {B M : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {Ac Bc Tc : η → Set E}
    (Hc : ∀ j, (Ac j ×ˢ I : Set (E × ℝ)) ≃ₜ Bc j)
    (C : ∀ j, (Ac j ×ˢ I : Set (E × ℝ)) ≃ₜ Tc j)
    (hC : ∀ j, (C j).f8)
    (r : E → E) (hr : fF r (⋃ j,Tc j))
    (hrv : ∀ j x, r (C j x) = Hc j x)
    (f : (⋃ j,Tc j : Set E) → X) (hf : Continuous f)
    (hcap : ∀ j x, f ⟨C j x,mem_iUnion.mpr ⟨j,(C j x).property⟩⟩ ∈ ⋃ i,S i ↔
      (x : E × ℝ).2 = 0 ∨ (x : E × ℝ).2 = 1)
    {D : Set (⋃ j,Tc j : Set E)}
    (H : D ≃ₜ B) (hH : ∀ x : D, f x = H x)
    (O K : κ → Set X) (W : ∀ i, (A × unitInterval) ≃ₜ K i)
    (hO : ∀ i, IsOpen (O i)) (hOK : ∀ i, O i ⊆ K i)
    (hOM : ∀ i, O i ⊆ M) (hSO : ∀ i, S i ⊆ O i)
    (hcenter : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2)
    (y₀ : X) (hcover : connectedComponentIn (M \ ⋃ i,S i) y₀ ⊆ B)
    (p : (⋃ j,as0 (C j) : Set E))
    (Γ : C(connectedComponentIn (⋃ j,as0 (C j)) (p : E) × I,(⋃ j,Tc j)))
    (bsF : ∀ q, (Γ (q,0) : E) = q)
    (az2 : ∀ q (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (q,t) ∈ D ∧ f (Γ (q,t)) ∈ connectedComponentIn (M \ ⋃ i,S i) y₀)
    (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F (⋃ i,S i))
    (hrF : ∀ x : (⋃ j,Tc j : Set E), r x = F (f x)) :
    ∃ i, ∃ Q : sphere (0 : V3) 1 ≃ₜ connectedComponentIn (⋃ j,as0 (C j)) (p : E),
      Q.f8 ∧ Q.symm.f8 ∧ ∀ z, r (Q z) = F ((sS i).parametrization z) := by
  let U := (⋃ j,Tc j : Set E)
  let Ends := (⋃ j,as0 (C j) : Set E)
  have hEU : Ends ⊆ U := iUnion_mono (fun j => eCw (C j))
  have hpre : f ⁻¹' (⋃ i,S i) = (Subtype.val : U → E) ⁻¹' Ends := by
    ext x
    obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
    let z := (C j).symm ⟨x,hj⟩
    have hzx : (C j z : E) = x := congrArg Subtype.val ((C j).apply_symm_apply ⟨x,hj⟩)
    have hpoint : (⟨C j z,mem_iUnion.mpr ⟨j,(C j z).property⟩⟩ : U) = x := Subtype.ext hzx
    constructor
    · intro hx
      have hz := (hcap j z).mp (hpoint.symm ▸ hx)
      exact mem_iUnion.mpr ⟨j,hzx ▸ (qYl (C j) z).mpr hz⟩
    · intro hx
      obtain ⟨k,⟨⟨a,b⟩,hk⟩⟩ := mem_iUnion.mp hx
      have ckH : (⟨aEG (C k) a b,
          mem_iUnion.mpr ⟨k,(aEG (C k) a b).property⟩⟩ : U) = x := Subtype.ext hk
      rw [← ckH]
      apply (hcap k _).mpr
      cases b <;> simp
  let p₀ : U := ⟨p,hEU p.property⟩
  have hp₀ : f p₀ ∈ ⋃ i,S i := by
    change p₀ ∈ f ⁻¹' (⋃ i,S i)
    rw [hpre]
    exact p.property
  have xO : (Subtype.val : U → E) '' connectedComponentIn (f ⁻¹' ⋃ i,S i) p₀ =
      connectedComponentIn Ends (p : E) := by
    rw [hpre]
    exact Poincare.Topology.aaVu hEU p₀ p.property
  let J : connectedComponentIn (f ⁻¹' ⋃ i,S i) p₀ ≃ₜ connectedComponentIn Ends (p : E) :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr xO)
  have hJ (q : connectedComponentIn (f ⁻¹' ⋃ i,S i) p₀) : (J q : E) = (q : U) := rfl
  let Γ' : C(connectedComponentIn (f ⁻¹' ⋃ i,S i) p₀ × I,U) :=
    ⟨fun z => Γ (J z.1,z.2),Γ.continuous.comp
      ((J.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have aaVv (q) : Γ' (q,0) = q := Subtype.ext ((bsF (J q)).trans (hJ q))
  have hfinite (y : X) : (f ⁻¹' {y}).Finite := by
    refine (kgu Hc C r hrv (F y)).1.of_injOn ?_
      Subtype.val_injective.injOn
    intro x hx
    exact ⟨x.property,(hrF x).trans (congrArg F hx)⟩
  obtain ⟨Kc,hKc,hKcs⟩ := gTa C hC
  obtain ⟨N,hN,hNs⟩ := mDN Kc hKc (p : E)
  have fko : N.space = connectedComponentIn Ends (p : E) := by simpa only [hKcs] using hNs
  have aaVx : fF r (connectedComponentIn Ends (p : E)) :=
    fko ▸ hr.restrict N hN
      (fko.subset.trans ((connectedComponentIn_subset Ends (p : E)).trans hEU))
  obtain ⟨i,_,Q,hQ,_,bwP⟩ := aaVy hr.isCompact
    S sS hdis f hf H hH O K W hO hOK hOM hSO hcenter y₀ hcover hfinite p₀ hp₀
    Γ' aaVv (fun q t ht ht1 => az2 (J q) t ht ht1) F hF hFi r
    (xO.symm ▸ aaVx) (fun q => hrF q)
  have hQ' := hQ.setCongr rfl xO
  exact ⟨i,Q.trans (Homeomorph.setCongr xO),hQ',hQ'.symm,bwP⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Geometry CategoryTheory Limits HomologicalComplex
open scoped Topology
universe u v
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def mNm
    {E F : Type*} [Qb E] [Qb F]
    {A : Set E} {B : Set F} (T : A ≃ₜ B) (x : A) :
    connectedComponentIn A (x : E) ≃ₜ connectedComponentIn B (T x : F) :=
  (e09 x).symm.trans
    ((bUN.kdV T x).trans
      (e09 (T x)))
theorem qZe
    {E F : Type*} [Qb E] [Qb F]
    {A : Set E} {B : Set F} (T : A ≃ₜ B) (x : A) (y : connectedComponentIn A (x : E)) :
    (mNm T x y : F) = T ⟨y,connectedComponentIn_subset _ _ y.property⟩ := by
  have hy : (((e09 x).symm y).val : E) = y :=
    congrArg Subtype.val ((e09 x).apply_symm_apply y)
  exact congrArg (fun z : A => (T z : F)) (Subtype.ext hy)
theorem aaWY
    {E F : Type*} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qh ℝ F]
    {A : Set E} {B : Set F} (T : A ≃ₜ B) (hT : T.f8) (x : A) :
    (mNm T x).f8 := by
  obtain ⟨f,⟨K,hK,hKA,hKf⟩,hfv⟩ := hT
  obtain ⟨J,hJ,hJC⟩ := mDN K hK (x : E)
  have a1w : J.space = connectedComponentIn A (x : E) := by simpa only [hKA] using hJC
  have hf : fF f A := ⟨K,hK,hKA,hKf⟩
  refine ⟨f,a1w ▸ hf.restrict J hJ
    (a1w.subset.trans (connectedComponentIn_subset A (x : E))),?_⟩
  intro y
  exact (qZe T x y).trans (hfv _)
theorem aaV0
    {E ι : Type*} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A B : ι → Set E} {V : Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (hpair : ∀ i j (x : E) (hi : x ∈ B i) (hj : x ∈ B j),
      cc4 (H i) ⟨x,hi⟩ = cc4 (H j) ⟨x,hj⟩)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (hτ : Function.Involutive τ)
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (T : (⋃ i, B i) ≃ₜ V) (hT : T.f8)
    (p : (⋃ i, as0 (H i) : Set E)) (hp : τ p ∉ connectedComponent p) :
    ∃ U : (connectedComponentIn (⋃ i, as0 (H i)) (p : E) ×ˢ I : Set (E × ℝ)) ≃ₜ
        connectedComponentIn V (T (ciS H p) : E),
      U.f8 ∧
      ∀ z, (U z : E) = T (bQW H L
        (⟨(z : E × ℝ).1,connectedComponentIn_subset _ _ z.property.1⟩,
          ⟨(z : E × ℝ).2,z.property.2⟩)) := by
  obtain ⟨U,hU,hUv⟩ := aaWX H hH L hL hpair τ hτ bzf p hp
  let C := mNm T (ciS H p)
  refine ⟨U.trans C,hU.trans (aaWY T hT _),?_⟩
  intro z
  change (C (U z) : E) = _
  rw [qZe]
  exact congrArg (fun y => (T y : E)) (Subtype.ext (hUv z))
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem mNc
    {E X : Type*} [Qb E] [Qb X] {A : Set E} {B : Set X}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) {δ : ℝ} (hδ : δ ≤ 1/4) :
    akL H ⊆ aJS H δ := by
  intro x hx
  have hxB := bul H hx
  have hh := (kgv H ⟨x,hxB⟩).mp hx
  exact ⟨hxB,by constructor <;> linarith [hh.1,hh.2]⟩
set_option maxHeartbeats 600000 in
theorem aaVb
    {E X : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ConnectedComponents.mk
        (⟨y,(D s).egx s.2.1 hgi y.property⟩ :
          (K.space \ g ⁻¹' S : Set E)) ∈ bad)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (C₀ : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (δ : ℝ) (cQ : δ ≤ 1/4)
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ aJS (H j) δ)
    (kO : Disjoint (⋃ j, aJS (H j) δ) (g ⁻¹' S))
    (Q : Set E)
    (aby : ∀ j (y : F.ball j.1.1 j.1.2), (y : E) ∈ Q →
      δ ≤ ((H j).symm y : E × ℝ).2 ∧ ((H j).symm y : E × ℝ).2 ≤ 1-δ)
    (x : (K.space \ g ⁻¹' S : Set E)) (hx : ConnectedComponents.mk x ∉ bad)
    (nT : IsConnected (⋃ j : bKg D F (x : E), akL (H j.1))) :
    Qe (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
    IsConnected (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
    (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ⊆
      connectedComponentIn (K.space \ g ⁻¹' S) (x : E) ∧
    connectedComponentIn (K.space \ g ⁻¹' S) (x : E) ∩ Q ⊆
      (⋃ j : bKg D F (x : E), aJS (H j.1) δ) ∧
    ∀ z ∈ (⋃ j : bKg D F (x : E), aJS (H j.1) δ),
      connectedComponentIn (⋃ j, aJS (H j) δ) z =
        ⋃ j : bKg D F (x : E), aJS (H j.1) δ := by
  classical
  let Cell := auL K g S D F.asI F.ball
  let Index := bKg D F (x : E)
  let P := connectedComponentIn (K.space \ g ⁻¹' S) (x : E)
  let T₀ := ⋃ j : Index, akL (H j.1)
  let T := ⋃ j : Index, aJS (H j.1) δ
  let U := ⋃ j : Cell, aJS (H j) δ
  letI : Finite (K.acf 4) := K.bwK hK 4
  letI (t : K.acf 4) : Finite (F.asI t) := F.dIw t
  letI : Finite Cell := by dsimp [Cell,auL]; infer_instance
  letI : Finite Index := by dsimp [Index,bKg]; infer_instance
  have hcover : P = ⋃ j : Index, F.ball j.1.1.1 j.1.1.2 \ g ⁻¹' S :=
    qYH K g hgi hpure D F bad hbad x hx
  have lP (j : Index) : F.ball j.1.1.1 j.1.1.2 \ g ⁻¹' S ⊆ P :=
    fun _ hy => hcover.symm.subset (mem_iUnion.mpr ⟨j,hy⟩)
  have gTg (j : Cell) : aJS (H j) δ ⊆ F.ball j.1.1 j.1.2 \ g ⁻¹' S :=
    fun _ hy => ⟨cEt (H j) δ hy,
      fun hS => disjoint_left.mp kO (mem_iUnion.mpr ⟨j,hy⟩) hS⟩
  have hsub : T ⊆ P := iUnion_subset (fun j => (gTg j.1).trans (lP j))
  have hcompact (j : Index) : Qe (aJS (H j.1) δ) := by
    letI : CompactSpace (F.cut j.1.1.1 (i₀ j.1) ×ˢ I : Set (E × ℝ)) :=
      isCompact_iff_compactSpace.mp ((F.dgN j.1.1.1 (i₀ j.1)).isCompact.prod isCompact_Icc)
    letI : CompactSpace (aJS (H j.1) δ) := (C j.1).compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hconnected (j : Index) : IsConnected (aJS (H j.1) δ) :=
    isConnected_iff_connectedSpace.mpr ((C j.1).symm.connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp
        ((F.dgN j.1.1.1 (i₀ j.1)).isConnected.prod (isConnected_Icc (by norm_num)))))
  have qYI (j : Index) : akL (H j.1) ⊆ aJS (H j.1) δ :=
    mNc (H j.1) cQ
  have qYJ : T₀ ⊆ T := iUnion_mono qYI
  have nZ (j : Index) : (aJS (H j.1) δ ∩ T₀).Nonempty := by
    have hne : (akL (H j.1)).Nonempty := by
      obtain ⟨a,ha⟩ := (F.dgN j.1.1.1 (i₀ j.1)).isConnected.nonempty
      exact ⟨C₀ j.1 ⟨(a,0),ha,le_rfl,zero_le_one⟩,(C₀ j.1 _).property⟩
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,qYI j ha,mem_iUnion.mpr ⟨j,ha⟩⟩
  have heq : (⋃ j : Index, aJS (H j.1) δ ∪ T₀) = T := by
    apply Subset.antisymm
    · exact iUnion_subset (fun j => union_subset
        (show aJS (H j.1) δ ⊆ T from subset_iUnion (fun j : Index => aJS (H j.1) δ) j) qYJ)
    · exact iUnion_mono (fun _ => subset_union_left)
  have hconn : IsConnected T := by
    refine ⟨nT.nonempty.mono qYJ,?_⟩
    rw [← heq]
    apply isPreconnected_iUnion
    · obtain ⟨y,hy⟩ := nT.nonempty
      exact ⟨y,mem_iInter.mpr (fun _ => Or.inr hy)⟩
    · intro j
      exact ((hconnected j).union (nZ j) nT).isPreconnected
  have hQP : P ∩ Q ⊆ T := by
    rintro y ⟨hyP,hyQ⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover.subset hyP)
    exact mem_iUnion.mpr ⟨j,hj.1,aby j.1 ⟨y,hj.1⟩ hyQ⟩
  refine ⟨isCompact_iUnion hcompact,hconn,hsub,hQP,?_⟩
  intro z hz
  have hUP : U ⊆ K.space \ g ⁻¹' S := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact ⟨K.convexHull_subset_space j.1.1.2.1
      (F.b3h j.1.1 j.1.2 (gTg j hj).1),(gTg j hj).2⟩
  apply Subset.antisymm
  · intro y hy
    have hyP := connectedComponentIn_mono z hUP hy
    rw [← connectedComponentIn_eq (hsub hz)] at hyP
    obtain ⟨j,hj⟩ := mem_iUnion.mp (connectedComponentIn_subset U z hy)
    exact mem_iUnion.mpr ⟨⟨j,⟨y,gTg j hj,hyP⟩⟩,hj⟩
  · apply hconn.isPreconnected.subset_connectedComponentIn hz
    exact iUnion_subset (fun j => subset_iUnion (fun j => aJS (H j) δ) j.1)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab40
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi psi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    (g : C(X0, X0))
    (ao3 : ∀ x, g x = q5 phi x ∨ g x = q5 psi x) :
    aa8 e d (bNH g) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  have hempty : aIT e d (bNH g) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d
    (bNH g) hempty
  intro x _
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, _, _, _⟩ :=
    jw.coordinates x (mem_univ x)
  let q : V3 → R0 := fun z =>
    ⟨(e i).symm z, br7.symm.subset (mem_univ _)⟩
  have hq : ContinuousOn q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e i).symm.continuousOn.mono hKt)
  have hi : Topology.IsEmbedding (fun z : K.space => (e i).symm z) :=
    (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hi.codRestrict R0 (fun _ => br7.symm.subset (mem_univ _))
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((e i).left_inv (hVi hxV))
  have cpi : V ⊆ range (fun z : K.space => q z) := by
    intro y hy
    exact ⟨⟨e i y, hVK ⟨y, hy, rfl⟩⟩, Subtype.ext ((e i).left_inv (hVi hy))⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have h0 := jw.cWY K hK akv
  have h1 := aad.cWY K hK akv
  have hg : e5 d (fun z => g (q z)) K.space :=
    h0.ejv hd.domain.cover hd.domain.compatible K hK h1
      (g.continuous.comp_continuousOn akv.continuousOn) (fun z _ => ao3 (q z))
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv, hg⟩
theorem ab41
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (psi : Bool → C(H0, H0)) (N : Bool → Set X0)
    (hN : ∀ s, IsClosed (N s))
    (hsep : ∀ s, N s ⊆ (interior (N (!s)))ᶜ)
    (hPL : ∀ s, aa8 e d (acD (Fin 0) (Fin 3) L0 (psi s)))
    (H : ∀ s, (q5 phi).HomotopyRel
      (q5 (psi s)) (interior (N s))ᶜ)
    {R : Set X0} (hNR : ∀ s, N s ⊆ R) :
    ∃ oF : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
      Nonempty (phi.HomotopyRel oF B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel oF B0) ∧
      (∀ s, EqOn (q5 oF) (q5 (psi s)) (N s)) ∧
      (∀ x, ∃ s, q5 oF x = q5 (psi s) x) ∧
      ∃ G : (q5 phi).HomotopyRel (q5 oF) (interior R)ᶜ,
        (∀ s t x, x ∈ N s → G (t, x) = H s (t, x)) ∧
        ∀ t x, ∃ s, G (t, x) = H s (t, x) := by
  classical
  have fq (t : unitInterval) (x : X0) (hx : x ∈ frontier (N false)) :
      H false (t, x) = H true (t, x) := by
    have hx0 : x ∉ interior (N false) := fun hi =>
      disjoint_left.mp disjoint_interior_frontier hi hx
    have hx1 : x ∉ interior (N true) := hsep false ((hN false).frontier_subset hx)
    exact ((H false).prop t x hx0).trans ((H true).prop t x hx1).symm
  let G : C(unitInterval × X0, X0) :=
    ⟨(Prod.snd ⁻¹' N false).piecewise (H false) (H true),
      Continuous.piecewise
        (fun z hz => fq z.1 z.2 (continuous_snd.frontier_preimage_subset (N false) hz))
        (H false).continuous (H true).continuous⟩
  have aoQ (x : X0) : G (0, x) = q5 phi x := by
    change (if x ∈ N false then H false (0, x) else H true (0, x)) = _
    split_ifs <;> exact ContinuousMap.Homotopy.map_zero_left _ _
  have bCT (s : Bool) (t : unitInterval) (x : X0) (hx : x ∈ N s) :
      G (t, x) = H s (t, x) := by
    change (if x ∈ N false then H false (t, x) else H true (t, x)) = _
    cases s
    · simp only [hx, if_true]
    · split_ifs with hx0
      · exact ((H false).prop t x (hsep true hx)).trans
          ((H true).prop t x (hsep false hx0)).symm
      · rfl
  have nar (t : unitInterval) (x : X0) : ∃ s, G (t, x) = H s (t, x) := by
    by_cases hx : x ∈ N false
    · exact ⟨false, by change (if x ∈ N false then _ else _) = _; rw [if_pos hx]⟩
    · exact ⟨true, by change (if x ∈ N false then _ else _) = _; rw [if_neg hx]⟩
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let oF := bda g
  have hg (x : X0) : q5 oF x = g x := by
    rw [bRj]
  have ao3 (x : X0) : ∃ s, g x = q5 (psi s) x := by
    obtain ⟨s, hs⟩ := nar 1 x
    exact ⟨s, hs.trans ((H s).map_one_left x)⟩
  refine ⟨oF, ?_, ⟨cdv phi G aoQ⟩,
    ⟨F.trans (cdv phi G aoQ)⟩, ?_, ?_, ?_⟩
  · rw [dKb]
    apply ab40 hd (hPL false) (hPL true) g
    intro x
    obtain ⟨s, hs⟩ := ao3 x
    cases s
    · exact Or.inl hs
    · exact Or.inr hs
  · intro s x hx
    exact (hg x).trans ((bCT s 1 x hx).trans ((H s).map_one_left x))
  · intro x
    obtain ⟨s, hs⟩ := ao3 x
    exact ⟨s, (hg x).trans hs⟩
  · refine ⟨{
      toFun := G
      continuous_toFun := G.continuous
      map_zero_left := aoQ
      map_one_left := fun x => (hg x).symm
      prop' := ?_ }, bCT, nar⟩
    intro t x hx
    obtain ⟨s, hs⟩ := nar t x
    exact hs.trans ((H s).prop t x (fun h => hx (interior_mono (hNR s) h)))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Q0" => afz.trans ahg
def rrL {ι κ η : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (R : Set X0) (phi : C(H0, H0)) (j : η → V2 → X0) (theta : η → C0)
    (alpha beta a b : ℝ) : Prop :=
  ∃ (v w : η → V2 → ℝ) (q : η → V2 → X0)
    (E : η → Disk ≃ₜ (Icc alpha beta ×ˢ Icc a b)) (psi : C(H0, H0)),
    (∀ i, fF (v i) Disk) ∧
    (∀ i, fF (w i) Disk) ∧
    (∀ i, (E i).f8) ∧
    (∀ i, ∀ z : Disk, (E i z : ℝ × ℝ) = (v i z, w i z)) ∧
    (∀ i, ∀ z ∈ Disk, v i z ∈ Icc alpha beta ∧ w i z ∈ Icc a b) ∧
    (∀ i, e5 d (q i) Disk) ∧
    (∀ i, ∀ z ∈ Disk, Q0 (q i z) = ((theta i, (w i z : C0)), (v i z : C0))) ∧
    (∀ i, InjOn (q i) Disk) ∧
    (∀ i, EqOn (q i) (fun z => q5 phi (j i z)) Rim) ∧
    aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
    Nonempty (phi.HomotopyRel psi B0) ∧
    Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
    aau psi = aau phi ∧
    (∀ i, ∀ z : Disk, q5 psi (j i z) = q i z) ∧
    (R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta) ∧
    (R ⊆ wM psi ⁻¹' AddCircle.nV p a b) ∧
    ∃ G : (q5 phi).HomotopyRel
        (q5 psi) (interior R)ᶜ,
      (∀ t x, (Q0 (G (t, x))).1.1 = aau phi x) ∧
      ∀ t x, x ∈ R → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta ∧
        (Q0 (G (t, x))).1.2 ∈ AddCircle.nV p a b
def ab4G {ι κ : Type*}
    (e : ι → Qa X0 V3) (d : κ → Qa X0 V3)
    (R : Set X0) (phi : C(H0, H0)) (u v alpha beta a b : ℝ) : Prop :=
  ∃ (n : Bool → ℕ) (j : (Σ s : Bool, Fin (n s)) → V2 → X0),
    (∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Disk) =
      R ∩ aau phi ⁻¹' {((if s then v else u : ℝ) : C0)}) ∧
    Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)) ∧
    (∀ i, e5 e (j i) Disk ∧
      Topology.IsEmbedding (fun z : Disk => j i z) ∧ MapsTo (j i) Disk R ∧
      (∀ z : Disk, j i z ∈ frontier R ↔ (z : V2) ∈ Rim) ∧
      Qe (j i '' Disk) ∧ IsPathConnected (j i '' Disk) ∧
      ∀ x ∈ j i '' Disk, connectedComponentIn
        (R ∩ aau phi ⁻¹' {((if i.1 then v else u : ℝ) : C0)}) x =
          j i '' Disk) ∧
    (rrL e d R phi j
      (fun i => ((if i.1 then v else u : ℝ) : C0)) alpha beta a b ∨
      ∃ i, kp6 e R phi (j i)
        ((if i.1 then v else u : ℝ) : C0) alpha beta a b)
theorem cFd.ab4H
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R) {u v : ℝ} (huv : (u : C0) ≠ (v : C0))
    (terminal : cFd e R phi u v)
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a < b) (hb : b < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (alO : ∀ x ∈ frontier R,
      rG phi x ∈ ({(alpha : C0), (beta : C0)} : Set C0) ∨
      wM phi x ∈ ({(a : C0), (b : C0)} : Set C0)) :
    ab4G e d R phi u v alpha beta a b := by
  classical
  have frH (s : Bool) := terminal.disks (if s then v else u) (by cases s <;> simp)
  choose n T hcover hdis aDX using frH
  let I := Σ s : Bool, Fin (n s)
  have ayf (i : I) := (aDX i.1 i.2).2.2.2
  choose H j hj hji hjR hjH brG blP using ayf
  have hsub (i : I) : T i.1 i.2 ⊆
      R ∩ aau phi ⁻¹' {((if i.1 then v else u : ℝ) : C0)} := by
    rw [← hcover i.1]
    exact subset_iUnion (T i.1) i.2
  have apq (i : I) (z : Disk) :
      aau phi (j i z) = ((if i.1 then v else u : ℝ) : C0) :=
    (hsub i ((brG i).subset ⟨z, z.property, rfl⟩)).2
  have hdisjoint : Pairwise (fun i k : I => Disjoint (j i '' Disk) (j k '' Disk)) := by
    rintro ⟨s, i⟩ ⟨t, k⟩ hik
    by_cases hst : s = t
    · subst t
      rw [brG, brG]
      exact hdis s (fun h => hik (by cases h; rfl))
    · apply disjoint_left.mpr
      intro x hx hy
      have bzu := (hsub ⟨s, i⟩ ((brG ⟨s, i⟩).subset hx)).2
      have kpr := (hsub ⟨t, k⟩ ((brG ⟨t, k⟩).subset hy)).2
      have heq := bzu.symm.trans kpr
      cases s <;> cases t <;> simp_all
  refine ⟨n, j, ?_, hdisjoint, ?_, ?_⟩
  · intro s
    simpa only [brG] using hcover s
  · intro i
    refine ⟨hj i, hji i, hjR i, blP i, ?_, ?_, ?_⟩
    · rw [brG]
      exact (aDX i.1 i.2).1
    · rw [brG]
      exact (aDX i.1 i.2).2.1
    · rw [brG]
      exact (aDX i.1 i.2).2.2.1
  · exact ab4I hd jw F heR
      j hj hji hjR (fun i z => (blP i z).symm) hdisjoint
      aal hab aam ha horder hb fO kJ
      (fun i => ((if i.1 then v else u : ℝ) : C0)) apq
      (fun i z hz => alO (j i z) ((blP i ⟨z, sphere_subset_closedBall hz⟩).mpr hz))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace PoincareMT.aY
theorem abUF
    {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (Λ : Submodule ℤ (κ → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (e : α → Qa (lY ι κ Λ) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ Λ) (Fin 3 → ℝ))
    (hι : Fintype.card ι = 1) (hκ : Fintype.card κ = 2)
    (hd : aex ι κ Λ d)
    (hI : alo e (p7 ι κ Λ))
    (hJ : alo d (p7 ι κ Λ))
    (phi : C(abh ι κ Λ, abh ι κ Λ))
    (jw : aa8 e d (acD ι κ Λ phi))
    (kZ : phi ⁻¹' agD ι κ Λ = agD ι κ Λ)
    (F : (ContinuousMap.id (abh ι κ Λ)).HomotopyRel phi
      (agD ι κ Λ)) :
    ∃ g : abh ι κ Λ ≃ₜ abh ι κ Λ,
      bbz e d (bjS ι κ Λ g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ (agD ι κ Λ)) ∧
      Nonempty ((ContinuousMap.id (abh ι κ Λ)).HomotopyRel
        ⟨g, g.continuous⟩ (agD ι κ Λ)) := by
  classical
  let τ : Fin 1 ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let σ : Fin 2 ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  obtain ⟨h, g, psi, hR, hg, hB, hconj, hd', hI', _, aad, _, ⟨F'⟩⟩ :=
    m7M τ σ (afI (Fin 2))
      Λ e d hd hI hJ phi jw kZ F
  obtain ⟨f, hf, ⟨Hf⟩, _⟩ := abUz hI' hd' psi aad F'
  exact m7N h g hR hg hB phi psi hconj F f hf Hf
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "First" => Set.ofPred (fun x : P2 => depth 8 x = -1)
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acvc
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R W : Set X} (F : Bool → Set X)
    (hR : Qe R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F true))
    (bt9 : Disjoint (F false) (F true)) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann) (hfR : MapsTo f Ann R) (hgR : MapsTo g Ann R)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F false ↔ depth 8 x = -1)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (bRR : MapsTo f (Ann ∩ Last) (F true)) (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false))
    (hW : IsOpen W) (hCW : f '' Ann ∩ g '' Ann ⊆ W) :
    ∃ k : P2 → X, e5 e k Ann ∧ IsEmbedding (fun x : Ann ↦ k x) ∧
      MapsTo k Ann R ∧ EqOn k f (Ann ∩ First) ∧ MapsTo k (Ann ∩ Last) (F true) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ F false ↔ depth 8 x = -1) ∧
      ((k '' Ann) ∩ (g '' Ann)) ∩ F false = {p} ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      EqOn k f (Ann ∩ k ⁻¹' (g '' Ann)) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      (∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false)) ∧
      Nonempty (af0 e R W Ann Ann
        (Ann ∩ g ⁻¹' (k '' Ann)) (Ann ∩ k ⁻¹' (g '' Ann)) g k) ∧
      c8 ℝ (Ann ∩ g ⁻¹' (k '' Ann))
        ((Ann ∩ g ⁻¹' (k '' Ann)) ∩ frontier Ann) ∧
      ∃ H : unitInterval ≃ₜ (Ann ∩ g ⁻¹' (k '' Ann) : Set P2),
        H.f8 ∧ H.symm.f8 ∧ g (H 0) = p ∧ g (H 1) ∈ F true ∧
        (∀ t : unitInterval, g (H t) ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
        (∀ t : unitInterval, g (H t) ∈ F false ↔ t = 0) ∧
        Nat.card (ConnectedComponents (Ann ∩ g ⁻¹' (k '' Ann) : Set P2)) = 1 := by
  obtain ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
    hkb, bFi, hball, u7⟩ :=
    acu9 F hR he hF aRc bt9
      hf hg hfi hgi hfR hgR hfp hgp aZ8 a5U bRR cFj p hpoint fq hinterior
  have bB0 : InjOn k Ann := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hki.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hkW : k '' Ann ∩ g '' Ann ⊆ W := by
    rintro z ⟨⟨x, hx, rfl⟩, hxg⟩
    exact hCW ⟨⟨x, hx, (cpk ⟨hx, hxg⟩).symm⟩, hxg⟩
  have neh := acvf he hk hg bB0 hgi hkR hgR
    hkp hgp hkb bFi hball hW hkW
  exact ⟨k, hk, hki, hkR, eAn, ger, hkp, dij, dKs, cwq, cpk,
    hkb, bFi, neh, hball, u7⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem acoH
    {X ι E₀ E₁ : Type*} [Qb X] [T2Space X]
    [Qd E₀] [Qh ℝ E₀] [FiniteDimensional ℝ E₀]
    [Qd E₁] [Qh ℝ E₁] [FiniteDimensional ℝ E₁]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint (P false).wR (P true).wR)
    {g₀ : E₀ → X} {g₁ : E₁ → X} {c₀ q₀ : Set E₀} {c₁ q₁ : Set E₁}
    (hc₀ : c8 P2 c₀ q₀) (hc₁ : c8 P2 c₁ q₁)
    (hg₀ : e5 e g₀ c₀) (hg₁ : e5 e g₁ c₁)
    (hi₀ : InjOn g₀ c₀) (hi₁ : InjOn g₁ c₁)
    (cL5 : (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {0})) = g₀ '' q₀)
    (c59 : (⋃ i, aOc U (P false) (P true) r w i '' (I ×ˢ {1})) = g₁ '' q₁)
    (aWG : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ (g₀ '' c₀) = g₀ '' q₀)
    (a4L : ((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
      ((P false).agy ∪ (P true).agy)) ∩ (g₁ '' c₁) = g₁ '' q₁)
    (eCB : Disjoint (g₀ '' c₀) (g₁ '' c₁)) :
    Nonempty (oG e
      (((⋃ i : Bool × Bool, U.map '' panel r (w/2) i) ∪
        ((P false).agy ∪ (P true).agy)) ∪ ((g₀ '' c₀) ∪ (g₁ '' c₁)))) := by
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  have hmaps := ryw U (P false) (P true) hR he hw hwr hr1
  obtain ⟨ajN,lZ⟩ := nd8 U P F ρ hw hρ hwρ hmark amI
  obtain ⟨kS,j6,acH⟩ := ryx U hR he hw hr1 P F ρ hρ hρr
    hwρ hmark amI ahi hdis
  have himage := krK U (P false) (P true) hR he hw hwr hr1
  have hs := cFi.acoI he.cover he.compatible
    (aOc U (P false) (P true) r w) (fun i => (hmaps i).1) (fun i => (hmaps i).2)
    ajN lZ kS j6 acH hc₀ hc₁ hg₀ hg₁ hi₀ hi₁ cL5 c59
    (by rw [himage]; exact aWG) (by rw [himage]; exact a4L) eCB
  simpa only [himage] using hs
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Phase" => Icc (-(1/2 : ℝ)) (3/2)
def bNF (i : Bool × Bool) (p : P2) : E :=
  (aEg i.1 p.1, sign i.2 * p.2)
def dvx (i : Bool × Bool) : Set E := bNF i '' aPo
def bzo : Set E := sphere (0 : V2) 1 ×ˢ Icc (-(1/2 : ℝ)) (1/2)
theorem acjw (i : Bool × Bool) :
    fF (bNF i) aPo := by
  have hball := (aa2 (show -(1/2 : ℝ) < 3/2 by norm_num)).prod
    (aa2 (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  have hid : fF (id : P2 → P2) aPo :=
    ⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ P2)⟩
  exact (ren
    (hid.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap) i.1).prod_mk
      (hid.postcomp (sign i.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
theorem acjx (i : Bool × Bool) :
    InjOn (bNF i) aPo := by
  intro p hp q hq heq
  apply Prod.ext
  · exact ndG i.1 hp.1 hq.1 (congrArg Prod.fst heq)
  · have h := congrArg Prod.snd heq
    cases ha : i.2 <;> simpa [bNF,ha,sign] using h
theorem acjy (i : Bool × Bool) :
    ∃ H : aPo ≃ₜ dvx i, H.f8 ∧
      ∀ p : aPo, (H p : E) = bNF i p :=
  (acjw i).akI (acjx i)
theorem e3V : (⋃ i, dvx i) = bzo := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := hx
    refine ⟨(gYX i.1 hp.1).1,?_⟩
    change sign i.2 * p.2 ∈ Icc (-(1/2 : ℝ)) (1/2)
    cases i.2 <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    all_goals exact ⟨by linarith [hp.2.1,hp.2.2],by linarith [hp.2.1,hp.2.2]⟩
  · intro hx
    have hz : x.1 ∈ aEg false '' Phase ∪ aEg true '' Phase :=
      acju.symm ▸ hx.1
    have hex : ∃ b t, t ∈ Phase ∧ aEg b t=x.1 := by
      rcases hz with ⟨t,ht,hv⟩ | ⟨t,ht,hv⟩
      · exact ⟨false,t,ht,hv⟩
      · exact ⟨true,t,ht,hv⟩
    obtain ⟨b,t,ht,hv⟩ := hex
    by_cases hh : 0 ≤ x.2
    · refine mem_iUnion.mpr ⟨(b,false),(t,x.2),⟨ht,hh,hx.2.2⟩,?_⟩
      exact Prod.ext hv (by simp [bNF,sign])
    · refine mem_iUnion.mpr ⟨(b,true),(t,-x.2),⟨ht,by linarith,by linarith [hx.2.1]⟩,?_⟩
      exact Prod.ext hv (by simp [bNF,sign])
theorem acjz {i j : Bool × Bool} (hij : i ≠ j)
    {p q : P2} (hp : p ∈ aPo) (hq : q ∈ aPo)
    (heq : bNF i p = bNF j q) : p ∈ frontier aPo := by
  rw [aPo,cji (by norm_num) (by norm_num)]
  by_cases hb : i.1 = j.1
  · have ha : i.2 ≠ j.2 := fun h ↦ hij (Prod.ext hb h)
    have hv := congrArg Prod.snd heq
    have hz : p.2=0 := by
      cases hi : i.2 <;> cases hj : j.2
      all_goals simp only [hi,hj] at ha
      all_goals try exact False.elim (ha rfl)
      all_goals simp only [bNF,hi,hj,sign,Bool.false_eq_true,if_false,if_true,
        one_mul,neg_one_mul] at hv
      all_goals linarith [hp.2.1,hq.2.1]
    exact Or.inl (Or.inl ⟨hp.1,hz⟩)
  · have hv := congrArg Prod.fst heq
    have hm : aEg i.1 p.1 ∈ aEg false '' Phase ∩ aEg true '' Phase := by
      have hi : aEg i.1 p.1 ∈ aEg i.1 '' Phase := ⟨p.1,hp.1,rfl⟩
      have hj : aEg i.1 p.1 ∈ aEg j.1 '' Phase := ⟨q.1,hq.1,hv.symm⟩
      cases hi' : i.1 <;> cases hj' : j.1 <;> simp_all
    rw [acjv] at hm
    rcases hm with hm | hm
    · have ht : p.1= -(1/2 : ℝ) := ndG i.1 hp.1
        (by norm_num) (hm.trans (i10 i.1).symm)
      exact Or.inr (Or.inl ⟨ht,hp.2⟩)
    · have ht : p.1=3/2 := ndG i.1 hp.1
        (by norm_num) (hm.trans (i11 i.1).symm)
      exact Or.inr (Or.inr ⟨ht,hp.2⟩)
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr
local notation "P2" => (ℝ × ℝ)
local notation "J" => Icc (0 : ℝ) 1
def duQ (b : Bool) : P2 →ᴬ[ℝ] P2 :=
  (sign b • (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
@[simp] theorem acjD (b : Bool) (p : P2) :
    duQ b p = (sign b*p.1,p.2) := rfl
theorem acjE (b : Bool) : Function.Involutive (duQ b) := by
  intro p
  cases b <;> simp [sign]
theorem i12 (b : Bool) {w : ℝ} {p : P2} :
    duQ b p ∈ parameter w ↔ p ∈ parameter w := by
  cases b
  · simp [parameter,sign]
  · simp only [acjD,parameter,mem_prod,mem_Icc,sign,if_true,neg_one_mul]
    constructor <;> rintro ⟨⟨h0,h1⟩,ht⟩ <;> exact ⟨⟨by linarith,by linarith⟩,ht⟩
theorem acjF {w : ℝ} {g : P2 → P2}
    (hg : fF g (parameter w)) (b : Bool) :
    fF (g ∘ duQ b) (parameter w) := by
  have hg' := hg
  obtain ⟨K,hK,hKs,_⟩ := hg'
  have hA : fF (duQ b) (parameter w) :=
    ⟨K,hK,hKs,K.wY (duQ b)⟩
  exact hg.comp hA (fun _ hp => (i12 b).mpr hp)
theorem acjG {w : ℝ} (hw : 0 < w) {g : P2 → P2}
    (hg : fF g (parameter w)) (hi : InjOn g (parameter w))
    (hcenter : ∀ t ∈ J, g (0,t) = (t,0))
    (hzero : ∀ p ∈ parameter w, (g p).2=0 ↔ p.1=0) :
    ∃ b : Bool,
      fF (g ∘ duQ b) (parameter w) ∧
      InjOn (g ∘ duQ b) (parameter w) ∧
      (∀ t ∈ J, (g ∘ duQ b) (0,t) = (t,0)) ∧
      (∀ p ∈ parameter w, ((g ∘ duQ b) p).2=0 ↔ p.1=0) ∧
      (∀ p ∈ Ioc (0 : ℝ) w ×ˢ J, 0 < ((g ∘ duQ b) p).2) ∧
      (∀ p ∈ Ico (-w) 0 ×ˢ J, ((g ∘ duQ b) p).2 < 0) := by
  obtain ⟨b,hpos,hneg⟩ := acjC hw hg hi hcenter hzero
  refine ⟨b,acjF hg b,?_,?_,?_,?_,?_⟩
  · intro p hp q hq heq
    exact (acjE b).injective
      (hi ((i12 b).mpr hp) ((i12 b).mpr hq) heq)
  · intro t ht
    simpa using hcenter t ht
  · intro p hp
    rw [Function.comp_apply,hzero _ ((i12 b).mpr hp)]
    cases b <;> simp [sign]
  · intro p hp
    cases b
    · simpa [sign] using hpos p hp
    · have h := hneg (-p.1,p.2) ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,hp.2⟩
      simpa [sign] using h
  · intro p hp
    cases b
    · simpa [sign] using hneg p hp
    · have h := hpos (-p.1,p.2) ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,hp.2⟩
      simpa [sign] using h
def e3U (a : Bool) : P2 →ᴬ[ℝ] P2 :=
  (sign a • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
def eD0 (a : Bool) : P2 →ᴬ[ℝ] P2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    (sign a • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
@[simp] theorem rxp (a : Bool) (p : P2) :
    e3U a p = (sign a*p.2,p.1) := rfl
@[simp] theorem m1c (a : Bool) (p : P2) :
    eD0 a p = (p.1,sign a*p.2) := rfl
theorem acjH {w : ℝ} (hw : 0 < w) (biW : w ≤ 1/2)
    {g : P2 → P2} (hg : fF g (parameter w))
    (hi : InjOn g (parameter w))
    (hmap : MapsTo g (parameter w)
      (Ioo (-(1/2 : ℝ)) (3/2) ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))
    (hcenter : ∀ t ∈ J, g (0,t)=(t,0))
    (hzero : ∀ p ∈ parameter w, (g p).2=0 ↔ p.1=0)
    (hpos : ∀ p ∈ Ioc (0 : ℝ) w ×ˢ J, 0 < (g p).2)
    (hneg : ∀ p ∈ Ico (-w) 0 ×ˢ J, (g p).2 < 0) (a : Bool) :
    ∃ H : aPo ≃ₜ aPo, H.f8 ∧
      (∀ p : cxt (w/2), (H ⟨p,by
        exact ⟨⟨by linarith [p.property.1.1],by linarith [p.property.1.2]⟩,
          ⟨p.property.2.1,by linarith [p.property.2.2]⟩⟩⟩ : P2) =
          eD0 a (g (e3U a p))) ∧
      (∀ p : aPo, (p : P2) ∈ frontier aPo → H p=p) ∧
      (∀ p : aPo, (p : P2) ∈ cxt (w/2) ↔
        (H p : P2) ∈ (eD0 a ∘ g ∘ e3U a) '' cxt (w/2)) := by
  have anc : MapsTo (e3U a) (cxt (w/2)) (parameter w) := by
    intro p hp
    refine ⟨?_,hp.1⟩
    cases a <;> simp only [rxp,sign,Bool.false_eq_true,if_false,if_true,
      one_mul,neg_one_mul,mem_Icc]
    all_goals constructor <;> linarith [hp.2.1,hp.2.2]
  have hball := (aa2 zero_lt_one).prod (aa2 (half_pos hw))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hball
  have hA : fF (e3U a) (cxt (w/2)) :=
    ⟨K,hK,hKs,K.wY (e3U a)⟩
  have hfin := (hg.comp hA anc).postcomp (eD0 a)
  have hiA : Function.Injective (e3U a) := by
    intro p q heq
    cases a <;> simpa [sign,Prod.ext_iff,and_comm] using heq
  have hiB : Function.Injective (eD0 a) := by
    intro p q heq
    cases a <;> simpa [sign,Prod.ext_iff] using heq
  apply acjI (half_pos hw) (by linarith) hfin
    (fun p hp q hq heq => hiA (hi (anc hp) (anc hq) (hiB heq)))
  · intro p hp
    have hm := hmap (anc hp)
    refine ⟨hm.1,?_,?_⟩
    · by_cases hz : p.2=0
      · have hz' := (hzero _ (anc hp)).mpr (by simp [hz])
        simp only [Function.comp_apply,m1c,hz',mul_zero,le_refl]
      · have hp' : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hz)
        cases a
        · have h := hpos (p.2,p.1) ⟨⟨hp',by linarith [hp.2.2]⟩,hp.1⟩
          simpa [sign] using h.le
        · have h := hneg (-p.2,p.1) ⟨⟨by linarith [hp.2.2],by linarith⟩,hp.1⟩
          simpa [sign] using (neg_nonneg.mpr h.le)
    · cases a
      · simpa [sign] using hm.2.2
      · simpa [sign] using (neg_lt_neg hm.2.1)
  · intro t ht
    simp only [Function.comp_apply,rxp,mul_zero,hcenter t ht,m1c]
  · intro p hp
    have hz := hzero (e3U a p) (anc hp)
    cases a <;> simpa [sign] using hz
end PoincareMT.aY.dO.Annuli.aqN
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli.b8i
open aht aht.aAr aqN aef
open bsa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Rect" => (I ×ˢ I : Set P2)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem ryv
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r)
    (hwρ : ∀ b, w / ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w / ρ b) * s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) =
        aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔
        ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (hdis : Disjoint (P false).wR (P true).wR) :
    ∃ b : V2 × ℝ → X,
      e5 e b (Rim ×ˢ I) ∧
      InjOn b (Rim ×ˢ I) ∧
      b '' (Rim ×ˢ I) =
        (⋃ i : Bool × Bool, U.map '' panel r (w / 2) i) ∪
          ((P false).agy ∪ (P true).agy) ∧
      (∀ i (s : ℝ), s ∈ Icc (i.val : ℝ) (i.val + 1) →
        ∀ t ∈ I,
          b (afP.av8
            ((s : ℝ) : AddCircle (4 * (2 : ℝ))), t) =
            aOc U (P false) (P true) r w i (s - i.val, t)) ∧
      ∀ t ∈ I,
        b '' (Rim ×ˢ {t}) =
          ⋃ i : Fin 8,
            aOc U (P false) (P true) r w i '' (I ×ˢ {t}) := by
  have hwr : w / 2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  let f : Fin 8 → P2 → X := aOc U (P false) (P true) r w
  have hfp : ∀ i, e5 e (f i) Rect ∧ InjOn (f i) Rect := by
    intro i
    simpa only [f] using ryw U (P false) (P true)
      hR he hw hwr hr1 i
  obtain ⟨ajN,lZ⟩ := nd8 U P F ρ
    hw hρ hwρ hmark amI
  obtain ⟨kS,j6,acH⟩ := ryx U hR he hw hr1 P F ρ
    hρ hρr hwρ hmark amI ahi hdis
  obtain ⟨g,hg,hgi,ax9,p8,_,_⟩ :=
    cFi.ryy he.cover he.compatible f
      (fun i => (hfp i).1) (fun i => (hfp i).2) ajN lZ kS j6 acH
  obtain ⟨b,hb,hbi,daC,dj3,nd9⟩ :=
    acmy f g hg hgi p8
  have aNM : (⋃ i, f i '' Rect) =
      (⋃ i : Bool × Bool, U.map '' panel r (w / 2) i) ∪
        ((P false).agy ∪ (P true).agy) := by
    simpa only [f] using krK U (P false) (P true) hR he hw hwr hr1
  refine ⟨b,hb,hbi,?_,dj3,?_⟩
  · rw [daC,ax9,aNM]
  · intro t ht
    simpa only [f] using nd9 t ht
end PoincareMT.aY.dO.Annuli.b8i
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.cqa
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
open bgt
open aht aht.aAr aqN aef
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W Q : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
local notation "Rim" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem i2q
    (U : af0 e R W S T C D f₀ f₁)
    {r : ℝ}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b)) :
    (⋃ i, range (a0g U P r i)) =
      U.map '' aS6 r ∪ ((P false).wR ∪ (P true).wR) := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    cases i with
    | none =>
        rcases hi with ⟨z, rfl⟩
        exact Or.inl ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩, rfl⟩
    | some b =>
        rcases hi with ⟨z, rfl⟩
        cases b with
        | false =>
            apply Or.inr
            apply Or.inl
            rw [← (cW2 (P false)).2.2.2]
            exact ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩, rfl⟩
        | true =>
            apply Or.inr
            apply Or.inr
            rw [← (cW2 (P true)).2.2.2]
            exact ⟨(z.1, z.2), ⟨z.1.property, z.2.property⟩, rfl⟩
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨p, hp, rfl⟩
      refine mem_iUnion.mpr ⟨none, ⟨⟨⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩⟩, ?_⟩⟩
      rfl
    · rcases hx with hx | hx
      · rcases hx with ⟨p, hp, rfl⟩
        have hx' : (P false).map p ∈ (P false).wR := ⟨p, hp, rfl⟩
        rw [← (cW2 (P false)).2.2.2] at hx'
        rcases hx' with ⟨q, hq, abR⟩
        refine mem_iUnion.mpr ⟨some false,
          ⟨(⟨q.1,hq.1⟩,⟨q.2,hq.2⟩), ?_⟩⟩
        simpa [a0g, bgv] using abR
      · rcases hx with ⟨p, hp, rfl⟩
        have hx' : (P true).map p ∈ (P true).wR := ⟨p, hp, rfl⟩
        rw [← (cW2 (P true)).2.2.2] at hx'
        rcases hx' with ⟨q, hq, abR⟩
        refine mem_iUnion.mpr ⟨some true,
          ⟨(⟨q.1,hq.1⟩,⟨q.2,hq.2⟩), ?_⟩⟩
        simpa [a0g, bgv] using abR
theorem acnV
    {B : Set X}
    (H : (Disk ×ˢ I : Set (P2 × ℝ)) ≃ₜ B) :
    ∃ HB : ((Disk : Set P2) × I) ≃ₜ B,
      ∀ z : (Disk : Set P2), ∀ t : I,
        (HB (z, t) : X) = H ((Homeomorph.Set.prod Disk I).symm (z, t)) := by
  let HB : ((Disk : Set P2) × I) ≃ₜ B := (Homeomorph.Set.prod Disk I).symm.trans H
  refine ⟨HB, ?_⟩
  intro z t
  rfl
end PoincareMT.aY.dO.Annuli.cqa
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr bsa aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W Q : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
theorem acmJ
    (U : af0 e R W S T C D f₀ f₁)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (i : Bool × Bool) (reverse : Bool) {x : ℝ} (hx : x ∈ I) :
    ∃ q ∈ bbB r, ∀ t : ℝ, cjw U r δ i reverse (x,t) = U.map (q,t) := by
  let q := (d0D r i (gY7 r δ reverse (x,0))).1
  have u7 := (ryz hδr reverse).1
    (show (x,(0 : ℝ)) ∈ I ×ˢ I from ⟨hx,by norm_num⟩)
  have bNL := (krp r δ i).subset (mem_image_of_mem (d0D r i) u7)
  have hq : q ∈ bbB r :=
    (b3Q r (gdY hδ hδr i bNL)).1
  refine ⟨q,hq,?_⟩
  intro t
  apply congrArg U.map
  rcases i with ⟨axis,s⟩
  cases axis <;> rfl
theorem i2j
    (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b))
    {r w : ℝ} (hw : 0 < w) (hwr : w/2 < r)
    (i : Fin 8) {x : ℝ} (hx : x ∈ I) :
    ∃ k : Option Bool, ∃ q ∈ bRp r k, ∀ t : ℝ,
      aOc U (P false) (P true) r w i (x,t) = bgv U P k (q,t) := by
  have bNL (a : Bool × Bool) (b : Bool) :=
    acmJ U (by linarith : 0 < w/2) hwr a b hx
  have hx' : 1-x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  fin_cases i <;> simp only [aOc,Matrix.cons_val_zero',Matrix.cons_val_succ',
    Function.comp_apply,ryA]
  · obtain ⟨q,hq,hv⟩ := bNL (false,false) true
    exact ⟨none,q,hq,hv⟩
  · exact ⟨some true,(1-x,-1/2),⟨hx',by norm_num⟩,fun _ => rfl⟩
  · obtain ⟨q,hq,hv⟩ := bNL (true,false) false
    exact ⟨none,q,hq,hv⟩
  · exact ⟨some false,(1-x,1/2),⟨hx',by norm_num⟩,fun _ => rfl⟩
  · obtain ⟨q,hq,hv⟩ := bNL (false,true) false
    exact ⟨none,q,hq,hv⟩
  · exact ⟨some true,(x,1/2),⟨hx,by norm_num⟩,fun _ => rfl⟩
  · obtain ⟨q,hq,hv⟩ := bNL (true,true) true
    exact ⟨none,q,hq,hv⟩
  · exact ⟨some false,(x,-1/2),⟨hx,by norm_num⟩,fun _ => rfl⟩
theorem acmE
    (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b))
    {r w : ℝ} (hw : 0 < w) (hwr : w/2 < r)
    (H : (⋃ k, range (a4Z U P r k)) × I ≃ₜ
      (⋃ k, range (a0g U P r k)))
    (hvalue : ∀ k x t, (H (⟨a4Z U P r k x,
      mem_iUnion.mpr ⟨k,mem_range_self x⟩⟩,t) : X) = a0g U P r k (x,t))
    (i : Fin 8) {x : ℝ} (hx : x ∈ I) :
    ∃ hbase : aOc U (P false) (P true) r w i (x,0) ∈
        ⋃ k, range (a4Z U P r k),
      ∀ t : I, (H (⟨aOc U (P false) (P true) r w i (x,0),hbase⟩,t) : X) =
        aOc U (P false) (P true) r w i (x,t) := by
  obtain ⟨k,q,hq,abR⟩ := i2j U P hw hwr i hx
  have hbase : aOc U (P false) (P true) r w i (x,0) ∈
      ⋃ k, range (a4Z U P r k) := by
    rw [abR 0]
    exact mem_iUnion.mpr ⟨k,⟨⟨q,hq⟩,rfl⟩⟩
  refine ⟨hbase,?_⟩
  intro t
  have harg : (⟨aOc U (P false) (P true) r w i (x,0),hbase⟩ :
      (⋃ k, range (a4Z U P r k))) =
      ⟨a4Z U P r k ⟨q,hq⟩,mem_iUnion.mpr ⟨k,mem_range_self _⟩⟩ :=
    Subtype.ext (abR 0)
  rw [harg,hvalue,abR t]
  rfl
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem acn0
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R W Q : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X} {j : Bool → V2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (P : ∀ b, uY e Q (j b))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Qe (⋃ i, range (a4Z U P r i)) := by
  apply isCompact_iUnion
  intro i
  let : CompactSpace (bRp r i) :=
    isCompact_iff_compactSpace.mp (by
      cases i <;> exact isCompact_Icc.prod isCompact_Icc)
  have hpl : e5 e (bgv U P i) (bRp r i ×ˢ I) := by
    cases i with
    | none => exact (i2o U hr hr1).1
    | some b => exact (cW2 (P b)).1
  have hc : Continuous (a4Z U P r i) :=
    hpl.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun z => ⟨z.property, by norm_num⟩)
  exact isCompact_range hc
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem ryW
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r ρ w : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hw : 0 < w) (hwρ : w / ρ ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,(w/ρ)*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ 0 1 side b (s,t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    {p : P2} (hp : p ∈ bRo) {t : ℝ} (ht : t ∈ I) :
    a40 P (p,t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
  have hr := hρ.trans hρr
  have ha : 0 < w / ρ := div_pos hw hρ
  have hs : p.2 ∈ J := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have has : (w/ρ)*p.2 ∈ J := by constructor <;> nlinarith [hs.1, hs.2]
  have harm (b : Bool) :
      a40 P ((if b then 0 else 1,p.2),t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
    rw [i2i, hmark _ (e5l b ht) _ hs, amI b t ht _ has]
    exact (krj U hR he hρ hρr hr1
      (Or.inl ⟨rfl, rfl⟩) side b).2.2.2.2.2 _ ⟨has, ht⟩
  have nem (b : Bool) (hb : p.1 = if b then 0 else 1) :
      a40 P (p,t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
    rw [show p = (if b then 0 else 1,p.2) from Prod.ext hb rfl]
    exact harm b
  have hout := (cW2 P).2.2.1 (show (p,t) ∈ bRo ×ˢ I from ⟨hp, ht⟩)
  constructor
  · intro hf
    have hfQ : a40 P (p,t) ∈ frontier (R \ U.map '' akT r) := by
      rw [aht.af0.dvz U hR he hr hr1]
      exact Or.inl ⟨hf, hout.2⟩
    have afm : (p.1,t) ∈ frontier (I ×ˢ I : Set P2) :=
      ((ej1 P hs).2.2.2.2 (p.1,t) ⟨hp.1, ht⟩).mp hfQ
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one] at afm
    rcases afm with ⟨_, rP⟩ | ⟨rP, _⟩
    · simpa only [mem_insert_iff, mem_singleton_iff] using rP
    · rcases rP with hx | hx
      · exact (nem true hx).mp hf
      · exact (nem false hx).mp hf
  · intro htend
    have hfQ := acn1 P hp htend
    rw [aht.af0.dvz U hR he hr hr1] at hfQ
    rcases hfQ with hold | ayS
    · exact hold.1
    · obtain ⟨b, hb⟩ := (krL U hR he hr hr1 ha hwρ
        P F hmark ahi hp ht).mp (image_mono (b3Q r) ayS)
      exact (nem b hb).mpr htend
theorem krO
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J, (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (i : Option Bool) {p : P2} (hp : p ∈ bRp r i) {t : ℝ} (ht : t ∈ I) :
    bgv U P i (p,t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
  cases i with
  | none => exact U.brS _ (bHl hr1 ⟨hp, ht⟩)
  | some b =>
    exact ryW U hR he (hρ b) (hρr b)
      hr1 hw (hwρ b) (P b) (F b) b (hmark b) (amI b) (ahi b) hp ht
end PoincareMT.aY.dO.Annuli.bgt
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aabW
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u})
    (hQ : IsPreconnected (univ : Set Q.carrier))
    (R : mAM F T hT P x Q)
    (aAc : ∀ i, ∃ B : ahm Q,
      frontier B.closedBall = range (R.sphere i)) :
    (∃ s : Qa Q.carrier aqG.{u}.carrier,
      closure R.region ⊆ s.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ s s.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ s.symm s.target) ∨
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) Q.carrier
      (av7 (aN6 F T hT P)
        (azT F T hT P x)).carrier ∞) := by
  classical
  choose B hB using aAc
  have hsep (i j) (hij : i ≠ j) :
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall) := by
    rw [hB, hB]
    exact R.bTw i j hij
  have afW : frontier R.region = ⋃ i, frontier (B i).closedBall := by
    simpa only [hB] using R.frontier_eq
  rcases mAN hQ R.gPZ R.connected
      B hsep afW with ⟨i, iK7⟩ | ⟨hdisjoint, hcompl⟩
  · left
    let pole : aqG.{u}.carrier := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    let s := bM7 (coI (B i) pole)
      (c4i (B i)) (c4i (bBj pole))
    exact ⟨s.toOpenPartialHomeomorph,
      iK7.trans (cwb (B i)),
      s.contMDiffOn_toFun, s.contMDiffOn_invFun⟩
  · right
    have hzero (i) : R.collar i '' (univ ×ˢ ({0} : Set ℝ)) = frontier (B i).closedBall := by
      rw [hB]
      ext y
      constructor
      · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
        have hs0 : s = 0 := hs
        subst s
        exact ⟨z, (R.cUP i z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), by simp, R.cUP i z⟩
    obtain ⟨B', r, hr, _, hsep', hRB, hmatch⟩ := kam
      B hdisjoint hcompl R.collar R.b7j R.b7k
      R.width R.anr R.f49 hzero R.do5
    obtain ⟨d, _, _⟩ := kak F T hT P x Q R.identify
      B' hsep' hRB (fun i => R.collar i) r R.width (fun i => (hr i).1) R.anr
      hmatch R.iK8
    exact ⟨d⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (x : azS F T hT) (t : Ico (F.event T hT).kQ T)
theorem kaY
    (e : OpenPartialHomeomorph (F.slice t.val).carrier aqG.{u}.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ e.source) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3)
      (F.slice t.val).carrier aqG.{u}.carrier ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hi }
  let c := ((F.event T hT).abr t).toPartialDiffeomorph.trans d
  apply iLb F T hT P x
    c.toOpenPartialHomeomorph c.contMDiffOn_toFun c.contMDiffOn_invFun
  intro y hy
  exact ⟨mem_univ _, hsource ⟨y, hy, rfl⟩⟩
theorem qHj
    {U : Set (F.slice t.val).carrier}
    (C : aDp .bFK U)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ U) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  let : LocallyConnectedSpace (F.slice t.val).carrier :=
    ChartedSpace.locallyConnectedSpace cZ _
  have hU : IsOpen U := by
    obtain ⟨y, rfl⟩ := C.component
    exact isOpen_connectedComponent
  let d := bM7 (aaax C.bI9)
    hU isOpen_univ
  exact kaY F T hT P x t
    d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun hsource
theorem aadr
    (C : nJ (F.metric t.val)) (ayi : C.aqJ = .euclidean)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ C.carrier) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  have H : aRl .euclidean C.puncture C.carrier := ayi ▸ C.aIN
  obtain ⟨e, heq, he, hi⟩ := kax
    (qGo H) C.rO isOpen_univ
  apply kaY F T hT P x t e he hi
  rwa [heq]
theorem aabS
    {U : Set (F.slice t.val).carrier} (hU : IsOpen U) (C : ae2 U)
    (hsource : (F.event T hT).abr t ''
      closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆ U) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  have hV : IsOpen {y : aQM.{u}.carrier | 1 < ‖y.down‖} :=
    isOpen_lt continuous_const continuous_uliftDown.norm
  obtain ⟨e, heq, he, hi⟩ := kax
    (aaay C) hU hV
  apply kaY F T hT P x t e he hi
  rwa [heq]
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] mzp
theorem aaeb
    (A : l5.{u}) (C : bhy A.carrier) :
    ∃ q : e8 → A.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q ∧
      Function.Surjective q ∧ range q = univ ∧
      (∀ x y, q x = q y ↔
        ∃ n : ℤ, x = cUK n y ∨ x = bYs n y) ∧
      IsQuotientCoveringMap q (DihedralGroup 0) ∧
      ∃ r : ℝ, 0 < r ∧
        ∀ (z : aZ) (s : ℝ), |s| < r →
          q (z, (1 + s / 2) / 4) = C.collar (z, s) := by
  obtain ⟨r, f, g, hr, hrs, hfl, hgl, hfi, hgi, hfr, hgr, hff, hgf, hf, hg⟩ :=
    aaec A C
  let q₄ := bwG C f g
  have hq₄ := aaee C f g
    (aaef C f g hr hrs hf hg hfl hgl hfr hgr)
  let D := f5f 4 0 (by norm_num)
  let q := q₄ ∘ D
  have hq : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q := fun p =>
    (D.isLocalDiffeomorph p).comp (𝓡 3) A.carrier (hq₄ _)
  have hsurj : Function.Surjective q :=
    (aaeg C f g hfi hgi).comp D.surjective
  have av3 (x y : e8) : q x = q y ↔
      ∃ n : ℤ, x = cUK n y ∨ x = bYs n y := by
    change q₄ (D x) = q₄ (D y) ↔ _
    rw [aaeh C f g hfi hgi hfr hgr hff hgf]
    constructor
    · rintro ⟨n, h | h⟩
      · refine ⟨n, Or.inl ?_⟩
        apply Prod.ext
        · exact h.1
        · change x.2 = y.2 + (n : ℝ)
          have ht := h.2
          change 4 * x.2 + 0 = (4 * y.2 + 0) + (n : ℝ) * 4 at ht
          linarith
      · refine ⟨n, Or.inr ?_⟩
        apply Prod.ext
        · exact h.1
        · change x.2 = (n : ℝ) - y.2
          have ht := h.2
          change 4 * x.2 + 0 = (n : ℝ) * 4 - (4 * y.2 + 0) at ht
          linarith
    · rintro ⟨n, h | h⟩
      · subst x
        refine ⟨n, Or.inl ⟨rfl, ?_⟩⟩
        change 4 * (y.2 + (n : ℝ)) + 0 = (4 * y.2 + 0) + (n : ℝ) * 4
        ring
      · subst x
        refine ⟨n, Or.inr ⟨rfl, ?_⟩⟩
        change 4 * ((n : ℝ) - y.2) + 0 = (n : ℝ) * 4 - (4 * y.2 + 0)
        ring
  refine ⟨q, hq, hsurj, hsurj.range_eq, av3,
    z7h q hq hsurj av3, r, hr, ?_⟩
  intro z s hs
  have hb := abs_lt.mp hs
  change bwG C f g (z, 4 * ((1 + s / 2) / 4) + 0) = _
  rw [show 4 * ((1 + s / 2) / 4) + 0 = 1 + s / 2 by ring]
  rw [f5g C f g
    ⟨by linarith, by linarith⟩,
    qIw C f g hrs hf hg z ⟨by linarith, by linarith⟩]
  congr 2
  ring
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem qH8
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
    (x : azS F T hT) (Q : l5.{u})
    (S : a4J Q)
    (e : OpenPartialHomeomorph (F.slice (F.event T hT).kQ).carrier Q.carrier)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hsource : closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ⊆
      e.source) :
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    Nonempty (a4J A) ∧
      Nonempty (aAG (fun _ : Fin 1 => A) A) := by
  classical
  obtain ⟨R, hR⟩ := kaL F T hT P x Q e he hi hsource
  obtain ⟨p, hp⟩ := R.connected.nonempty
  have hpf (i) : p ∉ range (R.sphere i) := by
    intro h
    have cW : p ∈ frontier R.region := R.frontier_eq.symm ▸ mem_iUnion.mpr ⟨i, h⟩
    exact cW.2 (R.gPZ.interior_eq.symm ▸ hp)
  choose B hB using fun i =>
    aaf4 Q S (R.sphere i) (R.inx i) p (hpf i)
  have hdisjoint (i j) (hij : i ≠ j) :
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall) := by
    rw [hB, hB]
    exact R.bTw i j hij
  have afW : frontier R.region = ⋃ i, frontier (B i).closedBall := by
    simpa only [hB] using R.frontier_eq
  rcases mAN S.connected.isPreconnected
      R.gPZ R.connected B hdisjoint afW with ⟨i, iK7⟩ | ⟨hsep, hcompl⟩
  · let pole : aqG.{u}.carrier := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    let b := bM7 (coI (B i) pole)
      (c4i (B i)) (c4i (bBj pole))
    let c := e.trans b.toOpenPartialHomeomorph
    have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c c.source :=
      b.contMDiffOn_toFun.comp (he.mono inter_subset_left) inter_subset_right
    have hci : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm c.target :=
      hi.comp (b.contMDiffOn_invFun.mono inter_subset_left) inter_subset_right
    apply iLb F T hT P x c hc hci
    intro y hy
    refine ⟨hsource hy, ?_⟩
    apply cwb (B i)
    apply iK7
    rw [hR, ← gP3 e
      (f46 F T hT x.val) hsource]
    exact mem_image_of_mem e hy
  · have hzero (i) : R.collar i '' (univ ×ˢ ({0} : Set ℝ)) = frontier (B i).closedBall := by
      rw [hB]
      ext y
      constructor
      · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
        have hs0 : s = 0 := hs
        subst s
        exact ⟨z, (R.cUP i z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), by simp, R.cUP i z⟩
    obtain ⟨D, r, hr, _, iKX, hRD, hmatch⟩ := kam
      B hsep hcompl R.collar R.b7j R.b7k R.width R.anr
      R.f49 hzero R.do5
    obtain ⟨d, _, _⟩ := kak F T hT P x Q R.identify
      D iKX hRD (fun i => R.collar i) r R.width (fun i => (hr i).1) R.anr
      hmatch R.iK8
    let A := av7 (aN6 F T hT P)
      (azT F T hT P x)
    have hcompact : IsCompact (univ : Set A.carrier) := by
      rw [← image_univ_of_surjective d.surjective]
      exact S.compact.image d.contMDiff.continuous
    exact ⟨⟨kaw A S.metric S.connection d.symm hcompact
      (eA1 _ _) S.round⟩,
      ⟨(fsb A).toAssembly⟩⟩
end PoincareMT.M38
end
