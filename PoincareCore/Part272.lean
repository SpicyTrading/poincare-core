/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PoincareCore.Part267
import PoincareCore.Part268
import PoincareCore.Part270
import PoincareCore.Part269
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => AddCircle
local notation:max "Qh" => AffineBasis
local notation:max "Qi" => IsCompact
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => HasCompactSupport
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => DecidableEq
local notation:max "Qp" => ContDiff
local notation:max "Qq" => Continuous
local notation:max "Qr" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
  (x₀ : G.jN.wA b)
private noncomputable local instance cIM :
    Qd (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qe ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qd
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qe ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance d9a :
    Qd (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance euf :
    Qe ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vC4
    (j5 : aaM.{u} n) (hmin : ajV p)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {J : Set ℝ} (hJ : IsOpen J) (hJsub : J ⊆ Ioo τ₁ τ₂)
    (hsrc : ∀ t ∈ J, p.curve t ∈ U) {a c s : ℝ} (hac : a < c) (dCv : Icc a c ⊆ J)
    (hs : s ∈ Ioo a c) (hη : Qp ℝ ∞ η) :
    ∃ d : ℝ,
      Qm (fun r =>
        bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
          (r, (lift (p.curve r)).2.val) (deriv (fun t => (lift (p.curve t)).2.val) r) (η r)) d s ∧
      Qm (fun v => aD5 G (bhw p b lift η v)
        (aEb G (bhw p b lift η v)) s) d 0 := by
  let u := fun t => (lift (p.curve t)).2.val
  let B := bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
  let V := cgH b (fun t => (lift (p.curve t)).1) x₀
  let q := derivWithin u (Icc a c)
  have hsC := Ioo_subset_Icc_self hs
  have hsJ := dCv hsC
  have boN := (oZN p b lift x₀ j5 hmin hU hlift
    hright hJ hJsub hsrc hac dCv).2 s hsC
  have hηd := (hη.differentiable (by simp) s).hasDerivAt
  have hpair := hηd.inner ℝ (boN.hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  simp only [M08.dbM, M08.dbN] at hpair
  let d := M08.aAB B (s, u s) (η s) (q s) (q s) / 2 +
    B (s, u s) (q s) (deriv η s) + M08.aAB V (s, u s) (η s)
  have aT8 : Qm (fun r => B (r, u r) (q r) (η r)) d s := by
    convert hpair using 1 <;> first | rfl | dsimp only [d, B, V, u, q]; ring
  have vDi : Qm (fun r => B (r, u r) (deriv u r) (η r)) d s := by
    apply aT8.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    rw [show q r = deriv u r from derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  refine ⟨d, vDi, ?_⟩
  let Ω := J ×ˢ (G.jN.wA b : Set (Qa ℝ (Fin n)))
  have hΩ : IsOpen Ω := hJ.prod (G.jN.wA b).isOpen
  have hpos : ∀ t ∈ J, 0 < t := fun _ ht => p.akW.trans_lt (hJsub ht).1
  have htime : ∀ t ∈ J, T - t ∈ (G.jN.interval b).domain := by
    intro t ht
    rw [← c1u p b lift hright (Ioo_subset_Icc_self (hJsub ht)) (hsrc t ht)]
    exact (lift (p.curve t)).1.property
  have hB : Qn ℝ ∞ B Ω := gzY
    (G.jN.wA b) (G.jN.metric b).metric (G.jN.metric b).smooth
      T x₀ hpos htime
  have hθ := iiX p b lift hright
    (hJsub.trans Ioo_subset_Icc_self) hsrc
  have hV : Qn ℝ ∞ V Ω :=
    jE6 b (fun t => (lift (p.curve t)).1) x₀ j5 hθ hpos
  have hmem : (s, u s) ∈ Ω := ⟨hsJ, (lift (p.curve s)).2.property⟩
  have hBd := M08.bPA hΩ B hB hmem
  have hVd := M08.bPA hΩ V hV hmem
  have zF : Qm
      (fun v : ℝ => B (s, u s + v • η s) (q s + v • deriv η s) (q s + v • deriv η s) / 2 +
        V (s, u s + v • η s)) d 0 := by
    have h := M08.gAe (fun z => B (s, z)) (fun z => V (s, z))
      (M08.aAB B (s, u s)) (M08.aAB V (s, u s))
      (u s) (η s) (q s) (deriv η s) 0
      (by simpa only [zero_smul, add_zero] using hBd)
      (by simpa only [zero_smul, add_zero] using hVd)
      (fun v w => lvy
        (G.jN.wA b) (G.jN.metric b).metric T x₀ _ v w)
    simpa only [zero_smul, add_zero] using h
  apply zF.congr_of_eventuallyEq
  have hshift : ∀ᶠ v : ℝ in 𝓝 0, u s + v • η s ∈ G.jN.wA b := by
    have hc : ContinuousAt (fun v : ℝ => u s + v • η s) 0 := by fun_prop
    exact hc.preimage_mem_nhds ((G.jN.wA b).isOpen.mem_nhds
      (by
        change (lift (p.curve s)).2.val + (0 : ℝ) • η s ∈ G.jN.wA b
        rw [zero_smul, add_zero]
        exact (lift (p.curve s)).2.property))
  filter_upwards [hshift] with v hv
  have hp := (p.a2Y s (hJsub hsJ)).contMDiffAt (isOpen_Ioo.mem_nhds (hJsub hsJ))
  have heq : bhw p b lift η v =ᶠ[𝓝 s]
      cA3 p b lift η v := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds (hU.mem_nhds (hsrc s hsJ))] with t ht
    exact fh6 p b lift η (hright _ ht) v
  rw [d86 heq]
  have hqs : q s = deriv u s := derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
  rw [hqs]
  exact lvA p b lift η x₀ hU hlift hright hη (hJsub hsJ)
    (hsrc s hsJ) hv
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
noncomputable def cBU
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {J : Set ℝ} (F : bY 3 cZ J) (j : ℕ) (t : ℝ) : cZ → FH 3 :=
  (F.metric t).c7 (amH e j) - bJt e t
theorem pvf
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {J : Set ℝ} (F : bY 3 cZ J) (j : ℕ) (t : ℝ) :
    Qn ℝ ∞ (cBU e F j t) (aoG e) := by
  have hj : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hA : Qn ℝ ∞ ((F.metric t).c7 (amH e j))
      (aoG e) := fun x hx => ((F.metric t).aii
    (((dcW e hj) x hx).contMDiffAt
      ((aj6 e).mem_nhds hx))).contDiffWithinAt
  exact hA.sub (((fVi e).comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn)
theorem wVA
    (P : kD.{0}) {g0 : k5}
    (E0 : aHV g0) (F : ao0 g0)
    (e : ahQ g0.metric) {T : ℝ}
    (hT : T ∈ Ico 0 F.lifetime ∩ Ico 0 1)
    {K : Set cZ} (hK : Qi K) (m : ℕ) :
    ∃ M : ℝ, ∀ j t, t ∈ Icc 0 T → ∀ x ∈ K, x ∈ aoG e →
      ‖iteratedFDeriv ℝ m (cBU e F.flow j t) x‖ ≤ M := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  obtain ⟨S, hTS, hSF⟩ := exists_between hT.1.2
  have hS : 0 < S := hT.1.1.trans_lt hTS
  obtain ⟨B0, _hB0, hb0⟩ := F.bf1 S hS.le hSF
  let B := max 1 B0
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have kL (s) (hs : s ∈ Ico 0 S) (x) : (F.flow.connection s).iQ x ≤ B :=
    (le_abs_self _).trans ((hb0 s ⟨hs.1, hs.2.le⟩ x).trans (le_max_right _ _))
  obtain ⟨aA, MA, _haA, _hMA, hA⟩ := jP5 P E0 F e
    hS hSF.le hB kL hK m
  obtain ⟨aB, MB, _haB, _hMB, lPc⟩ := lNz e hT.2.2 hK m
  refine ⟨MA + MB, ?_⟩
  intro j t ht x hx hxU
  have hj : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  let p : aoG e := ⟨x, hxU⟩
  have htI : t ∈ Ico 0 1 := ⟨ht.1, ht.2.trans_lt hT.2.2⟩
  have hjA := (hA j hj t ⟨ht.1, ht.2.trans_lt hTS⟩ p x hx hxU).1 m le_rfl
  have hjB := (lPc t ht p x hx hxU).1 m le_rfl
  rw [pvk e F.flow j hj t p m x hxU] at hjA
  rw [lNA e t htI p m x hxU] at hjB
  have hcA : ContDiffAt ℝ ∞ ((F.flow.metric t).c7 (amH e j)) x :=
    (F.flow.metric t).aii
      (((dcW e hj) x hxU).contMDiffAt
        ((aj6 e).mem_nhds hxU))
  have hcB : ContDiffAt ℝ ∞ (bJt e t) x :=
    ((fVi e).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  change ‖iteratedFDeriv ℝ m
    ((F.flow.metric t).c7 (amH e j) - bJt e t)
      x‖ ≤ MA + MB
  rw [iteratedFDeriv_sub_apply (hcA.of_le (by exact_mod_cast le_top))
    (hcB.of_le (by exact_mod_cast le_top))]
  exact (norm_sub_le _ _).trans (add_le_add hjA hjB)
theorem wVB
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {J : Set ℝ} (F : bY 3 cZ J) (p : aoG e)
    {t : ℝ} (ht : t ∈ J ∩ Ico 0 1) (j : ℕ) :
    letI : MeasurableSpace cZ := borel _
    letI : BorelSpace cZ := ⟨rfl⟩
    (∑ i, ∫ x, (aSU e x * qH (cBU e F j t x) i) ^ 2) ≤
      dEv e qH qA qS F p j t := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  have hj : -3 < (j : ℝ) := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  apply wQP (aoG e)
    (aj6 e) qH qA qS
    (c2D e).1.continuous (bXN e).1
    (cBY e)
    (bhG e F j hj) (ebF e) p ht
  intro x
  rw [ewv e F j hj t x]
  ext u v
  change ((F.metric t).c7 (amH e j) x u v -
    bJt e t x u v) =
      ((F.metric t).c7 (amH e j) x u v -
        (ebG e t).inner x u v)
  rw [gFW, bTV, if_pos ht.2]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
theorem pwF (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F F' : ao0 g0) (e : ahQ g0.metric)
    {t : ℝ} (ht : t ∈ Ico 0 F.lifetime ∩ Ico 0 F'.lifetime) :
    F.flow.metric t = F'.flow.metric t := by
  classical
  obtain ⟨S, htS, hSmin⟩ := exists_between (lt_min ht.1.2 ht.2.2)
  have hS : 0 < S := ht.1.1.trans_lt htS
  have hSF : S < F.lifetime := hSmin.trans_le (min_le_left _ _)
  have gF5 : S < F'.lifetime := hSmin.trans_le (min_le_right _ _)
  obtain ⟨B0, _hB0, hb0⟩ := F.bf1 S hS.le hSF
  obtain ⟨B1, _hB1, hb1⟩ := F'.bf1 S hS.le gF5
  let B := max 1 (max B0 B1)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hf (s) (hs : s ∈ Ico 0 S) (x) : (F.flow.connection s).iQ x ≤ B :=
    (le_abs_self _).trans ((hb0 s ⟨hs.1, hs.2.le⟩ x).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hf' (s) (hs : s ∈ Ico 0 S) (x) : (F'.flow.connection s).iQ x ≤ B :=
    (le_abs_self _).trans ((hb1 s ⟨hs.1, hs.2.le⟩ x).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  let qH : FH 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FH 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qA : FA 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FA 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let qS : FS 3 ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ (FS 3))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let p : aoG e := Classical.choice inferInstance
  let E := ebK e qH qA qS F.flow F'.flow p
  let D := fVV e qH qA qS F.flow F'.flow p
  obtain ⟨M, L, _hM, hL, hvalue, apU⟩ := wZw
    P E0 F F' e qH qA qS hS hSF.le gF5.le hB hf hf' p
  obtain ⟨C, hC, hsupport⟩ := wZg e qH qA qS
  have hclosed (s) (hs : s ∈ Icc 0 t) : s ∈ Ico 0 S := ⟨hs.1, hs.2.trans_lt htS⟩
  have agh (s) (hs : s ∈ Icc 0 t) : s ∈ Ico 0 F.lifetime ∩ Ico 0 F'.lifetime :=
    ⟨⟨hs.1, hs.2.trans_lt ht.1.2⟩, ⟨hs.1, hs.2.trans_lt ht.2.2⟩⟩
  have hinterior (s) (hs : s ∈ Ioo 0 t) :
      s ∈ interior (Ico 0 F.lifetime ∩ Ico 0 F'.lifetime) := by
    rw [interior_inter, interior_Ico, interior_Ico]
    exact ⟨⟨hs.1, hs.2.trans ht.1.2⟩, ⟨hs.1, hs.2.trans ht.2.2⟩⟩
  have hr (i a b c : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 t)
      (hD : D i s ≤ C * (E a s + E b s + E c s)) :
      deriv (E i) s ≤ (L * C) * (E a s + E b s + E c s) := by
    calc
      _ ≤ L * D i s := apU i s (hclosed s ⟨hs.1.le, hs.2.le⟩) (hinterior s hs)
      _ ≤ L * (C * (E a s + E b s + E c s)) := mul_le_mul_of_nonneg_left hD hL
      _ = _ := (mul_assoc _ _ _).symm
  have hzero : ∀ i, EqOn (E i) (fun _ => 0) (Icc 0 t) :=
    wXW (mul_nonneg hL hC)
      (fun i => wZx e qH qA qS F.flow F'.flow p
        isCompact_Icc (fun s hs => agh s hs) i)
      (fun i s hs => wZy e qH qA qS F.flow F'.flow p
        (hinterior s hs) i)
      (fun i => wZd e qH qA qS F.flow F'.flow p
        (F.aPW.trans F'.aPW.symm) i)
      (fun i s _ => pww e qH qA qS F.flow F'.flow p i s)
      (fun i s hs => hvalue i s (hclosed s hs))
      (fun s hs => hr 0 0 1 2 s hs
        (hsupport F.flow F'.flow p (agh s ⟨hs.1.le, hs.2.le⟩)).1)
      (fun s hs => hr 1 0 1 2 s hs
        (hsupport F.flow F'.flow p (agh s ⟨hs.1.le, hs.2.le⟩)).2.1)
      (fun j s hs => hr (j + 2) (j + 1) (j + 2) (j + 3) s hs
        ((hsupport F.flow F'.flow p (agh s ⟨hs.1.le, hs.2.le⟩)).2.2 j))
  exact wZe e qH qA qS F.flow F'.flow p ht
    (fun i => hzero i ⟨ht.1.1, le_rfl⟩)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afbV : Qd
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbW : Qe ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem jOk (P : aqZ.{u})
    (g0 : k5) (m : ℕ) {R0 H K : ℝ}
    (hR0 : 2 < R0) (hH : 0 < H) (hK : 0 < K) :
    ∃ delta alpha Z L : ℝ, 0 < delta ∧ 0 < alpha ∧ 1 ≤ Z ∧ 0 ≤ L ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (a : ℝ) (ha : a ∈ F.lG) [Nonempty (F.slice a).carrier],
      ∀ (i : Fin (F.event a ha).w6) {R eta B : ℝ}, R0 ≤ R → R < eta⁻¹ → 0 < B →
      ∀ Q : azy F.n5
        ((F.event a ha).ah7 i).output ((F.event a ha).ah7 i).metric
        ((F.event a ha).ah7 i).tip (((F.event a ha).vP i).b9.scale) eta,
      eta ≤ delta →
      (∀ r : ℝ, 0 < r → r ≤ eta⁻¹ → Q.map '' F.n5.metric.ball 0 r =
        ((F.event a ha).ah7 i).metric.ball ((F.event a ha).ah7 i).tip
          (((F.event a ha).vP i).b9.scale * r)) →
      ∀ f : PartialDiffeomorph (𝓡 3) (𝓡 3) E (F.slice a).carrier ∞,
      f.source = F.n5.metric.ball 0 R →
      (∀ y, f y = (F.event a ha).atJ i (Q.map y)) →
      ∀ {U : Set (F.slice a).carrier},
      ∀ e : rJ F (F.slice a) a ((F.parameters.h a)⁻¹ ^ 2) (Ico 0 B) U,
      f.target ⊆ U → (∀ h y, y ∈ U → HEq (e.forward 0 h y) y) →
      ∀ G : a6X e f,
      ∀ p : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier),
      ∀ T : ℝ, 0 < T → T < B → T ≤ H →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ y, (G.flow.connection s).iQ y ≤ K) →
      ∀ x ∈ F.n5.metric.ball 0 (R0 - 2),
        (∀ s ∈ Icc (0 : ℝ) T, ∀ w : E,
          alpha * ‖w‖ ^ 2 ≤ (G.flow.metric s).c7 (atK f p) x w w) ∧
        ∀ j ≤ m,
          (∀ s ∈ Icc (0 : ℝ) T,
            ‖iteratedFDeriv ℝ j ((G.flow.metric s).c7
              (atK f p)) x‖ ≤ Z) ∧
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
            ‖iteratedFDeriv ℝ j ((G.flow.metric t).c7 (atK f p)) x -
              iteratedFDeriv ℝ j ((G.flow.metric s).c7 (atK f p)) x‖ ≤
                L * |t - s|) := by
  let C := {y : E | g0.metric.edist 0 y ≤ ENNReal.ofReal R0}
  have hC : Qi C := M36.byJ g0 (by linarith)
  obtain ⟨delta, alpha, Z0, K0, hdelta, aal, hZ0, hK0, hbounds⟩ :=
    lMk.{u, u} g0 hC m
  let K1 := max K K0
  have hKK : K ≤ K1 := le_max_left _ _
  have b9V : K0 ≤ K1 := le_max_right _ _
  obtain ⟨Z, L, hZ, hL, hmod⟩ := lMe P m
    (hK.trans_le hKK) hH (r := 1) zero_lt_one aal (zero_le_one.trans hZ0) hZ0
  refine ⟨delta, Real.exp (-6 * K * H) * alpha, Z, L, hdelta,
    mul_pos (Real.exp_pos _) aal, hZ, hL, ?_⟩
  intro F hg0 a ha _ i R eta B hR b2b hB Q jh ahJ f bq6 aEP
    U e hfU z5 G p T hT hTB hTH kq x hx
  subst g0
  have hh := F.parameters.h_pos a (F.ao7 (F.aiI ha))
  have jg : 0 < (F.parameters.h a)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hh)
  let g := aEY (F.metric a) ((F.parameters.h a)⁻¹ ^ 2) jg
  have hg (y) (w z) : g.inner y w z = (F.parameters.h a)⁻¹ ^ 2 *
      (F.metric a).inner y w z := rfl
  let W := F.n5.metric.ball 0 R0
  let V := F.n5.metric.ball 0 (R0 - 2)
  have hW : IsOpen W := by
    dsimp [W]
    rw [M36.bf2 F.n5 (by linarith : 0 < R0)]
    exact Metric.isOpen_ball
  have hV : IsOpen V := by
    dsimp [V]
    rw [M36.bf2 F.n5 (by linarith : 0 < R0 - 2)]
    exact Metric.isOpen_ball
  have hVW : V ⊆ W := fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hWf : W ⊆ f.source := by
    rw [bq6]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hR)
  let c := ebj (eTI f p) hW hWf
  have hfQ : f.source ⊆ F.n5.metric.ball 0 eta⁻¹ := by
    rw [bq6]
    exact fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal b2b.le)
  have ace : EqOn ((G.flow.metric 0).c7 (atK f p))
      Q.a0U f.source := by
    intro y hy
    exact (G.iqW ⟨le_rfl, hB⟩ hfU z5 g hg p hy).trans
      (gEY F a ha i Q g hg f.open_source hfQ
        (fun z _ => aEP z) hy)
  let N : l5.{u} :=
    ⟨(⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier), inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  have hWC : W ⊆ C := by
    intro y hy
    change F.n5.metric.edist 0 y ≤ ENNReal.ofReal R0
    exact hy.le
  obtain ⟨qO, wKX, _⟩ := hbounds _ _ _ _ _ Q jh
    N (G.flow.metric 0) (G.flow.connection 0) c hWC (fun y hy => ace (hWf hy))
  have himage (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      f '' F.n5.metric.ball 0 r = g.ball ((F.event a ha).caps i).tip r :=
    lMl F a ha i hr (hrR.trans_lt b2b) Q
      (ahJ r hr (hrR.trans b2b.le)) g hg f (fun y _ => aEP y)
  have iq4 : c.target = Subtype.val ⁻¹' (f '' W) :=
    lLL f p hWf
  have d7 (y : (⟨f.target, f.open_target⟩ : Opens (F.slice a).carrier)) (w) :
      g.inner y.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val y w) ≤ (G.flow.metric 0).inner y w w := by
    rw [G.jOC ⟨le_rfl, hB⟩ hfU z5, hg]
  have adr (y : E) (hy : y ∈ V) :
      Qi (closure ((G.flow.metric 0).ball (c y) 1)) ∧
        closure ((G.flow.metric 0).ball (c y) 1) ⊆ c.target := by
    have hval : (c y).1 = f y := cBQ f p (hWf (hVW hy))
    have hinner : f y ∈ g.ball ((F.event a ha).caps i).tip (R0 - 2) := by
      rw [← himage (R0 - 2) (by linarith) (by linarith)]
      exact mem_image_of_mem f hy
    have lU : closure (g.ball (c y).1 1) ⊆ f '' W := by
      rw [hval, himage R0 (by linarith) hR]
      exact g.gE9 (by linarith) zero_le_one (by linarith) hinner
    have hcompact : Qi (closure (g.ball (c y).1 1)) :=
      (F.aLV a (F.aiI ha)).of_isClosed_subset
        isClosed_closure (subset_univ _)
    refine ⟨lMm _ g (G.flow.metric 0) d7 (c y) 1
      hcompact (lU.trans (by rintro _ ⟨z, hz, rfl⟩; exact f.map_source (hWf hz))), ?_⟩
    rw [iq4]
    exact (jOD _ g (G.flow.metric 0) d7
      (c y) 1).trans (preimage_mono lU)
  constructor
  · intro s hs w
    have hcmp := (P.curvature.aj0 3 _ (Ico 0 B) G.flow 0 s K
      ⟨le_rfl, hB⟩ ⟨hs.1, hs.2.trans_lt hTB⟩ hs.1 hK.le
      (fun t ht => kq t ⟨ht.1, ht.2.trans hs.2⟩)
      (atK f p x) (mfderiv (𝓡 3) (𝓡 3) (atK f p) x w)).1
    change Real.exp (-2 * (3 : ℝ) * K * (s - 0)) *
      (G.flow.metric 0).c7 (atK f p) x w w ≤ _ at hcmp
    have ahL := (qO x (hVW hx)).1 w
    change alpha * ‖w‖ ^ 2 ≤
      (G.flow.metric 0).c7 (atK f p) x w w at ahL
    calc
      _ = Real.exp (-6 * K * H) * (alpha * ‖w‖ ^ 2) := by ring
      _ ≤ Real.exp (-2 * (3 : ℝ) * K * (s - 0)) * (alpha * ‖w‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg aal.le (sq_nonneg _))
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left (hs.2.trans hTH) hK.le]
      _ ≤ Real.exp (-2 * (3 : ℝ) * K * (s - 0)) *
          (G.flow.metric 0).c7 (atK f p) x w w :=
        mul_le_mul_of_nonneg_left ahL (Real.exp_pos _).le
      _ ≤ _ := hcmp
  · intro j hj
    let Gc := Poincare.Geometry.bY.ad8.asr G.flow
      (show Icc (0 : ℝ) T ⊆ Ico 0 B from fun _ hs => ⟨hs.1, hs.2.trans_lt hTB⟩)
      ordConnected_Icc (Icc_infinite hT).nontrivial
    exact hmod _ hT hTH Gc c
      (fun s hs y _ => (kq s hs y).trans hKK)
      (fun l hl y hy => (wKX y hy l hl).trans b9V)
      hV hVW (fun y hy => (adr y hy).1) (fun y hy => (adr y hy).2)
      (fun y hy => (qO y (hVW hy)).1)
      (fun y hy => (qO y (hVW hy)).2.1)
      (fun y hy l hl => (qO y (hVW hy)).2.2 l (by omega)) j hj x hx
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.RiemannianMetric
open aO
theorem tir
    (m : ℕ) (K : ℝ) (hm : 0 < m) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
        [IsManifold (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
        (g : RiemannianMetric (m + 1) M) (hc : mC g)
        (D : aO g)
        (_hsec : ∀ x v w, |D.oH x v w| ≤ K)
        (m5 : ∀ x (v : TangentSpace (𝓡 (m + 1)) x),
          -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v)
        (Ω : ℕ → Set M) (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
        (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
        (O : M) (f : M → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f →
        (∀ x, |f x - (g.edist O x).toReal| ≤ 1) →
        (∀ x, g.cV x (D.gradient f x) ≤ 2) →
        let H := eJ9 D hm hc hK m5 S amW hcover
        let F : ℝ × M → ℝ := fun p => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ) →
        (∀ t, 0 < t → ∀ x, Integrable (fun y => f y * H.kernel x y t) g.e6) ∧
        (∀ t, 0 < t → ∀ x, HasDerivAt (fun s => F (s, x))
          (D.laplacian (fun y => F (t, y)) x) t) ∧
        TendstoUniformly (fun t x => F (t, x)) f (𝓝[>] 0) ∧
        (∀ t ∈ Ioc 0 1, ∀ x,
          |F (t, x) - f x| ≤ C ∧
          g.cV x (D.gradient (fun y => F (t, y)) x) ≤ C) := by
  obtain ⟨C₀, hC₀, aWY⟩ :=
    tio m K hm hK
  let C₁ := Real.sqrt ((2 + 6 * bOC) ^ 2 + 1) *
    Real.exp ((((m + 1 : ℕ) : ℝ) - 1) * K)
  refine ⟨max C₀ C₁, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g hc D hsec m5 Ω S amW hcover O f hf akM oR
  let H := eJ9 D hm hc hK m5 S amW hcover
  dsimp only
  intro hF
  obtain ⟨hint, hlim, hb⟩ :=
    aWY M g hc D m5 Ω S amW hcover f hf oR
  have aNB : ∀ x y t, H.kernel x y t = aDy
      (fun j => Dirichlet.aC1 D (S j)) t x y := fun _ _ _ => rfl
  have awQ := H.thV
    (by omega) hc hK hsec O S amW hcover (fun t _ x y => aNB x y t)
    hf akM oR hF (fun _ _ _ => rfl)
  have hk : 0 ≤ (m : ℝ) * K := mul_nonneg (Nat.cast_nonneg _) hK
  have cPw : ∀ x (v : TangentSpace (𝓡 (m + 1)) x),
      -((m : ℝ) * K) * g.inner x v v ≤ D.e4 x v v := by
    simpa only [neg_mul] using m5
  refine ⟨hint, ?_, hlim, ?_⟩
  · intro t ht x
    exact H.tis D hc hk cPw
      S amW hcover aNB O hf akM oR hF ht x
  · intro t ht x
    exact ⟨(hb t ht x).trans (le_max_left _ _),
      (awQ t ht x).trans (le_max_right C₀ C₁)⟩
theorem tit
    (m : ℕ) (K : ℝ) (hm : 0 < m) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [T3Space M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
        [IsManifold (𝓡 (m + 1)) ∞ M] [PreconnectedSpace M]
        (g : RiemannianMetric (m + 1) M) (hc : mC g)
        (D : aO g)
        (_hsec : ∀ x v w, |D.oH x v w| ≤ K)
        (m5 : ∀ x (v : TangentSpace (𝓡 (m + 1)) x),
          -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v)
        (Ω : ℕ → Set M) (S : ∀ j, Poincare.Manifold.auB (m + 1) (Ω j))
        (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
        (O : M) (f : M → ℝ), ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f →
        (∀ x, |f x - (g.edist O x).toReal| ≤ 1) →
        (∀ x, g.cV x (D.gradient f x) ≤ 2) →
        let H := eJ9 D hm hc hK.le m5 S amW hcover
        let F : ℝ × M → ℝ := fun p => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6
        (∀ t, 0 < t → ∀ x, Integrable (fun y => f y * H.kernel x y t) g.e6) ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (m + 1))) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ) ∧
        (∀ t, 0 < t → ∀ x, HasDerivAt (fun s => F (s, x))
          (D.laplacian (fun y => F (t, y)) x) t) ∧
        TendstoUniformly (fun t x => F (t, x)) f (𝓝[>] 0) ∧
        (∀ t ∈ Ioc 0 1, ∀ x,
          |F (t, x) - f x| ≤ C ∧
          g.cV x (D.gradient (fun y => F (t, y)) x) ≤ C) := by
  obtain ⟨C, hC, hreg⟩ :=
    tir m K hm hK.le
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g hc D hsec m5 Ω S amW hcover O f hf akM oR
  let H := eJ9 D hm hc hK.le m5 S amW hcover
  have zO : ∀ x y, |f y - f x| ≤ 2 * (g.edist x y).toReal := by
    intro x y
    rw [abs_sub_comm]
    exact g.dyE
      (hf.of_le (by simp)) (K := 2) (by norm_num)
      (fun z => (D.cq9 f z (by norm_num)).mp (oR z)) x y
  have hF := H.tiu (by omega) D hc hK hsec
    S amW hcover (fun _ _ _ => rfl) hf.continuous zO
  obtain ⟨hint, alz, hlim, hb⟩ :=
    hreg M g hc D hsec m5 Ω S amW hcover O f hf akM oR hF
  exact ⟨hint, hF, alz, hlim, hb⟩
theorem tiv
    (n : ℕ) (K : ℝ) (hn : 0 < n) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qc M] [T3Space M]
        [MeasurableSpace M] [BorelSpace M]
        [ChartedSpace (Qa ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [PreconnectedSpace M] [NoncompactSpace M]
        (g : RiemannianMetric n M), mC g →
        ∀ (D : aO g),
          (∀ x v w, |D.oH x v w| ≤ K) →
          ∀ (O : M) (f : M → ℝ), Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
            (∀ x, |f x - (g.edist O x).toReal| ≤ 1) →
            (∀ x, g.cV x (D.gradient f x) ≤ 2) →
            ∃ F : ℝ × M → ℝ,
              Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F
                (Ioi 0 ×ˢ univ) ∧
              (∀ t, 0 < t → ∀ x, Qm (fun s => F (s, x))
                (D.laplacian (fun y => F (t, y)) x) t) ∧
              TendstoUniformly (fun t x => F (t, x)) f (𝓝[>] 0) ∧
              (∀ t ∈ Ioc 0 1, ∀ x,
                |F (t, x) - f x| ≤ C ∧
                g.cV x (D.gradient (fun y => F (t, y)) x) ≤ C) := by
  cases n with
  | zero => omega
  | succ m =>
    by_cases hm : m = 0
    · subst m
      refine ⟨2 * Real.sqrt 2, by positivity, ?_⟩
      intro M _ _ _ _ _ _ _ _ g hc D _ _ f hf _ oR
      exact g.tif D hc hf oR
    · have a2D : 0 < m := Nat.pos_of_ne_zero hm
      obtain ⟨C, hC, hreg⟩ :=
        tit m K a2D hK
      refine ⟨C, hC, ?_⟩
      intro M _ _ _ _ _ _ _ _ g hc D hsec O f hf akM oR
      have m5 : ∀ x (v : TangentSpace (𝓡 (m + 1)) x),
          -(m : ℝ) * K * g.inner x v v ≤ D.e4 x v v := by
        intro x v
        simpa [Nat.cast_add] using
          D.eHL x K (hsec x) v
      obtain ⟨Ω, S, ake, hcover, _, _⟩ := D.tiw
      have amW : Monotone Ω := monotone_nat_of_le_succ fun j =>
        subset_closure.trans (ake j)
      let H := eJ9 D a2D hc hK.le m5 S amW hcover
      let F : ℝ × M → ℝ := fun p => ∫ y, f y * H.kernel p.2 y p.1 ∂g.e6
      obtain ⟨_, hF, alz, hlim, hb⟩ :=
        hreg M g hc D hsec m5 Ω S amW hcover O f hf akM oR
      exact ⟨F, hF, alz, hlim, hb⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal Manifold
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
theorem nWB
    {O : Set aW} {F DF : Fin 2 → aW → ℝ}
    {b Db : aW → ℝ} (k : Fin 2)
    (hF : ∀ i, IntegrableOn (F i) O) (hDF : ∀ i, IntegrableOn (DF i) O)
    (hwF : ∀ i, aaK k (DF i) (F i) O)
    (hwb : aaK k Db b O)
    (heq : ∀ phi : aW → ℝ, Qp ℝ ∞ phi → Qk phi →
      tsupport phi ⊆ O →
      (∫ x in O, ∑ i : Fin 2, F i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
        ∫ x in O, b x * phi x)
    {phi : aW → ℝ} (hp : Qp ℝ ∞ phi) (hc : Qk phi)
    (hs : tsupport phi ⊆ O) :
    (∫ x in O, ∑ i : Fin 2, DF i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x in O, Db x * phi x := by
  let azE (i : Fin 2) (x : aW) := fderiv ℝ phi x (EuclideanSpace.single i 1)
  have hd (i : Fin 2) : Qp ℝ ∞ (azE i) :=
    (hp.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc (i : Fin 2) : Qk (azE i) := hc.fderiv_apply ℝ _
  have hds (i : Fin 2) : tsupport (azE i) ⊆ O :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hcomm (i : Fin 2) (x : aW) :
      fderiv ℝ (azE i) x (EuclideanSpace.single k 1) =
        fderiv ℝ (azE k) x (EuclideanSpace.single i 1) := by
    have hp2 : ContDiffAt ℝ 2 phi x := hp.contDiffAt.of_le (by decide)
    dsimp only [azE]
    rw [ckt hp2, ckt hp2]
    exact (hp2.isSymmSndFDerivAt (by simp)).eq _ _
  have hI (A : aW → ℝ) (hA : IntegrableOn A O volume)
      (psi : aW → ℝ) (aad : Qp ℝ ∞ psi) (cOZ : Qk psi) :
      IntegrableOn (fun x => A x * psi x) O volume :=
    memLp_one_iff_integrable.mp
      (((aad.continuous.memLp_of_hasCompactSupport cOZ : MemLp psi ⊤ volume).restrict O).mul'
        (memLp_one_iff_integrable.mpr hA))
  have hI1 (i : Fin 2) := hI (DF i) (hDF i) (azE i) (hd i) (hdc i)
  have hI2 (i : Fin 2) := hI (F i) (hF i)
    (fun x => fderiv ℝ (azE k) x (EuclideanSpace.single i 1))
    (((hd k).fderiv_right (by simp)).clm_apply contDiff_const) ((hdc k).fderiv_apply ℝ _)
  have aqU (i : Fin 2) : (∫ x in O, DF i x * azE i x) =
      -(∫ x in O, F i x * fderiv ℝ (azE k) x (EuclideanSpace.single i 1)) := by
    have he := hwF i (azE i) (hd i) (hdc i) (hds i)
    simp_rw [hcomm i] at he
    linarith only [he]
  calc
    _ = ∑ i : Fin 2, ∫ x in O, DF i x * azE i x :=
      integral_finsetSum _ (fun i _ => hI1 i)
    _ = -(∑ i : Fin 2, ∫ x in O, F i x *
        fderiv ℝ (azE k) x (EuclideanSpace.single i 1)) := by
      simp_rw [aqU]
      exact Finset.sum_neg_distrib _
    _ = -(∫ x in O, ∑ i : Fin 2, F i x *
        fderiv ℝ (azE k) x (EuclideanSpace.single i 1)) := by
      rw [integral_finsetSum _ (fun i _ => hI2 i)]
    _ = -(∫ x in O, b x * azE k x) := by rw [heq _ (hd k) (hdc k) (hds k)]
    _ = _ := by rw [hwb phi hp hc hs, neg_neg]
def a3Z {m : ℕ} (u : aW → Qa ℝ (Fin m))
    (x : aW) : Qa ℝ (Fin (3 * m)) :=
  WithLp.toLp 2 fun a =>
    let j := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3 * m)).symm a
    Fin.cases (u x j.2)
      (fun i : Fin 2 => fderiv ℝ u x (EuclideanSpace.single i 1) j.2) j.1
def bp6 {m : ℕ}
    (V : Fin 2 → aW → Qa ℝ (Fin m))
    (H : Fin 2 → Fin 2 → aW → Qa ℝ (Fin m))
    (i : Fin 2) (x : aW) : Qa ℝ (Fin (3 * m)) :=
  WithLp.toLp 2 fun a =>
    let j := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3 * m)).symm a
    Fin.cases (V i x j.2) (fun l : Fin 2 => H l i x j.2) j.1
theorem jiJ {m : ℕ}
    {u : aW → EuclideanSpace ℝ (Fin m)}
    {V : Fin 2 → aW → EuclideanSpace ℝ (Fin m)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (H : dM6 u V center G.radius) :
    let r := H.radius / 2
    ContinuousOn (a3Z u) (Metric.closedBall center r) ∧
    MemLp (a3Z u) 2 (volume.restrict (Metric.ball center r)) ∧
    (∀ i, MemLp (bp6 V G.k8 i) 2
      (volume.restrict (Metric.ball center r))) ∧
    ∀ (i : Fin 2) (a : Fin (3 * m)),
      aaK i (fun x => bp6 V G.k8 i x a)
        (fun x => a3Z u x a) (Metric.ball center r) := by
  classical
  let r := H.radius / 2
  have hr : 0 < r := half_pos H.radius_pos
  have hrH : r < H.radius := half_lt_self H.radius_pos
  have hrG : r < G.radius := hrH.trans H.bgR
  have faN : Metric.ball center r ⊆ Metric.ball center H.radius :=
    Metric.ball_subset_ball hrH.le
  have eIW : Metric.ball center r ⊆ Metric.ball center G.radius :=
    Metric.ball_subset_ball hrG.le
  have dMU : Metric.closedBall center r ⊆ Metric.ball center H.radius :=
    Metric.closedBall_subset_ball hrH
  have huc := H.jiN.continuousOn.mono dMU
  have hdc := (H.jiN.continuousOn_fderiv_of_isOpen isOpen_ball
    (by norm_num)).mono dMU
  have nQ : ContinuousOn (a3Z u) (Metric.closedBall center r) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (3 * m) => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro a
    obtain ⟨⟨j, c⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3 * m)).surjective a
    simp only [Equiv.symm_apply_apply]
    cases j using Fin.cases with
    | zero =>
      exact (EuclideanSpace.proj c).continuous.comp_continuousOn huc
    | succ l =>
      exact (EuclideanSpace.proj c).continuous.comp_continuousOn
        (hdc.clm_apply continuousOn_const)
  have hLp : MemLp (a3Z u) 2 (volume.restrict (Metric.ball center r)) := by
    let : IsFiniteMeasure (volume.restrict (Metric.ball center r)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall center r).exists_bound_of_continuousOn nQ
    exact MemLp.of_bound
      ((nQ.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C
      ((ae_restrict_mem measurableSet_ball).mono fun x hx =>
        hC x (Metric.ball_subset_closedBall hx))
  have hcols (i : Fin 2) : MemLp (bp6 V G.k8 i) 2
      (volume.restrict (Metric.ball center r)) := by
    apply MemLp.of_eval_piLp
    intro a
    obtain ⟨⟨j, c⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3 * m)).surjective a
    dsimp only [bp6]
    simp only [Equiv.symm_apply_apply]
    cases j using Fin.cases with
    | zero =>
      exact ((show MemLp (V i) 2 (volume.restrict (Metric.ball center G.radius)) by
        simpa only [ENNReal.ofReal_ofNat] using G.bgN 2 (by norm_num) i
        ).eval_piLp c).mono_measure (Measure.restrict_mono eIW le_rfl)
    | succ l =>
      exact ((G.k8_memLp l i).eval_piLp c).mono_measure
        (Measure.restrict_mono eIW le_rfl)
  refine ⟨nQ, hLp, hcols, ?_⟩
  intro i a
  obtain ⟨⟨j, c⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin m ≃ Fin (3 * m)).surjective a
  dsimp only [a3Z, bp6]
  simp only [Equiv.symm_apply_apply]
  cases j using Fin.cases with
  | zero => exact (G.aUg i c).restrict isOpen_ball eIW
  | succ l =>
    have hae := (H.jiL l).filter_mono (ae_mono
      (Measure.restrict_mono faN le_rfl))
    intro phi hp hc hs
    have he := (G.dxU l i c).restrict isOpen_ball eIW phi hp hc hs
    calc
      _ = ∫ x in Metric.ball center r, V l x c *
          fderiv ℝ phi x (EuclideanSpace.single i 1) := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        change (fderiv ℝ u x (EuclideanSpace.single l 1)) c * _ = _
        rw [hx]
      _ = _ := he
set_option maxHeartbeats 800000 in
theorem nW1
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (x : aW) (y : EuclideanSpace ℝ (Fin n))
    {kappa : ℝ} (aaS : 0 < kappa)
    (hG : ∀ v : EuclideanSpace ℝ (Fin n), kappa * ‖v‖ ^ 2 ≤
      g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm y v v)
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let B := (alG x)⁻¹ • bu3
      (g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm y)
    HasFDerivAt (aZp g b alpha (x, y))
      (alG x • fEE B 1 alpha q) q := by
  let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm y
  let B := (alG x)⁻¹ • bu3 G
  have aaY : 0 < alG x := by dsimp [alG]; positivity
  have hpos (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : 0 ≤ B v v := by
    have he := gnl G aaS.le hG v
    change 0 ≤ (alG x)⁻¹ * bu3 G v v
    exact mul_nonneg (inv_nonneg.mpr aaY.le)
      ((mul_nonneg aaS.le (sq_nonneg _)).trans he)
  have hsymm (v w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      B v w = B w v := by
    change (alG x)⁻¹ * (G v.1 w.1 + G v.2 w.2) =
      (alG x)⁻¹ * (G w.1 v.1 + G w.2 v.2)
    congr 1
    exact congrArg₂ (fun a b : ℝ => a + b) (g.symm _ _ _) (g.symm _ _ _)
  exact (sTF B hpos hsymm
    (by norm_num) alpha q).const_smul (alG x)
set_option maxHeartbeats 800000 in
theorem nWX
    {n : ℕ} {M : Type*} [Qc M]
    [ChartedSpace (Qa ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha)
    (x : aW) (y : Qa ℝ (Fin n))
    {kappa : ℝ} (aaS : 0 < kappa)
    (hG : ∀ v : Qa ℝ (Fin n), kappa * ‖v‖ ^ 2 ≤
      g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y v v)
    (q v : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    2 * kappa * ‖v‖ ^ 2 ≤
      fderiv ℝ (aZp g b alpha (x, y)) q v v := by
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y
  let B := (alG x)⁻¹ • bu3 G
  have aaY : 0 < alG x := by dsimp [alG]; positivity
  have hpair (w : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :=
    gnl G aaS.le hG w
  have hpos (w : Qa ℝ (Fin n) × Qa ℝ (Fin n)) : 0 ≤ B w w :=
    mul_nonneg (inv_nonneg.mpr aaY.le)
      ((mul_nonneg aaS.le (sq_nonneg _)).trans (hpair w))
  have hw : 1 ≤ (1 + B q q) ^ (alpha - 1) :=
    Real.one_le_rpow (by linarith [hpos q]) (by linarith)
  have aiL : 2 ≤ 2 * alpha * (1 + B q q) ^ (alpha - 1) := by
    nlinarith
  have hlo := sTG B hpos (show (0 : ℝ) ≤ 1 by norm_num) ha q v
  have hp := mul_le_mul_of_nonneg_right aiL (hpos v)
  rw [(nW1 g b alpha x y aaS hG q).fderiv]
  change 2 * kappa * ‖v‖ ^ 2 ≤ alG x * fEE B 1 alpha q v v
  have he : alG x * (2 * B v v) = 2 * bu3 G v v := by
    change alG x * (2 * ((alG x)⁻¹ *
      bu3 G v v)) = _
    field_simp [aaY.ne']
  calc
    _ ≤ 2 * bu3 G v v := by linarith [hpair v]
    _ = alG x * (2 * B v v) := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp.trans hlo) aaY.le
theorem bB4.nWA {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (i j : Fin 2) :
    G.k8 i j =ᵐ[volume.restrict (Metric.ball center G.radius)] G.k8 j i := by
  have he (a : Fin m) := Poincare.Analysis.Elliptic.Iteration.nW3 isOpen_ball
    (G.aUg i a) (G.aUg j a)
    (G.dxU i j a) (G.dxU j i a)
    (((G.k8_memLp i j).eval_piLp a).locallyIntegrable (by norm_num))
    (((G.k8_memLp j i).eval_piLp a).locallyIntegrable (by norm_num))
  filter_upwards [ae_all_iff.mpr he] with x hx
  ext a
  exact hx a
def ajH {k m : ℕ} (j : Fin k) :
    Qa ℝ (Fin (k * m)) →L[ℝ] Qa ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 fun a => v (finProdFinEquiv (j, a))
    map_add' := by intro v w; ext a; rfl
    map_smul' := by intro c v; ext a; rfl
  }
def dkr {k m : ℕ}
    (C : (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ) :
    (Qa ℝ (Fin (k * m)) × Qa ℝ (Fin (k * m))) →L[ℝ]
      (Qa ℝ (Fin (k * m)) × Qa ℝ (Fin (k * m))) →L[ℝ] ℝ :=
  ∑ j : Fin k, C.bilinearComp ((ajH j).prodMap (ajH j))
    ((ajH j).prodMap (ajH j))
theorem g91 {k m : ℕ} (v : Qa ℝ (Fin (k * m))) :
    (∑ j : Fin k, ‖ajH j v‖ ^ 2) = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  change (∑ j : Fin k, ∑ a : Fin m, (v (finProdFinEquiv (j, a))) ^ 2) = ∑ a, v a ^ 2
  have he := (finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).sum_comp (fun a => v a ^ 2)
  rw [Fintype.sum_prod_type] at he
  exact he
theorem kNr {k m : ℕ}
    {C : (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ}
    {nu : ℝ} (hnu : 0 ≤ nu)
    (hC : ∀ q, nu * ‖q‖ ^ 2 ≤ C q q)
    (q : Qa ℝ (Fin (k * m)) × Qa ℝ (Fin (k * m))) :
    nu * ‖q‖ ^ 2 ≤ dkr C q q := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    hC (ajH j q.1, ajH j q.2)
  have hsq (v w : Qa ℝ (Fin m)) :
      ‖v‖ ^ 2 ≤ ‖(v, w)‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ ‖(v, w)‖ ^ 2 := by
    rw [Prod.norm_def]
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2,
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2⟩
  have h0 := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hsq (ajH j q.1) (ajH j q.2)).1
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hsq (ajH j q.1) (ajH j q.2)).2
  rw [g91] at h0 h1
  have hq : ‖q‖ ^ 2 ≤ ∑ j : Fin k, ‖(ajH j q.1, ajH j q.2)‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hb := mul_le_mul_of_nonneg_left hq hnu
  rw [Finset.mul_sum] at hb
  apply (hb.trans he).trans_eq
  simp only [dkr, sum_apply, ContinuousLinearMap.bilinearComp_apply]
  rfl
local instance kNh {m : ℕ} : Qd
    ((Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance kNi {m : ℕ} : Qe ℝ
    ((Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance kNj {m : ℕ} : Qd
    ((Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      Qa ℝ (Fin m) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance kNk {m : ℕ} : Qe ℝ
    ((Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      Qa ℝ (Fin m) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
structure a8P (m : ℕ) where
  principal : (aW × Qa ℝ (Fin m)) →
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ
  be5 : (aW × Qa ℝ (Fin m)) →
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ
  boe : (aW × Qa ℝ (Fin m)) →
    (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ]
      Qa ℝ (Fin m) →L[ℝ] ℝ
  bB6 : (aW × Qa ℝ (Fin m)) →
    Qa ℝ (Fin m) →L[ℝ] ℝ
namespace a8P
variable {m : ℕ}
def asX (C : a8P m)
    (z : aW × Qa ℝ (Fin m))
    (q : Qa ℝ (Fin m) × Qa ℝ (Fin m)) :=
  C.principal z q + C.be5 z
def source (C : a8P m)
    (z : aW × Qa ℝ (Fin m))
    (q : Qa ℝ (Fin m) × Qa ℝ (Fin m)) :=
  C.boe z q + C.bB6 z
def bdv (C : a8P m) : a8P (3 * m) where
  principal z := dkr (k := 3)
    (C.principal (z.1, ajH (0 : Fin 3) z.2))
  be5 z :=
    let p := (z.1, ajH (0 : Fin 3) z.2)
    let q := (ajH (1 : Fin 3) z.2, ajH (2 : Fin 3) z.2)
    (C.be5 p).comp ((ajH (0 : Fin 3)).prodMap (ajH (0 : Fin 3))) +
      ∑ k : Fin 2, ((fderiv ℝ C.principal p
        (EuclideanSpace.single k 1, ajH k.succ z.2)) q +
          fderiv ℝ C.be5 p (EuclideanSpace.single k 1, ajH k.succ z.2)).comp
            ((ajH k.succ).prodMap (ajH k.succ))
  boe z :=
    let p := (z.1, ajH (0 : Fin 3) z.2)
    ∑ j : Fin 3,
      ((ContinuousLinearMap.compL ℝ (Qa ℝ (Fin (3 * m)))
        (Qa ℝ (Fin m)) ℝ).flip (ajH j)).comp
          ((C.boe p).comp ((ajH j).prodMap (ajH j)))
  bB6 z :=
    let p := (z.1, ajH (0 : Fin 3) z.2)
    let q := (ajH (1 : Fin 3) z.2, ajH (2 : Fin 3) z.2)
    (C.bB6 p).comp (ajH (0 : Fin 3)) +
      ∑ k : Fin 2, ((fderiv ℝ C.boe p
        (EuclideanSpace.single k 1, ajH k.succ z.2)) q +
          fderiv ℝ C.bB6 p (EuclideanSpace.single k 1, ajH k.succ z.2)).comp
            (ajH k.succ)
theorem nWE (C : a8P m)
    (z : aW × Qa ℝ (Fin (3 * m))) {nu : ℝ} (hnu : 0 ≤ nu)
    (hC : ∀ q, nu * ‖q‖ ^ 2 ≤ C.principal (z.1, ajH (0 : Fin 3) z.2) q q)
    (q : Qa ℝ (Fin (3 * m)) × Qa ℝ (Fin (3 * m))) :
    nu * ‖q‖ ^ 2 ≤ C.bdv.principal z q q :=
  kNr hnu hC q
theorem nWz (C : a8P m)
    (z : aW × Qa ℝ (Fin m))
    (q : Qa ℝ (Fin m) × Qa ℝ (Fin m))
    (hA : Qr ℝ C.principal z) (hc : Qr ℝ C.be5 z)
    (v : aW × Qa ℝ (Fin m))
    (w : Qa ℝ (Fin m) × Qa ℝ (Fin m)) :
    fderiv ℝ (fun p => C.asX p.1 p.2) (z, q) (v, w) =
      C.principal z w + fderiv ℝ C.principal z v q + fderiv ℝ C.be5 z v := by
  have h1 : HasFDerivAt (fun p => C.principal p.1)
      ((fderiv ℝ C.principal z).comp (ContinuousLinearMap.fst ℝ
        (aW × Qa ℝ (Fin m))
        (Qa ℝ (Fin m) × Qa ℝ (Fin m)))) (z, q) :=
    hA.hasFDerivAt.comp (z, q) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p => C.be5 p.1)
      ((fderiv ℝ C.be5 z).comp (ContinuousLinearMap.fst ℝ
        (aW × Qa ℝ (Fin m))
        (Qa ℝ (Fin m) × Qa ℝ (Fin m)))) (z, q) :=
    hc.hasFDerivAt.comp (z, q) hasFDerivAt_fst
  have he := ((h1.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, q)))).add h2).fderiv
  rw [show fderiv ℝ (fun p => C.asX p.1 p.2) (z, q) = _ from he]
  rfl
theorem sTU (C : a8P m)
    (z : aW × Qa ℝ (Fin m))
    (q : Qa ℝ (Fin m) × Qa ℝ (Fin m))
    (hB : Qr ℝ C.boe z) (hd : Qr ℝ C.bB6 z)
    (v : aW × Qa ℝ (Fin m))
    (w : Qa ℝ (Fin m) × Qa ℝ (Fin m)) :
    fderiv ℝ (fun p => C.source p.1 p.2) (z, q) (v, w) =
      C.boe z w + fderiv ℝ C.boe z v q + fderiv ℝ C.bB6 z v := by
  have h1 : HasFDerivAt (fun p => C.boe p.1)
      ((fderiv ℝ C.boe z).comp (ContinuousLinearMap.fst ℝ
        (aW × Qa ℝ (Fin m))
        (Qa ℝ (Fin m) × Qa ℝ (Fin m)))) (z, q) :=
    hB.hasFDerivAt.comp (z, q) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p => C.bB6 p.1)
      ((fderiv ℝ C.bB6 z).comp (ContinuousLinearMap.fst ℝ
        (aW × Qa ℝ (Fin m))
        (Qa ℝ (Fin m) × Qa ℝ (Fin m)))) (z, q) :=
    hd.hasFDerivAt.comp (z, q) hasFDerivAt_fst
  have he := ((h1.clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, q)))).add h2).fderiv
  rw [show fderiv ℝ (fun p => C.source p.1 p.2) (z, q) = _ from he]
  rfl
end a8P
def a8P.dks {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin m))
    (H : Fin 2 → Fin 2 → Qa ℝ (Fin m)) : Qa ℝ (Fin m) :=
  WithLp.toLp 2 fun a => ∑ i : Fin 2,
    C.principal z (H 0 i, H 1 i) (aVq a i)
def a8P.g9W {m : ℕ} (C : a8P m)
    (z : aW × Qa ℝ (Fin m)) (q : Fin 2 → Qa ℝ (Fin m)) :
    Qa ℝ (Fin m) :=
  WithLp.toLp 2 fun a => C.source z (q 0, q 1) (EuclideanSpace.single a 1) +
    ∑ i : Fin 2, (fderiv ℝ C.principal z (EuclideanSpace.single i 1, q i) (q 0, q 1) +
      fderiv ℝ C.be5 z (EuclideanSpace.single i 1, q i)) (aVq a i)
structure eIT {m : ℕ} (C : a8P m)
    (O : Set (aW × EuclideanSpace ℝ (Fin m))) (delta : ℝ) where
  c7V : Qa ℝ (Fin m) ≃L[ℝ] Qa ℝ (Fin m)
  normalizer : (aW × Qa ℝ (Fin m)) →
    Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m)
  jiY : Qn ℝ ∞ normalizer O
  jiZ : ∀ z ∈ O, ∀ H : Fin 2 → Fin 2 → Qa ℝ (Fin m),
    ‖c7V ((∑ i : Fin 2, H i i) - normalizer z (C.dks z H))‖ ≤
      delta * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖c7V (H i j)‖ ^ 2)
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem nT9 {E : Type*}
    [Qd E] [Qe ℝ E] [CompleteSpace E]
    {φ ψ : Plane → ℝ} (hφ : Qq φ) (hcφ : Qk φ)
    (hψ : Qq ψ) (hcψ : Qk ψ)
    {u : Plane → E} (hu : LocallyIntegrable u volume) (x : Plane) :
    (φ ⋆[lsmul ℝ ℝ, volume] (ψ ⋆[lsmul ℝ ℝ, volume] u)) x =
      ((φ ⋆[mul ℝ ℝ, volume] ψ) ⋆[lsmul ℝ ℝ, volume] u) x := by
  have jhC : LocallyIntegrable (fun y => ‖u y‖) volume :=
    fun y => (hu y).norm
  have hnorm := hcψ.norm.continuous_convolution_left (mul ℝ ℝ) hψ.norm jhC
  apply (convolution_assoc (mul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun a b v => by simp only [mul_apply', lsmul_apply, mul_smul])
    hφ.aestronglyMeasurable hψ.aestronglyMeasurable hu.aestronglyMeasurable
    (Eventually.of_forall fun y =>
      hcφ.convolutionExists_left (mul ℝ ℝ) hφ hψ.locallyIntegrable y)
    (Eventually.of_forall fun y =>
      hcψ.norm.convolutionExists_left (mul ℝ ℝ) hψ.norm jhC y)
    (hcφ.norm.convolutionExists_left (mul ℝ ℝ) hφ.norm hnorm.locallyIntegrable x)).symm
theorem sLZ {E : Type*}
    [Qd E] [Qe ℝ E] [CompleteSpace E]
    {φ ψ : Plane → ℝ} (hφ : Qq φ) (hcφ : Qk φ)
    (hψ : Qq ψ) (hcψ : Qk ψ)
    {u : Plane → E} (hu : LocallyIntegrable u volume) (x : Plane) :
    (φ ⋆[lsmul ℝ ℝ, volume] (ψ ⋆[lsmul ℝ ℝ, volume] u)) x =
      (ψ ⋆[lsmul ℝ ℝ, volume] (φ ⋆[lsmul ℝ ℝ, volume] u)) x := by
  rw [nT9 hφ hcφ hψ hcψ hu, nT9 hψ hcψ hφ hcφ hu]
  have hcomm : φ ⋆[mul ℝ ℝ, volume] ψ = ψ ⋆[mul ℝ ℝ, volume] φ := by
    ext y
    rw [convolution_mul, convolution_mul_swap]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => mul_comm _ _
  rw [hcomm]
theorem nTa {E : Type*}
    [Qd E] [Qe ℝ E] [CompleteSpace E]
    {u : Plane → E} (hu : LocallyIntegrable u volume)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hr1 : r ≤ 1 / 16)
    {Lr Ls : ℝ} (hLr : 0 ≤ Lr) (hLs : 0 ≤ Ls)
    (sL0 : ∀ x ∈ Metric.closedBall (0 : Plane) (3 / 4),
      ∀ y ∈ Metric.closedBall (0 : Plane) (3 / 4),
      dist ((azq hr ⋆[lsmul ℝ ℝ, volume] u) x)
        ((azq hr ⋆[lsmul ℝ ℝ, volume] u) y) ≤ Lr * dist x y)
    (sL1 : ∀ x ∈ Metric.closedBall (0 : Plane) (3 / 4),
      ∀ y ∈ Metric.closedBall (0 : Plane) (3 / 4),
      dist ((azq hs ⋆[lsmul ℝ ℝ, volume] u) x)
        ((azq hs ⋆[lsmul ℝ ℝ, volume] u) y) ≤ Ls * dist x y)
    (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (1 / 2)) :
    dist ((azq hr ⋆[lsmul ℝ ℝ, volume] u) x)
      ((azq hs ⋆[lsmul ℝ ℝ, volume] u) x) ≤ (Lr + Ls) * r := by
  let vr := azq hr ⋆[lsmul ℝ ℝ, volume] u
  let vs := azq hs ⋆[lsmul ℝ ℝ, volume] u
  have hvr : Qq vr :=
    (bOg hr).continuous_convolution_left (lsmul ℝ ℝ)
      (eIj hr) hu
  have hvs : Qq vs :=
    (bOg hs).continuous_convolution_left (lsmul ℝ ℝ)
      (eIj hs) hu
  have hx' : x ∈ Metric.closedBall (0 : Plane) (3 / 4) :=
    Metric.closedBall_subset_closedBall (by norm_num) hx
  have hsub {t : ℝ} (ht : t ≤ r) :
      Metric.ball x t ⊆ Metric.closedBall (0 : Plane) (3 / 4) := by
    intro y hy
    have hy' := Metric.mem_ball.mp hy
    have hx0 := Metric.mem_closedBall.mp hx
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle y x (0 : Plane)])
  have fO : dist ((azq hs ⋆[lsmul ℝ ℝ, volume] vr) x) (vr x) ≤ Lr * r := by
    apply (bxz hs).dist_normed_convolution_le hvr.aestronglyMeasurable
    intro y hy
    exact (sL0 y (hsub hsr hy) x hx').trans
      (mul_le_mul_of_nonneg_left ((Metric.mem_ball.mp hy).le.trans hsr) hLr)
  have kJ : dist ((azq hr ⋆[lsmul ℝ ℝ, volume] vs) x) (vs x) ≤ Ls * r := by
    apply (bxz hr).dist_normed_convolution_le hvs.aestronglyMeasurable
    intro y hy
    exact (sL1 y (hsub le_rfl hy) x hx').trans
      (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le hLs)
  have hmid : (azq hs ⋆[lsmul ℝ ℝ, volume] vr) x =
      (azq hr ⋆[lsmul ℝ ℝ, volume] vs) x :=
    sLZ (eIj hs) (bOg hs)
      (eIj hr) (bOg hr) hu x
  calc
    dist (vr x) (vs x) ≤
        dist (vr x) ((azq hs ⋆[lsmul ℝ ℝ, volume] vr) x) +
          dist ((azq hs ⋆[lsmul ℝ ℝ, volume] vr) x) (vs x) := dist_triangle _ _ _
    _ ≤ Lr * r + Ls * r := add_le_add (by simpa only [dist_comm] using fO)
      (by rw [hmid]; exact kJ)
    _ = _ := by ring
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
noncomputable section
def c8u (c : Qh (Fin 3) ℝ Plane) (r : ℝ) : Set Plane :=
  {z | -r < c.coord 1 z ∧ c.coord 1 z < r} ∩
    {z | -r < c.coord 2 z ∧ c.coord 2 z < r}
theorem n5x (c : Qh (Fin 3) ℝ Plane) (r : ℝ) :
    IsOpen (c8u c r) :=
  (isOpen_Ioo.preimage (continuous_barycentric_coord c 1)).inter
    (isOpen_Ioo.preimage (continuous_barycentric_coord c 2))
theorem n5y (c : Qh (Fin 3) ℝ Plane) {r : ℝ} (hr : 0 < r) :
    c 0 ∈ c8u c r := by
  simpa [c8u] using And.intro (And.intro hr hr) (And.intro hr hr)
theorem kRl (c : Qh (Fin 3) ℝ Plane) {r : ℝ} (hr : 0 < r) :
    c8u c r ∈ 𝓝 (c 0) :=
  (n5x c r).mem_nhds (n5y c hr)
theorem kRm (c : Qh (Fin 3) ℝ Plane) (r : ℝ) :
    Convex ℝ (c8u c r) :=
  ((convex_Ioo (-r) r).affine_preimage (c.coord 1)).inter
    ((convex_Ioo (-r) r).affine_preimage (c.coord 2))
private def fGb (c : Qh (Fin 3) ℝ Plane) (t : ℝ) : Plane :=
  AffineMap.lineMap (c 0) (AffineMap.lineMap (c 1) (c 2) (1 / 2 : ℝ)) t
private theorem tb5 (c : Qh (Fin 3) ℝ Plane) (t : ℝ) :
    c.coord 1 (fGb c t) = t / 2 ∧ c.coord 2 (fGb c t) = t / 2 := by
  simp [fGb, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, mul_comm]
  constructor <;> ring
theorem tb6 (c : Qh (Fin 3) ℝ Plane) (r : ℝ) :
    IsPreconnected (c8u c r ∩ {z | 0 < c.coord 1 z ∧ 0 < c.coord 2 z}) :=
  ((kRm c r).inter
    (((convex_Ioi (0 : ℝ)).affine_preimage (c.coord 1)).inter
      ((convex_Ioi (0 : ℝ)).affine_preimage (c.coord 2)))).isPreconnected
private theorem tb7 (c : Qh (Fin 3) ℝ Plane) {r : ℝ}
    (hr : 0 < r) :
    fGb c (-r) ∈ c8u c r ∧
      c.coord 1 (fGb c (-r)) < 0 ∧ c.coord 2 (fGb c (-r)) < 0 := by
  have h := tb5 c (-r)
  change ((-r < _ ∧ _ < r) ∧ (-r < _ ∧ _ < r)) ∧ _ < 0 ∧ _ < 0
  rw [h.1, h.2]
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    by linarith, by linarith⟩
theorem tb8 (c : Qh (Fin 3) ℝ Plane) {r : ℝ}
    (hr : 0 < r) :
    IsPreconnected (c8u c r ∩ {z | c.coord 1 z < 0 ∨ c.coord 2 z < 0}) := by
  change IsPreconnected (c8u c r ∩
    ({z | c.coord 1 z < 0} ∪ {z | c.coord 2 z < 0}))
  rw [inter_union_distrib_left]
  have h := tb7 c hr
  exact ((kRm c r).inter
    ((convex_Iio (0 : ℝ)).affine_preimage (c.coord 1))).isPreconnected.union
      (fGb c (-r)) ⟨h.1, h.2.1⟩ ⟨h.1, h.2.2⟩
      ((kRm c r).inter
        ((convex_Iio (0 : ℝ)).affine_preimage (c.coord 2))).isPreconnected
theorem gpw (c : Qh (Fin 3) ℝ Plane) (z : Plane) :
    c 0 + c.coord 1 z • (c 1 - c 0) + c.coord 2 z • (c 2 - c 0) = z := by
  have hc := c.linear_combination_coord_eq_self z
  have hs := c.sum_coord_apply_eq_one z
  simp only [Fin.sum_univ_three] at hc hs
  have h0 : c.coord 0 z = 1 - c.coord 1 z - c.coord 2 z := by linarith
  rw [h0] at hc
  conv_rhs => rw [← hc]
  module
theorem n5z (c : Qh (Fin 3) ℝ Plane)
    {U : Set Plane} (hU : U ∈ 𝓝 (c 0)) :
    ∃ r : ℝ, 0 < r ∧ c8u c r ⊆ U := by
  let F : ℝ × ℝ → Plane := fun t => c 0 + t.1 • (c 1 - c 0) + t.2 • (c 2 - c 0)
  have hF : Continuous F := by fun_prop
  have hpre : F ⁻¹' U ∈ 𝓝 (0 : ℝ × ℝ) := by
    apply hF.continuousAt.preimage_mem_nhds
    simpa [F] using hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r, hr, ?_⟩
  intro z hz
  have hp : (c.coord 1 z, c.coord 2 z) ∈ Metric.ball (0 : ℝ × ℝ) r := by
    rw [← ball_prod_same]
    exact ⟨by simpa [Real.dist_eq, abs_lt] using hz.1,
      by simpa [Real.dist_eq, abs_lt] using hz.2⟩
  have h := hball hp
  change c 0 + c.coord 1 z • (c 1 - c 0) + c.coord 2 z • (c 2 - c 0) ∈ U at h
  rwa [gpw] at h
theorem tb9 (c : Qh (Fin 3) ℝ Plane) :
    closure {z | 0 < c.coord 1 z ∧ 0 < c.coord 2 z} =
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  rw [← n5A, kRn]
theorem tca (c : Qh (Fin 3) ℝ Plane) :
    closure {z | c.coord 1 z < 0 ∨ c.coord 2 z < 0} =
      {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
  have hs (i : Fin 3) (hi : i ≠ 0) : Function.Surjective (c.coord i) := by
    intro r
    exact ⟨AffineMap.lineMap (c 0) (c i) r, by
      simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hi]⟩
  have hcl (i : Fin 3) (hi : i ≠ 0) :
      closure {z | c.coord i z < 0} = {z | c.coord i z ≤ 0} := by
    change closure (c.coord i ⁻¹' Iio (0 : ℝ)) = c.coord i ⁻¹' Iic (0 : ℝ)
    rw [← ((c.coord i).isOpenMap (continuous_barycentric_coord c i) (hs i hi)).preimage_closure_eq_closure_preimage
      (continuous_barycentric_coord c i), closure_Iio]
  change closure ({z | c.coord 1 z < 0} ∪ {z | c.coord 2 z < 0}) = _
  rw [closure_union, hcl 1 (by decide), hcl 2 (by decide)]
  rfl
end
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem taR
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : S} (hq : q ∈ (T.bands p i).faces.carrier)
    (hl : q ∉ (T.bands p i).faces.akV)
    (hr : q ∉ (T.bands p i).faces.ajW)
    (a : T.decomposition.aGD T.chart T.cut T.graphs)
    (hR : a.1.1.1 = p.1.1) (ha : q ∈ (T.bands a.1 a.2).faces.carrier) :
    a = ⟨p, i⟩ := by
  by_cases he : a.1.1.2 = p.1.2
  · have hp : a.1 = p := Subtype.ext (Prod.ext hR he)
    rcases a with ⟨p', j⟩
    dsimp at hp
    subst p'
    by_cases hji : j = i
    · subst j
      rfl
    by_cases hnext : i.succ = j.castSucc
    · have j8 := T.rE_adjacent p i j hnext
      have hright := (T.bands p i).ho6 ((T.graphs p).aAR i).le
      simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply] at hright
      exact False.elim (hr (hright.symm ▸ j8 ▸ (show q ∈
        (T.bands p i).faces.carrier ∩ (T.bands p j).faces.carrier from ⟨hq, ha⟩)))
    by_cases aeH : j.succ = i.castSucc
    · have j8 := T.rE_adjacent p j i aeH
      have hleft := (T.bands p i).ho7 ((T.graphs p).aAR i).le
      simp only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply, ← aeH] at hleft
      exact False.elim (hl (hleft.symm ▸ j8 ▸ (show q ∈
        (T.bands p j).faces.carrier ∩ (T.bands p i).faces.carrier from ⟨ha, hq⟩)))
    have o8 : i.val + 1 < j.val ∨ j.val + 1 < i.val := by
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hn : i.val + 1 ≠ j.val := fun h => hnext (Fin.ext h)
      have hp : j.val + 1 ≠ i.val := fun h => aeH (Fin.ext h)
      omega
    exact False.elim ((Set.disjoint_left.mp (T.gpm
      ⟨p, i⟩ ⟨p, j⟩ (Or.inr ⟨rfl, o8⟩))) hq ha)
  · exact False.elim ((Set.disjoint_left.mp (T.gpm
      a ⟨p, i⟩ (Or.inl he))) ha hq)
omit [T2Space S] in
theorem goX (p : T.decomposition.aoB) :
    (T.bands p (T.graphs p).asn).faces.akV =
      (T.aRS p).be8 T.length := by
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    (T.graphs p).ceY, (T.graphs p).aJ7, (T.chains p).first,
    afO.aNz.be8,
    afO.ahk, Bool.false_eq_true, ite_false,
    OpenPartialHomeomorph.symm_symm] using
    (T.bands p (T.graphs p).asn).gpq
      ((T.graphs p).aAR (T.graphs p).asn).le
omit [T2Space S] in
theorem hog (p : T.decomposition.aoB) :
    (T.bands p (T.graphs p).asR).faces.ajW =
      (T.aRT p).be8 T.length := by
  simpa only [Prod.eta, ContinuousLinearEquiv.symm_apply_apply,
    (T.graphs p).b9r, (T.graphs p).aId, (T.chains p).last,
    afO.aNz.be8,
    afO.ahk, ite_true,
    OpenPartialHomeomorph.symm_symm] using
    (T.bands p (T.graphs p).asR).gpr
      ((T.graphs p).aAR (T.graphs p).asR).le
omit [T2Space S] in
theorem taS
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : S} (hq : q ∈ (T.bands p i).faces.carrier)
    (hl : q ∉ (T.bands p i).faces.akV)
    (hr : q ∉ (T.bands p i).faces.ajW) :
    q ∉ T.decomposition.aYG T.caps T.region p.1.1 := by
  intro hc
  have h := T.rE_caps p i ▸ (show q ∈ (T.bands p i).faces.carrier ∩
    T.decomposition.aYG T.caps T.region p.1.1 from ⟨hq, hc⟩)
  rcases h with h | h
  · split_ifs at h with hi
    · subst i
      exact hl (T.goX p ▸ h)
    · exact h
  · split_ifs at h with hi
    · subst i
      exact hr (T.hog p ▸ h)
    · exact h
theorem n4E
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : S} (hq : q ∈ (T.bands p i).faces.carrier)
    (hl : q ∉ (T.bands p i).faces.akV)
    (hr : q ∉ (T.bands p i).faces.ajW) :
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region p.1.1 =ᶠ[𝓝 q] (T.bands p i).faces.carrier := by
  let I := {a : T.decomposition.aGD T.chart T.cut T.graphs //
    a.1.1.1 = p.1.1}
  have hb : ∀ᶠ z in 𝓝 q, ∀ a : I, a.1 ≠ ⟨p, i⟩ →
      z ∉ (T.bands a.1.1 a.1.2).faces.carrier := by
    apply Filter.eventually_all.mpr
    intro a
    by_cases ha : a.1 = ⟨p, i⟩
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h ha))
    · have hn : q ∉ (T.bands a.1.1 a.1.2).faces.carrier := fun h =>
        ha (T.taR p i hq hl hr a.1 a.2 h)
      filter_upwards [(T.bands a.1.1 a.1.2).faces.aoL.isOpen_compl.mem_nhds hn]
        with z hz
      exact fun _ => hz
  have hc := (T.decomposition.jlM T.caps T.region p.1.1).isClosed.isOpen_compl.mem_nhds
    (T.taS p i hq hl hr)
  filter_upwards [hb, hc] with z hz hzc
  apply propext
  change (z ∈ T.decomposition.aYG T.caps T.region p.1.1 ∪
    T.decomposition.eoO T.chart T.cut T.graphs T.chains T.bands p.1.1) ↔ _
  rw [mem_union, or_iff_right hzc]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    have he : a.1 = ⟨p, i⟩ := by_contra (fun hn => hz a hn ha)
    have he' := congrArg (fun b : T.decomposition.aGD T.chart T.cut T.graphs =>
      (T.bands b.1 b.2).faces.carrier) he
    exact he' ▸ ha
  · intro h
    exact mem_iUnion.mpr ⟨⟨⟨p, i⟩, rfl⟩, h⟩
theorem n34
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {q : Plane} (hqs : q ∈ (chartAt Plane (T.chart p.1.1 : S)).target)
    (hq : (chartAt Plane (T.chart p.1.1 : S)).symm q ∈ (T.bands p i).faces.carrier)
    (hl : (chartAt Plane (T.chart p.1.1 : S)).symm q ∉ (T.bands p i).faces.akV)
    (hr : (chartAt Plane (T.chart p.1.1 : S)).symm q ∉ (T.bands p i).faces.ajW) :
    (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹'
      T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
        T.caps T.region p.1.1 =ᶠ[𝓝 q]
      (chartAt Plane (T.chart p.1.1 : S)).symm ⁻¹' (T.bands p i).faces.carrier :=
  (T.n4E p i hq hl hr).comp_tendsto
    ((chartAt Plane (T.chart p.1.1 : S)).symm.continuousAt hqs)
omit [T2Space S] in
theorem kQT
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Icc 0 ((T.bands p i).faces.height t)) :
    ((T.graphs p).piece i).strip ((T.chains p).atz i) (t, z) ∉
        (T.bands p i).faces.akV ∧
      ((T.graphs p).piece i).strip ((T.chains p).atz i) (t, z) ∉
        (T.bands p i).faces.ajW := by
  have hts : (t, z) ∈ (((T.graphs p).piece i).strip ((T.chains p).atz i)).source :=
    (T.bands p i).hp6 ⟨⟨ht.1.le, ht.2.le⟩, hz⟩
  constructor
  · intro h
    rw [← (T.bands p i).faces.cGN] at h
    obtain ⟨w, hw, he⟩ := h
    dsimp only at he
    rw [(T.bands p i).bLe] at he
    have hws : (0, w) ∈ (((T.graphs p).piece i).strip ((T.chains p).atz i)).source :=
      (T.bands p i).hp6 ⟨by simp, hw⟩
    have heq := (((T.graphs p).piece i).strip ((T.chains p).atz i)).injOn hws hts he
    exact ht.1.ne (congrArg Prod.fst heq)
  · intro h
    rw [← (T.bands p i).faces.cyZ] at h
    obtain ⟨w, hw, he⟩ := h
    dsimp only at he
    rw [(T.bands p i).bLe] at he
    have hws : (1, w) ∈ (((T.graphs p).piece i).strip ((T.chains p).atz i)).source :=
      (T.bands p i).hp6 ⟨by simp, hw⟩
    have heq := (((T.graphs p).piece i).strip ((T.chains p).atz i)).injOn hws hts he
    exact ht.2.ne (congrArg Prod.fst heq).symm
theorem taT
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {t z : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Icc 0 ((T.bands p i).faces.height t)) :
    T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region p.1.1 =ᶠ[𝓝 (((T.graphs p).piece i).strip
        ((T.chains p).atz i) (t, z))] (T.bands p i).faces.carrier := by
  have hn := T.kQT p i ht hz
  apply T.n4E p i _ hn.1 hn.2
  rw [(T.bands p i).c8o]
  exact mem_image_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, hz⟩
omit [T2Space S] in
theorem gpg
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : 0 < z) (hzh : z ≤ (T.bands p i).faces.height t) :
    ((T.graphs p).piece i).strip ((T.chains p).atz i) (t, z) ∈
      connectedComponentIn (acU T.decomposition.centers
        T.decomposition.radius)ᶜ p.1.1 := by
  have o7 : ((T.graphs p).piece i).strip ((T.chains p).atz i) (t, z) ∈
      (T.bands p i).faces.carrier := by
    rw [(T.bands p i).c8o]
    exact mem_image_of_mem _ ⟨ht, hz.le, hzh⟩
  apply T.decomposition.d4r p.1.1
    ⟨T.rE_regions p i o7, ?_⟩
  intro hK
  have hbase := T.rE_boundary p i ▸ (show
    ((T.graphs p).piece i).strip ((T.chains p).atz i) (t, z) ∈
      (T.bands p i).faces.carrier ∩ acU T.decomposition.centers
        T.decomposition.radius from ⟨o7, hK⟩)
  rw [← ((T.graphs p).piece i).gps ((T.chains p).atz i)
    ((T.graphs p).aAR i)] at hbase
  obtain ⟨s, hs, he⟩ := hbase
  have hts := (T.bands p i).hp6 (show
    (t, z) ∈ {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧
      0 ≤ q.2 ∧ q.2 ≤ (T.bands p i).faces.height q.1} from ⟨ht, hz.le, hzh⟩)
  have hss := ((T.graphs p).piece i).kQ2 ((T.chains p).atz i)
    ((T.graphs p).aAR i) hs
  have heq := (((T.graphs p).piece i).strip ((T.chains p).atz i)).injOn hss hts he
  exact hz.ne (congrArg Prod.snd heq)
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem kQF (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (q : S)
    (hq : afF g (chartAt Plane (T.chart R : S)).symm
      (T.refined.mesh R) q ≠ 0) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q) =
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refined.mesh R) q := by
  obtain ⟨u, v, hv, heq⟩ := s8q
    g (T.refined.mesh R) (chartAt Plane (T.chart R : S)).symm q hq
  rw [← heq]
  exact T.s8r g R u v hv
omit [T2Space S] in
theorem jlj
    (R : T.decomposition.regions) (b : Qh (Fin 3) ℝ Plane)
    (first : List (Plane →ᵃ[ℝ] ℝ)) (l : Plane →ᵃ[ℝ] ℝ)
    (aRR : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ l = a • k) :
    ((vE.single b b.ind).ac7
      (first ++ T.decomposition.bgW T.chart T.cut T.graphs
        T.chains T.bands T.caps T.region R)).aFJ l := by
  obtain ⟨k, hk, a, _, rfl⟩ := aRR
  exact jlk _ k
    ((vE.single b b.ind).dNG _
      (List.mem_append_right _ hk)) a
omit [T2Space S] in
theorem s8s (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (c : Qh (Fin 3) ℝ Plane)
    (h1 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k)
    (h2 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k)
    (hq : c 0 ∈ (T.refined.mesh R).tobzA.support)
    (hlocal : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    afF g (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R)
      ((chartAt Plane (T.chart R : S)).symm (c 0)) =
      g.agT ((chartAt Plane (T.chart R : S)).symm (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 2 - c 0)) := by
  obtain ⟨b, first, P, heq, lU⟩ := T.hoG R
  have hsource : (T.ce1 R).tobzA.support ⊆ (chartAt Plane (T.chart R : S)).target := by
    rw [← T.refined.support R]
    exact T.refined.source R
  rw [T.refined.support R] at hq hlocal
  rw [heq] at hsource hq hlocal lU
  rw [T.refined.bxF R, heq]
  exact n3k g
    (chartAt Plane (T.chart R : S)).symm b c first _ P
    (T.jlj R b first _ h1)
    (T.jlj R b first _ h2)
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) hsource hq (lU hq) hlocal
omit [T2Space S] in
theorem s8t (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (c : Qh (Fin 3) ℝ Plane)
    (h1 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k)
    (h2 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k)
    (hq : c 0 ∈ (T.refined.mesh R).tobzA.support)
    (hlocal : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})ᶜ) :
    afF g (chartAt Plane (T.chart R : S)).symm (T.refined.mesh R)
      ((chartAt Plane (T.chart R : S)).symm (c 0)) =
      2 * Real.pi - g.agT ((chartAt Plane (T.chart R : S)).symm (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 2 - c 0)) := by
  obtain ⟨b, first, P, heq, lU⟩ := T.hoG R
  have hsource : (T.ce1 R).tobzA.support ⊆ (chartAt Plane (T.chart R : S)).target := by
    rw [← T.refined.support R]
    exact T.refined.source R
  rw [T.refined.support R] at hq hlocal
  rw [heq] at hsource hq hlocal lU
  rw [T.refined.bxF R, heq]
  exact s8u g
    (chartAt Plane (T.chart R : S)).symm b c first _ P
    (T.jlj R b first _ h1)
    (T.jlj R b first _ h2)
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) hsource hq (lU hq) hlocal
omit [T2Space S] in
theorem go9 (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (c : Qh (Fin 3) ℝ Plane)
    (h1 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k)
    (h2 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k)
    (hq : c 0 ∈ (T.refined.mesh R).tobzA.support)
    (hlocal : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z}) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) ((chartAt Plane (T.chart R : S)).symm (c 0))) =
      g.agT ((chartAt Plane (T.chart R : S)).symm (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 2 - c 0)) := by
  have h := T.s8s g R c h1 h2 hq hlocal
  have ha := n3l g (chartAt Plane (T.chart R : S)).symm c
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) (T.refined.source R hq)
  rw [T.kQF g R _ (by rw [h]; exact ne_of_gt ha.1)]
  exact h
omit [T2Space S] in
theorem jll (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions) (c : Qh (Fin 3) ℝ Plane)
    (h1 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 1 = a • k)
    (h2 : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ c.coord 2 = a • k)
    (hq : c 0 ∈ (T.refined.mesh R).tobzA.support)
    (hlocal : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 (c 0)]
      (interior {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z})ᶜ) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) ((chartAt Plane (T.chart R : S)).symm (c 0))) =
      2 * Real.pi - g.agT ((chartAt Plane (T.chart R : S)).symm (c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 1 - c 0))
        ((mfderiv (𝓡 2) (𝓡 2) (chartAt Plane (T.chart R : S)).symm (c 0)) (c 2 - c 0)) := by
  have h := T.s8t g R c h1 h2 hq hlocal
  have ha := n3l g (chartAt Plane (T.chart R : S)).symm c
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) (T.refined.source R hq)
  rw [T.kQF g R _ (by rw [h]; linarith [Real.pi_pos, ha.2])]
  exact h
omit [T2Space S] in
theorem s8v (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hzq : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (hnew : ∀ t : (T.refined.mesh R).Triangle, z ∉ range (acE (T.refined.mesh R) t)) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q.1) =
      if z ∈ interior (T.refined.mesh R).tobzA.support then 2 * Real.pi else Real.pi := by
  have heq (t : (T.refined.mesh R).Triangle) : T.refinement.mesh (.inr (.inr ⟨R, t⟩)) =
      (vE.single (acE (T.refined.mesh R) t)
        (acE (T.refined.mesh R) t).ind).ac7
          (T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inr ⟨R, t⟩))).bxF
  simp_rw [heq]
  rw [← hzq]
  apply n3m g (chartAt Plane (T.chart R : S)).symm
    (T.refined.mesh R) (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) (T.refined.source R) _ hz hnew
  intro t ht
  have hw := T.n3n R q hzq t ht
  rw [heq t] at hw
  exact hw
omit [T2Space S] in
theorem goW (g : RiemannianMetric 2 S)
    (R : T.decomposition.regions)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    {z : Plane} (hzq : (chartAt Plane (T.chart R : S)).symm z = q.1)
    (hz : z ∈ (T.refined.mesh R).tobzA.support)
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    (aRR : ∃ k ∈ T.decomposition.bgW T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region R, ∃ a : ℝ, a ≠ 0 ∧ l = a • k)
    (hlz : l z = 0)
    (hlocal : (T.refined.mesh R).tobzA.support =ᶠ[𝓝 z] {w | 0 ≤ l w}) :
    (∑ t : (T.refined.mesh R).Triangle,
      afF g (chartAt Plane (T.chart R : S)).symm
        (T.refinement.mesh (.inr (.inr ⟨R, t⟩))) q.1) = Real.pi := by
  by_cases hold : ∃ t : (T.refined.mesh R).Triangle, z ∈ range (acE (T.refined.mesh R) t)
  · obtain ⟨t, ht⟩ := hold
    rw [aJD] at ht
    obtain ⟨v, hv, hpos⟩ := ht
    have h := T.s8w g R l hl aRR t v hv
      (hpos.symm ▸ hlz) (hpos.symm ▸ hlocal)
    rw [hpos, hzq] at h
    rw [T.kQF g R _ (by rw [h]; exact Real.pi_ne_zero)]
    exact h
  · rw [T.s8v g R q hzq hz (fun t ht => hold ⟨t, ht⟩)]
    rw [if_neg]
    intro hzi
    have hli := hlocal.mem_interior_iff.mp hzi
    rw [kQG l hl] at hli
    exact (ne_of_gt hli) hlz
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qc S] [T2Space S]
  [ChartedSpace Plane S] [IsManifold (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem taO {q : S}
    (hcap : ∀ p s, q ∉ ((T.caps p).face s).carrier)
    (sW : ∀ p i, q ∉ (T.bands p i).faces.carrier)
    (R : T.decomposition.regions) :
    q ∉ T.decomposition.aZu T.chart T.cut T.graphs T.chains T.bands
      T.caps T.region R := by
  rintro (hc | hb)
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hc
    exact hcap a.1.1 a.1.2 ha
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
    exact sW a.1.1 a.1.2 ha
theorem taP (q : S)
    (hcap : ∀ p s, q ∉ ((T.caps p).face s).carrier)
    (sW : ∀ p i, q ∉ (T.bands p i).faces.carrier) :
    ∃ R : T.decomposition.regions, q ∈ (chartAt Plane (T.chart R : S)).symm ''
      interior (T.refined.mesh R).tobzA.support := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace Plane S
  have hcover : q ∈ ⋃ R ∈ T.decomposition.regions, closure (connectedComponentIn
      (acU T.decomposition.centers T.decomposition.radius)ᶜ R) := by
    rw [T.decomposition.hoF]
    trivial
  obtain ⟨R, hR, hRq⟩ := mem_iUnion₂.mp hcover
  let r : T.decomposition.regions := ⟨R, hR⟩
  have hnot := T.taO hcap sW r
  rw [T.refined.cover r] at hRq
  have lP := hRq.resolve_left hnot
  have hreg := T.refined.cYP r lP
  have hopen : IsOpen (connectedComponentIn (acU
      T.decomposition.centers T.decomposition.radius)ᶜ r) :=
    (d4p T.decomposition.centers T.decomposition.radius).isOpen_compl.connectedComponentIn
  have hclosed : IsClosed (T.decomposition.aZu T.chart T.cut T.graphs
      T.chains T.bands T.caps T.region r) := by
    apply IsClosed.union
    · exact isClosed_iUnion_of_finite fun a => ((T.caps a.1.1).face a.1.2).aoL
    · exact isClosed_iUnion_of_finite fun a => (T.bands a.1.1 a.1.2).faces.aoL
  have hint : q ∈ interior ((chartAt Plane (T.chart r : S)).symm ''
      (T.refined.mesh r).tobzA.support) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hopen.mem_nhds hreg, hclosed.isOpen_compl.mem_nhds hnot] with z hz hn
    exact ((T.refined.cover r) ▸ subset_closure hz).resolve_left hn
  refine ⟨r, ?_⟩
  rwa [gpp _ (T.refined.source r)] at hint
set_option maxHeartbeats 800000 in
theorem s8E (g : RiemannianMetric 2 S)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hcap : ∀ p s, q.1 ∉ ((T.caps p).face s).carrier)
    (sW : ∀ p i, q.1 ∉ (T.bands p i).faces.carrier) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  obtain ⟨R, hR⟩ := T.taP q.1 hcap sW
  exact T.taQ g R q hR
end PoincareMT.Topology.Surface.awe
end
end
section
open Set
open scoped Manifold ContDiff
universe u v w
namespace Diffeomorph
variable {E : Type u} [Qd E] [Qe ℝ E]
  [CompleteSpace E] {H : Type v} [Qc H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {K : Type w} [Qc K] [ChartedSpace H K]
  [IsManifold I ∞ K] [CompactSpace K]
theorem adcJ
    (g0 g1 : K × ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hg0 : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g0
      (univ ×ˢ Ioo (-r) r))
    (hg1 : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g1
      (univ ×ˢ Ioo (1 - r) (1 + r)))
    (hzero : ∀ q : K, g0 (q, 0) = 0)
    (hone : ∀ q : K, g1 (q, 1) = 1)
    (hd0 : ∀ q : K, ∀ s ∈ Ioo (-r) r,
      0 < deriv (fun t : ℝ => g0 (q, t)) s)
    (hd1 : ∀ q : K, ∀ s ∈ Ioo (1 - r) (1 + r),
      0 < deriv (fun t : ℝ => g1 (q, t)) s) :
    ∃ (delta : ℝ)
      (D : Ql (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (K × ℝ) (K × ℝ) ∞),
      0 < delta ∧ delta < r ∧ delta < 1 / 8 ∧
      (∀ z : K × ℝ, (D z).1 = z.1 ∧ (D.symm z).1 = z.1) ∧
      (∀ q : K, D (q, 0) = (q, 0) ∧ D (q, 1) = (q, 1)) ∧
      (∀ q : K, ∀ s : ℝ,
        0 < deriv (fun t : ℝ => (D (q, t)).2) s) ∧
      EqOn (fun z : K × ℝ => (D z).2) g0
        (univ ×ˢ Ioo (-delta) delta) ∧
      EqOn (fun z : K × ℝ => (D z).2) g1
        (univ ×ˢ Ioo (1 - delta) (1 + delta)) ∧
      D '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      D ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      D '' (univ ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Ioo (0 : ℝ) 1 ∧
      D ⁻¹' (univ ×ˢ Ioo (0 : ℝ) 1) = univ ×ˢ Ioo (0 : ℝ) 1 := by
  classical
  have huniform (G : K × ℝ → ℝ) (c v : ℝ)
      (hG : ContinuousOn G (univ ×ˢ Ioo (c - r) (c + r)))
      (hc : ∀ q : K, G (q, c) = v) :
      ∃ a : ℝ, 0 < a ∧ ∀ (q : K) (s : ℝ), |s - c| < a →
        G (q, s) ∈ Ioo (v - 1 / 4) (v + 1 / 4) := by
    let O : Set (K × ℝ) :=
      (univ ×ˢ Ioo (c - r) (c + r)) ∩ G ⁻¹' Ioo (v - 1 / 4) (v + 1 / 4)
    have hO : IsOpen O :=
      hG.isOpen_inter_preimage (isOpen_univ.prod isOpen_Ioo) isOpen_Ioo
    have sO : (univ : Set K) ×ˢ {c} ⊆ O := by
      rintro ⟨q, s⟩ ⟨_, hs⟩
      have hsc : s = c := mem_singleton_iff.mp hs
      subst s
      refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
      · constructor <;> linarith
      · change v - 1 / 4 < G (q, c) ∧ G (q, c) < v + 1 / 4
        rw [hc q]
        constructor <;> linarith
    obtain ⟨U, V, _, hV, hKU, hcV, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hO sO
    have keW : c ∈ V := hcV (mem_singleton c)
    obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds keW)
    refine ⟨a, ha, ?_⟩
    intro q s hs
    exact (hUV ⟨hKU (mem_univ q), hball (by simpa [Real.dist_eq] using hs)⟩).2
  obtain ⟨a0, ha0, aYE⟩ :=
    huniform g0 0 0 (by simpa using hg0.continuousOn) hzero
  obtain ⟨a1, ha1, bIo⟩ := huniform g1 1 1 hg1.continuousOn hone
  have hmin : 0 < min (a0 / 4) (min (a1 / 4) (min (r / 4) (1 / 8 : ℝ))) := by
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  obtain ⟨d, hd, aZL⟩ := exists_between hmin
  have hda0 : 4 * d < a0 := by
    have h := (lt_min_iff.mp aZL).1
    linarith
  have hda1 : 4 * d < a1 := by
    have h := (lt_min_iff.mp (lt_min_iff.mp aZL).2).1
    linarith
  have hdr : 4 * d < r := by
    have h := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp aZL).2).2).1
    linarith
  have afCm : d < 1 / 8 :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp aZL).2).2).2
  let weight : ℝ → ℝ := fun s => Real.smoothTransition ((s - d) / d)
  let line : ℝ → ℝ := fun s => 3 / 8 + s / 4
  let aSQ : (K × ℝ → ℝ) → K × ℝ → ℝ := fun G z =>
    (1 - weight z.2) * G z + weight z.2 * line z.2
  have hws : Qp ℝ ∞ weight :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d)
  have hls : Qp ℝ ∞ line := contDiff_const.add (contDiff_id.div_const 4)
  have hwd : ∀ s : ℝ, 0 ≤ deriv weight s := by
    have hm : Monotone weight := by
      intro s t hst
      exact Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right hst d) hd.le)
    exact fun _ => hm.deriv_nonneg
  have hwb (s : ℝ) : weight s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ara (s : ℝ) (hs : s ≤ d) : weight s = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hd.le)
  have cl4 (s : ℝ) (hs : 2 * d ≤ s) : weight s = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))
  have hld (s : ℝ) : Qm line (1 / 4) s := by
    simpa only [line, one_div] using!
      ((hasDerivAt_id s).div_const 4).const_add (3 / 8)
  have hleft (G : K × ℝ → ℝ) (z : K × ℝ) (hz : z.2 ≤ d) : aSQ G z = G z := by
    simp only [aSQ, ara z.2 hz, sub_zero, one_mul, zero_mul, add_zero]
  have hright (G : K × ℝ → ℝ) (z : K × ℝ) (hz : 2 * d ≤ z.2) :
      aSQ G z = line z.2 := by
    simp only [aSQ, cl4 z.2 hz, sub_self, zero_mul, one_mul, zero_add]
  have hwm : Qj (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : K × ℝ => weight z.2) := hws.comp_contMDiff contMDiff_snd
  have hlm : Qj (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : K × ℝ => line z.2) := hls.comp_contMDiff contMDiff_snd
  have bVT (G : K × ℝ → ℝ)
      (hGs : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G
        (univ ×ˢ Ioo (-r) r))
      (hGp : ∀ q : K, ∀ s ∈ Ioo (-r) r,
        0 < deriv (fun t : ℝ => G (q, t)) s)
      (hGb : ∀ q : K, ∀ s ∈ Ioo (-d) (3 * d), G (q, s) < 1 / 4) :
      Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (aSQ G)
          (univ ×ˢ Ioi (-d)) ∧
        ∀ q : K, ∀ s ∈ Ioi (-d), 0 < deriv (fun t : ℝ => aSQ G (q, t)) s := by
    have hdom : univ ×ˢ Ioo (-d) (3 * d) ⊆ (univ : Set K) ×ˢ Ioo (-r) r := by
      intro z hz
      exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have cQ : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (aSQ G)
        (univ ×ˢ Ioo (-d) (3 * d)) :=
      ((contMDiff_const.sub hwm).contMDiffOn.mul (hGs.mono hdom)).add
        (hwm.mul hlm).contMDiffOn
    refine ⟨?_, ?_⟩
    · intro z hz
      by_cases hs : z.2 < 3 * d
      · exact (cQ.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, hz.2, hs⟩)).contMDiffWithinAt
      · have htwo : 2 * d < z.2 := by linarith
        apply (hlm.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds htwo] with y hy
        exact hright G y hy.le
    · intro q s hs
      change -d < s at hs
      by_cases htwo : 2 * d < s
      · have hder : Qm (fun t : ℝ => aSQ G (q, t)) (1 / 4) s := by
          apply (hld s).congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds htwo] with t ht
          exact hright G (q, t) ht.le
        rw [hder.deriv]
        norm_num
      · have g0Z : s ∈ Ioo (-r) r := by
          constructor <;> linarith [le_of_not_gt htwo]
        have hp := hGp q s g0Z
        have cCG := (differentiableAt_of_deriv_ne_zero (ne_of_gt hp)).hasDerivAt
        have gK2 := (hws.differentiable (by simp) s).hasDerivAt
        have oA : deriv (fun t : ℝ => aSQ G (q, t)) s =
            (1 - weight s) * deriv (fun t : ℝ => G (q, t)) s + weight s / 4 +
              deriv weight s * (line s - G (q, s)) := by
          have h := (((hasDerivAt_const s 1).sub gK2).mul cCG).add
            (gK2.mul (hld s))
          have h' : Qm (fun t : ℝ => aSQ G (q, t))
              ((0 - deriv weight s) * G (q, s) +
                (1 - weight s) * deriv (fun t : ℝ => G (q, t)) s +
                (deriv weight s * line s + weight s * (1 / 4))) s := by
            simpa only [aSQ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] using! h
          rw [h'.deriv]
          ring
        have o8 : 0 < line s - G (q, s) := by
          have hb := hGb q s ⟨hs, by linarith [le_of_not_gt htwo]⟩
          dsimp only [line]
          linarith
        have hbase : 0 <
            (1 - weight s) * deriv (fun t : ℝ => G (q, t)) s + weight s / 4 := by
          rcases lt_or_eq_of_le (hwb s).2 with hlt | heq
          · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hp)
              (div_nonneg (hwb s).1 (by norm_num))
          · rw [heq]
            norm_num
        rw [oA]
        exact add_pos_of_pos_of_nonneg hbase (mul_nonneg (hwd s) o8.le)
  have hb0 (q : K) (s : ℝ) (hs : s ∈ Ioo (-d) (3 * d)) : g0 (q, s) < 1 / 4 := by
    have ha : |s - 0| < a0 := abs_lt.mpr (by constructor <;> linarith [hs.1, hs.2])
    simpa using (aYE q s ha).2
  let reflect : K × ℝ → K × ℝ := fun z => (z.1, 1 - z.2)
  let G1 : K × ℝ → ℝ := fun z => 1 - g1 (reflect z)
  have hrefl : Qj (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ reflect :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  have hG1s : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G1
      (univ ×ˢ Ioo (-r) r) := by
    apply contMDiffOn_const.sub (hg1.comp hrefl.contMDiffOn ?_)
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change 1 - r < 1 - z.2 ∧ 1 - z.2 < 1 + r
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hG1p (q : K) (s : ℝ) (hs : s ∈ Ioo (-r) r) :
      0 < deriv (fun t : ℝ => G1 (q, t)) s := by
    have ht : 1 - s ∈ Ioo (1 - r) (1 + r) := by
      constructor <;> linarith [hs.1, hs.2]
    have hp := hd1 q (1 - s) ht
    have hgd := (differentiableAt_of_deriv_ne_zero (ne_of_gt hp)).hasDerivAt
    have hrd := (hasDerivAt_const s 1).sub (hasDerivAt_id s)
    have h := (hasDerivAt_const s 1).sub (hgd.comp s hrd)
    have heq : deriv (fun t : ℝ => G1 (q, t)) s =
        deriv (fun t : ℝ => g1 (q, t)) (1 - s) := by
      have h' : Qm (fun t : ℝ => G1 (q, t))
          (deriv (fun t : ℝ => g1 (q, t)) (1 - s)) s := by
        simpa only [G1, reflect, Function.comp_apply, Pi.sub_apply,
          zero_sub, mul_neg_one, neg_neg] using! h
      exact h'.deriv
    rw [heq]
    exact hp
  have hG1b (q : K) (s : ℝ) (hs : s ∈ Ioo (-d) (3 * d)) : G1 (q, s) < 1 / 4 := by
    have ha : |(1 - s) - 1| < a1 := by
      rw [show (1 - s) - 1 = -s by ring, abs_neg]
      exact abs_lt.mpr (by constructor <;> linarith [hs.1, hs.2])
    have hb := (bIo q (1 - s) ha).1
    dsimp only [G1, reflect]
    linarith
  obtain ⟨hlo, hlop⟩ := bVT g0 hg0 hd0 hb0
  obtain ⟨hup, apz⟩ := bVT G1 hG1s hG1p hG1b
  let upper : K × ℝ → ℝ := fun z => 1 - aSQ G1 (reflect z)
  have hu : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ upper
      (univ ×ˢ Iio (1 + d)) := by
    apply contMDiffOn_const.sub (hup.comp hrefl.contMDiffOn ?_)
    intro z hz
    have hz' : z.2 < 1 + d := hz.2
    exact ⟨mem_univ _, by change -d < 1 - z.2; linarith⟩
  have adcO (q : K) (s : ℝ) (hs : s < 1 + d) :
      0 < deriv (fun t : ℝ => upper (q, t)) s := by
    have hp := apz q (1 - s) (by change -d < 1 - s; linarith)
    have hgd := (differentiableAt_of_deriv_ne_zero (ne_of_gt hp)).hasDerivAt
    have hrd := (hasDerivAt_const s 1).sub (hasDerivAt_id s)
    have h := (hasDerivAt_const s 1).sub (hgd.comp s hrd)
    have heq : deriv (fun t : ℝ => upper (q, t)) s =
        deriv (fun t : ℝ => aSQ G1 (q, t)) (1 - s) := by
      have h' : Qm (fun t : ℝ => upper (q, t))
          (deriv (fun t : ℝ => aSQ G1 (q, t)) (1 - s)) s := by
        simpa only [upper, reflect, Function.comp_apply, Pi.sub_apply,
          zero_sub, mul_neg_one, neg_neg] using! h
      exact h'.deriv
    rw [heq]
    exact hp
  have hflat (z : K × ℝ) (hz0 : 2 * d ≤ z.2) (hz1 : z.2 ≤ 1 - 2 * d) :
      aSQ g0 z = upper z := by
    rw [hright g0 z hz0]
    change line z.2 = 1 - aSQ G1 (z.1, 1 - z.2)
    rw [hright G1 (z.1, 1 - z.2) (by dsimp; linarith)]
    dsimp only [line]
    ring
  let h : K × ℝ → ℝ := fun z => if z.2 ≤ 1 / 2 then aSQ g0 z else upper z
  have ePf (z : K × ℝ) (hz : z.2 < 3 / 4) : h z = aSQ g0 z := by
    dsimp only [h]
    split_ifs with ht
    · rfl
    · exact (hflat z (by linarith) (by linarith)).symm
  have fq8 (z : K × ℝ) (hz : 1 / 4 < z.2) : h z = upper z := by
    dsimp only [h]
    split_ifs with ht
    · exact hflat z (by linarith) (by linarith)
    · rfl
  have hh : Qf (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h
      (univ ×ˢ Ioo (-d) (1 + d)) := by
    intro z hz
    by_cases ht : z.2 < 3 / 4
    · have hs := hlo.contMDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds
        ⟨mem_univ _, hz.2.1⟩)
      apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds ht] with y hy
      exact ePf y hy
    · have ht' : 1 / 4 < z.2 := by linarith
      have hs := hu.contMDiffAt ((isOpen_univ.prod isOpen_Iio).mem_nhds
        ⟨mem_univ _, hz.2.2⟩)
      apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht'] with y hy
      exact fq8 y hy
  have hhp (q : K) (s : ℝ) (hs : s ∈ Ioo (-d) (1 + d)) :
      0 < deriv (fun t : ℝ => h (q, t)) s := by
    by_cases ht : s < 3 / 4
    · have hp := hlop q s hs.1
      have hder := (differentiableAt_of_deriv_ne_zero (ne_of_gt hp)).hasDerivAt
      have dAi : Qm (fun t : ℝ => h (q, t))
          (deriv (fun t : ℝ => aSQ g0 (q, t)) s) s := by
        apply hder.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds ht] with t hts
        exact ePf (q, t) hts
      rw [dAi.deriv]
      exact hp
    · have ht' : 1 / 4 < s := by linarith
      have hp := adcO q s hs.2
      have hder := (differentiableAt_of_deriv_ne_zero (ne_of_gt hp)).hasDerivAt
      have dAi : Qm (fun t : ℝ => h (q, t))
          (deriv (fun t : ℝ => upper (q, t)) s) s := by
        apply hder.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds ht'] with t hts
        exact fq8 (q, t) hts
      rw [dAi.deriv]
      exact hp
  have rQV (z : K × ℝ) (hz : z.2 ≤ d) : h z = g0 z := by
    rw [ePf z (by linarith), hleft g0 z hz]
  have rQW (z : K × ℝ) (hz : 1 - d ≤ z.2) : h z = g1 z := by
    rw [fq8 z (by linarith)]
    change 1 - aSQ G1 (z.1, 1 - z.2) = g1 z
    rw [hleft G1 (z.1, 1 - z.2) (by dsimp; linarith)]
    simp only [G1, reflect, sub_sub_cancel, Prod.eta]
  have czH (q : K) : h (q, 0) = 0 := by
    rw [rQV (q, 0) hd.le, hzero q]
  have adcP (q : K) : h (q, 1) = 1 := by
    rw [rQW (q, 1) (by dsimp; linarith), hone q]
  have rQX : -d < -d / 2 := by linarith
  have o8 : -d / 2 < 1 + d / 2 := by linarith
  have rQY : 1 + d / 2 < 1 + d := by linarith
  obtain ⟨rho, j3n, _, hrange, hagree, dnH, adcQ, bQk⟩ :=
    Real.lmQ rQX o8 rQY
  obtain ⟨D, hD, hDi, hDp, hDa, _⟩ :=
    lmV (Diffeomorph.refl I K ∞) h
      rQX o8 rQY hh hhp rho j3n hrange hagree dnH adcQ bQk
  have fO (z : K × ℝ) : (D z).1 = z.1 ∧ (D.symm z).1 = z.1 := by
    constructor
    · simpa using congrArg Prod.fst (hD z)
    · simpa using (hDi z).1
  have ana (z : K × ℝ) (hz : z.2 ∈ Icc (-d / 2) (1 + d / 2)) :
      D z = (z.1, h z) := by simpa using (hDa z hz).1
  have nT (q : K) : D (q, 0) = (q, 0) ∧ D (q, 1) = (q, 1) := by
    constructor
    · rw [ana (q, 0) (by constructor <;> dsimp <;> linarith), czH q]
    · rw [ana (q, 1) (by constructor <;> dsimp <;> linarith), adcP q]
  have mo (q : K) (s : ℝ) : 0 < deriv (fun t : ℝ => (D (q, t)).2) s := by
    have heq : (fun t : ℝ => (D (q, t)).2) =
        (fun t : ℝ => h (q, rho t) + t - rho t) := by
      funext t
      exact congrArg Prod.snd (hD (q, t))
    rw [heq]
    exact hDp q s
  have hmono (q : K) : StrictMono (fun s : ℝ => (D (q, s)).2) :=
    strictMono_of_deriv_pos (mo q)
  have cP4 (q : K) : (D (q, 0)).2 = 0 := congrArg Prod.snd (nT q).1
  have i0f (q : K) : (D (q, 1)).2 = 1 := congrArg Prod.snd (nT q).2
  have hclosed (z : K × ℝ) :
      D z ∈ univ ×ˢ Icc (0 : ℝ) 1 ↔ z ∈ univ ×ˢ Icc (0 : ℝ) 1 := by
    rcases z with ⟨q, s⟩
    simpa only [mem_prod, mem_univ, true_and, mem_Icc, cP4, i0f] using
      and_congr ((hmono q).le_iff_le (a := 0) (b := s))
        ((hmono q).le_iff_le (a := s) (b := 1))
  have hopen (z : K × ℝ) :
      D z ∈ univ ×ˢ Ioo (0 : ℝ) 1 ↔ z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
    rcases z with ⟨q, s⟩
    simpa only [mem_prod, mem_univ, true_and, mem_Ioo, cP4, i0f] using
      and_congr ((hmono q).lt_iff_lt (a := 0) (b := s))
        ((hmono q).lt_iff_lt (a := s) (b := 1))
  have himage (S : Set ℝ) (hmem : ∀ z : K × ℝ, D z ∈ univ ×ˢ S ↔ z ∈ univ ×ˢ S) :
      D '' (univ ×ˢ S) = univ ×ˢ S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).2 hx
    · intro hz
      refine ⟨D.symm z, (hmem (D.symm z)).1 ?_, D.apply_symm_apply z⟩
      simpa using hz
  refine ⟨d / 2, D, by positivity, by linarith, by linarith, fO, nT,
    mo, ?_, ?_, himage _ hclosed, Set.ext hclosed, himage _ hopen, Set.ext hopen⟩
  · intro z hz
    change (D z).2 = g0 z
    rw [ana z (by constructor <;> linarith [hz.2.1, hz.2.2])]
    exact rQV z (by linarith [hz.2.2])
  · intro z hz
    change (D z).2 = g1 z
    rw [ana z (by constructor <;> linarith [hz.2.1, hz.2.2])]
    exact rQW z (by linarith [hz.2.1])
end Diffeomorph
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open Classical in
theorem aaz.eFl
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : aaz g epsilon) {a b : ℤ}
    (hshape : C.shape = ae6.finite a b) :
    let L := epsilon⁻¹
    let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
    let H : M → ℝ := fun x =>
      if x ∈ (C.b9 a).carrier then
        ((C.b9 a).dD x).2 else L
    ContinuousOn H U ∧
      (∀ x ∈ U, H x ∈ Ioc (-L) L) ∧
      (∀ t ∈ Ioo (-L) L,
        U ∩ H ⁻¹' {t} =
          range (fun q : aZ =>
            (C.b9 a).cO (q, t))) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := epsilon⁻¹
  let N := C.b9 a
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let F : M → ℝ := fun x =>
    if x ∈ N.carrier then (N.dD x).2 else L
  change ContinuousOn F U ∧ (∀ x ∈ U, F x ∈ Ioc (-L) L) ∧
    (∀ t ∈ Ioo (-L) L,
      U ∩ F ⁻¹' {t} = range (fun q : aZ => N.cO (q, t)))
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have he : N.epsilon = epsilon := C.aaX a ha
  have aqp : 0 < epsilon := he ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have aL7 (x : M) (hx : x ∈ N.carrier) :
      F x = (N.dD x).2 := by
    simp only [F, if_pos hx]
  have ayo (x : M) (hx : x ∉ N.carrier) : F x = L := by
    simp only [F, if_neg hx]
  have hbounds (x : M) : F x ∈ Ioc (-L) L := by
    by_cases hx : x ∈ N.carrier
    · rw [aL7 x hx]
      have hc := (N.aa3 x hx).2
      rw [he] at hc
      exact ⟨hc.1, hc.2.le⟩
    · rw [ayo x hx]
      exact ⟨by linarith, le_rfl⟩
  have hcont (x : M) (hx : x ∈ U) : ContinuousAt F x := by
    by_cases hxN : x ∈ N.carrier
    · have hc := N.afX.continuousOn.continuousAt
        (N.rO.mem_nhds hxN)
      apply hc.snd.congr_of_eventuallyEq
      filter_upwards [N.rO.mem_nhds hxN] with y hy
      exact aL7 y hy
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      have haj : a < j := by
        have hja : a ≤ j := ((aaD j).mp hj).1
        have hne : j ≠ a := by
          intro h
          apply hxN
          simpa only [h] using hxj
        omega
      obtain ⟨c, hc, hdisjoint⟩ :=
        C.bcp a ha j hj haj
      change Filter.Tendsto F (𝓝 x) (𝓝 (F x))
      rw [ayo x hxN]
      apply tendsto_order.mpr
      constructor
      · intro d hd
        let K := N.cO '' (univ ×ˢ Icc c d)
        have aB9 : IsClosed K := by
          apply (N.aOz ?_ ?_).isClosed
          · rw [he]
            exact hc.1
          · rw [he]
            exact hd
        have hKsub : K ⊆ N.carrier := by
          rintro y ⟨z, hz, rfl⟩
          apply N.acj
          refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [he]
          · exact hc.1.trans_le hz.2.1
          · exact hz.2.2.trans_lt hd
        have hxK : x ∉ K := fun h => hxN (hKsub h)
        filter_upwards [((C.b9 j).rO.inter
          aB9.isOpen_compl).mem_nhds ⟨hxj, hxK⟩] with y hy
        by_cases hyN : y ∈ N.carrier
        · rw [aL7 y hyN]
          have hcy : c ≤ (N.dD y).2 := by
            by_contra h
            have hyc : (N.dD y).2 < c := lt_of_not_ge h
            have bHz := (N.aa3 y hyN).2
            rw [he] at bHz
            exact (Set.disjoint_left.mp hdisjoint) hy.1 ⟨hyN, bHz.1, hyc⟩
          by_contra h
          exact hy.2 ⟨N.dD y,
            ⟨mem_univ _, hcy, le_of_not_gt h⟩, N.an7 hyN⟩
        · rw [ayo y hyN]
          exact hd
      · intro d hd
        exact Filter.Eventually.of_forall fun y => (hbounds y).2.trans_lt hd
  refine ⟨continuousOn_of_forall_continuousAt hcont, ?_, ?_⟩
  · intro x _
    exact hbounds x
  · intro t ht
    apply Set.Subset.antisymm
    · intro x hx
      have hFx : F x = t := hx.2
      have hxN : x ∈ N.carrier := by
        by_contra h
        rw [ayo x h] at hFx
        exact (ne_of_lt ht.2) hFx.symm
      have ju : (N.dD x).2 = t := by
        rw [← aL7 x hxN]
        exact hFx
      refine ⟨(N.dD x).1, ?_⟩
      have hz : ((N.dD x).1, t) = N.dD x := by
        apply Prod.ext
        · rfl
        · exact ju.symm
      change N.cO ((N.dD x).1, t) = x
      rw [hz]
      exact N.an7 hxN
    · rintro x ⟨q, rfl⟩
      have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [he]
        exact ht
      have hxN := N.acj (show (q, t) ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, htN⟩)
      refine ⟨mem_iUnion₂.mpr ⟨a, ha, hxN⟩, ?_⟩
      change F (N.cO (q, t)) = t
      rw [aL7 _ hxN, N.aon (q, t) htN]
theorem axp.adhv
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (H : axp g) (oL : H.X = Set.univ)
    (C : aaz g H.epsilon) {a b : ℤ}
    (hshape : C.shape = ae6.finite a b)
    (hsource : C.axq = H.vP)
    (aG2 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      closure ((C.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
          (C.b9 (i + 1)).carrier ∧
        closure ((C.b9 (i + 1)).region
          (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆ (C.b9 i).carrier)
    (q : aZ)
    (γ : Path
      ((C.b9 a).cO (q, -H.epsilon⁻¹ / 2))
      ((C.b9 a).cO (q, H.epsilon⁻¹ / 2)))
    (hγ : ∀ t, γ t ∉ (C.b9 a).lK) :
    let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
    ∃ N' : d9 g,
      N' ∈ C.axq ∧ N'.epsilon = H.epsilon ∧
      N'.center ∈ Set.range γ ∧ N'.center ∈ frontier U ∧
      N'.center ∉ U ∧
      N'.center ∈ closure ((C.b9 b).region 0 H.epsilon⁻¹) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := H.epsilon⁻¹
  let N := C.b9 a
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let F : M → ℝ := fun x =>
    if x ∈ N.carrier then (N.dD x).2 else L
  change ∃ N' : d9 g,
    N' ∈ C.axq ∧ N'.epsilon = H.epsilon ∧
    N'.center ∈ range γ ∧ N'.center ∈ frontier U ∧
    N'.center ∉ U ∧ N'.center ∈ closure ((C.b9 b).region 0 L)
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have he : N.epsilon = H.epsilon := C.aaX a ha
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have ju := C.eFl hshape
  change ContinuousOn F U ∧ (∀ x ∈ U, F x ∈ Ioc (-L) L) ∧
    (∀ t ∈ Ioo (-L) L,
      U ∩ F ⁻¹' {t} = range (fun r : aZ => N.cO (r, t)))
    at ju
  obtain ⟨hF, _, oW⟩ := ju
  have hUopen : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      N.cO (q, t) ∈ U ∧ F (N.cO (q, t)) = t := by
    have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [he]
      exact ht
    have hc := N.acj (show (q, t) ∈
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, htN⟩)
    refine ⟨mem_iUnion₂.mpr ⟨a, ha, hc⟩, ?_⟩
    simp only [F, if_pos hc, N.aon (q, t) htN]
  have aeB := hpoint (L / 2) (by constructor <;> linarith)
  have aec := hpoint (-L / 2) (by constructor <;> linarith)
  let V : Set M := U ∩ F ⁻¹' Ioi 0
  have hVopen : IsOpen V := hF.isOpen_inter_preimage hUopen isOpen_Ioi
  have nZ : (range γ ∩ V).Nonempty := by
    refine ⟨N.cO (q, L / 2), γ.target_mem_range, aeB.1, ?_⟩
    change 0 < F (N.cO (q, L / 2))
    rw [aeB.2]
    linarith
  have hnot : ¬ range γ ⊆ V := by
    intro h
    have hm : 0 < F (N.cO (q, -L / 2)) := (h γ.source_mem_range).2
    rw [aec.2] at hm
    linarith
  have alQ : ¬ closure V ∩ range γ ⊆ V := by
    intro hsub
    exact hnot ((isConnected_range γ.continuous).2.subset_of_closure_inter_subset
      hVopen nZ hsub)
  obtain ⟨y, hy, hyV⟩ := Set.not_subset.mp alQ
  have aoF : y ∉ U := by
    intro hyU
    have hnonneg : 0 ≤ F y := by
      by_contra h
      have hneg : F y < 0 := lt_of_not_ge h
      let W : Set M := U ∩ F ⁻¹' Iio 0
      have amu : IsOpen W := hF.isOpen_inter_preimage hUopen isOpen_Iio
      obtain ⟨z, hzW, hzV⟩ := mem_closure_iff.mp hy.1 W amu ⟨hyU, hneg⟩
      have bLR : F z < 0 := hzW.2
      have hzpos : 0 < F z := hzV.2
      exact lt_asymm bLR hzpos
    have hne : F y ≠ 0 := by
      intro hzero
      have hz := oW 0 (show (0 : ℝ) ∈ Ioo (-L) L by constructor <;> linarith)
      have hymem : y ∈ range (fun r : aZ => N.cO (r, 0)) := by
        rw [← hz]
        exact ⟨hyU, hzero⟩
      obtain ⟨r, hr⟩ := hymem
      have h0N : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := N.dRj
      have hc := N.acj (show (r, (0 : ℝ)) ∈
        univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, h0N⟩)
      have hs : N.cO (r, 0) ∈ N.lK := by
        apply (N.aDr _).mpr
        refine ⟨hc, ?_⟩
        rw [N.aon (r, 0) h0N]
      obtain ⟨t, ht⟩ := hy.2
      apply hγ t
      rw [ht, ← hr]
      exact hs
    have hpos : 0 < F y := by
      rcases lt_or_eq_of_le hnonneg with h | h
      · exact h
      · exact (hne h.symm).elim
    exact hyV ⟨hyU, hpos⟩
  have auv : y ∈ frontier U := by
    rw [hUopen.frontier_eq]
    exact ⟨closure_mono (show V ⊆ U from inter_subset_left) hy.1, aoF⟩
  have hout (i : ℤ) (hi : i ∈ C.shape.active) : y ∉ (C.b9 i).carrier := by
    intro h
    exact aoF (mem_iUnion₂.mpr ⟨i, hi, h⟩)
  have hcover : V ⊆ N.region 0 L ∪ ⋃ i ∈ Ioc a b, (C.b9 i).carrier := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · left
      have hpos : 0 < (N.dD x).2 := by
        have hxpos : 0 < F x := hx.2
        simpa only [F, if_pos hxN] using hxpos
      have hc := (N.aa3 x hxN).2
      rw [he] at hc
      exact ⟨hxN, hpos, hc.2⟩
    · right
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.1
      have hai := ((aaD i).mp hi).1
      have hib := ((aaD i).mp hi).2
      have hne : i ≠ a := by
        intro h
        apply hxN
        simpa only [h] using hxi
      exact mem_iUnion₂.mpr ⟨i, ⟨by omega, hib⟩, hxi⟩
  have caS := closure_mono hcover hy.1
  rw [closure_union, (Set.finite_Ioc a b).closure_biUnion] at caS
  have cRA : y ∈ closure ((C.b9 b).region 0 L) := by
    rcases caS with rSV | adhw
    · by_cases hab' : a = b
      · simpa only [N, hab'] using rSV
      · have hnext : a + 1 ∈ C.shape.active :=
          (aaD _).mpr (by constructor <;> omega)
        let K := N.cO '' (univ ×ˢ Icc (0 : ℝ) (L / 2))
        have aB9 : IsClosed K := by
          apply (N.aOz ?_ ?_).isClosed
          · rw [he]
            change -L < 0
            linarith
          · rw [he]
            change L / 2 < L
            linarith
        have hKsub : K ⊆ N.carrier := by
          rintro x ⟨z, hz, rfl⟩
          apply N.acj
          refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [he]
          · change -L < z.2
            linarith [hz.2.1]
          · change z.2 < L
            linarith [hz.2.2]
        have adhx : N.region 0 L ⊆ K ∪ N.region (L / 2) L := by
          intro x hx
          by_cases hpos : L / 2 < (N.dD x).2
          · exact Or.inr ⟨hx.1, hpos, hx.2.2⟩
          · exact Or.inl ⟨N.dD x,
              ⟨mem_univ _, hx.2.1.le, le_of_not_gt hpos⟩,
              N.an7 hx.1⟩
        have aqU := closure_mono adhx rSV
        rw [closure_union, aB9.closure_eq] at aqU
        rcases aqU with hyK | hypos
        · exact (hout a ha (hKsub hyK)).elim
        · exact (hout (a + 1) hnext ((aG2 a ha hnext).1 hypos)).elim
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp adhw
      have afCp : a < i := hi.1
      have afCq : i ≤ b := hi.2
      have hia : i ∈ C.shape.active := (aaD i).mpr ⟨hi.1.le, hi.2⟩
      have hei : (C.b9 i).epsilon = H.epsilon := C.aaX i hia
      let K := (C.b9 i).cO '' (univ ×ˢ Icc (-L / 2) (L / 2))
      have aB9 : IsClosed K := by
        apply ((C.b9 i).aOz ?_ ?_).isClosed
        · rw [hei]
          change -L < -L / 2
          linarith
        · rw [hei]
          change L / 2 < L
          linarith
      have hKsub : K ⊆ (C.b9 i).carrier := by
        rintro x ⟨z, hz, rfl⟩
        apply (C.b9 i).acj
        refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [hei]
        · change -L < z.2
          linarith [hz.2.1]
        · change z.2 < L
          linarith [hz.2.2]
      have aiE : (C.b9 i).carrier ⊆
          K ∪ (C.b9 i).region (-L) (-L / 2) ∪ (C.b9 i).region (L / 2) L := by
        intro x hx
        have hc := ((C.b9 i).aa3 x hx).2
        rw [hei] at hc
        by_cases hneg : ((C.b9 i).dD x).2 < -L / 2
        · exact Or.inl (Or.inr ⟨hx, hc.1, hneg⟩)
        by_cases hpos : L / 2 < ((C.b9 i).dD x).2
        · exact Or.inr ⟨hx, hpos, hc.2⟩
        exact Or.inl (Or.inl ⟨(C.b9 i).dD x,
          ⟨mem_univ _, le_of_not_gt hneg, le_of_not_gt hpos⟩,
          (C.b9 i).an7 hx⟩)
      have aqU := closure_mono aiE hyi
      rw [closure_union, closure_union, aB9.closure_eq] at aqU
      rcases aqU with (hyK | bTc) | hypos
      · exact (hout i hia (hKsub hyK)).elim
      · have aeH : i - 1 ∈ C.shape.active :=
          (aaD _).mpr (by constructor <;> omega)
        have hnext : i - 1 + 1 ∈ C.shape.active := by simpa using hia
        have hsub := (aG2 (i - 1) aeH hnext).2
        exact (hout (i - 1) aeH (hsub (by simpa using bTc))).elim
      · have hib : i = b := by
          by_contra hne
          have hnext : i + 1 ∈ C.shape.active :=
            (aaD _).mpr (by constructor <;> omega)
          exact hout (i + 1) hnext ((aG2 i hia hnext).1 hypos)
        rw [hib] at hypos
        have hsub : (C.b9 b).region (L / 2) L ⊆ (C.b9 b).region 0 L := by
          intro x hx
          exact ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
        exact closure_mono hsub hypos
  obtain ⟨N', hN', hcenter⟩ := H.bCK y (by rw [oL]; exact mem_univ _)
  refine ⟨N', hsource.symm ▸ hN', H.aR8 N' hN', ?_, ?_, ?_, ?_⟩
  · simpa only [hcenter] using hy.2
  · simpa only [hcenter] using auv
  · simpa only [hcenter] using aoF
  · simpa only [hcenter] using cRA
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
theorem adgO (T : ℝ) (hT : 0 < T)
    (a b : ℝ) (_hab : a < b) (hlen : b < a + T) :
    ∃ e : Qb ℝ auS,
      e.source = Ioo a b ∧
      e.target = b3X T '' Ioo a b ∧
      (∀ s : ℝ, e s = b3X T s) ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 1) ∞ e e.source ∧
      Qf (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm e.target := by
  let : Fact (0 < T) := ⟨hT⟩
  obtain ⟨e0, adgP, _, he0⟩ :=
    AddCircle.adcd T a b hlen.le
  let J : Qg T ≃ₜ auS := i6j T hT.ne'
  let e := e0.trans J.toOpenPartialHomeomorph
  have hsource : e.source = Ioo a b := by
    simp only [e, OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, adgP]
  have yI (s : ℝ) : e s = b3X T s := by
    change J (e0 s) = b3X T s
    rw [he0]
    exact g09 T hT.ne' s
  have htarget : e.target = b3X T '' Ioo a b := by
    rw [← e.image_source_eq_target, hsource]
    exact congrArg (fun f : ℝ → auS => f '' Ioo a b) (funext yI)
  refine ⟨e, hsource, htarget, yI, ?_, ?_⟩
  · exact (addc T).contMDiffOn.congr (fun s _ => yI s)
  · intro z hz
    let t0 : ℝ := e.symm z
    have ht0 : t0 ∈ Ioo a b := hsource ▸ e.map_target hz
    obtain ⟨s, hs, hright⟩ := addd T hT.ne' z
    have jHL (y : auS) : b3X T (s y) = y := by
      simpa only [Function.comp_apply, id_eq] using congrFun hright y
    have adgQ : b3X T t0 = z :=
      (yI t0).symm.trans (e.right_inv hz)
    have alR : (t0 : Qg T) = (s z : Qg T) := by
      apply J.injective
      change i6j T hT.ne' (t0 : AddCircle T) =
        i6j T hT.ne' (s z : Qg T)
      rw [g09, g09]
      exact adgQ.trans (jHL z).symm
    have adgR : ((t0 - s z : ℝ) : Qg T) = 0 := by
      rw [AddCircle.coe_sub, alR, sub_self]
    let shifted : auS → ℝ := fun y => s y + (t0 - s z)
    have gv7 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ shifted z :=
      hs.add contMDiffAt_const
    have adgS (y : auS) : b3X T (shifted y) = y := by
      change b3X T (s y + (t0 - s z)) = y
      rw [← g09 T hT.ne', AddCircle.coe_add,
        adgR, add_zero, g09]
      exact jHL y
    have adgT : shifted z = t0 := by
      dsimp only [shifted]
      ring
    have iJ : ∀ᶠ y in 𝓝 z, shifted y ∈ Ioo a b := by
      apply gv7.continuousAt.preimage_mem_nhds
      rw [adgT]
      exact isOpen_Ioo.mem_nhds ht0
    have lbD : ∀ᶠ y in 𝓝 z, y ∈ e.target := e.open_target.mem_nhds hz
    have hagree : e.symm =ᶠ[𝓝 z] shifted := by
      filter_upwards [iJ, lbD] with y hy fnV
      apply e.injOn (e.map_target fnV) (hsource.symm ▸ hy)
      rw [e.right_inv fnV, yI, adgS]
    exact (gv7.congr_of_eventuallyEq hagree).contMDiffWithinAt
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
theorem adfN
    (v : vG) {aYs aJY : ℝ}
    (bMx : 0 < aYs) (dfd : 0 < aJY)
    (ad7 : 4 < aYs * aJY) :
    ∃ (B : E3 ≃ₗᵢ[ℝ] E3)
      (c0 c1 : Qb vG E3),
      (∀ x : E3, x ≠ 0 →
        aK0 (-v) ((aK0 v).symm x) =
          (4 / ‖x‖ ^ 2) • B x) ∧
      (c0 : vG → E3) = aK0 v ∧
      (c1 : vG → E3) = aK0 (-v) ∧
      (c0.symm : E3 → vG) = (aK0 v).symm ∧
      (c1.symm : E3 → vG) = (aK0 (-v)).symm ∧
      c0.source = (aK0 v).source ∩
        (aK0 v) ⁻¹' ball 0 aYs ∧
      c1.source = (aK0 (-v)).source ∩
        (aK0 (-v)) ⁻¹' ball 0 aJY ∧
      c0.target = ball 0 aYs ∧ c1.target = ball 0 aJY ∧
      c0.source ∪ c1.source = univ ∧
      Qf (𝓡 3) (𝓡 3) ∞ c0 c0.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ c1 c1.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ c0.symm c0.target ∧
      Qf (𝓡 3) (𝓡 3) ∞ c1.symm c1.target ∧
      (c0.symm.trans c1).source =
        {x : E3 | 4 / aJY < ‖x‖ ∧ ‖x‖ < aYs} ∧
      (∀ x ∈ (c0.symm.trans c1).source,
        c1 (c0.symm x) = (4 / ‖x‖ ^ 2) • B x) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨B, hB⟩ := adcY (n := 3) v
  change ∀ x : E3, x ≠ 0 →
    aK0 (-v) ((aK0 v).symm x) =
      (4 / ‖x‖ ^ 2) • B x at hB
  let s0 := aK0 v
  let s1 := aK0 (-v)
  let c0 := (s0.symm.restrOpen (ball 0 aYs) isOpen_ball).symm
  let c1 := (s1.symm.restrOpen (ball 0 aJY) isOpen_ball).symm
  have ht0 : c0.target = ball 0 aYs := by
    change s0.target ∩ ball 0 aYs = ball 0 aYs
    simp [s0]
  have ht1 : c1.target = ball 0 aJY := by
    change s1.target ∩ ball 0 aJY = ball 0 aJY
    simp [s1]
  have hvalid (x : E3) : s0.symm x ∈ s1.source ↔ x ≠ 0 := by
    have h := add4 v
    have hh : x ∈ (s0.symm.trans s1).source ↔ x ≠ 0 := by
      rw [h]
      simp
    simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      s0, c36, mem_inter_iff, mem_univ, true_and,
      mem_preimage] using hh
  have hnorm (x : E3) (hx : x ≠ 0) : ‖s1 (s0.symm x)‖ = 4 / ‖x‖ := by
    rw [hB x hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg _)), B.norm_map]
    field_simp [norm_ne_zero_iff.mpr hx]
  have hcover : c0.source ∪ c1.source = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p = v
    · right
      change p ∈ s1.source ∩ s1 ⁻¹' ball 0 aJY
      subst p
      have hz : s1 v = 0 := by
        simpa only [neg_neg] using gPm (-v)
      refine ⟨?_, ?_⟩
      · simpa only [s1, cUG, mem_compl_iff,
          mem_singleton_iff] using ne_neg_of_mem_unit_sphere ℝ v
      · simpa only [mem_preimage, hz, mem_ball, dist_self] using dfd
    · have hp0 : p ∈ s0.source := by
        simpa only [s0, cUG, mem_compl_iff,
          mem_singleton_iff] using hp
      by_cases hlt : ‖s0 p‖ < aYs
      · left
        exact ⟨hp0, by simpa only [OpenPartialHomeomorph.symm_symm,
          mem_preimage, mem_ball_zero_iff] using hlt⟩
      · right
        have hr : 0 < ‖s0 p‖ := bMx.trans_le (le_of_not_gt hlt)
        have hx : s0 p ≠ 0 := norm_pos_iff.mp hr
        have hp1 : p ∈ s1.source := by
          simpa only [s0.left_inv hp0] using (hvalid (s0 p)).2 hx
        refine ⟨hp1, ?_⟩
        change ‖s1 p - 0‖ < aJY
        rw [sub_zero, ← s0.left_inv hp0, hnorm (s0 p) hx]
        apply (div_lt_iff₀ hr).2
        nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt hlt) dfd.le]
  have adx : (c0.symm.trans c1).source =
      {x : E3 | 4 / aJY < ‖x‖ ∧ ‖x‖ < aYs} := by
    ext x
    change (x ∈ c0.target ∧ s0.symm x ∈ s1.source ∩ s1 ⁻¹' ball 0 aJY) ↔ _
    rw [ht0]
    simp only [mem_ball_zero_iff, mem_inter_iff, mem_preimage, hvalid, mem_ofPred_eq]
    constructor
    · rintro ⟨nqz, hx, i6J⟩
      rw [hnorm x hx] at i6J
      refine ⟨(div_lt_iff₀ dfd).2 ?_, nqz⟩
      have h := (div_lt_iff₀ (norm_pos_iff.mpr hx)).1 i6J
      nlinarith
    · rintro ⟨i6J, nqz⟩
      have hr : 0 < ‖x‖ := (div_pos (by norm_num) dfd).trans i6J
      have hx : x ≠ 0 := norm_pos_iff.mp hr
      refine ⟨nqz, hx, ?_⟩
      rw [hnorm x hx]
      apply (div_lt_iff₀ hr).2
      have h := (div_lt_iff₀ dfd).1 i6J
      nlinarith
  refine ⟨B, c0, c1, hB, rfl, rfl, rfl, rfl, rfl, rfl, ht0, ht1, hcover,
    ?_, ?_, ?_, ?_, adx, ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas
      (c37 v)).mono inter_subset_left
  · exact (contMDiffOn_of_mem_maximalAtlas
      (c37 (-v))).mono inter_subset_left
  · exact (contMDiffOn_symm_of_mem_maximalAtlas
      (c37 v)).mono inter_subset_left
  · exact (contMDiffOn_symm_of_mem_maximalAtlas
      (c37 (-v))).mono inter_subset_left
  · intro x hx
    rw [adx] at hx
    have hr : 0 < ‖x‖ := (div_pos (by norm_num) dfd).trans hx.1
    exact hB x (norm_pos_iff.mp hr)
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology IsManifold
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ
theorem rRd (p0 : vG) :
    IsLocalDiffeomorphOn (𝓡 3) 𝓘(ℝ, E3) ∞ (aK0 p0)
      (aK0 p0).source := by
  let e := aK0 p0
  have he := c37 p0
  let d : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, E3) vG E3 ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  intro x
  exact ⟨d, x.2, fun _ _ => rfl⟩
theorem rR4
    {p : akp} (p0 : vG) (hp0 : Quotient.mk' p0 = p)
    {a b : ℝ} {L : aZ × ℝ → vG}
    (hD : MapsTo L (univ ×ˢ Ioo a b) (aAL p))
    (hloc : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      L (univ ×ˢ Ioo a b))
    (hinj : InjOn L (univ ×ˢ Ioo a b)) :
    MapsTo L (univ ×ˢ Ioo a b) (aK0 p0).source ∧
    EqOn ((aK0 p0).symm ∘ aK0 p0 ∘ L)
      L (univ ×ˢ Ioo a b) ∧
    MapsTo (aK0 p0 ∘ L) (univ ×ˢ Ioo a b) ({0} : Set E3)ᶜ ∧
    IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
      (aK0 p0 ∘ L) (univ ×ˢ Ioo a b) ∧
    InjOn (aK0 p0 ∘ L) (univ ×ˢ Ioo a b) := by
  have hpair (z : aZ × ℝ) (hz : z ∈ univ ×ˢ Ioo a b) :
      L z ∈ ({p0, -p0} : Set vG)ᶜ := by
    rw [← i6q p0 hp0]
    exact hD hz
  have hsource : MapsTo L (univ ×ˢ Ioo a b) (aK0 p0).source := by
    intro z hz
    rw [cUG]
    change L z ≠ p0
    intro heq
    exact hpair z hz (by simp [heq])
  refine ⟨hsource, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (aK0 p0).left_inv (hsource hz)
  · intro z hz
    change aK0 p0 (L z) ≠ 0
    intro hzero
    have hanti : L z = -p0 := by
      calc
        L z = (aK0 p0).symm
            (aK0 p0 (L z)) :=
          ((aK0 p0).left_inv (hsource hz)).symm
        _ = (aK0 p0).symm 0 := congrArg _ hzero
        _ = -p0 := iJT p0
    exact hpair z hz (by simp [hanti])
  · intro z
    exact (hloc z).comp 𝓘(ℝ, E3) E3
      (rRd p0 ⟨L z.1, hsource z.2⟩)
  · intro z hz w hw heq
    exact hinj hz hw ((aK0 p0).injOn (hsource hz) (hsource hw) heq)
theorem adfj
    {p : akp} (p0 : vG) (hp0 : Quotient.mk' p0 = p)
    {a b : ℝ} {L : aZ × ℝ → vG}
    (hD : MapsTo L (univ ×ˢ Ioo a b) (aAL p))
    (hloc : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      L (univ ×ˢ Ioo a b))
    (hinj : InjOn L (univ ×ˢ Ioo a b))
    (t0 rho : ℝ) (jD : 0 < rho) (ha : a < t0 - rho) (hb : t0 + rho < b) :
    let Psi := fun z : aZ × ℝ =>
      aK0 p0 (L (z.1, t0 + rho * z.2))
    bIR Psi ∧
    IsClosedEmbedding (fun z : aZ × Icc (-1 : ℝ) 1 => Psi (z.1, z.2.1)) ∧
    ∀ z ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (aZ × ℝ)),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ Psi z := by
  let height : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toFun := fun u => t0 + rho * u
      invFun := fun t => (t - t0) / rho
      left_inv := by
        intro u
        field_simp [jD.ne']
        ring
      right_inv := by
        intro t
        field_simp [jD.ne']
        ring
      contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const rho).contMDiff }
  let A := (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr height
  let Psi := fun z : aZ × ℝ =>
    aK0 p0 (L (z.1, t0 + rho * z.2))
  obtain ⟨_, _, _, adfk, edI⟩ :=
    rR4 p0 hp0 hD hloc hinj
  have bcg : MapsTo A (univ ×ˢ Icc (-1 : ℝ) 1) (univ ×ˢ Ioo a b) := by
    intro z hz
    change (z.1, t0 + rho * z.2) ∈ univ ×ˢ Ioo a b
    have hlo := mul_le_mul_of_nonneg_left hz.2.1 jD.le
    have hhi := mul_le_mul_of_nonneg_left hz.2.2 jD.le
    exact ⟨mem_univ _, by nlinarith, by nlinarith⟩
  have nqd (z : aZ × ℝ) (hz : z ∈ univ ×ˢ Icc (-1 : ℝ) 1) :
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ Psi z :=
    (A.isLocalDiffeomorph z).comp 𝓘(ℝ, E3) E3 (adfk ⟨A z, bcg hz⟩)
  have rR5 : InjOn Psi (univ ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz w hw heq
    exact A.injective (edI (bcg hz) (bcg hw) heq)
  have hsubset : (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (aZ × ℝ)) ⊆
      univ ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have rR6 : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
      Psi (univ ×ˢ Ioo (-1 : ℝ) 1) :=
    fun z => nqd z.1 (hsubset z.2)
  refine ⟨⟨rR6.contMDiffOn, rR5.mono hsubset, ?_⟩, ?_, nqd⟩
  · intro z hz
    exact ((rR6 ⟨z, hz⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  · have hcont : ContinuousOn Psi (univ ×ˢ Icc (-1 : ℝ) 1) :=
      fun z hz => (nqd z hz).contMDiffAt.continuousAt.continuousWithinAt
    have adfl : Continuous
        (fun z : aZ × Icc (-1 : ℝ) 1 => Psi (z.1, z.2.1)) :=
      hcont.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun z => ⟨mem_univ _, z.2.2⟩)
    apply adfl.isClosedEmbedding
    intro z w hzw
    have heq := rR5 ⟨mem_univ _, z.2.2⟩ ⟨mem_univ _, w.2.2⟩ hzw
    exact Prod.ext (congrArg (fun v : aZ × ℝ => v.1) heq)
      (Subtype.ext (congrArg (fun v : aZ × ℝ => v.2) heq))
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.M25.abJ.aY1
section Ball
variable {ψ : aZ × ℝ → E3} {δ t : ℝ} (S : aY1 ψ δ)
theorem e6u (ht : t ∈ Ico δ 1) :
    Qi (S.chart '' closedBall 0 (S.radial t)) := by
  obtain ⟨D, hs, _, hD, _, _⟩ := S.e6s
  rw [← hD]
  exact D.g07 hs (S.cIm t ht)
theorem i6m (ht : t ∈ Ico δ 1) :
    interior (S.chart '' closedBall 0 (S.radial t)) =
      S.chart '' ball 0 (S.radial t) := by
  obtain ⟨D, hs, _, hD, _, _⟩ := S.e6s
  rw [← hD]
  exact D.rQ3 hs (S.bqT t ht) (S.cIm t ht)
theorem npH (ht : t ∈ Ico δ 1) :
    frontier (S.chart '' closedBall 0 (S.radial t)) =
      S.chart '' sphere 0 (S.radial t) := by
  obtain ⟨D, hs, _, hD, _, _⟩ := S.e6s
  rw [← hD]
  exact D.rQ4 hs (S.bqT t ht) (S.cIm t ht)
theorem npI (ht : t ∈ Ico δ 1) :
    IsConnected (S.chart '' closedBall 0 (S.radial t))ᶜ := by
  obtain ⟨D, hs, _, hD, _, _⟩ := S.e6s
  rw [← hD]
  exact D.adcT hs (S.bqT t ht)
    (S.cIm t ht) (by rw [← Module.finrank_eq_rank]; norm_num)
theorem kw1 (ht : t ∈ Ico δ 1) :
    S.chart '' sphere 0 (S.radial t) = (fun q => ψ (q, S.side * t)) '' univ := by
  have hr := S.bqT t ht
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have aB7 : ‖v‖ = S.radial t := mem_sphere_zero_iff_norm.mp hv
    let q' : aZ := ⟨(S.radial t)⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), aB7, inv_mul_cancel₀ hr.ne']⟩
    obtain ⟨q, hq⟩ := S.amf.surjective q'
    change S.amf q = q' at hq
    have hvq : S.radial t • (S.amf q).1 = v := by
      rw [hq]
      exact smul_inv_smul₀ hr.ne' v
    exact ⟨q, mem_univ _, (S.cRC q t ht).symm.trans (congrArg S.chart hvq)⟩
  · rintro ⟨q, _, rfl⟩
    refine ⟨S.radial t • (S.amf q).1, ?_, S.cRC q t ht⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (S.amf q).2, mul_one, abs_of_pos hr]
end Ball
private theorem addF
    {W : Type*} [Qc W] [T2Space W] (dQ : W ≃ₜ E3)
    {K T : Set W} (hK : Qi K) (hT : IsPreconnected T)
    (aFo : ¬ Bornology.IsBounded (dQ '' T)) (kO : Disjoint T (frontier K)) :
    T ⊆ Kᶜ := by
  have hcover : T ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior K
    · exact Or.inl hxi
    · exact Or.inr fun hxK => disjoint_left.mp kO hx
        ⟨subset_closure hxK, hxi⟩
  have hdisjoint : Disjoint (interior K) Kᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (interior_subset hx)
  rcases hT.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl hdisjoint hcover
      with lU | abY
  · exact (aFo ((hK.image dQ.continuous).isBounded.subset
      (image_mono (lU.trans interior_subset)))).elim
  · exact abY
private theorem rRt : ConnectedSpace aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) (0 : E3) zero_le_one).isConnected
section Cofinal
variable {W : Type*} [Qc W] (dQ : W ≃ₜ E3)
  (e : Qb (aZ × ℝ) W) {a b c h δ t : ℝ}
  (S : aY1 (fun p => dQ (e (p.1, c + h * p.2))) δ)
theorem rRu (ht : t ∈ Ico δ 1) :
    Qi (dQ.symm '' (S.chart '' closedBall 0 (S.radial t))) :=
  (S.e6u ht).image dQ.symm.continuous
theorem addH (ht : t ∈ Ico δ 1) :
    interior (dQ.symm '' (S.chart '' closedBall 0 (S.radial t))) =
      dQ.symm '' (S.chart '' ball 0 (S.radial t)) := by
  rw [← dQ.symm.image_interior, S.i6m ht]
theorem npJ (ht : t ∈ Ico δ 1) :
    frontier (dQ.symm '' (S.chart '' closedBall 0 (S.radial t))) =
      e.bMG (c + h * (S.side * t)) := by
  rw [← dQ.symm.image_frontier, S.npH ht,
    S.kw1 ht]
  ext x
  constructor
  · rintro ⟨_, ⟨q, _, rfl⟩, rfl⟩
    exact ⟨(q, c + h * (S.side * t)), ⟨mem_univ _, rfl⟩, (dQ.symm_apply_apply _).symm⟩
  · rintro ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hs' : s = c + h * (S.side * t) := hs
    subst s
    exact ⟨dQ (e (q, c + h * (S.side * t))), ⟨q, mem_univ _, rfl⟩,
      dQ.symm_apply_apply _⟩
theorem addI (ht : t ∈ Ico δ 1) :
    IsConnected (dQ.symm '' (S.chart '' closedBall 0 (S.radial t)))ᶜ := by
  rw [← dQ.symm.image_compl]
  exact (S.npI ht).image dQ.symm
    dQ.symm.continuous.continuousOn
private theorem npK (hh : 0 < h) (ha : a < c - h)
    (hb : c + h < b) (hδ : 0 ≤ δ) (ht : t ∈ Ico δ 1) :
    c + h * (S.side * t) ∈ Ioo a b := by
  have ht0 : 0 ≤ t := hδ.trans ht.1
  rcases mul_self_eq_one_iff.mp S.dBP with hs | hs
  · simp only [hs, one_mul, mem_Ioo]
    constructor <;> nlinarith [ht.2]
  · simp only [hs, neg_one_mul, mem_Ioo]
    constructor <;> nlinarith [ht.2]
private theorem rRv
    (hsource : e.source = univ ×ˢ Ioo a b)
    (j6 : ∀ d ∈ Ioo a b, Qi (e.aJZ b d)ᶜ)
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b) (hδ : 0 ≤ δ)
    (ht : t ∈ Ico δ 1) :
    e.aJZ b (c + h * (S.side * t)) ⊆
      (dQ.symm '' (S.chart '' closedBall 0 (S.radial t)))ᶜ := by
  let : T2Space W := dQ.isEmbedding.t2Space
  let : ConnectedSpace aZ := rRt
  have hd := S.npK dQ e hh ha hb hδ ht
  apply addF dQ (S.rRu dQ e ht)
    (e.npp hsource hd).isPreconnected
    (dQ.rQK (NormedSpace.unbounded_univ ℝ E3)
      (j6 _ hd))
  rw [S.npJ dQ e ht]
  apply disjoint_left.mpr
  rintro x hx ⟨z, hz, rfl⟩
  have hzs : z ∈ e.source := by
    rw [hsource]
    exact ⟨hz.1, (show z.2 = c + h * (S.side * t) from hz.2) ▸ hd⟩
  have f4d := ((e.ggm hsource hd.1 (e z)).mp hx).2.1
  rw [e.left_inv hzs, show z.2 = c + h * (S.side * t) from hz.2] at f4d
  exact lt_irrefl _ f4d
theorem npL
    (hsource : e.source = univ ×ˢ Ioo a b)
    (j6 : ∀ d ∈ Ioo a b, Qi (e.aJZ b d)ᶜ)
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b)
    (hδ : 0 ≤ δ) (addJ : δ < 1) : S.side = 1 := by
  rcases mul_self_eq_one_iff.mp S.dBP with kH | kH
  · exact kH
  · obtain ⟨t₀, hδ₀, h₀1⟩ := exists_between addJ
    obtain ⟨t₁, hδ₁, h₁₀⟩ := exists_between hδ₀
    have ht₀ : t₀ ∈ Ico δ 1 := ⟨hδ₀.le, h₀1⟩
    have ht₁ : t₁ ∈ Ico δ 1 := ⟨hδ₁.le, h₁₀.trans h₀1⟩
    have htail := S.rRv
      dQ e hsource j6 hh ha hb hδ ht₀
    have hd₁ := S.npK dQ e hh ha hb hδ ht₁
    obtain ⟨q, hq⟩ := (NormedSpace.sphere_nonempty (E := E3) (x := 0) (r := 1)).mpr
      (by norm_num)
    let q₀ : aZ := ⟨q, hq⟩
    have hx : e (q₀, c + h * (S.side * t₁)) ∈
        e.aJZ b (c + h * (S.side * t₀)) := by
      refine ⟨(q₀, c + h * (S.side * t₁)), ⟨mem_univ _, ?_, hd₁.2⟩, rfl⟩
      rw [kH]
      nlinarith
    exfalso
    apply htail hx
    refine ⟨S.chart (S.radial t₁ • (S.amf q₀).1), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        mem_sphere_zero_iff_norm.mp (S.amf q₀).2, mul_one,
        abs_of_pos (S.bqT t₁ ht₁)]
      exact (S.bjd ht₁ ht₀ h₁₀).le
    · rw [S.cRC q₀ t₁ ht₁]
      exact dQ.symm_apply_apply _
theorem rRx
    (hsource : e.source = univ ×ˢ Ioo a b)
    (j6 : ∀ d ∈ Ioo a b, Qi (e.aJZ b d)ᶜ)
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b) (hδ : 0 ≤ δ)
    (ht : t ∈ Ico δ 1) :
    (e.aJZ b (c + h * t))ᶜ =
      dQ.symm '' (S.chart '' closedBall 0 (S.radial t)) := by
  let : T2Space W := dQ.isEmbedding.t2Space
  let : WeaklyLocallyCompactSpace W := dQ.isClosedEmbedding.weaklyLocallyCompactSpace
  let : ConnectedSpace aZ := rRt
  have kH := S.npL
    dQ e hsource j6 hh ha hb hδ (ht.1.trans_lt ht.2)
  have hd := S.npK dQ e hh ha hb hδ ht
  have hsub := S.rRv
    dQ e hsource j6 hh ha hb hδ ht
  have cW := S.npJ dQ e ht
  simp only [kH, one_mul] at hd hsub cW
  have alQ : ∀ Q : Set W, Qi Q → ∀ d ∈ Ioo a b,
      ∃ u ∈ Ioo d b, Disjoint Q (e.aJZ b u) := by
    intro Q hQ d hd
    exact e.adcm dQ hsource j6 hQ hd
  have hclosure := e.adcp hsource alQ hd
  have aB9 := (S.rRu dQ e ht).isClosed
  have sO : e.bMG (c + h * t) ⊆
      dQ.symm '' (S.chart '' closedBall 0 (S.radial t)) := by
    rw [← cW]
    exact aB9.frontier_subset
  have addK : closure (e.aJZ b (c + h * t)) ∩
      (dQ.symm '' (S.chart '' closedBall 0 (S.radial t)))ᶜ ⊆
        e.aJZ b (c + h * t) := by
    rw [hclosure]
    rintro x ⟨hx | hx, hxc⟩
    · exact hx
    · exact (hxc (sO hx)).elim
  have hconnected := (S.addI dQ e ht).isPreconnected
  have ano := hconnected.subset_of_closure_inter_subset
    (e.rQD hsource hd.1)
      (by
        obtain ⟨x, hx⟩ := (e.npp hsource hd).nonempty
        exact ⟨x, hsub hx, hx⟩) addK
  rw [Subset.antisymm hsub ano, compl_compl]
theorem addM
    (hsource : e.source = univ ×ˢ Ioo a b)
    (j6 : ∀ d ∈ Ioo a b, Qi (e.aJZ b d)ᶜ)
    (hh : 0 < h) (ha : a < c - h) (hb : c + h < b) (hδ : 0 ≤ δ)
    (ht : t ∈ Ico δ 1) :
    interior (e.aJZ b (c + h * t))ᶜ =
      dQ.symm '' (S.chart '' ball 0 (S.radial t)) := by
  rw [S.rRx dQ e hsource j6 hh ha hb hδ ht]
  exact S.addH dQ e ht
end Cofinal
end PoincareMT.M25.abJ.aY1
end
section
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adqZ (ψ : aZ × ℝ → E3)
    (hψ : bIR ψ) (B : cxA E3 E3)
    (fq : B.boundary = ψ '' (univ ×ˢ {0})) :
    ∃ g : Ql (𝓡 2) (𝓡 2) aZ aZ ∞,
      ∀ q, B.chart (g q : E3) = ψ (q, 0) := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  obtain ⟨e, he, hsource, _, hi⟩ := kya ψ hψ
  have agO (q : aZ) : (q, (0 : ℝ)) ∈ e.source := by
    rw [hsource]
    exact ⟨mem_univ _, by norm_num⟩
  have hqB (q : aZ) : ψ (q, 0) ∈ B.boundary := by
    rw [fq]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have cfz (q : aZ) : ψ (q, 0) ∈ B.chart.target := by
    obtain ⟨x, hx, hxq⟩ := hqB q
    rw [← hxq]
    exact B.chart.map_source (B.b2K (sphere_subset_closedBall hx))
  let g : aZ → aZ := fun q =>
    ⟨B.chart.symm (ψ (q, 0)),
      mem_sphere_zero_iff_norm.mpr (B.adrg (hqB q))⟩
  let f : aZ → aZ := fun x => (e.symm (B.chart (x : E3))).1
  have aQG (q : aZ) : B.chart (g q : E3) = ψ (q, 0) :=
    B.chart.right_inv (cfz q)
  have adrs (x : aZ) :
      e.symm (B.chart (x : E3)) = (f x, 0) := by
    have hxb : B.chart (x : E3) ∈ B.boundary := ⟨x, x.2, rfl⟩
    rw [fq] at hxb
    obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hxq⟩ := hxb
    have hs0 : s = 0 := hs
    subst s
    have hinv : e.symm (B.chart (x : E3)) = (q, 0) := by
      rw [← hxq, ← he]
      exact e.left_inv (agO q)
    have hzero : (e.symm (B.chart (x : E3))).2 = 0 := by rw [hinv]
    exact Prod.ext rfl hzero
  have eyV (x : aZ) : B.chart (x : E3) ∈ e.target := by
    have hxb : B.chart (x : E3) ∈ B.boundary := ⟨x, x.2, rfl⟩
    rw [fq] at hxb
    obtain ⟨⟨q, s⟩, ⟨_, hs⟩, hxq⟩ := hxb
    have hs0 : s = 0 := hs
    subst s
    rw [← hxq, ← he]
    exact e.map_source (agO q)
  have hfg (q : aZ) : f (g q) = q := by
    change (e.symm (B.chart (g q : E3))).1 = q
    rw [aQG q, ← he, e.left_inv (agO q)]
  have hgf (x : aZ) : g (f x) = x := by
    apply Subtype.ext
    change B.chart.symm (ψ (f x, 0)) = (x : E3)
    rw [← he, ← adrs x, e.right_inv (eyV x)]
    exact B.chart.left_inv (B.b2K (sphere_subset_closedBall x.2))
  have aV4 : Qj (𝓡 2) 𝓘(ℝ, E3) ∞ (fun q => ψ (q, 0)) := by
    apply contMDiffOn_univ.mp
    exact hψ.1.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ _ => ⟨mem_univ _, by norm_num⟩)
  have adrt : Qj (𝓡 2) 𝓘(ℝ, E3) ∞ (fun q => (g q : E3)) := by
    apply contMDiffOn_univ.mp
    exact B.ce9.contMDiffOn.comp aV4.contMDiffOn (fun q _ => cfz q)
  have bR6 : Qj (𝓡 2) (𝓡 2) ∞ g :=
    adrt.codRestrict_sphere (fun q => (g q).2)
  have aHj : Qj (𝓡 2) 𝓘(ℝ, E3) ∞ (fun x : aZ => B.chart (x : E3)) := by
    apply contMDiffOn_univ.mp
    exact B.smooth.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn
      (fun x _ => B.b2K (sphere_subset_closedBall x.2))
  have buX : Qj (𝓡 2) (𝓡 2) ∞ f := by
    apply contMDiffOn_univ.mp
    exact contMDiff_fst.comp_contMDiffOn
      (hi.comp aHj.contMDiffOn (fun x _ => eyV x))
  exact ⟨{ toEquiv := { toFun := g, invFun := f, left_inv := hfg, right_inv := hgf }
           contMDiff_toFun := bR6
           contMDiff_invFun := buX }, aQG⟩
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adqJ (ψ : aZ × ℝ → E3) (hψ : bIR ψ)
    (B : cxA E3 E3)
    (fq : B.boundary = ψ '' (univ ×ˢ {0})) :
    (ψ '' (univ ×ˢ Ioo (-1) 0) ⊆ B.inside ∧
      ψ '' (univ ×ˢ Ioo 0 1) ⊆ B.cdPᶜ) ∨
    (ψ '' (univ ×ˢ Ioo (-1) 0) ⊆ B.cdPᶜ ∧
      ψ '' (univ ×ˢ Ioo 0 1) ⊆ B.inside) := by
  let N := ψ '' (univ ×ˢ Ioo (-1) 0)
  let P := ψ '' (univ ×ˢ Ioo 0 1)
  let U := ψ '' (univ ×ˢ Ioo (-1) 1)
  have hdim : 1 < Module.rank ℝ E3 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [E3])
  have hS : IsPreconnected (univ : Set aZ) := by
    let : PreconnectedSpace aZ := Subtype.preconnectedSpace
      (isPreconnected_sphere hdim (0 : E3) 1)
    exact isPreconnected_univ
  have hN : IsPreconnected N := (hS.prod isPreconnected_Ioo).image ψ
    (hψ.1.continuousOn.mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans zero_lt_one⟩)
  have hP : IsPreconnected P := (hS.prod isPreconnected_Ioo).image ψ
    (hψ.1.continuousOn.mono fun p hp => ⟨hp.1, (by norm_num : (-1 : ℝ) < 0).trans hp.2.1,
      hp.2.2⟩)
  have hnot (p : aZ × ℝ) (hp : p.2 ∈ Ioo (-1) 1) (hp0 : p.2 ≠ 0) :
      ψ p ∉ B.boundary := by
    rw [fq]
    rintro ⟨q, hq, heq⟩
    have hq0 : q.2 = 0 := hq.2
    have adqK : q ∈ (univ ×ˢ Ioo (-1) 1 : Set (aZ × ℝ)) := by
      refine ⟨mem_univ _, ?_⟩
      rw [hq0]
      norm_num
    have hpq := hψ.2.1 ⟨mem_univ _, hp⟩ adqK heq.symm
    exact hp0 ((congrArg Prod.snd hpq).trans hq0)
  have hcover (y : E3) (hy : y ∉ B.boundary) : y ∈ B.inside ∪ B.cdPᶜ := by
    by_cases hin : y ∈ B.inside
    · exact Or.inl hin
    · right
      intro hclosed
      rw [← B.rV0] at hclosed
      exact hclosed.elim hin hy
  have dqw : N ⊆ B.inside ∪ B.cdPᶜ := by
    rintro y ⟨p, hp, rfl⟩
    exact hcover _ (hnot p ⟨hp.2.1, hp.2.2.trans zero_lt_one⟩ hp.2.2.ne)
  have a38 : P ⊆ B.inside ∪ B.cdPᶜ := by
    rintro y ⟨p, hp, rfl⟩
    exact hcover _ (hnot p ⟨(by norm_num : (-1 : ℝ) < 0).trans hp.2.1,
      hp.2.2⟩ hp.2.1.ne')
  have hIO : Disjoint B.inside B.cdPᶜ := Set.disjoint_left.mpr fun _ hin hout =>
    hout (image_mono ball_subset_closedBall hin)
  have fyG := hN.subset_or_subset B.cl3 B.nsY.isClosed.isOpen_compl
    hIO dqw
  have m0Y := hP.subset_or_subset B.cl3 B.nsY.isClosed.isOpen_compl
    hIO a38
  have kF (y : E3) (hy : y ∈ U) (hyB : y ∉ B.boundary) : y ∈ N ∪ P := by
    obtain ⟨p, hp, rfl⟩ := hy
    have hp0 : p.2 ≠ 0 := by
      intro hz
      apply hyB
      rw [fq]
      exact ⟨p, ⟨mem_univ _, hz⟩, rfl⟩
    rcases lt_or_gt_of_ne hp0 with hn | hp'
    · exact Or.inl ⟨p, ⟨hp.1, hp.2.1, hn⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp.1, hp', hp.2.2⟩, rfl⟩
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := E3) (x := 0) |>.mpr zero_le_one
  let q : aZ := ⟨x, hx⟩
  have hqB : ψ (q, 0) ∈ B.boundary := by
    rw [fq]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hqU : ψ (q, 0) ∈ U := ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have ao6 := B.adqL hqB
  have hU : IsOpen U := adqM ψ hψ
  obtain ⟨yi, hyiU, hyi⟩ := mem_closure_iff.mp ao6.1 U hU hqU
  obtain ⟨yo, hyoU, hyo⟩ := mem_closure_iff.mp ao6.2 U hU hqU
  have adqP : yi ∈ N ∪ P := kF yi hyiU
    (fun hbd => Set.disjoint_left.mp B.nsZ hyi hbd)
  have adqQ : yo ∈ N ∪ P := kF yo hyoU
    (fun hbd => hyo (image_mono sphere_subset_closedBall hbd))
  change (N ⊆ B.inside ∧ P ⊆ B.cdPᶜ) ∨
    (N ⊆ B.cdPᶜ ∧ P ⊆ B.inside)
  rcases fyG with hNi | hNo <;> rcases m0Y with hPi | hPo
  · exact (Set.disjoint_left.mp hIO
      (adqQ.elim (fun h => hNi h) (fun h => hPi h)) hyo).elim
  · exact Or.inl ⟨hNi, hPo⟩
  · exact Or.inr ⟨hNo, hPi⟩
  · exact (Set.disjoint_left.mp hIO hyi
      (adqP.elim (fun h => hNo h) (fun h => hPo h))).elim
theorem adqR (ψ : aZ × ℝ → E3)
    (hψ : bIR ψ) (B : cxA E3 E3)
    (fq : B.boundary = ψ '' (univ ×ˢ {0})) :
    ∃ side : ℝ, side * side = 1 ∧
      (fun p : aZ × ℝ => ψ (p.1, side * p.2)) ''
        (univ ×ˢ Ioo (-1) 0) ⊆ B.inside ∧
      (fun p : aZ × ℝ => ψ (p.1, side * p.2)) ''
        (univ ×ˢ Ioo 0 1) ⊆ B.cdPᶜ := by
  rcases adqJ ψ hψ B fq with ⟨hN, hP⟩ | ⟨hN, hP⟩
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · simpa only [one_mul, Prod.eta] using hN
    · simpa only [one_mul, Prod.eta] using hP
  · refine ⟨-1, by norm_num, ?_, ?_⟩
    · rintro y ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      simp only [neg_one_mul]
      exact hP ⟨(q, -s), ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩, rfl⟩
    · rintro y ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
      simp only [neg_one_mul]
      exact hN ⟨(q, -s), ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩, rfl⟩
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem rVX {side s : ℝ} (kH : side * side = 1)
    (hs : s ∈ Ioo (-1) 1) : 0 < 1 + side * s ∧ 1 + side * s < 2 := by
  rcases mul_self_eq_one_iff.mp kH with rfl | rfl <;>
    constructor <;> nlinarith [hs.1, hs.2]
theorem adqq
    (g : Ql (𝓡 2) (𝓡 2) aZ aZ ∞)
    {side : ℝ} (kH : side * side = 1) :
    ∃ e : Qb E3 (aZ × ℝ),
      e.source = {x | 0 < ‖x‖ ∧ ‖x‖ < 2} ∧
      e.target = univ ×ˢ Ioo (-1) 1 ∧
      (∀ x, e x = (g.symm (dvQ x), side * (‖x‖ - 1))) ∧
      (∀ p, e.symm p = (1 + side * p.2) • (g p.1 : E3)) ∧
      Qf 𝓘(ℝ, E3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e e.source ∧
      Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ e.symm e.target := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  let U : Set E3 := {x | 0 < ‖x‖ ∧ ‖x‖ < 2}
  let f : E3 → aZ × ℝ :=
    fun x => (g.symm (dvQ x), side * (‖x‖ - 1))
  let k : aZ × ℝ → E3 := fun p => (1 + side * p.2) • (g p.1 : E3)
  have hf : Qf 𝓘(ℝ, E3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f U := by
    have hdir := adp4.mono
      (show U ⊆ ({0}ᶜ : Set E3) from fun _ hx => norm_pos_iff.mp hx.1)
    have hn : Qn ℝ ∞ (fun x : E3 => ‖x‖) U :=
      fun _ hx => (contDiffAt_norm ℝ (norm_pos_iff.mp hx.1)).contDiffWithinAt
    have hs : Qn ℝ ∞ (fun x : E3 => side * (‖x‖ - 1)) U :=
      contDiffOn_const.mul (hn.sub contDiffOn_const)
    exact (g.symm.contMDiff.comp_contMDiffOn hdir).prodMk
      hs.contMDiffOn
  have hk : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ k := by
    have ha : Qp ℝ ∞ (fun s : ℝ => 1 + side * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hs : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : aZ × ℝ => 1 + side * p.2) :=
      ha.contMDiff.comp contMDiff_snd
    have hg : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞
        (fun p : aZ × ℝ => (g p.1 : E3)) :=
      contMDiff_coe_sphere.comp (g.contMDiff.comp contMDiff_fst)
    exact hs.smul hg
  let e : Qb E3 (aZ × ℝ) := {
    toFun := f
    invFun := k
    source := U
    target := univ ×ˢ Ioo (-1) 1
    map_source' := by
      intro x hx
      refine ⟨mem_univ _, ?_⟩
      rcases mul_self_eq_one_iff.mp kH with hs | hs <;>
        simp only [f, hs, one_mul, neg_one_mul] <;>
        constructor <;> linarith [hx.1, hx.2]
    map_target' := by
      intro p hp
      have hr := rVX kH hp.2
      change 0 < ‖k p‖ ∧ ‖k p‖ < 2
      simpa only [k, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        norm_eq_of_mem_sphere, mul_one] using hr
    left_inv' := by
      intro x hx
      change (1 + side * (side * (‖x‖ - 1))) •
        (g (g.symm (dvQ x)) : E3) = x
      rw [g.apply_symm_apply]
      have hr : 1 + side * (side * (‖x‖ - 1)) = ‖x‖ := by
        rw [← mul_assoc, kH, one_mul]
        ring
      rw [hr, nsT (norm_pos_iff.mp hx.1)]
      exact NormedSpace.norm_smul_normalize x
    right_inv' := by
      intro p hp
      have hr := rVX kH hp.2
      apply Prod.ext
      · change g.symm (dvQ ((1 + side * p.2) • (g p.1 : E3))) = p.1
        rw [rVP (g p.1) hr.1, g.symm_apply_apply]
      · change side * (‖(1 + side * p.2) • (g p.1 : E3)‖ - 1) = p.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, norm_eq_of_mem_sphere,
          mul_one, add_sub_cancel_left, ← mul_assoc, kH, one_mul]
    open_source := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    open_target := isOpen_univ.prod isOpen_Ioo
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hk.continuous.continuousOn }
  exact ⟨e, rfl, rfl, fun _ => rfl, fun _ => rfl, hf, hk.contMDiffOn⟩
theorem adqr (ψ : aZ × ℝ → E3)
    (hψ : bIR ψ)
    (g : Ql (𝓡 2) (𝓡 2) aZ aZ ∞)
    {side : ℝ} (kH : side * side = 1) :
    ∃ R : Qb E3 E3,
      R.source = {x | 0 < ‖x‖ ∧ ‖x‖ < 2} ∧
      (∀ x, R x = ψ (g.symm (dvQ x), side * (‖x‖ - 1))) ∧
      Qn ℝ ∞ R R.source ∧ Qn ℝ ∞ R.symm R.target ∧
      ∀ (q : aZ) (s : ℝ), -1 < s → s < 1 →
        R ((1 + s) • (g q : E3)) = ψ (q, side * s) := by
  obtain ⟨e, hes, het, hef, _, he, hei⟩ := adqq g kH
  obtain ⟨c, hcf, hcs, _, hci⟩ := kya ψ hψ
  let R := e.trans c
  have hRs : R.source = e.source := by
    apply Set.Subset.antisymm inter_subset_left
    intro x hx
    exact ⟨hx, hcs.symm ▸ (het ▸ e.map_source hx)⟩
  have hc : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ c c.source := by
    simpa only [hcf, hcs] using hψ.1
  have hsmooth : Qn ℝ ∞ R R.source :=
    (hc.comp (he.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  have hinv : Qn ℝ ∞ R.symm R.target :=
    (hei.comp (hci.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  have oA (x : E3) : R x =
      ψ (g.symm (dvQ x), side * (‖x‖ - 1)) := by
    change c (e x) = _
    rw [hcf, hef]
  refine ⟨R, hRs.trans hes, oA, hsmooth, hinv, ?_⟩
  intro q s hs _hs'
  have hr : 0 < 1 + s := by linarith
  rw [oA, rVP (g q) hr, g.symm_apply_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere,
    mul_one, add_sub_cancel_left]
end PoincareMT.M25.abJ
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
def kxS : Prop :=
  ∀ (h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) {K : Set (ℝ × ℝ)}, Qi K →
    (∀ x, x ∉ K → h x = x) →
    ∃ H : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qp ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
      Qp ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (H p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → ∀ x, H t x = h x) ∧
      (∀ t, 1 ≤ t → ∀ x, H t x = x) ∧
      ∃ Q : Set (ℝ × ℝ), Qi Q ∧
        ∀ t x, x ∉ Q → H t x = x ∧ (H t).symm x = x
theorem adnS
    (dAu : kxS) (p : aZ)
    (g : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
    {U : Set aZ} (hU : IsOpen U) (hp : p ∈ U)
    (hfix : ∀ x ∈ U, g x = x) :
    ∃ J : ℝ → aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ,
      Qj (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × aZ => J q.1 q.2) ∧
      Qj (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × aZ => (J q.1).symm q.2) ∧
      (∀ t, t ≤ 0 → ∀ x, J t x = g x) ∧
      (∀ t, 1 ≤ t → ∀ x, J t x = x) := by
  obtain ⟨h, K, hK, _, _, hZ7, aMW⟩ :=
    adnA p g hU hp hfix
  obtain ⟨H, hH, hHI, hH0, hH1, Q, hQ, auH⟩ :=
    dAu h hK (fun x hx => (hZ7 x hx).1)
  let T := bNU p
  have ht : T.target = univ := i7h p
  obtain ⟨J, hJ, _, hJs, hJi, _, bXY⟩ :=
    rU0 (𝓡 2) T ht
      (i7i p) (g1u p)
      H hH hHI hQ (fun t x hx => (auH t x hx).1)
  have hnot : p ∉ T.symm '' Q := by
    rintro ⟨y, _, heq⟩
    have hs : T.symm y ∈ T.source := T.map_target (ht ▸ mem_univ y)
    rw [heq] at hs
    simp only [T, ggP, mem_compl_iff, mem_singleton_iff,
      not_true_eq_false] at hs
  refine ⟨J, hJs, hJi, ?_, ?_⟩
  · intro t ht0 x
    by_cases hx : x = p
    · subst x
      exact (bXY t p hnot).1.trans (hfix p hp).symm
    · have hxs : x ∈ T.source := by
        simpa only [T, ggP, mem_compl_iff, mem_singleton_iff] using hx
      rw [hJ t x hxs, hH0 t ht0]
      exact aMW x hx
  · intro t ht1 x
    by_cases hx : x = p
    · subst x
      exact (bXY t p hnot).1
    · have hxs : x ∈ T.source := by
        simpa only [T, ggP, mem_compl_iff, mem_singleton_iff] using hx
      rw [hJ t x hxs, hH1 t ht1, T.left_inv hxs]
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
private instance i7g : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem nsn (p : aZ) :
    bNU (-p) p = 0 := by
  have hs : stereographic' 2 (-p) p = 0 := by
    dsimp [stereographic']
    simp only [EmbeddingLike.map_eq_zero_iff]
    exact stereographic_neg_apply p
  simp [bNU, hs]
@[simp] theorem adnO (p : aZ) :
    (bNU (-p)).symm 0 = p := by
  rw [← nsn p]
  apply (bNU (-p)).left_inv
  simpa only [ggP, mem_compl_iff, mem_singleton_iff] using
    ne_neg_of_mem_unit_sphere ℝ p
theorem adnK (p : aZ)
    (g : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) (Q : E3 → E3)
    (hQ : Qr ℝ Q (p : E3)) (hQp : Q (p : E3) = (p : E3))
    (hDQ : fderiv ℝ Q (p : E3) = ContinuousLinearMap.id ℝ E3)
    (hgQ : ∀ q : aZ, g q = aNj p (Q (q : E3))) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧
      Qn ℝ ∞ (fun y => bNU (-p)
        (g ((bNU (-p)).symm y))) U ∧
      bNU (-p) (g ((bNU (-p)).symm 0)) = 0 ∧
      fderiv ℝ (fun y => bNU (-p)
        (g ((bNU (-p)).symm y))) 0 =
          ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  let T := bNU (-p)
  have hps : p ∈ T.source := by
    simpa only [T, ggP, mem_compl_iff, mem_singleton_iff] using
      ne_neg_of_mem_unit_sphere ℝ p
  have hg : g p = p := by rw [hgQ, hQp, cDd]
  have hT0 : T p = 0 := nsn p
  have hI0 : T.symm 0 = p := adnO p
  let h : (ℝ × ℝ) → (ℝ × ℝ) := fun y => T (g (T.symm y))
  let U := (fun y => g (T.symm y)) ⁻¹' T.source
  have hU : IsOpen U := T.open_source.preimage
    (g.continuous.comp (g1u (-p)).continuous)
  have h0 : (0 : ℝ × ℝ) ∈ U := by
    change g (T.symm 0) ∈ T.source
    rw [hI0, hg]
    exact hps
  have hh : Qn ℝ ∞ h U := by
    intro y hy
    have hout := (i7i (-p)).contMDiffAt
      (T.open_source.mem_nhds hy)
    exact (hout.comp y (g.contMDiff.contMDiffAt.comp y
      (g1u (-p)).contMDiffAt)).contDiffAt.contDiffWithinAt
  have hh0 : h 0 = 0 := by simp only [h, hI0, hg, hT0]
  let σ : (ℝ × ℝ) → E3 := fun y => (T.symm y : E3)
  let τ : E3 → (ℝ × ℝ) := fun x => T (aNj p x)
  have hσ : Qp ℝ ∞ σ :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)).comp
      (g1u (-p))).contDiff
  have hσ0 : σ 0 = (p : E3) := congrArg Subtype.val hI0
  have hτ : ContDiffAt ℝ ∞ τ (p : E3) := by
    have hπ := (eeD (n := 2) (m := ∞) p).contMDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds
        (show (p : E3) ∈ ({0} : Set E3)ᶜ from ne_zero_of_mem_unit_sphere p))
    have lC := (i7i (-p)).contMDiffAt
      (T.open_source.mem_nhds hps)
    have fNo : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ T
        (aNj p (p : E3)) := by
      rw [cDd]
      exact lC
    exact (fNo.comp (p : E3) hπ).contDiffAt
  have irW : τ ∘ σ = id := by
    funext y
    change T (aNj p (T.symm y : E3)) = y
    rw [cDd]
    exact T.right_inv (i7h (-p) ▸ mem_univ y)
  have hdσ : DifferentiableAt ℝ σ 0 := hσ.differentiable (by simp) 0
  have hdτ : DifferentiableAt ℝ τ (p : E3) := hτ.differentiableAt (by simp)
  have hcancel : (fderiv ℝ τ (p : E3)).comp (fderiv ℝ σ 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← hσ0, ← fderiv_comp 0 (hσ0.symm ▸ hdτ) hdσ, irW, fderiv_id]
  have hrep : h = τ ∘ Q ∘ σ := by
    funext y
    change T (g (T.symm y)) = T (aNj p (Q (T.symm y : E3)))
    rw [hgQ]
  have hderiv : fderiv ℝ h 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [hrep, fderiv_comp 0]
    · rw [fderiv_comp 0 (hσ0.symm ▸ hQ) hdσ, comp_apply, hσ0, hQp, hDQ,
        ContinuousLinearMap.id_comp, hcancel]
    · simpa only [comp_apply, hσ0, hQp] using hdτ
    · exact (hσ0.symm ▸ hQ).comp 0 hdσ
  exact ⟨U, hU, h0, hh, hh0, hderiv⟩
end PoincareMT.M25.abJ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw.aUX
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
  {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
def bGK (A : aUX D C h a b) (c : Real) : Set S2 :=
  (D.chart '' closedBall 0 1) ∪ A.chart '' (univ ×ˢ Icc D.center c)
theorem mrg (A : aUX D C h a b)
    (haD : a ≤ D.center) {c : Real} (hcb : c ≤ b) :
    Qi (A.bGK c) := by
  apply IsCompact.union
  · exact (isCompact_closedBall 0 1).image_of_continuousOn
      (D.chart.continuousOn.mono D.source)
  · apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    apply A.chart.continuousOn.mono
    rintro ⟨q, t⟩ ⟨_, ht⟩
    rw [A.source]
    exact ⟨mem_univ _, by linarith [ht.1, A.avI],
      by linarith [ht.2, A.avI]⟩
theorem fq1 (A : aUX D C h a b)
    {p : S2} (hp : p ∈ D.chart '' closedBall (0 : E2) 1) :
    inner Real v (g p) ≤ D.center := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [D.bGJ x hx]
  have hh := mul_nonpos_of_nonneg_of_nonpos (D.ezO hx) A.b7p.le
  rw [div_mul_cancel₀ _ D.aIq] at hh
  linarith
end Poincare.Manifold.kG.adw.aUX
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ama
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zNc
    {f : S2 -> E3} (M : ama f)
    {g : S2 -> E3} (hg : g ∈ M.tree.leaves) :
    (∃ F : Ql (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g) ∨
    ∃ P : amr (M.v : E3) (fun p => M.D (f p)) g,
      P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
        {p | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}) ∧
      P.a4M ∧ ∃ p ∈ interior P.core,
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (M.v : E3) (g q)) p = 0 ∧
        (∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (M.v : E3) (g y)) q = 0 -> q = p) ∧
        ∃ e : Qb E2 S2,
          0 ∈ e.source ∧ e 0 = p ∧
          Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          e.target ⊆ interior P.core ∧
          ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
            inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2 := by
  obtain ⟨P, hP, adJ⟩ := M.tree.zVC hg
    M.j6J M.eYG
  rcases M.zVD hg P hP with hreg | hmin | hmax | zVE
  · exact Or.inl (P.zVF
      (M.tree.bhS hg) adJ hreg)
  · obtain ⟨p, hp, hmin⟩ := hmin
    exact Or.inl (M.zVG hg P hP adJ hp hmin)
  · obtain ⟨p, hp, hmax⟩ := hmax
    exact Or.inl (M.zVH hg P hP adJ hp hmax)
  · exact Or.inr ⟨P, hP, adJ, zVE⟩
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g g' : S2 → E3} {B : Set Real}
def eAv (D : adw v g B)
    (heq : EqOn g' g (D.chart '' closedBall (0 : E2) 1)) :
    adw v g' B :=
  { D with
    bGJ := fun x hx =>
      (heq (mem_image_of_mem D.chart hx)).trans (D.bGJ x hx) }
def aUX.eAv
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : aUX D C h a b)
    (heq : EqOn g' g (D.chart '' closedBall (0 : E2) 1))
    (ju : ∀ p, inner Real v (g' p) = inner Real v (g p)) :
    aUX (D.eAv heq) C h a b :=
  { A with
    by4 := by
      intro q t ht
      rw [ju]
      exact A.by4 q t ht }
def blD.eAv
    {D : adw v g B} {C : Set S2} {h : S2 → Real} {a b : Real}
    (A : blD D C h a b)
    (heq : EqOn g' g (D.chart '' closedBall (0 : E2) 1))
    (ju : ∀ p, inner Real v (g' p) = inner Real v (g p)) :
    blD (D.eAv heq) C h a b where
  reflected := { A.reflected with
    by4 := by
      intro q t ht
      have hh := A.reflected.by4 q t ht
      change inner Real v (Poincare.Geometry.Euclidean.arS D.avY
        (g' (A.reflected.chart (q, t)))) = t
      rw [Poincare.Geometry.Euclidean.aWU, ju]
      simpa only [Poincare.Geometry.Euclidean.aWU] using hh }
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace adw
structure axt (v : E3) (g : S2 → E3) (B : Set Real) (C : Set S2) where
  caps : List (adw v g B)
  eYt : caps.Pairwise (fun D E => Disjoint
    (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1))
  ezJ : C = (⋃ D ∈ caps, D.chart '' ball 0 1)ᶜ
  height : S2 → Real
  dsc : Qj (𝓡 2) 𝓘(Real, Real) ∞ height
  cUo : ∀ p ∈ C, height =ᶠ[𝓝 p] (fun q => inner Real v (g q))
  lowerBound : Real
  adT : Real
  adM : Real
  upperBound : Real
  eYA : lowerBound < adT
  bwz : adT < adM
  eYB : adM < upperBound
  fq9 : ∀ p ∈ C, height p ∈ Ioo lowerBound upperBound
  lower : ∀ D ∈ caps, D.center < adT → aUX D C height lowerBound adT
  upper : ∀ D ∈ caps, adM < D.center → blD D C height adM upperBound
  gN6 : ∀ D hD hDb E hE hEb, D ≠ E →
    Disjoint (lower D hD hDb).region (lower E hE hEb).region
  gN7 : ∀ D hD haD E hE haE, D ≠ E →
    Disjoint (upper D hD haD).region (upper E hE haE).region
  ezX : (⋃ D, ⋃ hD : D ∈ caps, ⋃ hDb : D.center < adT,
    (lower D hD hDb).region) = C ∩ height ⁻¹' Iic adT
  ezY : (⋃ D, ⋃ hD : D ∈ caps, ⋃ haD : adM < D.center,
    (upper D hD haD).region) = C ∩ height ⁻¹' Ici adM
  ezN : ∀ D ∈ caps, D.center < adT ∨ adM < D.center
  iHU : ∀ D ∈ caps, ∀ q ∈ D.chart '' ball 0 1,
    (inner Real v (g q) - D.center) / D.scale < 1 / 4 →
      height =ᶠ[𝓝 q] (fun y => inner Real v (g y))
namespace axt
variable {v : E3} {g : S2 → E3} {B : Set Real} {C : Set S2}
def a67 (A : axt v g B C) :=
  {D : {D // D ∈ A.caps} // D.1.center < A.adT} ⊕
    {D : {D // D ∈ A.caps} // A.adM < D.1.center}
instance (A : axt v g B C) : Fintype A.a67 := by
  classical
  unfold a67
  infer_instance
def c3O (A : axt v g B C) : A.a67 → Set S2
  | .inl D => (A.lower D.1.1 D.1.2 D.2).region
  | .inr D => (A.upper D.1.1 D.1.2 D.2).region
def f3a (A : axt v g B C) : Set S2 :=
  C ∩ A.height ⁻¹' Icc A.adT A.adM
theorem qAw (A : axt v g B C)
    (D : adw v g B) (hD : D ∈ A.caps) (hDb : D.center < A.adT)
    {p : S2} (hp : p ∈ (A.lower D hD hDb).region) : A.height p ≤ A.adT :=
  (A.ezX.subset (mem_iUnion_of_mem D (mem_iUnion_of_mem hD
    (mem_iUnion_of_mem hDb hp)))).2
theorem qAx (A : axt v g B C)
    (D : adw v g B) (hD : D ∈ A.caps) (haD : A.adM < D.center)
    {p : S2} (hp : p ∈ (A.upper D hD haD).region) : A.adM ≤ A.height p :=
  (A.ezY.subset (mem_iUnion_of_mem D (mem_iUnion_of_mem hD
    (mem_iUnion_of_mem haD hp)))).2
theorem pairwise_disjoint (A : axt v g B C) :
    Pairwise (fun i j : A.a67 => Disjoint (A.c3O i) (A.c3O j)) := by
  rintro (D | D) (E | E) hne
  · apply A.gN6
    intro heq
    apply hne
    congr 1
    apply Subtype.ext
    exact Subtype.ext heq
  · apply Set.disjoint_left.mpr
    intro p hpD hpE
    exact (not_le_of_gt A.bwz) ((A.qAx E.1.1 E.1.2 E.2 hpE).trans
      (A.qAw D.1.1 D.1.2 D.2 hpD))
  · apply Set.disjoint_left.mpr
    intro p hpD hpE
    exact (not_le_of_gt A.bwz) ((A.qAx D.1.1 D.1.2 D.2 hpD).trans
      (A.qAw E.1.1 E.1.2 E.2 hpE))
  · apply A.gN7
    intro heq
    apply hne
    congr 1
    apply Subtype.ext
    exact Subtype.ext heq
theorem j54 (A : axt v g B C) (i : A.a67) :
    A.c3O i ⊆ C := by
  rcases i with D | D
  · exact (A.lower D.1.1 D.1.2 D.2).retained
  · exact (A.upper D.1.1 D.1.2 D.2).retained
theorem qqv (A : axt v g B C) :
    C = A.f3a ∪ ⋃ i, A.c3O i := by
  apply Subset.antisymm
  · intro p hp
    by_cases hl : A.height p ≤ A.adT
    · right
      have hpl := A.ezX.superset ⟨hp, hl⟩
      simp only [mem_iUnion] at hpl
      obtain ⟨D, hD, hDb, hpD⟩ := hpl
      exact mem_iUnion_of_mem (.inl ⟨⟨D, hD⟩, hDb⟩) hpD
    · by_cases hu : A.adM ≤ A.height p
      · right
        have hpu := A.ezY.superset ⟨hp, hu⟩
        simp only [mem_iUnion] at hpu
        obtain ⟨D, hD, haD, hpD⟩ := hpu
        exact mem_iUnion_of_mem (.inr ⟨⟨D, hD⟩, haD⟩) hpD
      · exact Or.inl ⟨hp, (lt_of_not_ge hl).le, (lt_of_not_ge hu).le⟩
  · rintro p (hp | hp)
    · exact hp.1
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact A.j54 i hi
theorem j6c (A : axt v g B C)
    (D : adw v g B) (hD : D ∈ A.caps)
    (x : E2) (hx : x ∈ closedBall 0 1) :
    inner Real v (D.parametrization x) < A.adT ∨
      A.adM < inner Real v (D.parametrization x) := by
  rcases A.ezN D hD with hl | hu
  · left
    have hs := (A.lower D hD hl).b7p
    have hh := mul_nonpos_of_nonneg_of_nonpos (D.ezO hx) hs.le
    rw [div_mul_cancel₀ _ D.aIq] at hh
    linarith
  · right
    have hs := (A.upper D hD hu).iO
    have hh := mul_nonneg (D.ezO hx) hs.le
    rw [div_mul_cancel₀ _ D.aIq] at hh
    linarith
end axt
end adw
namespace ama
open adw
theorem qAy
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0) :
    ∃ ε : Real, 0 < ε ∧ ∀ η : Real, 0 < η → η ≤ ε →
      ∃ A : axt (M.v : E3) g
        ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
          {q | mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) P.core,
        A.adT = inner Real (M.v : E3) (g p) - η ∧
        A.adM = inner Real (M.v : E3) (g p) + η := by
  obtain ⟨L, hpair, lP, h, a, b, ε, hh, hε, ha, hb, hbounds, acP,
      aFj, _, akf, nW⟩ :=
    M.zWU hg P hP adJ hp hc
  let c := inner Real (M.v : E3) (g p)
  have hpc : h p = c := (acP p hp).eq_of_nhds
  have ibR (q : S2) (hq : q ∈ P.core) : h q ∈ Ioo a b := by
    rw [(acP q hq).eq_of_nhds]
    exact hbounds q hq
  refine ⟨ε, hε, ?_⟩
  intro η hη hηε
  have hal : a < c - η := by dsimp [c]; linarith
  have hub : c + η < b := by dsimp [c]; linarith
  have ahw : c - η < c + η := by linarith
  have zWV : ∀ q, h q ∈ Icc a (c - η) → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0 := by
    intro q hq de0
    have hqp : q = p := mem_singleton_iff.mp (aFj.subset
      ⟨⟨hq.1, by linarith [hq.2]⟩, de0⟩)
    subst q
    rw [hpc] at hq
    linarith [hq.2]
  have c61 : ∀ q, h q ∈ Icc (c + η) b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0 := by
    intro q hq de0
    have hqp : q = p := mem_singleton_iff.mp (aFj.subset
      ⟨⟨by linarith [hq.1], hq.2⟩, de0⟩)
    subst q
    rw [hpc] at hq
    linarith [hq.1]
  have kH (D : adw (M.v : E3) g _) (hD : D ∈ L) :
      D.center < c - η ∨ c + η < D.center := by
    have o8 : η < |D.center - c| := hηε.trans_lt (akf D hD)
    by_cases hl : D.center < c - η
    · exact Or.inl hl
    · right
      by_contra hu
      have habs : |D.center - c| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (not_le_of_gt o8) habs
  obtain ⟨lower, j8e, zWW⟩ := qAm L hpair lP
    (P.cKi adJ).isPreconnected P.dfq hh acP hal
    (fun q hq => (ibR q hq).1) ⟨p, hp, by rw [hpc]; linarith⟩ zWV
    (by intro D hD heq; rcases kH D hD with hl | hu <;> linarith)
  obtain ⟨upper, zWX, mxi⟩ := zWG
    (by simpa only [mem_sphere, dist_zero_right] using M.v.property) L hpair lP
    (P.cKi adJ).isPreconnected P.dfq hh acP hub
    (fun q hq => (ibR q hq).2) ⟨p, hp, by rw [hpc]; linarith⟩ c61
    (by intro D hD heq; rcases kH D hD with hl | hu <;> linarith)
  exact ⟨{
    caps := L
    eYt := hpair
    ezJ := lP
    height := h
    dsc := hh
    cUo := acP
    lowerBound := a
    adT := c - η
    adM := c + η
    upperBound := b
    eYA := hal
    bwz := ahw
    eYB := hub
    fq9 := ibR
    lower := lower
    upper := upper
    gN6 := j8e
    gN7 := zWX
    ezX := zWW
    ezY := mxi
    ezN := kH
    iHU := nW }, rfl, rfl⟩
end ama
end Poincare.Manifold.kG
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qo E]
  {A L : SimplicialComplex ℝ E} [Fintype A.faces]
  {n : ℕ} {p : Fin (n + 3) → E}
theorem cEJ.q7F
    (D : cEJ A L p)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hLA : L ≤ A)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 2)
    (hpi : Function.Injective p)
    (u6 : ∀ j, ({p j, p (finRotate (n + 3) j)} : Finset E) ∈ L.faces)
    (j : Fin (n + 3)) (x : alP 0) :
    (D.joint j x : E) ∈
        (A.aaB.auK (A.ai9 L)).space ↔
      x.val.2 = -1 ∨ x.val.2 = 1 := by
  obtain ⟨t, ht, hne, hex, rP⟩ := D.abf9 hpure k9 hpi
    (fun j ↦ hLA (u6 j)) j
  have hnext : j ≠ finRotate (n + 3) j := by
    intro heq
    have hh : (0 : Fin (n + 3)) = 1 := add_left_cancel
      (show j + 0 = j + 1 by simpa only [finRotate_apply, add_zero] using heq)
    have := congrArg Fin.val hh
    norm_num at this
  have j8 := A.abeb L hpure kL aIs
    (u6 j) (Finset.card_pair (hpi.ne hnext))
  have himage : (fun s : Finset E ↦ s.centroid ℝ id) ''
      {s | s ∈ A.faces ∧ s.card = 3 ∧ ({p j, p (finRotate (n + 3) j)} : Finset E) ⊆ s} =
      ({(t false).centroid ℝ id, (t true).centroid ℝ id} : Set E) := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hex s hs.1 hs.2.1 hs.2.2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨t false, ht false, rfl⟩
      · exact ⟨t true, ht true, rfl⟩
  rw [himage] at j8
  have hmem : (D.joint j x : E) ∈
      (A.m6 {p j, p (finRotate (n + 3) j)}).space :=
    (D.joint j x).property
  exact ((and_iff_right hmem).symm.trans (Set.ext_iff.mp j8 _)).trans (rP x)
theorem cEJ.abf8
    (D : cEJ A L p)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hLA : L ≤ A)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 2)
    (hpi : Function.Injective p) (hpv : range p = L.vertices)
    (hpf : ∀ s : Finset E, s ∈ L.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (abz : ∀ v ∈ L.vertices, IsConnected (A.link v).space)
    (j : Fin (n + 3)) (x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1)) :
    (D.map j x : E) ∈
        (A.aaB.auK (A.ai9 L)).space ↔
      x.val.1.2 = -1 ∨ x.val.1.2 = 1 := by
  classical
  let next := finRotate (n + 3)
  have hpL (k : Fin (n + 3)) : p k ∈ L.vertices := hpv ▸ mem_range_self k
  have hpA (k : Fin (n + 3)) : p k ∈ A.vertices := hLA (hpL k)
  have u6 (k : Fin (n + 3)) : ({p k, p (next k)} : Finset E) ∈ L.faces :=
    (hpf _).mpr ⟨Finset.insert_nonempty _ _, k, subset_rfl⟩
  by_cases hzero : x.val.2 = 0
  · have hx : x = ⟨(x.val.1, 0), x.property.1, le_rfl, zero_le_one⟩ :=
      Subtype.ext (Prod.ext rfl hzero)
    have hv := D.lower j ⟨x.val.1, x.property.1⟩
    have hm : (D.map j x : E) = D.joint ((finRotate (n + 3)).symm j)
        ⟨x.val.1, x.property.1⟩ :=
      (congrArg (fun y ↦ (D.map j y : E)) hx).trans hv
    rw [hm]
    exact D.q7F hpure k9 hLA kL aIs hpi u6 _ _
  by_cases hone : x.val.2 = 1
  · have hx : x = ⟨(x.val.1, 1), x.property.1, zero_le_one, le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl hone)
    have hv := D.upper j ⟨x.val.1, x.property.1⟩
    have hm : (D.map j x : E) = D.joint j ⟨x.val.1, x.property.1⟩ :=
      (congrArg (fun y ↦ (D.map j y : E)) hx).trans hv
    rw [hm]
    exact D.q7F hpure k9 hLA kL aIs hpi u6 _ _
  have lW := D.abga hpure k9 hpA
    (fun k ↦ abz _ (hpL k)) j x
  constructor
  · intro j8
    obtain ⟨u, hu, hdu⟩ := mem_iUnion₂.mp
      ((A.q6Z L hpure (p j)).subset
        ⟨(D.map j x).property, j8⟩)
    have hne : p j ≠ u := fun heq ↦ hu.2 (heq ▸ hpL j)
    have ace := (A.fuC (hpA j) hu.1 hne hdu).1
    rcases lW.mp ace with hm | hp | h0 | h1
    · exact Or.inl hm
    · exact Or.inr hp
    · exact False.elim (hzero h0)
    · exact False.elim (hone h1)
  · intro byb
    have ace := lW.mpr (byb.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
    rw [A.mP2 (hpA j)] at ace
    obtain ⟨u, hu, hdu⟩ := mem_iUnion₂.mp ace
    have huA : u ∈ A.vertices := A.ala hu.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    by_cases huL : u ∈ L.vertices
    · have f9X : ({p j, u} : Finset E) ∈ L.faces := kL _ hu.2 (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hpL j
        · exact Finset.mem_singleton.mp hv ▸ huL)
      obtain ⟨k, hsub⟩ := ((hpf _).mp f9X).2
      have hpj : p j ∈ ({p k, p (next k)} : Finset E) :=
        hsub (Finset.mem_insert_self _ _)
      have heq : ({p j, u} : Finset E) = {p k, p (next k)} :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hu.1.symm]
          simpa only [Finset.card_singleton] using Finset.card_insert_le (p k) {p (next k)})
      have hJ : (D.map j x : E) ∈ (A.m6 {p k, p (next k)}).space :=
        heq ▸ hdu
      let z := (D.joint k).symm ⟨D.map j x, hJ⟩
      have hz : (D.joint k z : E) = D.map j x :=
        congrArg Subtype.val ((D.joint k).apply_symm_apply _)
      rcases Finset.mem_insert.mp hpj with hjk | hjk
      · have hjk := hpi hjk
        subst k
        have hx : x = ⟨(z, 1), z.property, zero_le_one, le_rfl⟩ := by
          apply (D.map j).injective
          exact Subtype.ext (hz.symm.trans (D.upper j z).symm)
        exact False.elim (hone (congrArg
          (fun y : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ↦ y.val.2) hx))
      · have hjk := hpi (Finset.mem_singleton.mp hjk)
        have hk : k = next.symm j := (next.eq_symm_apply).mpr hjk.symm
        have hx : x = ⟨(z, 0), z.property, le_rfl, zero_le_one⟩ := by
          apply (D.map j).injective
          apply Subtype.ext
          exact hz.symm.trans ((hk ▸ D.lower j z).symm)
        exact False.elim (hzero (congrArg
          (fun y : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ↦ y.val.2) hx))
    · exact ((A.q6Z L hpure (p j)).symm.subset
        (mem_iUnion₂.mpr ⟨u, ⟨huA, huL⟩, hdu⟩)).2
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
structure cjg
    (D : a9E step K j R Rim)
    (a b : K.space) (W : Set s.Carrier) (ε : ℝ) where
  window : a3z (step.projection ∘ step.inclusion)
  coordinates : V3 ≃L[ℝ] C3
  chart : Qb s.Carrier V3
  iT6 : D.endpoint a ∈ window.left.source
  iT7 : D.endpoint b ∈ window.right.source
  point : D.projected a ∈ chart.source
  centered : chart (D.projected a) = 0
  bc4 : chart.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ window.target)
  dZf : ∀ k, (s.charts k).symm.trans chart ∈ jz V3
  iT8 : ∀ k,
    (t.charts k).symm.trans (window.left.trans chart) ∈ jz V3 ∧
    (t.charts k).symm.trans (window.right.trans chart) ∈ jz V3
  eih : ∀ y ∈ chart.source, y ∈ (step.projection ∘ step.inclusion) ''
    (D.endpoint '' K.space ∩ window.left.source) ↔ (coordinates (chart y)).2 = 0
  support : SimplicialComplex ℝ V3
  source : SimplicialComplex ℝ V3
  fixed : SimplicialComplex ℝ V3
  cw8 : SimplicialComplex ℝ V3
  arP : SimplicialComplex ℝ V3
  aH3 : SimplicialComplex ℝ V3
  plane : SimplicialComplex ℝ V3
  parameter : V3 → ℝ × ℝ
  radius : ℝ
  radius_pos : 0 < radius
  duA : support.faces.Finite
  fv0 : Convex ℝ support.space
  aTZ : support.space ⊆ chart.target
  cWd : (0 : V3) ∈ interior support.space
  eDz : closedBall (0 : V3) radius ⊆ interior support.space
  a9B : source.faces.Finite
  ayU : source.space = (window.right.trans chart) ''
    (D.endpoint '' K.space ∩ (window.right.trans chart).source) ∩ support.space
  a3y : (0 : V3) ∈ source.space
  iT9 : fixed.faces.Finite
  bU8 : fixed.space = source.space \ ball (0 : V3) radius
  f9Q : fF parameter source.space
  c49 : InjOn parameter source.space
  fv3 : ∀ z ∈ source.space, z ∈ interior support.space →
    parameter z ∈ interior (parameter '' source.space)
  ci7 : cw8.faces.Finite
  subdivision : cw8.aqi support
  bQ7 : arP ≤ cw8
  bKl : arP.space = source.space
  bYV : arP.n9 parameter
  cw5 : aH3 ≤ arP
  dJp : aH3.space = fixed.space
  eDy : ∀ face ∈ arP.faces,
    (∀ v ∈ face, v ∈ aH3.vertices) → face ∈ aH3.faces
  mWl : plane.faces.Finite
  mWm : plane.space = support.space ∩ {z | (coordinates z).2 = 0}
  iUa : ∀ v ∈ arP.vertices, v ∈ interior support.space →
    ∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (arP.link v).space
  motion : aCl support.space fixed.space ε
  bQ6 : cw8.n9 (motion.map 1)
  signs : ∀ v ∈ cw8.vertices, (coordinates v).2 ≠ 0 → ∀ u,
    (0 < (coordinates (motion.map u v)).2 ↔ 0 < (coordinates v).2) ∧
      ((coordinates (motion.map u v)).2 < 0 ↔ (coordinates v).2 < 0)
  gVe : ∀ v ∈ arP.vertices,
    (coordinates (motion.map 1 v)).2 = 0 ↔
      v ∈ aH3.vertices ∧ (coordinates v).2 = 0
  ehi : ∀ face ∈ arP.faces,
    (∀ v ∈ face, (coordinates (motion.map 1 v)).2 = 0) ↔
      face ∈ aH3.faces ∧ ∀ v ∈ face, (coordinates v).2 = 0
  position : ∀ face ∈ arP.faces, face ∉ aH3.faces →
    ∀ other ∈ plane.faces,
      affineSpan ℝ (motion.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (motion.map 1 '' (face : Set V3))))
          (convexHull ℝ (other : Set V3))
  dJq : SimplicialComplex ℝ V3
  bnE : SimplicialComplex ℝ V3
  iUb : dJq.faces.Finite
  iUc : dJq.space = support.space
  iUd : bnE ≤ dJq
  e3e : bnE.space = motion.map 1 '' source.space
  iUe : aH3 ≤ bnE
  mWn : bnE.n9 (parameter ∘ (motion.map 1).symm)
  mWo : InjOn (parameter ∘ (motion.map 1).symm) bnE.space
  iUf : ∀ v ∈ arP.vertices,
    (bnE.link (motion.map 1 v)).space = motion.map 1 '' (arP.link v).space ∧
    (bnE.jZ (motion.map 1 v)).space =
      motion.map 1 '' (arP.jZ v).space
  mWp : ∀ v ∈ arP.vertices, v ∈ interior support.space →
    ∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (bnE.link (motion.map 1 v)).space
  ambient : I → t.Carrier ≃ₜ t.Carrier
  continuous : Qq (fun z : I × t.Carrier ↦ ambient z.1 z.2)
  bp3 : Qq (fun z : I × t.Carrier ↦ (ambient z.1).symm z.2)
  zero : ∀ x, ambient 0 x = x
  formula : ∀ u, EqOn (ambient u)
    ((window.right.trans chart).symm ∘ motion.map u ∘ (window.right.trans chart))
    (window.right.trans chart).source
  outside : ∀ u, EqOn (ambient u) id ((window.right.trans chart).symm '' support.space)ᶜ
  eio : ∀ u, EqOn (ambient u) id ((window.right.trans chart).symm '' fixed.space)
  dhn : ∀ u, EqOn (ambient u) id window.left.source
  eid : ∀ u, EqOn (ambient u) id (frontier (t.projection ⁻¹' R))
  region : ∀ u, (ambient u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  fvX : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3
  bbs : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3
theorem a9E.abfd
    (D : a9E step K j R Rim)
    (hK : K.faces.Finite) (hKs : K.space = afx.source)
    (a b : K.space) (hab : a ≠ b) (hpair : D.projected a = D.projected b)
    {W : Set s.Carrier} (hW : IsOpen W) (haW : D.projected a ∈ W)
    (ε : ℝ) (hε : 0 < ε) : Nonempty (cjg D a b W ε) := by
  classical
  obtain ⟨w, c, Q, hal, hbr, haQ, hQzero, hQW, akn, bfn, _, adH, aKo⟩ :=
    D.abfe hK hKs a b hab hpair hW haW
  have bPz : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  obtain ⟨r₀, J, hr₀, hJ, hJs, hJQ, _, _⟩ :=
    SimplicialComplex.ef5 Q.open_target bPz
  have hcv : Convex ℝ J.space := hJs.symm ▸ convex_closedBall (0 : V3) (3 * r₀)
  have bQY : (0 : V3) ∈ interior J.space := by
    rw [hJs]
    apply ball_subset_interior_closedBall
    simpa only [mem_ball, dist_self] using (show 0 < 3 * r₀ by positivity)
  obtain ⟨P, g, q₀, hP, hPs, _, _, _, _, hq₀, f9R, kkc⟩ := aKo J hJ hJQ
  obtain ⟨ρ, P₀, hρ, hclosed, hP₀, a55, cW⟩ :=
    mWq J P hP bQY
  have aGq : P₀.space ⊆ P.space := a55.subset.trans sdiff_subset
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  let q : V3 → ℝ × ℝ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ∘ q₀
  have hq : fF q P.space :=
    hq₀.postcomp (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
  have hqi : InjOn q P.space := fun x hx y hy h ↦
    f9R hx hy ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).injective h)
  have aEo (z : V3) (hz : z ∈ P.space) (hzJ : z ∈ interior J.space) :
      q z ∈ interior (q '' P.space) := by
    let E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toHomeomorph
    change E (q₀ z) ∈ interior ((E ∘ q₀) '' P.space)
    exact interior_mono (image_image E q₀ P.space).subset
      ((E.image_interior _).subset (mem_image_of_mem E (kkc z hz hzJ)))
  let B := w.right.trans Q
  have hJB : J.space ⊆ B.target := by
    intro z hz
    exact ⟨hJQ hz, w.bG6.symm.subset ((hQW (Q.map_target (hJQ hz))).2.2)⟩
  have hbB : D.endpoint b ∈ B.source := by
    refine ⟨hbr, ?_⟩
    change w.right (D.endpoint b) ∈ Q.source
    rw [w.arF]
    change D.projected b ∈ Q.source
    rw [← hpair]
    exact haQ
  have dIO : (0 : V3) ∈ P.space := by
    apply hPs.symm.subset
    refine ⟨⟨D.endpoint b, ⟨mem_image_of_mem _ b.property, hbB⟩, ?_⟩,
      interior_subset bQY⟩
    change Q (w.right (D.endpoint b)) = 0
    rw [w.arF]
    change Q (D.projected b) = 0
    rw [← hpair, hQzero]
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hell : ell ≠ 0 := by
    intro h
    have hv : ell (c.symm ((0, 0), 1)) = 1 := by
      change (c (c.symm ((0, 0), 1))).2 = 1
      rw [c.apply_symm_apply]
    rw [h, zero_apply] at hv
    exact zero_ne_one hv
  obtain ⟨T, L, L₀, plane, hT, hTJ, hLT, hLs, hqL, mWr, iUg, kL,
    mWs, mWt, abz, δ, _, _, cpz⟩ :=
    mWu J P P₀ hJ hP hP₀ hcv aGq hPJ
      cW q hq hqi ell hell
  obtain ⟨H, a18, hsign, hzero, q7, arx,
    T', L', hT', hT's, mWv, mWw, mWx, mWy, mWz, ac6, dIW⟩ := cpz ε hε
  have dH1 : B.source ⊆ interior (t.projection ⁻¹' R) := by
    intro x hx
    have hxp : (step.projection ∘ step.inclusion) x ∈ Q.source :=
      (congrFun w.arF x) ▸ hx.2
    have h := preimage_interior_subset_interior_preimage
      (step.projection.continuous.comp step.inclusion.continuous) (hQW hxp).2.1
    exact interior_mono (step.c5z R).symm.subset h
  obtain ⟨G, hG, hGi, aoQ, oA, hout, nT, _, _, afW,
    wD, anu, f9S⟩ := H.iTO J hJ B.symm hJB
      (aGq.trans (hPJ.trans hJB)) t.charts t.compatible (fun k ↦ (bfn k).2)
      (R := t.projection ⁻¹' R) (F := ∅) (empty_subset _) (Or.inl dH1)
  have hleft (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply hout u
    rintro ⟨z, hz, rfl⟩
    exact disjoint_left.mp w.disjoint hx (B.map_target (hJB hz)).1
  exact ⟨{
    window := w, coordinates := c, chart := Q
    iT6 := hal, iT7 := hbr, point := haQ, centered := hQzero
    bc4 := hQW, dZf := akn, iT8 := bfn, eih := adH
    support := J, source := P, fixed := P₀, cw8 := T
    arP := L, aH3 := L₀, plane := plane, parameter := q
    radius := ρ, radius_pos := hρ, duA := hJ, fv0 := hcv
    aTZ := hJQ, cWd := bQY, eDz := hclosed
    a9B := hP, ayU := hPs, a3y := dIO
    iT9 := hP₀, bU8 := a55
    f9Q := hq, c49 := hqi, fv3 := aEo
    ci7 := hT, subdivision := hTJ, bQ7 := hLT, bKl := hLs
    bYV := hqL, cw5 := mWr, dJp := iUg, eDy := kL
    mWl := mWs, mWm := mWt
    iUa := fun v hv hi ↦ abz v hv (aEo v (hLs.subset (L.vertices_subset_space hv)) hi)
    motion := H, bQ6 := a18
    signs := fun v hv hn u ↦ (hsign v hv hn u).2
    gVe := hzero, ehi := q7, position := arx
    dJq := T', bnE := L', iUb := hT', iUc := hT's
    iUd := mWv, e3e := mWw, iUe := mWx
    mWn := mWy, mWo := mWz, iUf := ac6
    mWp := fun v hv hi ↦ dIW v hv (aEo v (hLs.subset (L.vertices_subset_space hv)) hi)
    ambient := G, continuous := hG, bp3 := hGi, zero := aoQ
    formula := oA, outside := hout, eio := nT, dhn := hleft
    eid := afW, region := fun u ↦ (wD u).1
    fvX := anu, bbs := f9S }⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.aaU
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem cEK.abfP
    (L : Submodule ℤ V2) {α : Type*}
    {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
    {h : Qb (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h)
    (d : cEK L retained)
    (j : (V1 × V2) → d.initial.Carrier)
    (hj : e5 d.initial.charts j d.cMt.space)
    (hji : IsEmbedding (fun x : d.cMt.space ↦ j x))
    (hjR : MapsTo j d.cMt.space (d.initial.projection ⁻¹' aNW L retained))
    (kZ : ∀ x ∈ d.cMt.space,
      j x ∈ frontier (d.initial.projection ⁻¹' aNW L retained) ↔ x ∈ Rim)
    (oL : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (endpoint b, u) = d.initial.aRB d.ayU b u) :
    ∃ k : (V1 × V2) → aIU L retained,
      e5 (fun _ : Unit ↦ (aIU L retained).openPartialHomeomorphSubtypeCoe
        (b7R L retained)) k source ∧
      IsEmbedding (fun x : source ↦ k x) ∧ MapsTo k source (aNW L retained) ∧
      (∀ x ∈ Rim, (k x : V3) = h (coordinates x)) ∧
      ∀ x : source, k x ∈ frontier (aNW L retained) ↔
        x.val.1 ∈ sphere (0 : V1) 1 := by
  obtain ⟨k, hk, hki, hkR, bbt, abfR⟩ :=
    d.initial.abe0 d.q4R d.ayU j hj hji hjR kZ oL
  refine ⟨k, d.ayU ▸ hk, ?_, d.ayU ▸ hkR, ?_, ?_⟩
  · exact hki.comp (Homeomorph.setCongr d.ayU.symm).isEmbedding
  · rintro ⟨v, u⟩ ⟨hv, hu⟩
    obtain ⟨b, rfl⟩ := (ehS v).mp hv
    rw [abfR b ⟨u, hu⟩]
    exact d.brW _ ⟨aOb b, hu⟩
  · intro x
    have hx := bbt x (d.ayU.symm.subset x.property)
    exact hx.trans ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, x.property.2⟩⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem abeq {S D Q : Set E}
    (H : S ≃ₜ frontier (aqr 1)) (hH : H.f8)
    (hD : c8 (ℝ × ℝ) D Q) (hDS : D ⊆ S)
    (hout : (S \ D).Nonempty) :
    c8 (ℝ × ℝ) (S \ (D \ Q)) Q := by
  obtain ⟨f, hf, hfH⟩ := hH
  obtain ⟨g, hg, hgH⟩ := (show H.f8 from ⟨f, hf, hfH⟩).symm
  have hgf (x : E) (hx : x ∈ S) : g (f x) = x := by
    rw [← hfH ⟨x, hx⟩, ← hgH, H.symm_apply_apply]
  have hfg (y) (hy : y ∈ frontier (aqr 1)) : f (g y) = y := by
    rw [← hgH ⟨y, hy⟩, ← hfH, H.apply_symm_apply]
  have hfi : InjOn f S := by
    intro x hx y hy hxy
    exact (hgf x hx).symm.trans ((congrArg g hxy).trans (hgf y hy))
  have hgi : InjOn g (frontier (aqr 1)) := by
    intro x hx y hy hxy
    exact (hfg x hx).symm.trans ((congrArg f hxy).trans (hfg y hy))
  have hfs : f '' S = frontier (aqr 1) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hfH ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hfH, H.apply_symm_apply]
  have hgS (y) (hy : y ∈ frontier (aqr 1)) : g y ∈ S := by
    rw [← hgH ⟨y, hy⟩]
    exact (H.symm ⟨y, hy⟩).property
  have hqS := hD.1.trans hDS
  have hD' := hD.aqT hf hDS hfi
  have hdB : f '' D ⊆ frontier (aqr 1) := by
    rw [← hfs]
    exact image_mono hDS
  have bOA : (frontier (aqr 1) \ f '' D).Nonempty := by
    obtain ⟨x, hx, hxd⟩ := hout
    refine ⟨f x, hfs.subset (mem_image_of_mem f hx), ?_⟩
    rintro ⟨y, hy, hyx⟩
    exact hxd ((hfi (hDS hy) hx hyx) ▸ hy)
  have hball := eBN (h := 1) (Or.inl rfl)
  rw [← fsS (Or.inl rfl)] at hball
  have hcomp := hball.cc1
    (by simp [Module.finrank_prod]) hD' hdB bOA
  have wL := hcomp.aqT hg sdiff_subset hgi
  have dJk : g '' (f '' Q) = Q := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [hgf y (hqS hy)]
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf x (hqS hx)⟩
  have bb2 (T : Set E) (hTS : T ⊆ S) (y) (hy : y ∈ frontier (aqr 1)) :
      g y ∈ T ↔ y ∈ f '' T := by
    constructor
    · intro ht
      exact ⟨g y, ht, hfg y hy⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [hgf x (hTS hx)]
  have aber : g '' (frontier (aqr 1) \ (f '' D \ f '' Q)) = S \ (D \ Q) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hgS y hy.1, ?_⟩
      rintro ⟨hd, hnq⟩
      exact hy.2 ⟨(bb2 D hDS y hy.1).mp hd,
        fun hq ↦ hnq ((bb2 Q hqS y hy.1).mpr hq)⟩
    · rintro ⟨hx, hnot⟩
      have hfB := hfs.subset (mem_image_of_mem f hx)
      refine ⟨f x, ⟨hfB, ?_⟩, hgf x hx⟩
      rintro ⟨hd, hnq⟩
      have hxd := (bb2 D hDS (f x) hfB).mpr hd
      rw [hgf x hx] at hxd
      exact hnot ⟨hxd, fun hq ↦ hnq (mem_image_of_mem f hq)⟩
  rwa [dJk, aber] at wL
open Classical in
theorem iTG
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space) (hcount : K.aiu = 1) (hLK : L ≤ K)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if s ∈ L.faces then 1 else 2) :
    c8 (ℝ × ℝ) K.space L.space := by
  classical
  obtain ⟨J, hJ, hJs, H, hH⟩ := abes
    K L hK hpure abz hconn hcount hLK gamma kN fq
  let z : E → E × ℝ := fun x ↦ (x, 0)
  have hcap := (f9F true gamma kN).blH
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have abet : aU5 true L.space ⊆ J.space := by
    rw [hJs]
    exact subset_union_right
  have hnot : (K.space \ L.space).Nonempty := by
    by_contra hn
    have hsub : K.space ⊆ L.space := by
      intro x hx
      by_contra hxl
      exact hn ⟨x, hx, hxl⟩
    have hKL := K.bYR K L le_rfl hLK hsub
    obtain ⟨x, hx⟩ := hconn.nonempty
    obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hc, _⟩ := hpure s hs
    have hdim := (cVz L (hK.subset hLK) gamma kN).1 t (hKL ht)
    omega
  have hout : (J.space \ aU5 true L.space).Nonempty := by
    obtain ⟨x, hx, hxl⟩ := hnot
    refine ⟨z x, hJs.symm.subset (Or.inl (mem_image_of_mem z hx)), ?_⟩
    intro mMu
    exact hxl ((eh7 true L.space).subset
      ⟨mMu, mem_univ _, rfl⟩).1
  have aj9 := abeq H hH hcap abet hout
  have o7 : J.space \ (aU5 true L.space \ L.space ×ˢ {0}) =
      z '' K.space := by
    ext x
    rw [hJs]
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · exact hx
      · have hq : x ∈ L.space ×ˢ ({0} : Set ℝ) := by
          by_contra hnq
          exact hnot ⟨hx, hnq⟩
        exact ⟨x.1, SimplicialComplex.zV hLK hq.1,
          Prod.ext rfl hq.2.symm⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Or.inl (mem_image_of_mem z hy), ?_⟩
      rintro ⟨mL6, hnq⟩
      exact hnq ((eh7 true L.space).subset ⟨mL6, mem_univ _, rfl⟩)
  rw [o7] at aj9
  let fst : (E × ℝ) →ᴬ[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  have hi : InjOn fst (z '' K.space) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg z he
  have hpair := aj9.affine_image fst hi
  have hbase : fst '' (z '' K.space) = K.space := by
    rw [image_image]
    exact image_id _
  have lW : fst '' (L.space ×ˢ ({0} : Set ℝ)) = L.space := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ hy.1, fun hx ↦ ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩⟩
  rwa [hbase, lW] at hpair
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
local notation "V2" => (Fin 2 → ℝ)
local notation "Ann" => m9 8 1
open Classical in
theorem mVA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (hconn : IsConnected K.space) (hzero : K.aiu = 0)
    (L : Bool → SimplicialComplex ℝ E) (hLK : ∀ b, L b ≤ K)
    (gamma : ∀ b, sphere (0 : V2) 1 ≃ₜ (L b).space)
    (kN : ∀ b, (gamma b).f8)
    (hdis : Disjoint (L false).space (L true).space)
    (fq : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ b, s ∈ (L b).faces then 1 else 2) :
    ∃ H : Ann ≃ₜ K.space, H.f8 ∧
      (∀ p : Ann, depth 8 (p : ℝ × ℝ) = -1 ↔ (H p : E) ∈ (L false).space) ∧
      (∀ p : Ann, depth 8 (p : ℝ × ℝ) = 1 ↔ (H p : E) ∈ (L true).space) := by
  classical
  obtain ⟨J, _, hJs, e, he⟩ := abdD K hK hpure abz
    hconn hzero L hLK gamma kN hdis fq
  let d := fun b ↦ aU5 b (L b).space
  let q := fun b ↦ (L b).space ×ˢ ({0} : Set ℝ)
  have hd (b : Bool) : c8 (ℝ × ℝ) (d b) (q b) :=
    (f9F b (gamma b) (kN b)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hdJ (b : Bool) : d b ⊆ J.space := by
    rw [hJs]
    cases b
    · exact fun _ h ↦ Or.inl (Or.inr h)
    · exact fun _ h ↦ Or.inr h
  have hcv : Convex ℝ (aoI.aqr 1) := by
    rw [aoI.cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i ↦ (convex_Iic 0).affine_preimage
      (aoI.ci2 1 i)
  obtain ⟨A, hA, hA0, hA1⟩ := abdy e he
    (aoI.cMf (Or.inl rfl)) hcv
    (aoI.c43 (Or.inl rfl))
    (by simp [Module.finrank_prod]) (hd false) (hd true) (hdJ false) (hdJ true)
    (q6F hdis)
  let Z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have cZY (b : Bool) : q b ⊆ Z '' K.space := by
    rintro x ⟨hx, hx0⟩
    exact ⟨x.1, SimplicialComplex.zV (hLK b) hx, Prod.ext rfl hx0.symm⟩
  have adH (x : E × ℝ) (hx : x ∈ Z '' K.space) : x.2 = 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    rfl
  have o7 : J.space \ ((d false \ q false) ∪ (d true \ q true)) = Z '' K.space := by
    apply Subset.antisymm
    · intro x hx
      rcases hJs.subset hx.1 with (h | h) | h
      · exact h
      · exact cZY false (by
          by_contra hq
          exact hx.2 (Or.inl ⟨h, hq⟩))
      · exact cZY true (by
          by_contra hq
          exact hx.2 (Or.inr ⟨h, hq⟩))
    · intro x hx
      refine ⟨hJs.symm.subset (Or.inl (Or.inl hx)), ?_⟩
      have hq (b : Bool) (hxd : x ∈ d b) : x ∈ q b :=
        (eh7 b (L b).space).subset ⟨hxd, trivial, adH x hx⟩
      rintro (h | h)
      · exact h.2 (hq false h.1)
      · exact h.2 (hq true h.1)
  have hZ : fF Z K.space :=
    ⟨K, hK, rfl, K.wY Z⟩
  obtain ⟨B, hB, a2K⟩ := hZ.akI
    (fun x _ y _ h ↦ congrArg Prod.fst h)
  let A' := A.trans (Homeomorph.setCongr o7)
  let H := A'.trans B.symm
  have hval (p : Ann) : Z (H p) = (A p : E × ℝ) := by
    calc
      _ = (B (H p) : E × ℝ) := (a2K (H p)).symm
      _ = (A p : E × ℝ) := congrArg Subtype.val (B.apply_symm_apply (A' p))
  refine ⟨H, (hA.setCongr rfl o7).trans hB.symm, ?_, ?_⟩
  · intro p
    apply (hA0 p).trans
    rw [← hval p]
    change ((H p : E) ∈ (L false).space ∧ (0 : ℝ) ∈ ({0} : Set ℝ)) ↔ _
    simp only [mem_singleton_iff, and_true]
  · intro p
    apply (hA1 p).trans
    rw [← hval p]
    change ((H p : E) ∈ (L true).space ∧ (0 : ℝ) ∈ ({0} : Set ℝ)) ↔ _
    simp only [mem_singleton_iff, and_true]
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E β : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Fintype β]
open Classical in
theorem f9H
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (L : β → SimplicialComplex ℝ E) (hLK : ∀ i, L i ≤ K)
    (hdis : Pairwise (fun i j ↦ Disjoint (L i).space (L j).space))
    (gamma : ∀ i, sphere (0 : Fin 2 → ℝ) 1 ≃ₜ (L i).space)
    (kN : ∀ i, (gamma i).f8)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
        if ∃ i, s ∈ (L i).faces then 1 else 2) :
    K.aiu ≤ 2 - (Nat.card β : ℤ) := by
  classical
  let : Fintype K.faces := hK.fintype
  let : Fintype K.vertices := (K.asy hK).fintype
  let KA := K.lJ.toPreAbstractSimplicialComplex
  let B (i : β) (e : Edge KA) : Prop :=
    e.val.map (Function.Embedding.subtype _) ∈ (L i).faces
  have hL (i : β) : (L i).faces.Finite := hK.subset (hLK i)
  have htri := K.eCE
    (K.eCF hK
      (fun s hs ↦ by
        obtain ⟨t, ht, htc, hst⟩ := hpure s hs
        exact ⟨t, ht, hst, htc⟩)
      hconn (fun v hv ↦ by simpa only [K.aYo] using abz v hv))
  have r7 := K.bns hK hconn
  have bQO (e : Edge KA) :
      (azV KA e).card = if ∃ i, B i e then 1 else 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have aKY : ∀ i j, i ≠ j → ∀ e, B i e → ¬ B j e := by
    intro i j hij e hei hej
    obtain ⟨v, hv⟩ := (L i).nonempty_of_mem_faces hei
    exact Set.disjoint_left.mp (hdis hij)
      ((L i).convexHull_subset_space hei (subset_convexHull ℝ _ hv))
      ((L j).convexHull_subset_space hej (subset_convexHull ℝ _ hv))
  have hne (i : β) : ∃ e, B i e :=
    K.abdL (L i) (hLK i) (hL i) (gamma i) (kN i)
  have bap (i : β) : (apR KA).dualMap (dus KA (B i)) = 0 := by
    obtain ⟨_, _, _, hdegree, _⟩ :=
      PoincareMT.aY.dO.Annuli.cVz (L i) (hL i) (gamma i) (kN i)
    exact K.abdM (L i) (hLK i) hdegree
  have h0 := (apR KA).finrank_range_add_finrank_ker
  rw [K.lJ.f9e r7,
    Module.finrank_pi] at h0
  have h1 := (apR KA).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    Module.finrank_pi] at h1
  have hcount : Nat.card K.vertices + Nat.card (Triangle KA) + Nat.card β ≤
      Nat.card (Edge KA) + 2 := by
    cases isEmpty_or_nonempty β with
    | inr hβ =>
      let : Nonempty β := hβ
      have hbound := abdN KA B aKY hne bap bQO htri
      simp only [Nat.card_eq_fintype_card] at hbound ⊢
      omega
    | inl hβ =>
      let : IsEmpty β := hβ
      have htwo (e : Edge KA) : (azV KA e).card = 2 := by
        rw [bQO, if_neg (by rintro ⟨i, _⟩; exact isEmptyElim i)]
      have h2 := (ak5 KA).dualMap.finrank_range_add_finrank_ker
      rw [kjT KA htwo htri,
        Subspace.dual_finrank_eq, Module.finrank_pi] at h2
      have hTZ : LinearMap.range (ak5 KA).dualMap ≤
          LinearMap.ker (apR KA).dualMap := by
        rintro _ ⟨c, rfl⟩
        apply LinearMap.ext
        intro f
        change c (ak5 KA (apR KA f)) = 0
        rw [dgW, map_zero]
      have hle := Submodule.finrank_mono hTZ
      simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero] at ⊢
      omega
  rw [K.dut]
  change (Nat.card K.vertices : ℤ) - Nat.card (Edge KA) + Nat.card (Triangle KA) ≤ _
  omega
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
local notation "Left" => Set.prod Q (Icc (-1 : ℝ) (-1 / 2))
local notation "Middle" => Set.prod Q (Icc (-1 / 2 : ℝ) 0)
local notation "Right" => Set.prod Q (Icc (0 : ℝ) 1)
theorem abcN
    {X : Type*} {B : Set P2} {a : P2 → X} {g : (V2 × ℝ) → X}
    (copy : B ≃ₜ Middle) (ha : InjOn a B)
    (hvalue : ∀ x : B, g (copy x) = a x) : InjOn g Middle := by
  intro x hx y hy hxy
  let u := copy.symm ⟨x, hx⟩
  let v := copy.symm ⟨y, hy⟩
  have huv : a u = a v := by
    rw [← hvalue u, ← hvalue v]
    simpa only [u, v, Homeomorph.apply_symm_apply] using hxy
  have heq : u = v := Subtype.ext (ha u.property v.property huv)
  have hh := congrArg (fun p : B ↦ (copy p : V2 × ℝ)) heq
  simpa only [u, v, Homeomorph.apply_symm_apply] using hh
theorem abcM
    {E X : Type*} [Qc E] {O I : Set E} {B : Set P2}
    {f : E → X} {a : P2 → X} {g : (V2 × ℝ) → X} {iG : Set X}
    (a0e : O ≃ₜ Left) (br0 : B ≃ₜ Middle) (a59 : I ≃ₜ Right)
    (ha : InjOn a B) (hO : ∀ x : O, g (a0e x) = f x)
    (hA : ∀ x : B, g (br0 x) = a x) (hI : ∀ x : I, g (a59 x) = f x)
    (gUS : a '' B ⊆ iG)
    (iG0 : ∀ x : O, f x ∈ iG → (a0e x : V2 × ℝ).2 = -1 / 2)
    (kjf : ∀ x : I, f x ∈ iG → (a59 x : V2 × ℝ).2 = 0) :
    ∀ z ∈ Middle, ∀ w ∈ Cyl, g w = g z → w = z := by
  have hinj := abcN br0 ha hA
  intro z hz w hw hvalue
  have iS6 : g z ∈ iG := by
    let u := br0.symm ⟨z, hz⟩
    have hu := gUS (mem_image_of_mem a u.property)
    rw [← hA u] at hu
    simpa only [u, Homeomorph.apply_symm_apply] using hu
  have q5M : g w ∈ iG := hvalue ▸ iS6
  have hwM : w ∈ Middle := by
    by_cases hlo : w.2 ≤ -1 / 2
    · have hwL : w ∈ Left := ⟨hw.1, hw.2.1, hlo⟩
      let x := a0e.symm ⟨w, hwL⟩
      have mUh : f x ∈ iG := by
        rw [← hO x]
        simpa only [x, Homeomorph.apply_symm_apply] using q5M
      have ht := iG0 x mUh
      simp only [x, Homeomorph.apply_symm_apply] at ht
      exact ⟨hw.1, by rw [ht]; exact ⟨le_rfl, by norm_num⟩⟩
    · by_cases hhi : 0 ≤ w.2
      · have hwR : w ∈ Right := ⟨hw.1, hhi, hw.2.2⟩
        let x := a59.symm ⟨w, hwR⟩
        have mUh : f x ∈ iG := by
          rw [← hI x]
          simpa only [x, Homeomorph.apply_symm_apply] using q5M
        have ht := kjf x mUh
        simp only [x, Homeomorph.apply_symm_apply] at ht
        exact ⟨hw.1, by rw [ht]; exact ⟨by norm_num, le_rfl⟩⟩
      · exact ⟨hw.1, (lt_of_not_ge hlo).le, (lt_of_not_ge hhi).le⟩
  exact hinj hwM hz hvalue
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => (Set.prod Q (Icc (-1 : ℝ) 1) : Set (V2 × ℝ))
local notation "Left" => (Set.prod Q (Icc (-1 : ℝ) (-(1 / 2 : ℝ))) : Set (V2 × ℝ))
local notation "Middle" => (Set.prod Q (Icc (-(1 / 2 : ℝ)) 0) : Set (V2 × ℝ))
local notation "Right" => (Set.prod Q (Icc (0 : ℝ) 1) : Set (V2 × ℝ))
theorem abcz
    {E X : Type*} [Qc E] {O I : Set E} {L d : ℝ}
    (outer : Cyl ≃ₜ O) (inner : Cyl ≃ₜ I)
    (a0e : O ≃ₜ Left) (br0 : m9 L d ≃ₜ Middle)
    (a59 : I ≃ₜ Right) (f : E → X) (a : P2 → X) (g : (V2 × ℝ) → X)
    (hvO : ∀ x : O, g (a0e x) = f x)
    (hvA : ∀ x : m9 L d, g (br0 x) = a x)
    (hvI : ∀ x : I, g (a59 x) = f x)
    (abcH : ∀ x : O, (a0e x).val.2 = ((outer.symm x).val.2 - 3) / 4)
    (mUe : ∀ x : I, (a59 x).val.2 = ((inner.symm x).val.2 + 1) / 2)
    {Z : Set X}
    (hO : ∀ x : O, f x ∈ Z ↔ (outer.symm x).val.2 = -1)
    (hA : ∀ x : m9 L d, a x ∉ Z)
    (hI : ∀ x : I, f x ∈ Z ↔ (inner.symm x).val.2 = 1) :
    ∀ x : Cyl, g x ∈ Z ↔ x.val.2 = -1 ∨ x.val.2 = 1 := by
  intro x
  by_cases hlo : x.val.2 ≤ -(1 / 2 : ℝ)
  · let y : O := a0e.symm ⟨x, x.property.1, x.property.2.1, hlo⟩
    have hxy : (a0e y : V2 × ℝ) = x := congrArg Subtype.val (a0e.apply_symm_apply _)
    change g x.val ∈ Z ↔ _
    rw [← hxy, hvO, hO, abcH]
    constructor
    · intro h
      exact Or.inl (by rw [h]; norm_num)
    · rintro (h | h)
      · linarith
      · linarith [(outer.symm y).property.2.2]
  by_cases hhi : x.val.2 ≤ 0
  · let y : m9 L d := br0.symm ⟨x, x.property.1, (lt_of_not_ge hlo).le, hhi⟩
    have hxy : (br0 y : V2 × ℝ) = x := congrArg Subtype.val (br0.apply_symm_apply _)
    have hnot : g x.val ∉ Z := by rw [← hxy, hvA]; exact hA y
    constructor
    · exact fun h ↦ (hnot h).elim
    · rintro (h | h) <;> exfalso <;> linarith
  · let y : I := a59.symm ⟨x, x.property.1, (lt_of_not_ge hhi).le, x.property.2.2⟩
    have hxy : (a59 y : V2 × ℝ) = x := congrArg Subtype.val (a59.apply_symm_apply _)
    change g x.val ∈ Z ↔ _
    rw [← hxy, hvI, hI, mUe]
    constructor
    · intro h
      exact Or.inr (by rw [h]; norm_num)
    · rintro (h | h)
      · linarith [(inner.symm y).property.2.1]
      · linarith
theorem abcy
    {X : Type*} {O I : Set P2} {L d : ℝ} (f : P2 → X) (Z : Set X)
    (hf : ∀ x ∈ m9 L d, f x ∈ Z ↔ depth L x = -d ∨ depth L x = d)
    (hOS : O ⊆ m9 L d) (hIS : I ⊆ m9 L d)
    (abcI : ∀ x : O, depth L x < d) (abcJ : ∀ x : I, -d < depth L x)
    (outer : Cyl ≃ₜ O) (inner : Cyl ≃ₜ I)
    (o9 : ∀ x : Cyl, x.val.2 = -1 ↔ depth L (outer x : P2) = -d)
    (hinner : ∀ x : Cyl, x.val.2 = 1 ↔ depth L (inner x : P2) = d) :
    (∀ x : O, f x ∈ Z ↔ (outer.symm x).val.2 = -1) ∧
      (∀ x : I, f x ∈ Z ↔ (inner.symm x).val.2 = 1) := by
  constructor
  · intro x
    have hh := o9 (outer.symm x)
    rw [outer.apply_symm_apply] at hh
    rw [hf x (hOS x.property), hh]
    exact or_iff_left (ne_of_lt (abcI x))
  · intro x
    have hh := hinner (inner.symm x)
    rw [inner.apply_symm_apply] at hh
    rw [hf x (hIS x.property), hh]
    exact or_iff_right (ne_of_gt (abcJ x))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
  {h : Qb (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
theorem abax (d : cEK L retained)
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source) :
    let g := fun b ↦ d.f9c.graph ∘ d.stage.ehT b
    (∀ b, fF (g b) Q2) ∧
    (∀ b, InjOn (g b) Q2) ∧
    (∀ b, MapsTo (g b) Q2 d.f9c.boundary.space) ∧
    Disjoint (g false '' Q2) (g true '' Q2) := by
  classical
  let N := d.f9c
  let F := N.graph
  let rim := d.stage.aRB d.ayU
  let J := N.homeomorph
  have q4S (b : Bool) (u : Q2) : rim b u ∈ N.region :=
    N.ayI (d.stage.fvw d.ayU b (mem_range_self u))
  have ki1 (b : Bool) : Function.Injective (rim b) :=
    (d.stage.q4J d.ayU b
      (mTs L retained hsource d.brW b)).injective
  have abay : Disjoint (range (rim false)) (range (rim true)) :=
    d.stage.abaf d.ayU
      (q4K L retained hsource d.brW)
  have hFeq (b c : Bool) (u v : Q2) (heq : F (rim b u) = F (rim c v)) :
      rim b u = rim c v := by
    have hh : J ⟨rim b u, q4S b u⟩ = J ⟨rim c v, q4S c v⟩ := by
      apply Subtype.ext
      rw [N.bnB, N.bnB]
      exact heq
    exact congrArg Subtype.val (J.injective hh)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    let K := aK2.aSn a7i
    have hK := aK2.bew a7i
    have hKs : K.space = Q2 :=
      (aK2.a69 a7i).trans
        bD9
    have hPL := d.stage.ki0 d.ayU b
    rw [← hKs] at hPL
    simpa only [hKs] using hPL.aQN K hK N.dYd
  · intro b u hu v hv huv
    exact congrArg Subtype.val (ki1 b (hFeq b b ⟨u, hu⟩ ⟨v, hv⟩ huv))
  · intro b u hu
    rw [N.bM0]
    refine ⟨rim b ⟨u, hu⟩, ?_, rfl⟩
    apply N.ki2 (afx.endpoint b, u)
      (d.ayU.symm.subset ⟨sphere_subset_closedBall (aOb b), hu⟩)
    exact (d.brS ⟨(afx.endpoint b, u),
      sphere_subset_closedBall (aOb b), hu⟩).mpr (aOb b)
  · apply disjoint_left.mpr
    rintro z ⟨u, hu, huz⟩ ⟨v, hv, hvz⟩
    have heq := hFeq false true ⟨u, hu⟩ ⟨v, hv⟩ (huz.trans hvz.symm)
    exact disjoint_left.mp abay (mem_range_self ⟨u, hu⟩) ⟨⟨v, hv⟩, heq.symm⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem anD.iTk
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (p : D.sample → ℝ × V3) (hps : p ∈ s) :
    letI : Fintype D.complex.faces := D.aJU.fintype
    ∃ (x y : V2) (C : aU6 e f R x y) (J : ax3 (D.sample → ℝ × V3)),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      J.disk = (D.complex.m6 s).space ∧
      J.rim = ((D.complex.m6 s).link (s.centroid ℝ id)).space ∧
      J.coordinate = (fun j z => C.chart (D.inverse z) j.castSucc) ∧
      J.center = s.centroid ℝ id ∧
      ∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
        t ∈ ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).faces ∧
        s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
  classical
  let : Fintype D.complex.faces := D.aJU.fintype
  obtain ⟨x, y, C, hC, n8, mJ, aer, hJ, hJA, ahM⟩ :=
    D.mU6 lP s hs hcard p hps
  let K := D.complex.m6 s
  let N (j : Fin 2) := (D.complex.jZ p).ayT
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}
  let _ (j : Fin 2) : Fintype (N j).faces :=
    ((D.complex.jZ p).bUR _
      (SimplicialComplex.bnr D.aJU p)).fintype
  choose t ht u hu hst hsu htc huc htu hco hI hmI hbI hzero fq hneg hpos bLB nZ
    using ahM
  let endpoint (j : Fin 2) (b : Bool) := if b then (u j).centroid ℝ id else (t j).centroid ℝ id
  have c2b : K.space ⊆ (D.complex.jZ p).space := by
    intro z hz
    have hzV := SimplicialComplex.zV
      (D.complex.a04 (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := SimplicialComplex.mem_space_iff.mp hzV
    obtain ⟨w, hw, hvw⟩ := D.complex.bHa
      (D.aKw (D.axis.ala hs hps)) hv
    exact (D.complex.jZ p).convexHull_subset_space hw (hvw hzv)
  have hKK : K.space ⊆ D.complex.space := c2b.trans
    (SimplicialComplex.zV (show D.complex.jZ p ≤ D.complex
      from fun _ ht => ht.1))
  let lam (j : Fin 2) (z : D.sample → ℝ × V3) := C.chart (D.inverse z) j.castSucc
  have hcont (j : Fin 2) : ContinuousOn (lam j) K.space :=
    (continuous_apply j.castSucc).comp_continuousOn
      (C.chart.continuousOn.comp (D.bbs.continuousOn.mono hKK)
        (fun _ hz => hC (c2b hz)))
  have hball (j : Fin 2) : c8 ℝ (K.space ∩ {z | lam j z = 0})
      {endpoint j false, endpoint j true} := by
    rw [← hzero j]
    exact hI j
  have hmid (j : Fin 2) : s.centroid ℝ id ∈ (K.space ∩ {z | lam j z = 0}) \
      {endpoint j false, endpoint j true} := by
    rw [← hzero j]
    exact hmI j
  have lW (j : Fin 2) : (K.link (s.centroid ℝ id)).space ∩ {z | lam j z = 0} =
      {endpoint j false, endpoint j true} := by
    change (K.link (s.centroid ℝ id)).space ∩ {z | lam j z = 0} =
      {(t j).centroid ℝ id, (u j).centroid ℝ id}
    rw [← fq j, hzero j]
    ext z
    exact ⟨fun hz => ⟨⟨hJ.1 hz.1, hz.2⟩, hz.1⟩, fun hz => ⟨hz.2, hz.1.2⟩⟩
  have mD : (K.space ∩ {z | lam 0 z = 0}) ∩
      (K.space ∩ {z | lam 1 z = 0}) = {s.centroid ℝ id} := by
    rw [← hJA]
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.1, (mJ z (c2b h0.1)).mpr
        ⟨interior_subset (lP (D.inverse z).property), h0.2, h1.2⟩⟩
    · rintro ⟨hz, hzA⟩
      have h := (mJ z (c2b hz)).mp hzA
      exact ⟨⟨hz, h.2.1⟩, hz, h.2.2⟩
  let J : ax3 (D.sample → ℝ × V3) := {
    disk := K.space
    rim := (K.link (s.centroid ℝ id)).space
    coordinate := lam
    center := s.centroid ℝ id
    endpoint := endpoint
    cV1 := hJ
    a8N := hcont
    iTp := hball
    cWd := hmid
    iTq := lW
    f9A := mD
    dY9 := by intro j b; cases b; exact hneg j; exact hpos j
    iTr := by intro j; rw [← hzero j]; exact bLB j }
  refine ⟨x, y, C, J, hC, n8, mJ, rfl, rfl, rfl, rfl, ?_⟩
  intro j b
  cases b
  · exact ⟨t j, ht j, hst j, htc j, rfl⟩
  · exact ⟨u j, hu j, hsu j, huc j, rfl⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.q8U
    (D : aT0 old i) (j : Fin 2) :
    (D.clips j.castSucc).space ∩ aac f D2 =
      old.pieces (if j = 0 then i else old.mate i) := by
  have hinj (k : Fin 2) : InjOn f (D.source k.castSucc).space := by
    have he : IsEmbedding (fun x : (D.source k.castSucc).space ↦ f x) := by
      fin_cases k
      · exact D.brY
      · exact D.brZ
    intro x hx y hy hxy
    exact congrArg Subtype.val (he.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  ext x
  constructor
  · rintro ⟨gad, duD⟩
    have ax7 := ((D.bbw j.castSucc).2.1.subset gad).1
    have aj8 := ((D.bbw j.castSucc).2.1.subset gad).2
    let y := old.ae4 ⟨x, duD⟩
    have hfy : f y = f x := old.cMq ⟨x, duD⟩
    have aMC : f y ∈ D.core := hfy ▸ aj8
    have dRJ := D.b3s y y.property.1 (D.bem aMC)
    have b7s : (y : V2) ∈ (D.source j.rev.castSucc).space := by
      fin_cases j
      · rcases dRJ with hy0 | hy1
        · exact False.elim (old.dg7 ⟨x, duD⟩
            (hinj 0 hy0 ax7 hfy))
        · exact hy1
      · rcases dRJ with hy0 | hy1
        · exact hy0
        · exact False.elim (old.dg7 ⟨x, duD⟩
            (hinj 1 hy1 ax7 hfy))
    have a6E : f x ∈ f '' (D.source 0).space ∩ f '' (D.source 1).space := by
      fin_cases j
      · exact ⟨⟨x, ax7, rfl⟩, ⟨y, b7s, hfy⟩⟩
      · exact ⟨⟨y, b7s, hfy⟩, ⟨x, ax7, rfl⟩⟩
    have aar := D.intersection.subset ⟨D.bem aj8, a6E⟩
    have aiE := (old.cES i x duD.1).mp aar
    fin_cases j
    · rcases aiE with hi | hm
      · exact hi
      · exact False.elim (disjoint_left.mp D.disjoint ax7 (D.eC8 hm))
    · rcases aiE with hi | hm
      · exact False.elim (disjoint_left.mp D.disjoint (D.eC7 hi) ax7)
      · exact hm
  · intro hx
    have duD := old.aDw (if j = 0 then i else old.mate i) hx
    have ax7 : x ∈ (D.source j.castSucc).space := by
      fin_cases j
      · exact D.eC7 hx
      · exact D.eC8 hx
    have aar : f x ∈ f '' old.pieces i := by
      fin_cases j
      · exact mem_image_of_mem f hx
      · exact (old.gVr i).subset (mem_image_of_mem f hx)
    exact ⟨(D.bbw j.castSucc).2.1.symm.subset
      ⟨ax7, show f x ∈ D.core from interior_subset (D.bEi aar)⟩,
      duD⟩
theorem aT0.abh3
    (D : aT0 old i) (A : Fin 2 → Set V2)
    (hA : ∀ j, A j ⊆ (D.clips j.castSucc).space)
    (aeG : ∀ j, old.pieces (if j = 0 then i else old.mate i) ⊆ A j) :
    (∀ j, A j ∩ aac f D2 = old.pieces (if j = 0 then i else old.mate i)) ∧
      ∀ k, k ≠ i → k ≠ old.mate i → ∀ j, Disjoint (old.pieces k) (A j) := by
  have hinter (j : Fin 2) : A j ∩ aac f D2 =
      old.pieces (if j = 0 then i else old.mate i) := by
    apply Subset.antisymm
    · rintro x ⟨hx, hd⟩
      exact (D.q8U j).subset ⟨hA j hx, hd⟩
    · intro x hx
      exact ⟨aeG j hx, old.aDw _ hx⟩
  refine ⟨hinter, ?_⟩
  intro k hki hkm j
  apply disjoint_left.mpr
  intro x hx hxA
  have hxs := (hinter j).subset ⟨hxA, old.aDw k hx⟩
  fin_cases j
  · exact disjoint_left.mp (old.disjoint hki) hx hxs
  · exact disjoint_left.mp (old.disjoint hkm) hx hxs
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open dO
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aap0
    (P : Fin 3 → SimplicialComplex ℝ V3) (hP : ∀ i, (P i).faces.Finite)
    {m : ℕ} (L : Polygon V3 (m + 3)) (hL : L.vH)
    (hLi : Function.Injective L) (hPL : (P 2).space = L.boundary ℝ)
    {W : Set V3} (hW : IsOpen W) (hLW : L.boundary ℝ ⊆ W)
    (aZ6 : ∀ x ∈ W, x ∈ L.boundary ℝ ↔ x ∈ (P 0).space ∧ x ∈ (P 1).space)
    (abp : ∀ x ∈ L.boundary ℝ, ∃ B : Qb V3 V3,
      x ∈ B.source ∧ B ∈ jz V3 ∧
      ∀ (i : Fin 2) y, y ∈ B.source → (y ∈ (P i.castSucc).space ↔ B y i.castSucc = 0))
    (f : Fin 2 → V3 → V2)
    (hf : ∀ i, fF (f i) (P i.castSucc).space)
    (hfi : ∀ i, InjOn (f i) (P i.castSucc).space) :
    ∃ (n : ℕ) (sigma : C3 → V3),
      fF sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      MapsTo sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) W ∧
      L.boundary ℝ ⊆ interior (sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3))) ∧
      (∀ k (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))),
        sigma x ∈ (P k.castSucc).space ↔ (x : C3).1 ∈ alP k) ∧
      (∀ x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x ∈ L.boundary ℝ ↔ (x : C3).1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) = L.boundary ℝ ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ (x : C3).1 = (y : C3).1 ∧
          ((x : C3).2 = (y : C3).2 ∨
            ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3) ∨
            ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3)) := by
  classical
  obtain ⟨n, closing, sigma, aUT, hSW, hInt, kcr, aIK, aap1, bYF⟩ :=
    aap2 P hP L hL hLi hPL hW hLW aZ6 abp
  have hLP (j : Fin 2) : L.boundary ℝ ⊆ (P j.castSucc).space := by
    intro x hx
    have h := (aZ6 x (hLW hx)).mp hx
    fin_cases j
    · exact h.1
    · exact h.2
  have bYG (j : Fin 2) : ∃ k : ℕ, ∃ Q : Polygon V2 (k + 3),
      Function.Injective Q ∧ Q.vH ∧ Q.boundary ℝ = f j '' L.boundary ℝ :=
    L.brO hL hLi (hf j) (hLP j) ((hfi j).mono (hLP j))
  choose k Q hQi hQ hQb using bYG
  choose u hu huf using fun j => (hf j).akI (hfi j)
  have gva (j : Fin 2) (z : (P j.castSucc).space) :
      (u j z : V2) ∈ (Q j).boundary ℝ ↔ (z : V3) ∈ L.boundary ℝ := by
    rw [huf, hQb]
    constructor
    · rintro ⟨x, hx, heq⟩
      exact (hfi j) (hLP j hx) z.property heq ▸ hx
    · exact fun hz => mem_image_of_mem (f j) hz
  have bzc := qM9
    (by positivity : (0 : ℝ) < n + 3) sigma closing aUT bYF
    (fun j => (P j.castSucc).space) (fun j => f j '' (P j.castSucc).space)
    (L.boundary ℝ) u hu k Q hQ hQi kcr aIK gva
  have aap3 : closing = fun _ => true := funext bzc
  refine ⟨n, sigma, aUT, hSW, hInt, kcr, aIK, aap1, ?_⟩
  intro x y
  rw [bYF, aap3]
  simp only [egb, ↓reduceIte, one_mul, Prod.eta]
  constructor
  · rintro (h | h | h)
    · cases h
      exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨h.2.2, Or.inr (Or.inl ⟨h.1, h.2.1⟩)⟩
    · exact ⟨h.2.2.symm, Or.inr (Or.inr ⟨h.1, h.2.1⟩)⟩
  · rintro ⟨hxy, h | h | h⟩
    · exact Or.inl (Subtype.ext (Prod.ext hxy h))
    · exact Or.inr (Or.inl ⟨h.1, h.2, hxy⟩)
    · exact Or.inr (Or.inr ⟨h.1, h.2, hxy.symm⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem a4S.aatc
    {E X : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qc X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces)
    (Q : Qb X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {S : Set X} (arx : a4S Q S g s A) :
    ∃ (γ : Type) (_ : Finite γ) (d r : γ → Set V3),
      (Pairwise fun i j => Disjoint (d i) (d j)) ∧
      Q.symm '' (⋃ i, d i) = S ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (⋃ i, d i) ⊆ convexHull ℝ (A '' (s : Set E)) ∩ Q.target ∧
      ∀ i, c8 ℝ (d i) (r i) ∧
        r i = d i ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) ∧
        ∀ a : Finset E, a ⊆ s → a.card = 2 →
          ¬ r i ⊆ convexHull ℝ (A '' (a : Set E)) := by
  classical
  obtain ⟨G, hG, hGT, hdim, aar, hint, hext, hfinite,
    _, aqe, fq⟩ := arx
  let t := s.image A
  have ht : t.Nonempty := Finset.image_nonempty.mpr (K.nonempty_of_mem_faces hs)
  have hind : AffineIndependent ℝ ((↑) : t → V3) := by
    change AffineIndependent ℝ ((↑) : ↥((s.image A : Finset V3) : Set V3) → V3)
    rw [Finset.coe_image]
    exact gRh K g hgi hs Q A hmap hA
  have c4D : (t : Set V3) = A '' (s : Set E) := Finset.coe_image
  obtain ⟨o7, hdis, awT⟩ := G.aatd hG hdim
    t ht hind (by simpa only [c4D] using hGT.trans inter_subset_left)
    (by simpa only [c4D] using hfinite)
    (by simpa only [c4D] using hint) (by simpa only [c4D] using hext)
    (by simpa only [c4D] using fq)
  let γ := G.lJ.pZ.ConnectedComponent
  let d : γ → Set V3 := fun C => C.toSimpleGraph.akK (fun v => (v.val : V3))
  let r : γ → Set V3 := fun C => d C ∩
    intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))
  let : Finite G.vertices := (G.asy hG).to_subtype
  refine ⟨γ, inferInstance, d, r, hdis, o7 ▸ aar, o7 ▸ hGT, ?_⟩
  intro C
  obtain ⟨n, e, _, hball, _, _⟩ := awT C
  refine ⟨by simpa only [c4D] using hball, rfl, ?_⟩
  intro a ha hac hsub
  have cW : r C = Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
      (G.lJ.pZ.neighborSet v).ncard = 1} := by
    simpa only [c4D] using G.iNi
      hdim t ht hind (by simpa only [c4D] using hGT.trans inter_subset_left)
      (by simpa only [c4D] using hfinite)
      (by simpa only [c4D] using hint) (by simpa only [c4D] using hext) C
  obtain ⟨x, hx⟩ := fq C
  obtain ⟨v, hv, _⟩ := cW.subset hx
  exact aqe a ha hac ⟨C, ⟨⟨v, hv.1⟩, hv.2⟩, cW ▸ hsub⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem b7G.kcT
    {E X ι κ : Type*} [Qd E] [Qe ℝ E]
    [Qc X] [T2Space X] [Finite κ] [Qo κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool)
    (b7H : ∀ j, oG e (aS0 S i new j))
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k))
    {Q : Qb X V3} {g : E → X} {s : Finset E} {A : E →ᴬ[ℝ] V3}
    (h : b7G Q (⋃ j, aS0 S i new j) g s A) :
    b7G Q (⋃ j, bui S i new b j)
      g s A := by
  classical
  obtain ⟨G, hG, hGT, hdim, aar, hint, hext, cW, mD, aqe⟩ := h
  obtain ⟨H, hHG, hH, oD, himage, _, hdegree⟩ :=
    mEY S i new b b7H kL Q G hG
      (hGT.trans inter_subset_right) aar
  have hsub : H.space ⊆ G.space := oD ▸ inter_subset_left
  refine ⟨H, hH, hsub.trans hGT, (fun a ha => hdim a (hHG ha)), himage,
    ?_, ?_, cW.subset (inter_subset_inter_left _ hsub), ?_,
    G.mFX H hG hHG hdegree s A aqe⟩
  · intro v hv
    exact (hdegree v).trans (hint ⟨v.val, hHG v.property⟩ hv)
  · intro v hv
    exact (hdegree v).trans (hext ⟨v.val, hHG v.property⟩ hv)
  · intro w hw
    have hwH := hw.1
    rw [oD] at hwH
    exact mEZ S i new b b7H kL Q
      (hGT hwH.1).2 hwH.2 (mD w ⟨hwH.1, hw.2⟩)
theorem a4S.kcT
    {E X ι κ : Type*} [Qd E] [Qe ℝ E]
    [Qc X] [T2Space X] [Finite κ] [Qo κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (i : κ) (new : Bool → Set X) (b : Bool)
    (b7H : ∀ j, oG e (aS0 S i new j))
    (kL : Pairwise fun j k => Disjoint (aS0 S i new j)
      (aS0 S i new k))
    {Q : Qb X V3} {g : E → X} {s : Finset E} {A : E →ᴬ[ℝ] V3}
    (h : a4S Q
      (⋃ j, aS0 S i new j) g s A) :
    a4S Q
      (⋃ j, bui S i new b j) g s A := by
  classical
  obtain ⟨G, hG, hGT, hdim, aar, hint, hext, cW, mD, aqe, hfree⟩ := h
  obtain ⟨H, hHG, hH, oD, himage, _, hdegree⟩ :=
    mEY S i new b b7H kL Q G hG
      (hGT.trans inter_subset_right) aar
  have hsub : H.space ⊆ G.space := oD ▸ inter_subset_left
  refine ⟨H, hH, hsub.trans hGT, (fun a ha => hdim a (hHG ha)), himage,
    ?_, ?_, cW.subset (inter_subset_inter_left _ hsub), ?_,
    G.mFX H hG hHG hdegree s A aqe,
    G.aauq H hG hHG hdegree _ hfree⟩
  · intro v hv
    exact (hdegree v).trans (hint ⟨v.val, hHG v.property⟩ hv)
  · intro v hv
    exact (hdegree v).trans (hext ⟨v.val, hHG v.property⟩ hv)
  · intro w hw
    have hwH := hw.1
    rw [oD] at hwH
    exact mEZ S i new b b7H kL Q
      (hGT hwH.1).2 hwH.2 (mD w ⟨hwH.1, hw.2⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatA
    {E X ι κ : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qo E] [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    (hSZ : Disjoint (⋃ i, S i) Z) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 → apP e (S i) K g a)
    (Q : K.acf 3 → Qb X V3)
    (hQ : ∀ s i, (e i).symm.trans (Q s) ∈ jz V3)
    (A : K.acf 3 → E →ᴬ[ℝ] V3)
    (hmap : ∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source)
    (hA : ∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E))) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ Z ∪ g '' K.vertices ⊆ W ∧
      EqOn F id W ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (F '' S i)) ∧
      (Pairwise fun i j => Disjoint (F '' S i) (F '' S j)) ∧
      Disjoint (F '' (⋃ i, S i)) (Z ∪ g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (F '' S i) K g a) ∧
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).ncard ≤
        ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (⋃ i, S i)).ncard ∧
      ∀ s : K.acf 3,
        b7G (Q s) (F '' (⋃ i, S i)) g s.1 (A s) := by
  classical
  obtain ⟨F₀, W₀, ⟨sF₀⟩, hW₀, qPG, kdp, gRi, gRj,
      a2c, hF₀Z, hF₀V, aawR, aawS, afx9, qPH⟩ :=
    aavA S sS hdis hcover he K hK g
      hSZ hSV alO k9
  have aawT := qPb
    S K g Z hcover F₀ hW₀ qPG kdp gRi gRj qPH
  have hid : ∀ i j, (e i).symm.trans
      ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3 := by
    intro i j
    change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
    simpa only [OpenPartialHomeomorph.refl_trans] using he i j
  have dtl := qPH (Homeomorph.refl X) univ isOpen_univ (subset_univ _)
    (fun _ _ => rfl) hid hid
    (by simpa only [Homeomorph.refl_apply, id_eq, image_id'] using alO)
    (by simpa only [Homeomorph.refl_apply, id_eq, image_id'] using k9)
  have agz : ∀ t : Finset (K.acf 3), ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ Z ∪ g '' K.vertices ⊆ W ∧ EqOn F id W ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (F '' S i)) ∧
      (Pairwise fun i j => Disjoint (F '' S i) (F '' S j)) ∧
      Disjoint (F '' (⋃ i, S i)) (Z ∪ g '' K.vertices) ∧
      (∀ a ∈ K.faces, a.card = 2 →
        ((F '' (⋃ i, S i)) ∩ (g '' convexHull ℝ (a : Set E))).Finite) ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (F '' S i) K g a) ∧
      fs0 e (fun i => F '' S i) K g Z ∧
      ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
        (F '' (⋃ i, S i))).ncard ≤
        ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ (⋃ i, S i)).ncard ∧
      ∀ s ∈ t, b7G (Q s) (F '' (⋃ i, S i)) g s.1 (A s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨F₀, W₀, hW₀, qPG, kdp, gRi, gRj, ⟨sF₀⟩,
        a2c, disjoint_union_right.mpr ⟨hF₀Z, hF₀V⟩, aawR, aawS,
        aawT, ?_, by simp⟩
      simpa only [Homeomorph.refl_apply, id_eq, image_id'] using dtl
    | @insert s t hst ih =>
      obtain ⟨F, W, hW, hmarks, hfix, akw, auc, ⟨sF⟩, f6j,
        kdq, gRw, iNM, ai4, hbound, dgo⟩ := ih
      have hunion : (⋃ i, F '' S i) = F '' (⋃ i, S i) := image_iUnion.symm
      obtain ⟨dQ, V, hV, gRu, dtk, fs2, b28, bYB,
          mGf, mGg, aawU, hagree, mGe, iNJ,
          aawV, arx⟩ :=
        aavb
          (fun i => F '' S i) sF f6j hcover he hK hNK g hgc hgi hZ hmark
          (by simpa only [hunion] using kdq.mono_right subset_union_left)
          (by simpa only [hunion] using kdq.mono_right subset_union_right)
          s.2.1 s.2.2
          (by simpa only [hunion] using gRw) iNM
          (Q s) (hQ s) (A s) (hmap s) (hA s) ai4
      let F' := F.trans dQ
      have himage (B : Set X) : F' '' B = dQ '' (F '' B) := by
        rw [image_image]
        rfl
      obtain ⟨mGT, aawW⟩ := iNA
        e hcover F dQ akw auc b28 bYB
      obtain ⟨hWV, mFY, mFZ, _⟩ := mF0
        F dQ hW hV hmarks gRu hfix dtk
      have hcount :
          ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
            (F' '' (⋃ i, S i))).ncard =
          ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩
            (F '' (⋃ i, S i))).ncard := by
        congr 1
        rw [himage, ← hunion, iUnion_inter, iUnion_inter]
        apply iUnion_congr
        intro a
        exact hagree a.1 a.2.1 a.2.2.le
      refine ⟨F', W ∩ V, hWV, mFY, mFZ, mGT, aawW,
        ?_, ?_, ?_, ?_, ?_, ?_, hcount.le.trans hbound, ?_⟩
      · obtain ⟨sPhi⟩ := mGf
        refine ⟨fun i => ?_⟩
        rw [himage]
        exact sPhi i
      · simpa only [himage] using mGg
      · simpa only [himage, hunion] using aawU
      · simpa only [himage, hunion] using mGe
      · simpa only [himage] using iNJ
      · simpa only [himage] using aawV
      · intro q hq
        rcases Finset.mem_insert.mp hq with hqs | hqt
        · subst q
          simpa only [himage, hunion] using arx
        · have hqs : q.1 ≠ s.1 := by
            intro heq
            have iNT : q = s := Subtype.ext heq
            exact hst (iNT ▸ hqt)
          have hh := (dgo q hqt).mFR dQ hV
            (fs2 q.1 q.2.1 q.2.2.le hqs) dtk
          simpa only [himage] using hh
  let := K.bwK hK 3
  let := Fintype.ofFinite (K.acf 3)
  obtain ⟨F, W, hW, hmarks, hfix, akw, auc, hsF, f6j, kdq,
      gRw, iNM, _, hbound, dgo⟩ := agz Finset.univ
  exact ⟨F, W, hW, hmarks, hfix, akw, auc, hsF, f6j, kdq,
    gRw, iNM, hbound, fun s => dgo s (Finset.mem_univ s)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
open Classical in
structure kpE (P : d0l T)
    (p : (T.marked 2).vertices) where
  map : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  afd : fF map
    ((T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
  injective : InjOn map
    ((T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
  inside : MapsTo map
    ((T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
    (T.ak6 {(p : T.index → ℝ × V3)})
  central : ∀ x ∈ T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space,
    map (x, 0) = x
  positive : ∀ x ∈ (T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I,
    0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I,
    T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  proper : ∀ x ∈ (T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  fwX : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → (p : T.index → ℝ × V3) ∈ s →
    ∀ x ∈ T.apH s ×ˢ I, map x = P.map s x
  fwY : (T.aiQ p).space ∩ (T.marked 1).space ⊆
    map '' ((T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
theorem cpR (p : (T.marked 2).vertices) :
    T.apH {(p : T.index → ℝ × V3)} =
      (T.aiQ p).space ∩ (T.marked 2).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  change ((T.aiQ p).space ∩ (T.marked 0).space) ∩
    (T.marked 2).space = (T.aiQ p).space ∩ (T.marked 2).space
  exact Set.ext (fun _ => ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, T.fyk h.2⟩, h.2⟩⟩)
open Classical in
theorem cWy (p : (T.marked 2).vertices) :
    T.ak6 {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space =
      (T.apH {(p : T.index → ℝ × V3)} ∩ ((T.aiQ p).link p).space) ∪
        (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  have ace : (N.link p).space ⊆ N.space :=
    SimplicialComplex.zV (show N.link p ≤ N from fun _ hs => hs.1)
  have lW : T.ak6 {(p : T.index → ℝ × V3)} =
      ((N.link p).space ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) := by
    dsimp only [ak6]
    rw [Finset.centroid_singleton]
    rfl
  rw [lW, T.cpR]
  change (((N.link p).space ∩ (T.marked 0).space) ∪
      (N.space ∩ (T.marked 1).space)) ∩ (T.marked 2).space =
    ((N.space ∩ (T.marked 2).space) ∩ (N.link p).space) ∪
      ((N.space ∩ (T.marked 2).space) ∩ (T.marked 1).space)
  ext x
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact Or.inl ⟨⟨ace hx.1, hxD⟩, hx.1⟩
    · exact Or.inr ⟨⟨hx.1, hxD⟩, hx.2⟩
  · rintro (hx | hx)
    · exact ⟨Or.inl ⟨hx.2, T.fyk hx.1.2⟩, hx.1.2⟩
    · exact ⟨Or.inr ⟨hx.1.1, hx.2⟩, hx.1.2⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem ab2Q
    {E : Type*} [Qc E] {K : Set E} {R : Set X0}
    (phi : C(H0, H0)) (hK : Qi K) {r : ℝ} (hr : 0 ≤ r)
    (c : E × ℝ → X0)
    (hi : IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) ↦ c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (hvalue : ∀ x : K, (Q0 (q5 phi (c (x, 0)))).1 = g x) :
    IsCoveringMap (cxn phi (frontier R)) := by
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let z : C(K, K ×ˢ Icc (-r) r) :=
    ⟨fun x ↦ ⟨(x, 0), x.property, neg_nonpos.mpr hr, hr⟩, by fun_prop⟩
  let f : C(K, frontier R) := {
    toFun := fun x ↦ ⟨c (x, 0), hzero.subset ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩⟩
    continuous_toFun := (hi.continuous.comp z.continuous).subtype_mk _ }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hz : z x = z y := hi.injective (congrArg Subtype.val hxy)
      exact Subtype.ext (congrArg (fun w : K ×ˢ Icc (-r) r ↦ w.val.1) hz)
    · intro y
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩ := hzero.symm.subset y.property
      have ht0 : t = 0 := ht
      subst t
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let H : K ≃ₜ frontier R :=
    (Equiv.ofBijective f hf).toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap
  have heq : (cxn phi (frontier R) :
      frontier R → C0 × C0) = g ∘ H.symm := by
    funext y
    obtain ⟨x, rfl⟩ := H.surjective y
    rw [Function.comp_apply, H.symm_apply_apply]
    exact hvalue x
  rw [heq]
  exact hg.comp_homeomorph H.symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem aa8.ab8y
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {D S : Set X0} (b : adW e D S)
    (lower upper : ℝ) (jG : 0 < lower) (horder : lower ≤ upper) (j4 : upper < p)
    (fq : ∀ x ∈ S, wM phi x ∈
      AddCircle.nV p lower upper) :
    ∃ (psi : C(H0, H0)) (G : C(unitInterval × X0, X0)),
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ x, G (1, x) = q5 psi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ interior D →
        G (t, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).2 = rG phi x) ∧
      (∀ (t : unitInterval) (x : X0),
        (Q0 (G (t, x))).1.1 = (Q0 (q5 phi x)).1.1) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (∀ x ∈ D, wM psi x ∈
        AddCircle.nV p lower upper) ∧
      (∀ c : C0, c ∉ AddCircle.nV p lower upper →
        (wM psi ⁻¹' {c}) =
          (wM phi ⁻¹' {c}) \ D) := by
  let f := q5 phi
  let q : C({x : D | (x : X0) ∈ S}, C0) :=
    ⟨fun x => wM phi x,
      (wM phi).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)⟩
  obtain ⟨boundary, naK, cFa⟩ :=
    AddCircle.m8M p q lower upper jG j4
      (fun x => fq x x.property)
  obtain ⟨g, T, jU, atG, hrange⟩ :=
    ab8l b f boundary
      (by intro x; simpa only [q, ContinuousMap.coe_mk,
        bnI] using naK x)
      lower upper horder cFa
  let psi := bda g
  let G := T.toHomotopy.toContinuousMap
  have hzero (x : X0) : G (0, x) = q5 phi x := T.apply_zero x
  have j6 : (⟨fun x => G (1, x),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X0, X0)) = g := by
    exact ContinuousMap.ext (fun x => T.apply_one x)
  have hH : Nonempty (phi.HomotopyRel psi B0) := by
    have H := cdv phi G hzero
    rw [j6] at H
    exact ⟨H⟩
  have hone (x : X0) : G (1, x) = q5 psi x := by
    rw [bRj]
    exact T.apply_one x
  have hq2 (x : X0) : wM psi x = (Q0 (g x)).1.2 := by
    rw [bnI, bRj]
  have nT (x : X0) (hx : x ∉ interior D) :
      q5 psi x = q5 phi x := by
    rw [← hone]
    exact T.eq_fst 1 hx
  refine ⟨psi, G, hzero, hone, fun t x hx => T.eq_fst t hx, ?_,
    fun t x => (jU t x).1, ?_, hH, ⟨F.trans hH.some⟩, ?_, ?_, ?_⟩
  · intro t x
    rw [← bw3]
    exact (jU t x).2
  · rw [dKb]
    exact jw.ab8w hd lower upper g atG
  · apply ContinuousMap.ext
    intro x
    rw [← bw3, ← bw3,
      bRj]
    simpa only [T.apply_one] using (jU 1 x).2
  · intro x hx
    rw [hq2]
    exact hrange x hx
  · intro c hc
    ext x
    by_cases hx : x ∈ D
    · have hnew : wM psi x ≠ c := by
        intro h
        exact hc (h ▸ (hq2 x ▸ hrange x hx))
      simp only [mem_preimage, mem_singleton_iff, hnew, mem_sdiff, hx,
        not_true_eq_false, and_false]
    · have heq : wM psi x = wM phi x := by
        rw [bnI, bnI,
          nT x (fun hi => hx (interior_subset hi))]
      simp only [mem_preimage, mem_singleton_iff, heq, mem_sdiff, hx,
        not_false_eq_true, and_true]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem rqX
    {E X T : Type*} [Qc E] [Qc X]
    [Qc T] [CompactSpace E] [T1Space T]
    (i : C(E, X)) (f : C(X, T)) (hcover : IsCoveringMap (f.comp i))
    (x : E) (hinj : Function.Injective (FundamentalGroup.map f (i x))) :
    (FundamentalGroup.map i x).range.FiniteIndex := by
  have hc := hcover.ab28 x
  change (FundamentalGroup.map (f.comp i) x).range.FiniteIndex at hc
  rw [FundamentalGroup.map_comp, MonoidHom.range_comp] at hc
  have hindex := hc.index_ne_zero
  rw [(FundamentalGroup.map i x).range.index_map_of_injective hinj] at hindex
  exact ⟨fun h => hindex (by rw [h, zero_mul])⟩
theorem ab29
    {E₀ E₁ X : Type*} [Qc E₀] [Qc E₁]
    [Qc X]
    (i₀ : C(E₀, X)) (i₁ : C(E₁, X)) (x₀ : E₀) (x₁ : E₁)
    (h₀ : (FundamentalGroup.map i₀ x₀).range.FiniteIndex)
    (h₁ : (FundamentalGroup.map i₁ x₁).range.FiniteIndex)
    (k : Path (i₀ x₀) (i₁ x₁)) :
    (FundamentalGroup.map i₀ x₀).range.Commensurable
      (((FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm).toMonoidHom).comp
        (FundamentalGroup.map i₁ x₁)).range := by
  let := h₀
  let := h₁
  let T := FundamentalGroup.fundamentalGroupMulEquivOfPath k.symm
  have aeF : ((T.toMonoidHom).comp (FundamentalGroup.map i₁ x₁)).range.FiniteIndex := by
    rw [MonoidHom.range_comp]
    constructor
    rw [Subgroup.index_map_of_bijective (f := T.toMonoidHom) T.bijective]
    exact h₁.index_ne_zero
  let := aeF
  exact ⟨Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero,
    Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero⟩
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab3a
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {cut a b : ℝ}
    (ha : cut < a) (hab : a ≤ b) (hb : b < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p a b)
    (x : R)
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x)) :
    Function.Injective (FundamentalGroup.map (cxn phi R) x) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let ambient : C(X0, H0) := afz
  let coords : C(H0, (C0 × C0) × C0) := ahg
  let inc : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let f := coords.comp (phi.comp (ambient.comp inc))
  have hf : Function.Injective (FundamentalGroup.map f x) := by
    change Function.Injective (FundamentalGroup.map
      (coords.comp (phi.comp (ambient.comp inc))) x)
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    exact (ahg.bjn
      (phi (ambient x))).injective.comp
      ((F.eji (ambient x)).1.comp
        ((afz.bjn x).injective.comp hinj))
  obtain ⟨H, _⟩ := AddCircle.kpR p ha hb
    (show a ∈ Icc a b from ⟨le_rfl, hab⟩) f (fun y => hR y.property)
  let j : C(C0 × C0, (C0 × C0) × C0) :=
    ⟨fun z => (z, (a : C0)), continuous_id.prodMk continuous_const⟩
  have heq : j.comp (cxn phi R) =
      ⟨fun y => ((f y).1, (a : C0)), f.continuous.fst.prodMk continuous_const⟩ := by
    apply ContinuousMap.ext
    intro y
    rfl
  have hg := FundamentalGroup.rqY H.toHomotopy x hf
  rw [← heq, FundamentalGroup.map_comp] at hg
  exact Function.Injective.of_comp hg
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "V2" => (Fin 2 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => (Set.ofPred (fun z : Disk => (z : V2) ∈ sphere (0 : V2) 1))
local notation "Q0" => afz.trans ahg
theorem ab4e
    {ι κ η : Type*} [Fintype η]
    {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    (j : η → V2 → X0) (hj : ∀ i, e5 e (j i) Disk)
    (hji : ∀ i, Topology.IsEmbedding (fun z : Disk => j i z))
    (hjR : ∀ i, MapsTo (j i) Disk R)
    (lW : ∀ i, ∀ z : Disk,
      (z : V2) ∈ sphere (0 : V2) 1 ↔ j i z ∈ frontier R)
    (hdis : Pairwise (fun i k => Disjoint (j i '' Disk) (j k '' Disk)))
    (q : η → V2 → X0) (hq : ∀ i, e5 d (q i) Disk)
    (v : η → C(Disk, X0)) (hv : ∀ i, ∀ z : Disk, q i z = v i z)
    (zW : ∀ i, ∀ z : Disk, (Q0 (v i z)).1.1 =
      (Q0 (q5 phi (j i z))).1.1)
    (H : ∀ i, (⟨fun z : Disk => q5 phi (j i z),
      (q5 phi).continuous.comp (hj i).continuousOn.domRestrict⟩ :
      C(Disk, X0)).HomotopyRel (v i) Rim)
    {cut alpha beta aZj a b : ℝ} (aal : cut < alpha) (hab : alpha ≤ beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a ≤ b) (hb : b < aZj + p)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (ab4V : ∀ i, ∀ z : Disk, (Q0 (v i z)).1.2 ∈ AddCircle.nV p a b)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (e3C : ∀ i, ∀ z : Disk, (Q0 (v i z)).2 ∈ AddCircle.nV p alpha beta) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      aau psi = aau phi ∧
      (∀ i, ∀ z : Disk, q5 psi (j i z) = v i z) ∧
      (R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta) ∧
      (R ⊆ wM psi ⁻¹' AddCircle.nV p a b) ∧
      ∃ G : (q5 phi).HomotopyRel
          (q5 psi) (interior R)ᶜ,
        (∀ t x, (Q0 (G (t, x))).1.1 = aau phi x) ∧
        ∀ t x, x ∈ R → (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (G (t, x))).1.2 ∈ AddCircle.nV p a b := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let : Fact (0 < p) := ⟨by norm_num⟩
  let u (i : η) : C(Disk, X0) := ⟨fun z => q5 phi (j i z),
    (q5 phi).continuous.comp (hj i).continuousOn.domRestrict⟩
  have hex (i : η) := ab4W
    hd jw (hj i) (hq i) (hv i) (zW i) (H i)
  choose w hw fyr e46 a94 using hex
  obtain ⟨W, hW, cUa, nal, gdq⟩ :=
    ab4X e heR j hj hji hjR lW hdis
      w hw (fun i z hz => fyr i ⟨z, hz⟩) e46
  let coord (k : Bool) : C(X0, C0) := ⟨fun x => if k then (Q0 x).1.2 else (Q0 x).2, by
    cases k <;> dsimp <;> fun_prop⟩
  let wn (i : η) (k : Fin 3) : C(Disk, ℝ) := ⟨fun z => w i z k,
    (continuous_apply k).comp (hw i).continuousOn.domRestrict⟩
  have hwn (i : η) (k : Bool) (z : Disk) :
      (wn i (if k then 1 else 2) z : C0) = coord k (v i z) - coord k (u i z) := by
    have h := congrArg (fun x : X0 => coord k x) ((a94 i z).trans (hv i z))
    cases k
    · change (Q0 (aOP (_, _))).2 = _ at h
      rw [c5Y] at h
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
    · change (Q0 (aOP (_, _))).1.2 = _ at h
      rw [c5Y] at h
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  have nao (i : η) := rrS
    ((coord false).comp (u i)) ((coord false).comp (v i)) aal hab aam
    (fun z => hR (hjR i z.property)) (e3C i) (wn i 2) (hwn i false)
    (fun z hz => congrFun (e46 i z hz) 2)
  have ab4Y (i : η) := rrS
    ((coord true).comp (u i)) ((coord true).comp (v i)) ha horder hb
    (fun z => kJ (hjR i z.property)) (ab4V i) (wn i 1) (hwn i true)
    (fun z hz => congrFun (e46 i z hz) 1)
  obtain ⟨V, eEy, e4O, bWj, _, nap, naq⟩ :=
    ab4Z hd jw heR aal hab aam
      ha horder hb hR kJ W hW gdq nal
  have gdr (i : η) (z : Disk) : V (j i z) = w i z := by
    rw [nap (j i z) (hjR i z.property) (by
      rw [cUa i z]
      exact (nao i z).2) (by
      rw [cUa i z]
      exact (ab4Y i z).2), cUa i z]
  obtain ⟨psi, aad, aXE, auY, aap, oA, _, _⟩ :=
    jw.ab4N hd F V eEy e4O bWj
  let G : (q5 phi).HomotopyRel
      (q5 psi) (interior R)ᶜ := {
    toFun := fun z => aOP
      ((z.1 : ℝ) • V z.2, q5 phi z.2)
    continuous_toFun := aOP.continuous.comp
      (((continuous_subtype_val.comp continuous_fst).smul
        (V.continuous.comp continuous_snd)).prodMk
        ((q5 phi).continuous.comp continuous_snd))
    map_zero_left := by
      intro x
      change aOP ((0 : ℝ) • V x, _) = _
      rw [zero_smul, d0m]
    map_one_left := by
      intro x
      change aOP ((1 : ℝ) • V x, _) = _
      rw [one_smul]
      exact (oA x).symm
    prop' := by
      intro t x hx
      change aOP ((t : ℝ) • V x, _) = _
      rw [bWj x hx, smul_zero, d0m] }
  have dKj (t : unitInterval) (x : X0) (hx : x ∈ R) :
      (Q0 (G (t, x))).2 ∈ AddCircle.nV p alpha beta ∧
      (Q0 (G (t, x))).1.2 ∈ AddCircle.nV p a b := naq x hx t
  refine ⟨psi, aad, aXE, auY, aap, ?_, ?_, ?_, G, ?_, dKj⟩
  · intro i z
    rw [oA, gdr]
    exact (a94 i z).trans (hv i z)
  · intro x hx
    have h := dKj 1 x hx
    rw [G.apply_one] at h
    exact h.1
  · intro x hx
    have h := dKj 1 x hx
    rw [G.apply_one] at h
    exact h.2
  · intro t x
    change (Q0 (aOP
      ((t : ℝ) • V x, q5 phi x))).1.1 = _
    rw [c5Y]
    simp only [Pi.smul_apply, smul_eq_mul, e4O, mul_zero, AddCircle.coe_zero, add_zero]
    exact (bBy phi x).symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
theorem ab5k
    {ι : Type*} {e : ι → Qb X0 V3} {D S : Set X0}
    (b : adW e D S) (u : C(D, X0))
    (boundary : C({x : D | (x : X0) ∈ S}, ℝ))
    (fq : ∀ x : {x : D | (x : X0) ∈ S},
      (boundary x : C0) = (Q0 (u x)).1.1)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ x, boundary x ∈ Icc lower upper) :
    ∃ (v : C(D, X0)) (T : u.HomotopyRel v {x : D | (x : X0) ∈ S}),
      (∀ (t : unitInterval) (x : D),
        (Q0 (T (t, x))).1.2 = (Q0 (u x)).1.2 ∧ (Q0 (T (t, x))).2 = (Q0 (u x)).2) ∧
      (∀ x : D, v x = u x ∨ v x = c53 lower (u x) ∨
        v x = c53 upper (u x)) ∧
      ∀ x : D, (Q0 (v x)).1.1 ∈ AddCircle.nV p lower upper := by
  let : ContractibleSpace D := b.contractibleSpace
  let : LocallyPathConnectedSpace (closedBall (0 : V3) 1) :=
    (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace D :=
    b.parametrization.symm.isOpenEmbedding.locallyPathConnectedSpace
  let q : C(D, C0) := ⟨fun x => (Q0 (u x)).1.1,
    ((Q0).continuous.comp u.continuous).fst.fst⟩
  obtain ⟨lift, endpoint, W, hlift, _, ao4, hrange, _⟩ :=
    AddCircle.m8Q p q
      b.kpp boundary fq lower upper horder cFa
  let v : C(D, X0) := ⟨fun x => (Q0).symm ((endpoint x, (Q0 (u x)).1.2), (Q0 (u x)).2),
    (Q0).symm.continuous.comp
      ((endpoint.continuous.prodMk ((Q0).continuous.comp u.continuous).fst.snd).prodMk
        ((Q0).continuous.comp u.continuous).snd)⟩
  let T : u.HomotopyRel v {x : D | (x : X0) ∈ S} := {
    toFun := fun z => (Q0).symm ((W z, (Q0 (u z.2)).1.2), (Q0 (u z.2)).2)
    continuous_toFun := (Q0).symm.continuous.comp
      ((W.continuous_toFun.prodMk
        ((Q0).continuous.comp (u.continuous.comp continuous_snd)).fst.snd).prodMk
          ((Q0).continuous.comp (u.continuous.comp continuous_snd)).snd)
    map_zero_left := by
      intro x
      rw [W.apply_zero]
      exact (Q0).symm_apply_apply (u x)
    map_one_left := by intro x; rw [W.apply_one]; rfl
    prop' := by
      intro t x hx
      change (Q0).symm ((W (t, x), (Q0 (u x)).1.2), (Q0 (u x)).2) = u x
      rw [W.eq_fst t hx]
      exact (Q0).symm_apply_apply (u x) }
  have hv (x : D) : Q0 (v x) = ((endpoint x, (Q0 (u x)).1.2), (Q0 (u x)).2) :=
    (Q0).apply_symm_apply _
  refine ⟨v, T, ?_, ?_, ?_⟩
  · intro t x
    change (Q0 ((Q0).symm ((W (t, x), (Q0 (u x)).1.2), (Q0 (u x)).2))).1.2 = _ ∧
      (Q0 ((Q0).symm ((W (t, x), (Q0 (u x)).1.2), (Q0 (u x)).2))).2 = _
    rw [(Q0).apply_symm_apply]
    exact ⟨rfl, rfl⟩
  · intro x
    by_cases nW : lift x ≤ lower
    · right; left
      apply (Q0).injective
      rw [hv, i0V, ao4,
        projIcc_of_le_left horder nW]
    · by_cases apz : upper ≤ lift x
      · right; right
        apply (Q0).injective
        rw [hv, i0V, ao4,
          projIcc_of_right_le horder apz]
      · left
        apply (Q0).injective
        rw [hv, ao4, projIcc_of_mem horder
          ⟨(lt_of_not_ge nW).le, (lt_of_not_ge apz).le⟩, hlift]
        rfl
  · intro x
    rw [hv]
    exact hrange ⟨x, rfl⟩
theorem ab5l
    {ι : Type*} {e : ι → Qb X0 V3} {D S : Set X0}
    (b : adW e D S) (f : C(X0, X0))
    (boundary : C({x : D | (x : X0) ∈ S}, ℝ))
    (fq : ∀ x : {x : D | (x : X0) ∈ S},
      (boundary x : C0) = (Q0 (f x)).1.1)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ x, boundary x ∈ Icc lower upper) :
    ∃ (g : C(X0, X0)) (T : f.HomotopyRel g (interior D)ᶜ),
      (∀ (t : unitInterval) (x : X0),
        (Q0 (T (t, x))).1.2 = (Q0 (f x)).1.2 ∧ (Q0 (T (t, x))).2 = (Q0 (f x)).2) ∧
      (∀ x : X0, g x = f x ∨ g x = c53 lower (f x) ∨
        g x = c53 upper (f x)) ∧
      ∀ x ∈ D, (Q0 (g x)).1.1 ∈ AddCircle.nV p lower upper := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let u : C(D, X0) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨v, W, dEW, iZO, e4P⟩ :=
    ab5k b u boundary fq
      lower upper horder cFa
  let outer : C(unitInterval × X0, X0) := f.comp ⟨Prod.snd, continuous_snd⟩
  obtain ⟨G, aWl, anQ⟩ := ContinuousMap.e4J
    b.isCompact.isClosed W.toHomotopy.toContinuousMap outer (by
      intro t x hx
      have hxS : (x : X0) ∈ S := by rwa [b.frontier_eq] at hx
      exact W.eq_fst t hxS)
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hzero (x : X0) : G (0, x) = f x := by
    by_cases hx : x ∈ D
    · exact (aWl 0 ⟨x, hx⟩).trans (W.apply_zero ⟨x, hx⟩)
    · exact anQ 0 x (fun h => hx (interior_subset h))
  let T : f.HomotopyRel g (interior D)ᶜ := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := hzero
    map_one_left := fun _ => rfl
    prop' := fun t x hx => anQ t x hx }
  have hg (x : D) : g x = v x := (aWl 1 x).trans (W.apply_one x)
  refine ⟨g, T, ?_, ?_, ?_⟩
  · intro t x
    change (Q0 (G (t, x))).1.2 = _ ∧ (Q0 (G (t, x))).2 = _
    by_cases hx : x ∈ D
    · rw [aWl t ⟨x, hx⟩]
      exact dEW t ⟨x, hx⟩
    · rw [anQ t x (fun h => hx (interior_subset h))]
      exact ⟨rfl, rfl⟩
  · intro x
    by_cases hx : x ∈ D
    · rw [hg ⟨x, hx⟩]
      exact iZO ⟨x, hx⟩
    · exact Or.inl (anQ 1 x (fun h => hx (interior_subset h)))
  · intro x hx
    rw [hg ⟨x, hx⟩]
    exact e4P ⟨x, hx⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
theorem abXv
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (hA : ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C)), ∀ side z,
      (A theta lX (dO.ab3 side z) : X) =
        (aU9 phi theta F (aQb side)
          (beK side)
          (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p
            (by norm_num) (by norm_num) z) : X)) :
    ∃ E : ↥(frontier (wQ phi a b)) ≃ₜ
        ↥(frontier (wQ (ContinuousMap.id H) a b)),
      (∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x) ∧
      ∀ theta (lX : theta ∈ ({(a : C), (b : C)} : Set C))
        (x : v7 phi theta),
        (E ⟨x, cW.symm ▸ Or.inr (by
          rcases lX with rfl | rfl
          · exact Or.inl x.property
          · exact Or.inr x.property)⟩ : X) =
          bw2 theta ((A theta lX).symm x) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hne : (a : C) ≠ (b : C) := by
    intro heq
    have haI : a ∈ Ico c (c + p) := ⟨ha.le, hab.trans hb⟩
    have hbI : b ∈ Ico c (c + p) := ⟨(ha.trans hab).le, hb⟩
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp heq)
  exact abXy phi (ContinuousMap.id H) F (.refl _ _)
    a b hne cW (kpc ha hab.le hb) A
    (fun theta _ => bw2 theta)
    (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num) (by norm_num)) hA
    (fun theta _ => abXz theta)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem abWB (a b : ℝ) (tO : b < a + p)
    (z : (D1 × C) × Icc a b) :
    eEu (iZH a b tO z) =
      (((z.1.1 : V1), z.1.2), ((z.2 : ℝ) : C)) := by
  change ((_, (aHc (Fin 2))
    ((aHc (Fin 2)).symm ![z.1.2, ((z.2 : ℝ) : C)]) 0),
    (aHc (Fin 2))
    ((aHc (Fin 2)).symm ![z.1.2, ((z.2 : ℝ) : C)]) 1) = _
  rw [Homeomorph.apply_symm_apply]
  rfl
private theorem m8y (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (z : (D1 × C) × Icc a b) :
    (iZH a b tO z : X) ∈
        frontier (wQ (ContinuousMap.id H) a b) ↔
      ‖(z.1.1 : V1)‖ = 1 ∨ (z.2 : ℝ) = a ∨ (z.2 : ℝ) = b := by
  let c := (a + b - p) / 2
  have hca : c < a := by dsimp [c]; linarith
  have hbc : b < c + p := by dsimp [c]; linarith
  rw [kpc hca hab.le hbc]
  have abC := (iZH a b tO z).property
  rw [mem_union, mem_inter_iff, and_iff_right abC, mem_union]
  rw [rol, ← eEu.preimage_frontier,
    frontier_prod_univ_eq, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero,
    kpd,
    kpd]
  simp only [mem_preimage, abWB, mem_prod, mem_univ,
    and_true, mem_sphere_zero_iff_norm, z.1.1.property, true_and, mem_singleton_iff]
  have hz : (z.2 : ℝ) ∈ Ico a (a + p) := ⟨z.2.property.1, z.2.property.2.trans_lt tO⟩
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico hz ⟨le_rfl, by linarith⟩,
    AddCircle.coe_eq_coe_iff_of_mem_Ico hz ⟨hab.le, tO⟩]
private theorem rom (s t : ℝ) : ‖(![s, t] : V2)‖ = max |s| |t| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg s) (le_max_left _ _))).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (norm_le_pi_norm (![s, t] : V2) 0)
      (norm_le_pi_norm (![s, t] : V2) 1)
private theorem abWC (v : V1) : ‖v‖ = |v 0| := by
  have hv : v = fun _ => v 0 := by funext i; congr 1; exact Subsingleton.elim _ _
  rw [hv, pi_norm_const, Real.norm_eq_abs]
private noncomputable def cv0 (a b t : ℝ) : ℝ := (b - a) * (t + 1) / 2 + a
private noncomputable def d0f (a b t : ℝ) : ℝ := 2 * (t - a) / (b - a) - 1
private theorem abWD {a b t : ℝ} (hab : a < b)
    (ht : |t| ≤ 1) : cv0 a b t ∈ Icc a b := by
  dsimp [cv0]
  have ht' := abs_le.mp ht
  constructor <;> nlinarith
private theorem ron {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) : |d0f a b t| ≤ 1 := by
  dsimp [d0f]
  apply abs_le.mpr
  constructor
  · have h : 0 ≤ 2 * (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) (by linarith)
    linarith
  · have h : 2 * (t - a) / (b - a) ≤ 2 := (div_le_iff₀ (by linarith : 0 < b-a)).mpr (by linarith [ht.2])
    linarith
private theorem abWE {a b : ℝ} (hab : a < b) (t : ℝ) :
    d0f a b (cv0 a b t) = t := by
  dsimp [d0f, cv0]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring
private theorem abWF {a b t : ℝ} (hab : a < b) :
    |d0f a b t| = 1 ↔ t = a ∨ t = b := by
  rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  dsimp [d0f]
  have hne : b-a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  constructor
  · rintro (h | h)
    · right
      have he : 2*(t-a)/(b-a) = 2 := by linarith
      have := (div_eq_iff hne).mp he
      linarith
    · left
      have he : 2*(t-a)/(b-a) = 0 := by linarith
      have := (div_eq_iff hne).mp he
      linarith
  · rintro (rfl | rfl)
    · right; simp
    · left; rw [mul_div_cancel_right₀ _ hne]; norm_num
private noncomputable def iZI (a b : ℝ) (hab : a < b) :
    C(D2, (D1 × C) × Icc a b) where
  toFun x := ((⟨fun _ => x.val 0, by
    rw [mem_closedBall_zero_iff, pi_norm_const]
    exact (norm_le_pi_norm x.val 0).trans (mem_closedBall_zero_iff.mp x.property)⟩, 0),
      ⟨cv0 a b (x.val 1), abWD hab
        ((norm_le_pi_norm x.val 1).trans (mem_closedBall_zero_iff.mp x.property))⟩)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.prodMk
      · apply Continuous.subtype_mk
        apply continuous_pi
        intro i
        exact (continuous_apply 0).comp continuous_subtype_val
      · exact continuous_const
    · apply Continuous.subtype_mk
      dsimp [cv0]
      have hc : Qq (fun x : D2 => x.val 1) :=
        (continuous_apply 1).comp continuous_subtype_val
      exact ((continuous_const.mul (hc.add continuous_const)).div_const 2).add continuous_const
private noncomputable def gXN (a b : ℝ) :
    C((D1 × C) × Icc a b, V2) where
  toFun z := ![(z.1.1 : V1) 0, d0f a b (z.2 : ℝ)]
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : (D1 × C) × Icc a b => (z.1.1 : V1) 0)
      exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst.fst)
    · dsimp [d0f]
      fun_prop
private theorem kpe (a b : ℝ) (hab : a < b) (x : D2) :
    gXN a b (iZI a b hab x) = x.val := by
  funext i
  fin_cases i
  · rfl
  · exact abWE hab _
private theorem m8z (a b : ℝ) (hab : a < b)
    (z : (D1 × C) × Icc a b) :
    gXN a b z ∈ Q2 ↔
      ‖(z.1.1 : V1)‖ = 1 ∨ (z.2 : ℝ) = a ∨ (z.2 : ℝ) = b := by
  change ![(z.1.1 : V1) 0, d0f a b (z.2 : ℝ)] ∈ Q2 ↔ _
  rw [mem_sphere_zero_iff_norm, rom, abWC]
  have hx : |(z.1.1 : V1) 0| ≤ 1 :=
    (norm_le_pi_norm (z.1.1 : V1) 0).trans (mem_closedBall_zero_iff.mp z.1.1.property)
  have hy := ron hab z.2.property
  rw [max_eq_iff, ← abWF hab]
  constructor
  · tauto
  · rintro (h | h)
    · exact Or.inl ⟨h, by rw [h]; exact hy⟩
    · exact Or.inr ⟨h, by rw [h]; exact hx⟩
theorem abWG (a b : ℝ) (hab : a < b) (tO : b < a + p) :
    ∃ (f : C(D2, wQ (ContinuousMap.id H) a b))
      (gamma : C(Q2, frontier (wQ (ContinuousMap.id H) a b)))
      (r : C(frontier (wQ (ContinuousMap.id H) a b), Q2)),
      (∀ x : Q2, (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = gamma x) ∧
      (∀ x : Q2, r (gamma x) = x) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (dO.acZ.map gamma.continuous)) ≠ 1 := by
  let T := iZH a b tO
  let j : C(Q2, D2) := ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let f : C(D2, wQ (ContinuousMap.id H) a b) :=
    (⟨T, T.continuous⟩ : C(_, _)).comp (iZI a b hab)
  have hf : ∀ x : Q2, (f (j x) : X) ∈
      frontier (wQ (ContinuousMap.id H) a b) := by
    intro x
    apply (m8y a b hab tO _).mpr
    apply (m8z a b hab _).mp
    rw [kpe]
    exact x.property
  let gamma : C(Q2, frontier (wQ (ContinuousMap.id H) a b)) :=
    ⟨fun x => ⟨f (j x), hf x⟩,
      (continuous_subtype_val.comp (f.continuous.comp j.continuous)).subtype_mk _⟩
  have hclosed : IsClosed (wQ (ContinuousMap.id H) a b) := by
    rw [roo]
    exact ((isClosed_closedBall.prod isClosed_univ).prod
      (AddCircle.br5 p a b).isClosed).preimage
        eEu.continuous
  let k : C(frontier (wQ (ContinuousMap.id H) a b),
      wQ (ContinuousMap.id H) a b) :=
    ⟨fun x => ⟨x, hclosed.frontier_subset x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let r0 := (gXN a b).comp
    ((⟨T.symm, T.symm.continuous⟩ : C(_, _)).comp k)
  have hr0 : ∀ x, r0 x ∈ Q2 := by
    intro x
    apply (m8z a b hab _).mpr
    apply (m8y a b hab tO _).mp
    change (T (T.symm (k x)) : X) ∈ _
    rw [T.apply_symm_apply]
    exact x.property
  let r : C(frontier (wQ (ContinuousMap.id H) a b), Q2) :=
    ⟨fun x => ⟨r0 x, hr0 x⟩, r0.continuous.subtype_mk _⟩
  have hleft : ∀ x : Q2, r (gamma x) = x := by
    intro x
    apply Subtype.ext
    change gXN a b
      (T.symm (T (iZI a b hab (j x)))) = x.val
    rw [T.symm_apply_apply, kpe]
    rfl
  exact ⟨f, gamma, r, fun _ => rfl, hleft,
    dO.mS3 gamma r hleft⟩
noncomputable def dvk (a b : ℝ) (hab : a < b)
    (tO : b < a + p) : (D2 × C) ≃ₜ wQ (ContinuousMap.id H) a b := by
  let F := iZI a b hab
  let P := gXN a b
  have hP (z : (D1 × C) × Icc a b) : P z ∈ D2 := by
    rw [mem_closedBall_zero_iff]
    change ‖(![(z.1.1 : V1) 0, d0f a b (z.2 : ℝ)] : V2)‖ ≤ 1
    rw [rom]
    exact max_le
      ((norm_le_pi_norm (z.1.1 : V1) 0).trans (mem_closedBall_zero_iff.mp z.1.1.property))
      (ron hab z.2.property)
  let rect : (D2 × C) ≃ₜ ((D1 × C) × Icc a b) := {
    toFun := fun z => (((F z.1).1.1, z.2), (F z.1).2)
    invFun := fun z => (⟨P z, hP z⟩, z.1.2)
    left_inv := by
      intro z
      apply Prod.ext
      · apply Subtype.ext
        change P (((F z.1).1.1, z.2), (F z.1).2) = z.1.val
        exact kpe a b hab z.1
      · rfl
    right_inv := by
      intro z
      apply Prod.ext
      · apply Prod.ext
        · apply Subtype.ext
          funext i
          change (z.1.1 : V1) 0 = (z.1.1 : V1) i
          exact congrArg z.1.1.val (Subsingleton.elim _ _)
        · rfl
      · apply Subtype.ext
        change cv0 a b (d0f a b z.2) = z.2
        dsimp [cv0, d0f]
        field_simp [ne_of_gt (sub_pos.mpr hab)]
        ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact rect.trans (iZH a b tO)
theorem roq (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (z : D2 × C) :
    (dvk a b hab tO z : X) ∈
      frontier (wQ (ContinuousMap.id H) a b) ↔ (z.1 : V2) ∈ Q2 := by
  rw [dvk, Homeomorph.trans_apply,
    m8y a b hab tO,
    ← m8z a b hab]
  change gXN a b (iZI a b hab z.1) ∈ Q2 ↔ _
  rw [kpe]
noncomputable def c5V (a b : ℝ) (hab : a < b)
    (tO : b < a + p) : (Q2 × C) ≃ₜ frontier (wQ (ContinuousMap.id H) a b) := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  let T := dvk a b hab tO
  let inc : C(Q2, D2) := ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩, by fun_prop⟩
  have hclosed : IsClosed (wQ (ContinuousMap.id H) a b) :=
    (bRh (ContinuousMap.id H) a b).isClosed
  let tofOM : C(frontier (wQ (ContinuousMap.id H) a b),
      wQ (ContinuousMap.id H) a b) := ContinuousMap.inclusion hclosed.frontier_subset
  have fq (z : frontier (wQ (ContinuousMap.id H) a b)) :
      ((T.symm (tofOM z)).1 : V2) ∈ Q2 := by
    apply (roq a b hab tO _).mp
    change (T (T.symm (tofOM z)) : X) ∈ _
    rw [T.apply_symm_apply]
    exact z.property
  exact {
    toFun := fun z => ⟨T (inc z.1, z.2),
      (roq a b hab tO _).mpr z.1.property⟩
    invFun := fun z => (⟨(T.symm (tofOM z)).1, fq z⟩, (T.symm (tofOM z)).2)
    left_inv := by
      intro z
      apply Prod.ext
      · apply Subtype.ext
        change ((T.symm (T (inc z.1, z.2))).1 : V2) = z.1
        rw [T.symm_apply_apply]
        rfl
      · change (T.symm (T (inc z.1, z.2))).2 = z.2
        rw [T.symm_apply_apply]
    right_inv := by
      intro z
      apply Subtype.ext
      change (T ((T.symm (tofOM z)).1, (T.symm (tofOM z)).2) : X) = z
      rw [Prod.eta, T.apply_symm_apply]
      rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
theorem kpb (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (x : D2) (t : ℝ) :
    (dvk a b hab tO (x, (t : C)) : X) =
      ((fun _ => x.val 0), QuotientAddGroup.mk ![t, (b - a) * (x.val 1 + 1) / 2 + a]) := by
  change ((aoO (Fin 1) (Fin 2) L).symm
    (aKy.symm
      ((⟨fun _ => x.val 0, _⟩, (t : C)),
        (((b - a) * (x.val 1 + 1) / 2 + a : ℝ) : C))) : X) = _
  rw [ror]
  rfl
theorem abWe (a b : ℝ) (hab : a < b)
    (tO : b < a + p) (x : Q2) (t : ℝ) :
    (c5V a b hab tO (x, (t : C)) : X) =
      ((fun _ => x.val 0), QuotientAddGroup.mk ![t, (b - a) * (x.val 1 + 1) / 2 + a]) :=
  kpb a b hab tO
    ⟨x, sphere_subset_closedBall x.property⟩ t
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "T" => (Fin 2 → C)
local notation "W" => ((Fin 1 ⊕ Fin 2) → ℝ)
noncomputable def ejs : H ≃ₜ (unitInterval × T) :=
  (gXP.symm.trans (iccHomeoI (-1 : ℝ) 1 (by norm_num))).prodCongr
    (aHc (Fin 2))
theorem roD (x : H) :
    ((ejs x).1 : ℝ) = ((x.1 : V1) 0 + 1) / 2 := by
  change ((x.1 : V1) 0 - (-1)) / (1 - (-1)) = _
  ring
theorem roy (x : H) :
    x ∈ B ↔ (ejs x).1 = 0 ∨ (ejs x).1 = 1 := by
  have hn : ‖(x.1 : V1)‖ = |(x.1 : V1) 0| := by
    have h : (x.1 : V1) = fun _ => (x.1 : V1) 0 := by
      funext i
      exact congrArg (x.1 : V1) (Subsingleton.elim i 0)
    rw [h, pi_norm_const, Real.norm_eq_abs]
  change (‖(x.1 : V1)‖ = 1 ∧ True) ↔ _
  rw [and_true, hn, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [Subtype.ext_iff, roD]
  change ((x.1 : V1) 0 = 1 ∨ (x.1 : V1) 0 = -1) ↔
    ((x.1 : V1) 0 + 1) / 2 = 0 ∨ ((x.1 : V1) 0 + 1) / 2 = 1
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith
noncomputable def c5W (n : Fin 2 → ℤ) : H ≃ₜ H :=
  (ejs.trans (eEv n)).trans ejs.symm
theorem abW9 (n : Fin 2 → ℤ) (x : H) :
    ejs (c5W n x) =
      eEv n (ejs x) :=
  ejs.apply_symm_apply _
theorem abXa (n : Fin 2 → ℤ) (x : D1) (y : V2) :
    c5W n (x, QuotientAddGroup.mk y) =
      (x, QuotientAddGroup.mk (fun i => y i + p * (n i : ℝ) * (((x : V1) 0 + 1) / 2))) := by
  apply ejs.injective
  rw [abW9]
  apply Prod.ext
  · rfl
  · funext i
    change (y i : C) + ((p * (n i : ℝ) * ((ejs
      (x, QuotientAddGroup.mk y)).1 : ℝ) : ℝ) : C) = _
    rw [roD]
    exact (AddCircle.coe_add p _ _).symm
noncomputable def iZM (n : Fin 2 → ℤ) : (V1 × V2) →ᴬ[ℝ] W :=
  (ContinuousLinearMap.pi fun i : Fin 1 ⊕ Fin 2 => match i with
    | Sum.inl j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ V1 V2)
    | Sum.inr j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ V1 V2) +
        (p * (n j : ℝ) / 2) •
          ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ V1 V2))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (V1 × V2) (Sum.elim (fun _ => 0) (fun j => p * (n j : ℝ) / 2))
theorem abXb (n : Fin 2 → ℤ) (x : D1) (y : V2) :
    aU8 (Fin 1) (Fin 2) L
      (iZM n ((x : V1), y)) =
        ((c5W n (x, QuotientAddGroup.mk y)).1.val,
          (c5W n (x, QuotientAddGroup.mk y)).2) := by
  rw [abXa]
  apply Prod.ext
  · funext i
    simp [iZM, aU8]
  · apply congrArg QuotientAddGroup.mk
    funext i
    simp [iZM]
    ring
private theorem abXc
    {β : Type*} {d : β → Qb X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (f : C(R, R))
    (hlift : ∀ i, ∃ v : V3 →ᴬ[ℝ] W,
      ∀ z ∈ (d i).target, ∀ hz : (d i).symm z ∈ R,
        (f ⟨(d i).symm z, hz⟩ : X) =
          aU8 (Fin 1) (Fin 2) L (v z)) :
    aa8 d d f := by
  classical
  apply gXQ (E := V3) d d hd.domain hd.domain f
  intro x
  obtain ⟨i, _, K, U, _, hK, hU, hxU, _, hUi, hUK, hKt, khL, _, _⟩ :=
    (kpg hd).coordinates x (mem_univ _)
  have hKR (z : V3) (hz : z ∈ K.space) : (d i).symm z ∈ R := by
    obtain ⟨y, _, hy⟩ := khL hz
    exact hy ▸ y.property
  let q : V3 → R := fun z => if hz : (d i).symm z ∈ R then ⟨(d i).symm z, hz⟩ else x
  have abR (z : V3) (hz : z ∈ K.space) : (q z : X) = (d i).symm z := by
    simp only [q, dif_pos (hKR z hz)]
  have hq : ContinuousOn q K.space := by
    apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact ((d i).symm.continuousOn.mono hKt).congr (fun z hz => abR z hz)
  have hi : Topology.IsEmbedding (fun z : K.space => (d i).symm z) :=
    (d i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) := by
    convert hi.codRestrict R (fun z => hKR z z.property) using 1
    funext z
    apply Subtype.ext
    exact abR z z.property
  have hxK : d i x ∈ K.space := hUK ⟨x, hxU, rfl⟩
  let z : K.space := ⟨d i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((abR z z.property).trans ((d i).left_inv (hUi hxU)))
  have abXd : U ⊆ range (fun z : K.space => q z) := by
    intro y hy
    refine ⟨⟨d i y, hUK ⟨y, hy, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact (abR _ (hUK ⟨y, hy, rfl⟩)).trans ((d i).left_inv (hUi hy))
  have akv : e5 d (fun z => (q z : X)) K.space :=
    (cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK)
      i hKt).congr (fun z hz => (abR z hz).symm)
  obtain ⟨v, hv⟩ := hlift i
  have bY1 : fF v K.space :=
    (K.wY v).afb hK
  have gcW : e5 d (fun z => (f (q z) : X)) K.space := by
    apply (hd.cxg bY1).congr
    intro z hz
    have hqeq : q z = ⟨(d i).symm z, hKR z hz⟩ := Subtype.ext (abR z hz)
    change aU8 (Fin 1) (Fin 2) L (v z) = (f (q z) : X)
    rw [hqeq]
    exact (hv z (hKt hz) _).symm
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hU.mem_nhds hxU) abXd, akv, gcW⟩
theorem abW4
    {β : Type*} {d : β → Qb X V3}
    (hd : aex (Fin 1) (Fin 2) L d) (n : Fin 2 → ℤ) :
    aa8 d d (acD (Fin 1) (Fin 2) L
      ⟨c5W n, (c5W n).continuous⟩) := by
  apply abXc hd
  intro i
  obtain ⟨a, ha⟩ := hd.cMT i
  refine ⟨(iZM n).comp a.toContinuousAffineMap, ?_⟩
  intro z hz hR
  have hxD : (a z).1 ∈ D1 := by
    rw [ha z hz] at hR
    exact hR.1
  let x : D1 := ⟨(a z).1, hxD⟩
  have anc : (aoO (Fin 1) (Fin 2) L) ⟨(d i).symm z, hR⟩ =
      (x, QuotientAddGroup.mk (a z).2) := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (ha z hz)
    · change ((d i).symm z).2 = QuotientAddGroup.mk (a z).2
      exact congrArg Prod.snd (ha z hz)
  change ((c5W n ((aoO (Fin 1) (Fin 2) L)
      ⟨(d i).symm z, hR⟩)).1.val,
    (c5W n ((aoO (Fin 1) (Fin 2) L)
      ⟨(d i).symm z, hR⟩)).2) =
      aU8 (Fin 1) (Fin 2) L (iZM n (a z))
  rw [anc]
  exact (abXb n x (a z).2).symm
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem aa8.abZ8
    {E ι κ : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X0 V3} {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d) {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (J : Bool → SimplicialComplex ℝ E) (hJ : ∀ s, (J s).faces.Finite)
    {r : ℝ} (hr : 0 < r) (c : Bool → E × ℝ → X0)
    (hc : ∀ s, e5 e (c s) ((J s).space ×ˢ Icc (-r) r))
    (hi : ∀ s, Topology.IsEmbedding (fun z : (J s).space ×ˢ Icc (-r) r => c s z))
    (hopen : ∀ s, ∀ eps : ℝ, 0 < eps → eps ≤ r →
      IsOpen (c s '' ((J s).space ×ˢ Ioo (-eps) eps)))
    (hdis : Disjoint (c false '' ((J false).space ×ˢ Icc (-r) r))
      (c true '' ((J true).space ×ˢ Icc (-r) r)))
    (theta : Bool → C0) (sigma : Bool → ℝ) (oO : ∀ s, sigma s ≠ 0)
    (ad7 : ∀ s, ∀ x : (J s).space, ∀ t ∈ Icc (-r) r,
      Q0 (q5 phi (c s (x, t))) =
        ((Q0 (q5 phi (c s (x, 0)))).1,
          theta s + ((sigma s * t : ℝ) : C0)))
    (g : ∀ s, C((J s).space, C0 × C0)) (hg : ∀ s, IsCoveringMap (g s))
    (H : ∀ s, (e4V phi (J s) hr (c s) (hc s)).Homotopy (g s))
    (abw : ∀ s, e5 d (cM1 (J s) (g s) (theta s)) (J s).space) :
    ∃ (psi : C(H0, H0)) (A : Set X0), Qi A ∧
      A ⊆ (c false '' ((J false).space ×ˢ Ioo (-(r / 2)) (r / 2))) ∪
        (c true '' ((J true).space ×ˢ Ioo (-(r / 2)) (r / 2))) ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      rG psi = rG phi ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      (∀ s, ∀ x : (J s).space, ∀ t ∈ Icc (-(r / 4)) (r / 4),
        Q0 (q5 psi (c s (x, t))) =
          (g s x, theta s + ((sigma s * t : ℝ) : C0))) ∧
      ∀ s, IsLocalHomeomorphOn (q5 psi)
        (c s '' ((J s).space ×ˢ Ioo (-(r / 4)) (r / 4))) := by
  obtain ⟨c96, A0, hA0, rpM, cG5, ⟨H0'⟩, ⟨F0⟩, _, dAZ, cP4, ab0a, _, _⟩ :=
    jw.rpN hd F (J false) (hJ false) hr
      (c false) (hc false) (hi false) (hopen false) (theta false) (sigma false) (oO false)
      (ad7 false) (g false) (hg false) (H false) (abw false)
  have cQ (s : Bool) : (J s).space ×ˢ Ioo (-(r / 2)) (r / 2) ⊆
      (J s).space ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have ctg (z : E × ℝ) (hz : z ∈ (J true).space ×ˢ Icc (-r) r) : c true z ∉ A0 := by
    intro h
    exact disjoint_left.mp hdis (image_mono (cQ false) (rpM h)) (mem_image_of_mem _ hz)
  have m9j (z : E × ℝ) (hz : z ∈ (J true).space ×ˢ Icc (-r) r) :
      q5 c96 (c true z) = q5 phi (c true z) :=
    cP4 _ (ctg z hz)
  have hmap : e4V c96 (J true) hr (c true) (hc true) =
      e4V phi (J true) hr (c true) (hc true) := by
    apply ContinuousMap.ext
    intro x
    change (Q0 (q5 c96 (c true (x, 0)))).1 = _
    rw [m9j _ ⟨x.property, by constructor <;> linarith⟩]
    rfl
  have gt9 (x : (J true).space) (t : ℝ) (ht : t ∈ Icc (-r) r) :
      Q0 (q5 c96 (c true (x, t))) =
        ((Q0 (q5 c96 (c true (x, 0)))).1,
          theta true + ((sigma true * t : ℝ) : C0)) := by
    rw [m9j _ ⟨x.property, ht⟩, m9j _ ⟨x.property, by constructor <;> linarith⟩]
    exact ad7 true x t ht
  have H1 : (e4V c96 (J true) hr (c true) (hc true)).Homotopy (g true) :=
    hmap.symm ▸ H true
  obtain ⟨psi, A1, hA1, rpO, aad, ⟨H1'⟩, auY, _, ab0b, i0f, hnew1, _, _⟩ :=
    cG5.rpN hd F0 (J true) (hJ true) hr
      (c true) (hc true) (hi true) (hopen true) (theta true) (sigma true) (oO true)
      gt9 (g true) (hg true) H1 (abw true)
  have c0o (z : E × ℝ) (hz : z ∈ (J false).space ×ˢ Icc (-r) r) : c false z ∉ A1 := by
    intro h
    exact disjoint_left.mp hdis (mem_image_of_mem _ hz) (image_mono (cQ true) (rpO h))
  have aiw (s : Bool) : (J s).space ×ˢ Icc (-(r / 4)) (r / 4) ⊆
      (J s).space ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hnew (s : Bool) (x : (J s).space) (t : ℝ) (ht : t ∈ Icc (-(r / 4)) (r / 4)) :
      Q0 (q5 psi (c s (x, t))) =
        (g s x, theta s + ((sigma s * t : ℝ) : C0)) := by
    cases s with
    | false =>
      rw [i0f _ (c0o _ (aiw false ⟨x.property, ht⟩))]
      exact ab0a x t ht
    | true => exact hnew1 x t ht
  refine ⟨psi, A0 ∪ A1, hA0.union hA1, union_subset_union rpM rpO,
    aad, ⟨H0'.trans H1'⟩, auY, ab0b.trans dAZ, ?_, hnew, ?_⟩
  · intro x hx
    exact (i0f x (fun h => hx (Or.inr h))).trans (cP4 x (fun h => hx (Or.inl h)))
  · intro s
    exact rpP psi (c s)
      ((hi s).comp (Topology.IsEmbedding.inclusion (aiw s)))
      (hopen s (r / 4) (by positivity) (by linarith)) (g s) (hg s) (theta s) (oO s) (hnew s)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval wZ
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {K₀ A₀ : SimplicialComplex ℝ P2}
  {j : P2 → t.Carrier} {R wS : Set M}
set_option maxHeartbeats 800000 in
theorem aLz.acx9
    (D : aLz step K₀ A₀ j R wS)
    (aq5 : D.K.space = Ann) (bgg : A₀.space = Rim)
    {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
    (N : bbC step D.endpoint R wS a b W ε)
    (aDB : W ∩ ((fun z : P2 × P2 => D.projected z.1) '' D.bnM) ⊆
      {D.projected a}) :
    ∃ B K : SimplicialComplex ℝ V3,
      B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧
      B.space = (N.window.right.trans N.chart) ''
        (((N.ambient 1) ∘ D.endpoint) '' Ann ∩ (N.window.right.trans N.chart).source) ∩
          N.support.space ∧
      K.space = (N.window.right.trans N.chart) ''
        (((N.ambient 1) ∘ D.endpoint) '' Rim ∩ (N.window.right.trans N.chart).source) ∩
          N.support.space ∧
      K.space = B.space ∩ {z | (N.coordinates z).1.1 = 0} ∧
      ∀ z ∈ K.space, z ∈ interior N.support.space → (N.coordinates z).2 = 0 →
        ∀ O : Set s.Carrier, IsOpen O → N.chart.symm z ∈ O →
          ∃ T : Qb s.Carrier V3,
            N.chart.symm z ∈ T.source ∧ T (N.chart.symm z) = 0 ∧
            T.source ⊆ O ∩ N.chart.source ∧
            (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
            (step.projection ∘ step.inclusion) ⁻¹' T.source =
              (N.window.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                (N.window.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
            (∀ y ∈ T.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (N.coordinates (T y)).2) ∧
            (∀ y ∈ T.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (N.coordinates (T y)).2 = 0) ∧
            (∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
              (((N.ambient 1) ∘ D.endpoint) '' Ann ∩ N.window.left.source) ↔
                0 ≤ (N.coordinates (T y)).2 ∧ (N.coordinates (T y)).1.1 = 0) ∧
            ∀ y ∈ T.source, y ∈ (step.projection ∘ step.inclusion) ''
              (((N.ambient 1) ∘ D.endpoint) '' Ann ∩ N.window.right.source) ↔
                0 ≤ (N.coordinates (T y)).2 ∧ (N.coordinates (T y)).1.2 = 0 := by
  classical
  have hj : e5 t.charts D.endpoint Ann :=
    aq5 ▸ (D.states D.length).bnz
  obtain ⟨B, K, hB, hK, hKB, _, aeu, hBs, hKs, a0F, hqB, hqi,
    rtn, cMh, k9⟩ := N.acx3 hj
  have hzero := D.acya aq5 bgg N aDB K aeu
  let q := N.parameter ∘ (N.motion.map 1).symm
  have hqK : K.n9 q := fun face hf => hqB face (hKB hf)
  have eN1 : InjOn q K.space := hqi.mono (zV hKB)
  have mPO : q '' K.space ⊆ Rim := by
    rintro _ ⟨x, hx, rfl⟩
    exact (cMh x (zV hKB hx)).mp hx
  have acyb : Rim = frontier Ann := by
    ext x
    exact (PoincareMT.aY.dO.Annuli.bzm x).symm
  have ciH (face : Finset V3) (hf : face ∈ K.faces) : face.card ≤ 2 := by
    have hint : interior (q '' K.space) = ∅ := by
      apply Set.subset_empty_iff.mp
      have h := interior_mono mPO
      rwa [acyb, interior_frontier
        PoincareMT.aY.dO.Annuli.dJr.isClosed] at h
    simpa using hqK.mPP eN1 hint hf
  let p := step.projection ∘ step.inclusion
  let Q := N.chart
  let w := N.window
  let c := N.coordinates
  let moved := (N.ambient 1) ∘ D.endpoint
  have f8q : moved '' Ann ∩ w.left.source = D.endpoint '' Ann ∩ w.left.source := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have he : N.ambient 1 (D.endpoint y) = x := hyx
      have hold : D.endpoint y = x := (N.ambient 1).injective (he.trans (N.dhn 1 hx).symm)
      exact ⟨⟨y, hy, hold⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy, N.dhn 1 hx⟩, hx⟩
  have e2d (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (moved '' Ann ∩ w.left.source) ↔ 0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0 := by
    rw [f8q]
    exact N.ges y hy
  have iQ5 (z : V3) (hz : z ∈ B.space) : 0 ≤ (c z).1.1 := by
    obtain ⟨v, hv, rfl⟩ := hBs.subset hz
    rw [N.height]
    obtain ⟨⟨u, ⟨⟨x, hx, hxu⟩, huT⟩, huv⟩, _⟩ := N.ayU.subset hv
    have huQ : p u ∈ Q.source := by
      have h : w.right u ∈ Q.source := huT.2
      rw [congrFun w.arF u] at h
      exact h
    have huR : p u ∈ s.projection ⁻¹' R := by
      have h := D.iTT (aq5.symm.subset hx)
      change p (D.endpoint x) ∈ s.projection ⁻¹' R at h
      exact hxu ▸ h
    have hh := (N.ksG (p u) huQ).mp huR
    change Q (w.right u) = v at huv
    rw [congrFun w.arF u] at huv
    exact huv ▸ hh
  have hBs' : B.space = (w.right.trans Q) '' (moved '' Ann ∩ (w.right.trans Q).source) ∩
      N.support.space := hBs.trans (N.e2Z 1).symm
  have ej9 : K.space = (w.right.trans Q) '' (moved '' Rim ∩ (w.right.trans Q).source) ∩
      N.support.space := hKs.trans (N.bM0 1).symm
  refine ⟨B, K, hB, hK, hKB, hBs', ej9, a0F, ?_⟩
  intro z hzK hzJ hz0 O hO hzO
  let V := Q.target ∩ Q.symm ⁻¹' O
  have hV : IsOpen V := Q.symm.isOpen_inter_preimage hO
  have hzV : z ∈ V := ⟨N.aTZ (interior_subset hzJ), hzO⟩
  obtain ⟨F, N₀, hN₀, iQ7, bqs, avB, bph, csZ, hlocal⟩ :=
    acyc N.support B K c hK hKB ciH a0F
      hzero iQ5 k9 hzK hzJ hz0 V hV hzV
  let perm : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.2, x.1.1), x.1.2)
      invFun := fun x => ((x.1.2, x.2), x.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coord := (F.trans perm.toAffineEquiv.toContinuousAffineEquiv).trans
    c.symm.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let T := Q.trans (coord.toHomeomorph.toOpenPartialHomeomorph.restrOpen N₀ hN₀)
  have hzT : Q.symm z ∈ T.source := by
    refine ⟨Q.map_target (N.aTZ (interior_subset hzJ)), mem_univ _, ?_⟩
    change Q (Q.symm z) ∈ N₀
    rw [Q.right_inv (N.aTZ (interior_subset hzJ))]
    exact iQ7
  have hvalue (y : s.Carrier) : c (T y) =
      (((c (Q y)).2, (F (Q y)).1.1), (c (Q y)).1.1) := by
    change c (c.symm (perm (F (Q y)))) = _
    rw [c.apply_symm_apply]
    change (((F (Q y)).2, (F (Q y)).1.1), (F (Q y)).1.2) = _
    rw [csZ, bph]
  have hsource (y : s.Carrier) (hy : y ∈ T.source) : y ∈ O ∩ Q.source := by
    have hyO := (bqs hy.2.2).1.2
    change Q.symm (Q y) ∈ O at hyO
    rw [Q.left_inv hy.1] at hyO
    exact ⟨hyO, hy.1⟩
  have aw1 (k : s.Index) : (s.charts k).symm.trans T ∈ jz V3 := by
    apply (amL _).mpr
    exact ((adV coord.toContinuousAffineMap isOpen_univ).comp
      (N.dZf k).1).mono ((s.charts k).symm.trans T).open_source
        (fun x hx => ⟨⟨hx.1, hx.2.1⟩, mem_univ _⟩)
  refine ⟨T, hzT, ?_, hsource, aw1, ?_, ?_, ?_, ?_, ?_⟩
  · change c.symm (perm (F (Q (Q.symm z)))) = 0
    rw [Q.right_inv (N.aTZ (interior_subset hzJ)), avB, map_zero, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset ((N.bc4 hx.1).2) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx => hx.elim And.right And.right
  · intro y hy
    rw [hvalue]
    exact N.ksG y hy.1
  · intro y hy
    rw [hvalue]
    exact N.nf3 y hy.1
  · intro y hy
    rw [hvalue]
    exact e2d y hy.1
  · intro y hy
    have hyJ := interior_subset (bqs hy.2.2).2
    have hright : y ∈ p '' (moved '' Ann ∩ w.right.source) ↔ Q y ∈ B.space := by
      rw [hBs']
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.arF x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.arF x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : p x ∈ Q.source := by
          have h : w.right x ∈ Q.source := hxT.2
          rw [congrFun w.arF x] at h
          exact h
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.arF x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact hlocal (Q y) hy.2.2
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU.bbC
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ A} {j : A → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
  {a b : wZ.m9 8 1} {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step D.endpoint R wS a b W ε)
  (aq5 : D.K.space = wZ.m9 8 1)
include aq5
theorem rBN
    (hW : W ∩ ((fun z : A × A => D.projected z.1) '' D.bnM) ⊆ {D.projected a})
    {v : V3} (hv : v ∈ N.source.space) (hvJ : v ∈ interior N.support.space)
    (alA : 0 < (N.coordinates v).1.1)
    (aom : (N.coordinates v).2 = 0) :
    ∃ H : Qb V3 C3,
      (0 : V3) ∈ H.source ∧ H 0 = 0 ∧
      k7 H.symm H.target ∧
      (∀ z ∈ H.source, z ∈ (fun x : V3 ↦ -v + x) '' N.arP.space ↔
        (H z).1.1 = 0) ∧
      ∀ z ∈ H.source, (N.coordinates z).2 = 0 ↔ (H z).2 = 0 := by
  obtain ⟨x, y, left, right, T, coord, hxl, hyr, dA2, f9P, hxz, hyz,
    hleq, hreq, hzT, aGz, aw1, e18, e19⟩ :=
    N.acyh aq5 hW hv hvJ alA aom
  let p := step.projection ∘ step.inclusion
  let Q := N.chart
  let w := N.window
  let z₀ := Q.symm v
  have hzQ : z₀ ∈ Q.source := Q.map_target (N.aTZ (interior_subset hvJ))
  have hQz : Q z₀ = v := Q.right_inv (N.aTZ (interior_subset hvJ))
  let V₀ := (w.left.target ∩ w.left.symm ⁻¹' left.source) ∩
    (w.right.target ∩ w.right.symm ⁻¹' right.source)
  have hV₀ : IsOpen V₀ := (w.left.symm.isOpen_inter_preimage left.open_source).inter
    (w.right.symm.isOpen_inter_preimage right.open_source)
  have hzV : z₀ ∈ V₀ := by
    have hl : w.left (D.endpoint x) = z₀ := by rw [congrFun w.aU2]; exact hxz
    have hr : w.right (D.endpoint y) = z₀ := by rw [congrFun w.arF]; exact hyz
    refine ⟨⟨hl ▸ w.left.map_source hxl, ?_⟩,
      ⟨hr ▸ w.right.map_source hyr, ?_⟩⟩
    · change w.left.symm z₀ ∈ left.source
      rw [← hl, w.left.left_inv hxl]
      exact dA2
    · change w.right.symm z₀ ∈ right.source
      rw [← hr, w.right.left_inv hyr]
      exact f9P
  have dtZ (B₀ B₁ : Qb t.Carrier s.Carrier)
      (hB₀ : (B₀ : t.Carrier → s.Carrier) = p)
      (hB₁ : (B₁ : t.Carrier → s.Carrier) = p) (z : s.Carrier)
      (hz : z ∈ B₀.target ∩ B₀.symm ⁻¹' B₁.source) :
      (z ∈ p '' (D.endpoint '' D.K.space ∩ B₀.source) ↔
        z ∈ p '' (D.endpoint '' D.K.space ∩ B₁.source)) := by
    have hp : p (B₀.symm z) = z := by rw [← hB₀]; exact B₀.right_inv hz.1
    have hBz := B₀.map_target hz.1
    constructor
    · rintro ⟨u, ⟨hu, huB⟩, huz⟩
      have heu : u = B₀.symm z := B₀.injOn huB hBz
        (by rw [hB₀]; exact huz.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hz.2⟩, huz⟩
    · rintro ⟨u, ⟨hu, huB⟩, huz⟩
      have heu : u = B₀.symm z := B₁.injOn huB hz.2
        (by rw [hB₁]; exact huz.trans hp.symm)
      exact ⟨u, ⟨hu, heu.symm ▸ hBz⟩, huz⟩
  obtain ⟨i, hzi⟩ := s.cover z₀
  let A₀ := (s.charts i).symm.trans Q
  let B₀ := (s.charts i).symm.trans T
  let F := A₀.symm.trans B₀
  have hF : F ∈ jz V3 :=
    (jz V3).trans
      ((jz V3).symm (N.dZf i)) (aw1 i)
  have hvA : v ∈ A₀.target := ⟨N.aTZ (interior_subset hvJ), hzi⟩
  have hvB : A₀.symm v ∈ B₀.source := by
    refine ⟨(s.charts i).map_source hzi, ?_⟩
    change (s.charts i).symm ((s.charts i) z₀) ∈ T.source
    rw [(s.charts i).left_inv hzi]
    exact hzT
  have hvF : v ∈ F.source := ⟨hvA, hvB⟩
  have cpA (z : V3) (hz : z ∈ F.source) : F z = T (Q.symm z) := by
    change T ((s.charts i).symm ((s.charts i) (Q.symm z))) = T (Q.symm z)
    rw [(s.charts i).left_inv hz.1.2]
  let shift : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-v)
  have hshift : shift v = 0 := by change -v + v = 0; exact neg_add_cancel v
  have dt0 : shift.symm 0 = v := by rw [← hshift, shift.symm_apply_apply]
  let b7S := coord.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let H₀ := shift.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (F.trans b7S.toHomeomorph.toOpenPartialHomeomorph)
  let O := shift '' ((interior N.support.space ∩ (Q.target ∩ Q.symm ⁻¹' V₀)) ∩
    {u | 0 < (N.coordinates u).1.1})
  have hO : IsOpen O := shift.toHomeomorph.isOpenMap _
    ((isOpen_interior.inter (Q.symm.isOpen_inter_preimage hV₀)).inter
      (isOpen_lt continuous_const (N.coordinates.continuous.fst.fst)))
  let H := H₀.restrOpen O hO
  have a6S : (0 : V3) ∈ H.source := by
    refine ⟨⟨mem_univ _, ?_, mem_univ _⟩, ?_⟩
    · change shift.symm 0 ∈ F.source
      rw [dt0]
      exact hvF
    · exact ⟨v, ⟨⟨hvJ, N.aTZ (interior_subset hvJ), hzV⟩, alA⟩, hshift⟩
  have bkv : H 0 = 0 := by
    change b7S (F (shift.symm 0)) = 0
    rw [dt0, cpA v hvF, aGz]
    exact map_zero coord
  have aNc : k7 H.symm H.target := by
    have fO := hF.2.comp
      (adV b7S.symm.toContinuousAffineMap isOpen_univ)
    have kJ := (adV
      shift.toContinuousAffineMap isOpen_univ).comp fO
    apply kJ.mono H.open_target
    intro z hz
    exact ⟨⟨mem_univ _, hz.1.1.2⟩, mem_univ _⟩
  have ju (z : V3) : (N.coordinates (shift z)).2 = (N.coordinates z).2 := by
    change (N.coordinates (-v + z)).2 = (N.coordinates z).2
    rw [map_add, map_neg]
    change -(N.coordinates v).2 + (N.coordinates z).2 = (N.coordinates z).2
    rw [aom, neg_zero, zero_add]
  refine ⟨H, a6S, bkv, aNc, ?_⟩
  suffices ∀ z ∈ H.source,
      (z ∈ shift '' N.arP.space ↔ (H z).1.1 = 0) ∧
        ((N.coordinates z).2 = 0 ↔ (H z).2 = 0) from
    ⟨fun z hz ↦ (this z hz).1, fun z hz ↦ (this z hz).2⟩
  intro z hz
  let u := shift.symm z
  let y' := Q.symm u
  have huF : u ∈ F.source := hz.1.2.1
  have huJ : u ∈ interior N.support.space := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change shift.symm z ∈ interior N.support.space
    rw [← haz, shift.symm_apply_apply]
    exact ha.1.1
  have hyV : y' ∈ V₀ := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change Q.symm (shift.symm z) ∈ V₀
    rw [← haz, shift.symm_apply_apply]
    exact ha.1.2.2
  have hupos : 0 < (N.coordinates u).1.1 := by
    obtain ⟨a, ha, haz⟩ := hz.2
    change 0 < (N.coordinates (shift.symm z)).1.1
    rw [← haz, shift.symm_apply_apply]
    exact ha.2
  have hyQ : y' ∈ Q.source := Q.map_target (N.aTZ (interior_subset huJ))
  have hyT : y' ∈ T.source := by
    have h := huF.2.2
    change (s.charts i).symm ((s.charts i) y') ∈ T.source at h
    rwa [(s.charts i).left_inv huF.1.2] at h
  have hQy : Q y' = u := Q.right_inv (N.aTZ (interior_subset huJ))
  have e2a : u ∈ N.arP.space ↔
      y' ∈ p '' (D.endpoint '' D.K.space ∩ w.right.source) := by
    rw [N.bKl, N.ayU, aq5]
    constructor
    · rintro ⟨⟨q, ⟨hq, hqT⟩, hqu⟩, _⟩
      refine ⟨q, ⟨hq, hqT.1⟩, ?_⟩
      have hqQ : w.right q ∈ Q.source := hqT.2
      rw [congrFun w.arF q] at hqQ
      apply Q.injOn hqQ hyQ
      change Q (w.right q) = u at hqu
      rw [congrFun w.arF q] at hqu
      exact hqu.trans hQy.symm
    · rintro ⟨q, ⟨hq, hqw⟩, hqy⟩
      refine ⟨⟨q, ⟨hq, hqw, ?_⟩, ?_⟩, interior_subset huJ⟩
      · change w.right q ∈ Q.source
        rw [congrFun w.arF q]
        change p q ∈ Q.source
        rw [hqy]
        exact hyQ
      · change Q (w.right q) = u
        rw [congrFun w.arF q]
        change Q (p q) = u
        rw [hqy, hQy]
  have dXK : (N.coordinates u).2 = 0 ↔
      y' ∈ p '' (D.endpoint '' D.K.space ∩ w.left.source) := by
    rw [aq5]
    have h := (N.ges y' hyQ).symm
    change (0 ≤ (N.coordinates (Q y')).1.1 ∧ (N.coordinates (Q y')).2 = 0) ↔
      y' ∈ p '' (D.endpoint '' wZ.m9 8 1 ∩ w.left.source) at h
    simpa only [hQy, hupos.le, true_and] using h
  have wL : z ∈ shift '' N.arP.space ↔ u ∈ N.arP.space := by
    constructor
    · rintro ⟨q, hq, hqz⟩
      change shift.symm z ∈ N.arP.space
      rwa [← hqz, shift.symm_apply_apply]
    · intro h
      exact ⟨u, h, shift.apply_symm_apply z⟩
  have e2b : (N.coordinates z).2 = (N.coordinates u).2 := by
    have hh := ju u
    change (N.coordinates (shift (shift.symm z))).2 = (N.coordinates u).2 at hh
    simpa only [shift.apply_symm_apply] using hh
  have anh : H z = coord (T y') := by
    change b7S (F u) = coord (T y')
    rw [cpA u huF]
    rfl
  constructor
  · rw [wL, e2a, dtZ w.right right w.arF hreq y' hyV.2,
      e19 y' hyT, anh]
  · rw [e2b, dXK, dtZ w.left left w.aU2 hleq y' hyV.1,
      e18 y' hyT, anh]
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qd U] [Qe ℝ U]
  [Qd V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qc M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
  {D : aLz step K₀ A₀ j R wS}
namespace dvF
variable (F : dvF D)
noncomputable def composite : I → t.Carrier ≃ₜ t.Carrier :=
  a7j F.motion (List.finRange F.size)
theorem mV8
    (a b : D.K.space) (hab : a ≠ b)
    (hpair : (step.projection ∘ step.inclusion) (F.composite 1 (D.endpoint a)) =
      (step.projection ∘ step.inclusion) (F.composite 1 (D.endpoint b))) :
    Nonempty (b3w s.charts (step.projection ∘ step.inclusion)
      (F.composite 1 ∘ D.endpoint) D.K.space (s.projection ⁻¹' R) a b) := by
  classical
  let p := step.projection ∘ step.inclusion
  let l := List.finRange F.size
  have hl : l.Nodup := List.nodup_finRange _
  let H := F.composite 1
  let Changed := ⋃ k ∈ l, p '' (F.small k ∪ F.motion k 1 '' F.small k)
  have himage (G : t.Carrier ≃ₜ t.Carrier) :
      (G ∘ D.endpoint) '' D.K.space = G '' (D.endpoint '' D.K.space) :=
    (image_image G D.endpoint D.K.space).symm
  change p (H (D.endpoint a)) = p (H (D.endpoint b)) at hpair
  have hPV (k : Fin F.size) : p '' (F.small k ∪ F.motion k 1 '' F.small k) ⊆ F.window k := by
    rintro y ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
    · exact F.dhj k hx
    · exact gTK (F.motion k 1) (F.outside k 1) (F.dhj k hz)
  by_cases hy : p (H (D.endpoint a)) ∈ Changed
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    have hyV := hPV k hyk
    have hval (x : t.Carrier) (hx : p (F.motion k 1 x) ∈ F.window k ∨ p (H x) ∈ F.window k) :
        H x = F.motion k 1 x :=
      mPu p F.motion F.window F.outside F.disjoint
        l hl 1 hk hx
    have ha := hval (D.endpoint a) (Or.inr hyV)
    have hb := hval (D.endpoint b) (Or.inr (hpair ▸ hyV))
    have iQ2 : p (F.motion k 1 (D.endpoint a)) = p (F.motion k 1 (D.endpoint b)) := by
      simpa only [ha, hb] using hpair
    obtain ⟨B, hBV⟩ := F.crossings k a b hab iQ2 (ha ▸ hyk)
    refine ⟨B.transport ha hb ?_⟩
    intro A₀ z hz
    change z ∈ p '' ((H ∘ D.endpoint) '' D.K.space ∩ A₀) ↔
      z ∈ p '' ((F.motion k 1 ∘ D.endpoint) '' D.K.space ∩ A₀)
    rw [himage H, himage (F.motion k 1)]
    exact mPv p F.motion F.window F.outside F.disjoint
      l hl 1 hk (D.endpoint '' D.K.space) A₀ (hBV hz)
  · have hclosed : IsClosed Changed := mPw p
      (step.projection.continuous.comp step.inclusion.continuous)
        F.motion F.small F.compact l 1
    have hval (x : V) (hx : x ∈ D.K.space)
        (hz : p (D.endpoint x) ∉ Changed ∨ p (H (D.endpoint x)) ∉ Changed) :
        H (D.endpoint x) = D.endpoint x :=
      mPx p F.motion F.window F.outside F.disjoint
        (D.endpoint '' D.K.space) F.small F.dhj F.eie l hl 1
        (mem_image_of_mem D.endpoint hx) hz
    have ha := hval a a.property (Or.inr hy)
    have hb := hval b b.property (Or.inr (hpair ▸ hy))
    have ea2 : D.projected a = D.projected b := by
      change p (D.endpoint a) = p (D.endpoint b)
      simpa only [ha, hb] using hpair
    have bjy : p (D.endpoint a) ∉ Changed := ha ▸ hy
    have hex : D.projected a ∉ D.cw7 := by
      intro he
      have heD : D.projected a ∈ (fun z : V × V => D.projected z.1) '' D.bnM :=
        ⟨(a, b), (D.ksE a.property b.property
          (fun h => hab (Subtype.ext h)) ea2).mpr he, rfl⟩
      obtain ⟨k, x, hx, hval⟩ := mem_iUnion.mp (F.cover heD)
      exact bjy (mem_iUnion₂.mpr ⟨k, List.mem_finRange _, x, Or.inl hx, hval⟩)
    obtain ⟨w, T, ae0, hpoint, hsource, _, hPL, _, _, hleft, hright⟩ :=
      D.gVd a.property b.property
        (fun h ↦ hab (Subtype.ext h)) ea2 hex Changedᶜ hclosed.isOpen_compl bjy
    let B : b3w s.charts p D.endpoint D.K.space
        (s.projection ⁻¹' R) a b := {
      window := w
      chart := T
      labels := ae0
      point := hpoint
      source := fun _ hz ↦ (hsource hz).2.2
      compatible := hPL
      blR := fun z hz ↦ (hleft z hz).trans
        ⟨fun h ↦ ⟨h, interior_subset (hsource hz).2.1⟩, And.left⟩
      blS := fun z hz ↦ (hright z hz).trans
        ⟨fun h ↦ ⟨h, interior_subset (hsource hz).2.1⟩, And.left⟩
      region := Or.inl (fun _ hz ↦ (hsource hz).2.1) }
    refine ⟨B.transport ha hb ?_⟩
    intro A₀ z hz
    have hzC := (hsource hz).1
    change z ∉ ⋃ k ∈ l, p '' (F.small k ∪ F.motion k 1 '' F.small k) at hzC
    have heq := mPy p F.motion F.window
      F.outside F.disjoint (D.endpoint '' D.K.space) F.small F.dhj F.eie
      l hl 1 A₀
    have hm := congrArg (fun Z : Set s.Carrier ↦ z ∈ Z) heq
    change z ∈ p '' ((H ∘ D.endpoint) '' D.K.space ∩ A₀) ↔
      z ∈ p '' (D.endpoint '' D.K.space ∩ A₀)
    rw [himage H]
    change z ∈ p '' (a7j F.motion l 1 '' D.endpoint '' D.K.space ∩ A₀) ↔ _
    exact Eq.to_iff (by simpa only [mem_sdiff, hzC, not_false_eq_true, and_true] using hm)
end dvF
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU.cjy
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (ℝ × ℝ)
variable {U M ι : Type*} [Qd U] [Qe ℝ U]
  [Qc M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ A} {j : A → t.Carrier} {R : Set M}
  {a b : K.space} {W : Set s.Carrier} {ε : ℝ}
  (N : cjy step K j R a b W ε)
theorem eim : N.support.space ⊆ (N.window.right.trans N.chart).target := by
  intro z hz
  exact ⟨N.aTZ hz, N.window.bG6.symm.subset
    ((N.bc4 (N.chart.map_target (N.aTZ hz))).2.2)⟩
theorem iT4 (u : I) (x : t.Carrier) :
    N.ambient u x ∈ (N.window.right.trans N.chart).source ↔
      x ∈ (N.window.right.trans N.chart).source := by
  let B := N.window.right.trans N.chart
  have hout (y : t.Carrier) (hy : y ∉ B.source) : N.ambient u y = y := by
    apply N.outside u
    rintro ⟨z, hz, rfl⟩
    exact hy (B.map_target (N.eim hz))
  constructor
  · intro hx
    by_contra hn
    exact hn (hout x hn ▸ hx)
  · intro hx
    by_contra hn
    have heq : N.ambient u x = x := (N.ambient u).injective (hout (N.ambient u x) hn)
    exact hn (heq.symm ▸ hx)
theorem iT5 (u : I) {x : t.Carrier}
    (hx : x ∈ (N.window.right.trans N.chart).source) :
    (N.window.right.trans N.chart) (N.ambient u x) =
      N.motion.map u ((N.window.right.trans N.chart) x) := by
  let B := N.window.right.trans N.chart
  rw [N.formula u hx]
  change B (B.symm (N.motion.map u (B x))) = N.motion.map u (B x)
  apply B.right_inv
  by_cases hz : B x ∈ N.support.space
  · exact N.eim ((N.motion.carrier u).subset
      (mem_image_of_mem (N.motion.map u) hz))
  · rw [N.motion.outside u (B x) (fun h ↦ hz (interior_subset h))]
    exact B.map_source hx
theorem iT3 :
    (N.window.right.trans N.chart) ''
      ((N.ambient 1 ∘ j) '' K.space ∩ (N.window.right.trans N.chart).source) ∩
        N.support.space = N.bnE.space := by
  let B := N.window.right.trans N.chart
  have duz (z : V3) : N.motion.map 1 z ∈ N.support.space ↔ z ∈ N.support.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (N.motion.carrier 1).symm.subset hz
      exact (N.motion.map 1).injective heq ▸ hy
    · intro hz
      exact (N.motion.carrier 1).subset (mem_image_of_mem (N.motion.map 1) hz)
  rw [N.e3e]
  apply Subset.antisymm
  · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyB⟩, hyz⟩, hzJ⟩
    have hxy' : N.ambient 1 (j x) = y := hxy
    have hxB : j x ∈ B.source :=
      (N.iT4 1 _).mp (hxy'.symm ▸ hyB)
    have heq : N.motion.map 1 (B (j x)) = z :=
      (N.iT5 1 hxB).symm.trans ((congrArg B hxy).trans hyz)
    refine ⟨B (j x), N.ayU.symm.subset ?_, heq⟩
    exact ⟨⟨j x, ⟨mem_image_of_mem _ hx, hxB⟩, rfl⟩,
      (duz _).mp (heq.symm ▸ hzJ)⟩
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvB⟩, hvy⟩, hyJ⟩ := N.ayU.subset hy
    have hxB : j x ∈ B.source := hxv.symm ▸ hvB
    have hxy : B (j x) = y := (congrArg B hxv).trans hvy
    refine ⟨⟨N.ambient 1 (j x),
      ⟨⟨x, hx, rfl⟩, (N.iT4 1 _).mpr hxB⟩, ?_⟩, (duz _).mpr hyJ⟩
    rw [N.iT5 1 hxB, hxy]
theorem iT2 (u : I) :
    (N.ambient u ∘ j) '' K.space ∩ N.window.left.source =
      j '' K.space ∩ N.window.left.source := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hxl⟩
    have heq : j y = x := (N.ambient u).injective
      (hyx.trans (N.dhn u hxl).symm)
    exact ⟨⟨y, hy, heq⟩, hxl⟩
  · rintro ⟨⟨y, hy, rfl⟩, hyl⟩
    exact ⟨⟨y, hy, N.dhn u hyl⟩, hyl⟩
theorem mWh :
    ∃ Small : Set t.Carrier, Qi Small ∧
      Qi (Small ∪ N.ambient 1 '' Small) ∧
      Small ∪ N.ambient 1 '' Small ⊆
        (N.window.right.trans N.chart).symm '' interior N.support.space ∧
      Small ∪ N.ambient 1 '' Small ⊆
        (step.projection ∘ step.inclusion) ⁻¹' W ∧
      (step.projection ∘ step.inclusion ∘ j) a ∈ (step.projection ∘ step.inclusion) '' Small ∧
      ∀ u, EqOn (N.ambient u) id (j '' K.space \ Small) := by
  let B := N.window.right.trans N.chart
  let Small := B.symm '' closedBall (0 : V3) N.radius
  obtain ⟨hS, f5A, hSJ, hfix⟩ := iQE B
    (j '' K.space) N.support.space N.source.space N.fixed.space N.radius
    N.eDz N.eim N.ayU N.bU8
    N.motion N.ambient N.formula N.outside N.eio
  refine ⟨Small, hS, f5A, hSJ, ?_, ?_, hfix⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hSJ hx
    have hzB := N.eim (interior_subset hz)
    have hsource := B.map_target hzB
    have jU : N.window.right (B.symm z) ∈ N.chart.source := hsource.2
    rw [N.window.arF] at jU
    exact (N.bc4 jU).1
  · have h0J : (0 : V3) ∈ N.support.space := interior_subset N.cWd
    have h0B := N.eim h0J
    refine ⟨B.symm 0, ⟨0, ?_, rfl⟩, ?_⟩
    · simpa only [mem_closedBall, dist_self] using N.radius_pos.le
    · change (step.projection ∘ step.inclusion) (N.window.right.symm (N.chart.symm 0)) =
        (step.projection ∘ step.inclusion ∘ j) a
      exact (congrFun N.window.arF _).symm.trans
        ((N.window.right.right_inv h0B.2).trans
          ((congrArg N.chart.symm N.centered).symm.trans (N.chart.left_inv N.point)))
end Geometry.aaU.cjy
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY.aqa
open dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem acoz
    {E₀ E₁ X ι I J : Type*}
    [Qd E₀] [Qe ℝ E₀] [FiniteDimensional ℝ E₀]
    [Qd E₁] [Qe ℝ E₁] [FiniteDimensional ℝ E₁]
    [Qc X] [T2Space X] {e : ι → Qb X V3}
    {R S₀ S₁ : Set X} (he : j3 e R) (hR : Qi R) (hconn : IsConnected R)
    (hS₀ : S₀ ⊆ frontier R) (hS₁ : S₁ ⊆ frontier R) (hdis : Disjoint S₀ S₁)
    (hclopen : IsClopen ((Subtype.val : frontier R → X) ⁻¹' S₁))
    {p₀ p₁ : ℝ} [Fact (0 < p₀)] [Fact (0 < p₁)]
    {K₀ : SimplicialComplex ℝ E₀} {K₁ : SimplicialComplex ℝ E₁}
    (M₀ : aGT p₀ K₀) (H₀ : K₀.space ≃ₜ S₀)
    (F₀ : E₀ → X) (hF₀ : e5 e F₀ K₀.space)
    (gdT : ∀ x : K₀.space, F₀ x = (H₀ x : X))
    (h₀ : (Qg p₀ × Qg p₀) ≃ₜ S₀)
    (e5j : ∀ z : Square p₀, h₀ (projection p₀ z) = H₀ (M₀.map z))
    (M₁ : aGT p₁ K₁) (hK₁ : K₁.faces.Finite) (H₁ : K₁.space ≃ₜ S₁)
    (F₁ : E₁ → X) (hF₁ : e5 e F₁ K₁.space)
    (e5k : ∀ x : K₁.space, F₁ x = (H₁ x : X))
    (h₁ : (Qg p₁ × Qg p₁) ≃ₜ S₁)
    (dKo : ∀ z : Square p₁, h₁ (projection p₁ z) = H₁ (M₁.map z))
    (f : Bool → V1 × V2 → X) (q : Bool → Q ≃ₜ Qg p₀)
    (hf : ∀ i, e5 e (f i) source)
    (hfi : ∀ i, InjOn (f i) source) (hfR : ∀ i, MapsTo (f i) source R)
    (kZ : ∀ i z, z ∈ source → (f i z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1))
    (jG : ∀ i (z : Q), f i (endpoint false, z) =
      (h₀ (if i then (((p₀ / 2 : ℝ) : Qg p₀), q i z)
        else (q i z, ((p₀ / 2 : ℝ) : Qg p₀))) : X))
    (j4 : ∀ i (z : Q), f i (endpoint true, z) ∈ S₁)
    [Finite I] [Finite J] (a b : I → P2) (c d : J → P2)
    (hcd : ∀ j, c j ≠ d j)
    (ej2 : ∀ i k, i ≠ k →
      segment ℝ (a i) (b i) ∩ segment ℝ (a k) (b k) ⊆ {a i, b i})
    (ej3 : ∀ j k, j ≠ k →
      segment ℝ (c j) (d j) ∩ segment ℝ (c k) (d k) ⊆ {c j, d j})
    (ej4 : ∀ z ∈ Icc (-p₁) (2 * p₁) ×ˢ Icc (-p₁) (2 * p₁),
      (h₁ ((z.1 : Qg p₁), (z.2 : Qg p₁)) : X) ∈
        (fun u => f false (endpoint true, u)) '' Q ↔ z ∈ ⋃ i, segment ℝ (a i) (b i))
    (gd5 : ∀ z ∈ Icc (-p₁) (2 * p₁) ×ˢ Icc (-p₁) (2 * p₁),
      (h₁ ((z.1 : Qg p₁), (z.2 : Qg p₁)) : X) ∈
        (fun u => f true (endpoint true, u)) '' Q ↔ z ∈ ⋃ j, segment ℝ (c j) (d j)) :
    ∃ g : Bool → V1 × V2 → X,
      (∀ i, e5 e (g i) source ∧ InjOn (g i) source ∧
        MapsTo (g i) source R ∧
        (∀ z ∈ source, g i z ∈ frontier R ↔ z.1 ∈ sphere (0 : V1) 1) ∧
        (∀ z : Q, g i (endpoint false, z) = f i (endpoint false, z)) ∧
        ∀ z : Q, g i (endpoint true, z) ∈ S₁) ∧
      ((g false '' source ∩ g true '' source) ∩ S₀ =
        {(h₀ (((p₀ / 2 : ℝ) : Qg p₀), ((p₀ / 2 : ℝ) : Qg p₀)) : X)}) ∧
      ∀ x ∈ g false '' source ∩ g true '' source, x ∈ frontier R →
        ∃ C : aes e (g false '' source) (g true '' source) x true,
          (∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) ∧
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔
            (C.coordinates z).1.2 = 0 := by
  let k (t : Qg p₁ × Qg p₁) : X := h₁ t
  let C (i : Bool) := k ⁻¹' ((fun u => f i (endpoint true, u)) '' Q)
  have hC (i : Bool) : k '' C i = (fun u => f i (endpoint true, u)) '' Q := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ht
    · rintro _ ⟨u, hu, rfl⟩
      let x : S₁ := ⟨f i (endpoint true, u), j4 i ⟨u, hu⟩⟩
      have hx : k (h₁.symm x) = f i (endpoint true, u) :=
        congrArg Subtype.val (h₁.apply_symm_apply x)
      exact ⟨h₁.symm x, ⟨u, hu, hx.symm⟩, hx⟩
  obtain ⟨v, _, _, nfs⟩ := M₁.actC H₁ F₁ hF₁
    e5k h₁ dKo a b c d hcd ej2 ej3 (C false) (C true) ej4 gd5
  have rAv (i : Bool) (u : Q) : f i (endpoint false, u) ∈ S₀ := by
    rw [jG]
    exact (h₀ _).property
  obtain ⟨j, hj, hji, hjR, _, nft, ksk, ksl, jeL⟩ :=
    M₁.actD he hR hconn hS₀ hS₁ hdis hclopen
      hK₁ F₁ hF₁ H₁ e5k h₁ dKo v f hf hfi hfR kZ rAv j4
  let D := (fun t => t + ((v.1 : Qg p₁), (v.2 : Qg p₁))) '' C true
  have rAw : (fun u => j false (endpoint true, u)) '' Q = k '' C false := by
    rw [hC]
    exact image_congr (fun u hu => ksk ⟨u, hu⟩)
  have rAx : (fun u => j true (endpoint true, u)) '' Q = k '' D := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      let x : S₁ := ⟨f true (endpoint true, u), j4 true ⟨u, hu⟩⟩
      have hx : k (h₁.symm x) = f true (endpoint true, u) :=
        congrArg Subtype.val (h₁.apply_symm_apply x)
      refine ⟨h₁.symm x + ((v.1 : Qg p₁), (v.2 : Qg p₁)), ?_,
        (ksl ⟨u, hu⟩).symm⟩
      exact ⟨h₁.symm x, ⟨u, hu, hx.symm⟩, rfl⟩
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨u, hu, hut⟩ := ht
      have ht' : h₁.symm ⟨f true (endpoint true, u), j4 true ⟨u, hu⟩⟩ = t := by
        apply h₁.injective
        rw [h₁.apply_symm_apply]
        exact Subtype.ext hut
      refine ⟨u, hu, ?_⟩
      change j true (endpoint true, u) = k (t + ((v.1 : AddCircle p₁), (v.2 : AddCircle p₁)))
      rw [ksl ⟨u, hu⟩, ht']
  let S (b : Bool) := if b then S₁ else S₀
  have dzD (i b : Bool) : MapsTo (fun u => j i (endpoint b, u)) Q (S b) := by
    intro u hu
    cases b
    · change j i (endpoint false, u) ∈ S₀
      rw [nft i ⟨u, hu⟩]
      exact rAv i ⟨u, hu⟩
    · exact jeL i ⟨u, hu⟩
  have actE : ∀ b x,
      x ∈ (fun u => j false (endpoint b, u)) '' Q ∩
        (fun u => j true (endpoint b, u)) '' Q →
      ∃ d : ℝ, 0 < d ∧ ∃ u : P2 → X,
        e5 e u (Icc (-d) d ×ˢ Icc (-d) d) ∧
        InjOn u (Icc (-d) d ×ˢ Icc (-d) d) ∧
        MapsTo u (Icc (-d) d ×ˢ Icc (-d) d) (S b) ∧ u 0 = x ∧
        (∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d,
          u z ∈ (fun w => j false (endpoint b, w)) '' Q ↔ z.2 = 0) ∧
        ∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d,
          u z ∈ (fun w => j true (endpoint b, w)) '' Q ↔ z.1 = 0 := by
    intro b x hx
    cases b
    · exact M₀.actF H₀ F₀ hF₀ gdT h₀ e5j
        (fun i u => j i (endpoint false, u)) q
        (fun i u => (nft i u).trans (jG i u)) x hx
    · rw [rAw, rAx] at hx
      obtain ⟨δ, hδ, u, hu, hui, huS, hu0, gej, gek⟩ := nfs x hx
      exact ⟨δ, hδ, u, hu, hui, huS, hu0,
        (fun z hz => by rw [rAw]; exact gej z hz),
        (fun z hz => by rw [rAx]; exact gek z hz)⟩
  obtain ⟨g, hg, fLc⟩ := he.actG hR hconn S
    (fun b => by cases b; exact hS₀; exact hS₁) hdis j hj hji hjR dzD actE
  have i2H (i : Bool) (u : Q) : g i (endpoint false, u) = f i (endpoint false, u) :=
    ((hg i).2.2.2.2 false u u.property).trans (nft i u)
  have ksm (i : Bool) (u : Q) : g i (endpoint true, u) ∈ S₁ := by
    rw [(hg i).2.2.2.2 true u u.property]
    exact jeL i u
  refine ⟨g, (fun i => ⟨(hg i).1, (hg i).2.1, (hg i).2.2.1,
    (hg i).2.2.2.1, i2H i, ksm i⟩), ?_, fLc⟩
  exact acc4 hS₀ hdis h₀ q
    ((p₀ / 2 : ℝ) : Qg p₀) g
    (fun i z => (hg i).2.2.2.1 z z.property)
    (fun u => (i2H false u).trans (jG false u))
    (fun u => (i2H true u).trans (jG true u)) ksm
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acrK
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {Z d0G : Set X}
    (Source : SimplicialComplex ℝ V2) (axH : Source.faces.Finite)
    {f : V2 → X} (hf : e5 e f Source.space)
    (hfi : InjOn f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K M : SimplicialComplex ℝ V2) (hK : K.faces.Finite) (hMK : M ≤ K)
    (g : V2 → X) (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    (hg : e5 e g K.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (K.jZ p).n9 (B ∘ g))
    (hZ : IsClosed Z) (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ M.space)
    (geh : Disjoint (f '' Source.space ∩ Z) (g '' K.vertices))
    (faces : Finset (K.acf 3))
    (fyJ : ∀ a ∈ M.faces, a.card = 2 → (∃ s ∈ faces, a ⊆ s.1) →
      (f '' Source.space ∩ (g '' convexHull ℝ (a : Set V2))).Finite ∧
        apP e (f '' Source.space) K g a)
    (ksa : d0G ⊆ Z)
    (lW : ∀ x ∈ Source.space, x ∉ interior Source.space → f x ∈ d0G)
    (aaD : ∀ s ∈ faces, s.1 ∉ M.faces)
    (q7 : ∀ s : K.acf 3, s.1 ∉ M.faces → s ∈ faces)
    (Q : K.acf 3 → Qb X V3)
    (hQ : ∀ s ∈ faces, ∀ i, (e i).symm.trans (Q s) ∈ jz V3)
    (dWo : ∀ s ∈ faces, Disjoint (Q s).source d0G)
    (A : K.acf 3 → V2 →ᴬ[ℝ] V3)
    (hmap : ∀ s ∈ faces, MapsTo g (convexHull ℝ (s.1 : Set V2)) (Q s).source)
    (hA : ∀ s ∈ faces, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set V2)))
    (acrL : K.space \ interior K.space ⊆ M.space)
    (fq : ∀ x ∈ K.space \ interior K.space, g x ∈ f '' Source.space →
      Nonempty (aes e (f '' Source.space) (g '' K.space) (g x) true))
    (ad6 : ∀ x ∈ M.space, x ∈ interior K.space → g x ∈ f '' Source.space →
      Nonempty (aes e (f '' Source.space) (g '' K.space) (g x) false)) :
    ∃ (F : X ≃ₜ X) (W : Set X),
      IsOpen W ∧ EqOn F id W ∧ g '' M.space ⊆ W ∧ EqOn F id d0G ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (F ∘ f) Source.space ∧
      InjOn (F ∘ f) Source.space ∧
      (∀ x ∈ Source.space, x ∉ interior Source.space → F (f x) = f x) ∧
      (∀ x ∈ K.space \ interior K.space, g x ∈ (F ∘ f) '' Source.space →
        Nonempty (aes e ((F ∘ f) '' Source.space)
          (g '' K.space) (g x) true)) ∧
      (∀ x ∈ interior K.space, g x ∈ (F ∘ f) '' Source.space →
        Nonempty (aes e ((F ∘ f) '' Source.space)
          (g '' K.space) (g x) false)) ∧
      Nonempty (aIt Source.space K.space (F ∘ f) g
        (K.space \ interior K.space)) := by
  classical
  have f6n (a : Finset V2) (ha : a ∈ M.faces) : a.card ≤ 3 := by
    have hc := (M.indep ha).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_prod, Module.finrank_self, Nat.reduceAdd] using hc
  obtain ⟨F, W, hW, hfix, hMW, bUO, hPL, hInv, hfF, gc7, hFV, alO, hpos⟩ :=
    acrM Source axH hf hfi hcover he
      K M hK hMK f6n g hgc hgi ac6 hZ hmark geh faces fyJ
      ksa lW aaD Q hQ dWo A hmap hA
  have himage : (F ∘ f) '' Source.space = F '' (f '' Source.space) :=
    (image_image F f Source.space).symm
  have f4c : ∀ x ∈ K.space \ interior K.space, g x ∈ (F ∘ f) '' Source.space →
      Nonempty (aes e ((F ∘ f) '' Source.space)
        (g '' K.space) (g x) true) := by
    intro x hx hxf
    rw [himage] at hxf ⊢
    exact acrs F hW hfix
      (hMW (mem_image_of_mem g (acrL hx))) (fq x hx) hxf
  have ksb : ∀ x ∈ interior K.space, g x ∈ (F ∘ f) '' Source.space →
      Nonempty (aes e ((F ∘ f) '' Source.space)
        (g '' K.space) (g x) false) := by
    intro x hx hxf
    rw [himage] at hxf ⊢
    exact acrq K M hK hgc hgi F W hW hfix
      hMW ad6 hFV (fun a ha hc hnot => (alO a ha hc (Or.inl hnot)).2)
      faces q7 Q hQ A hmap hA hpos hx hxf
  have hFi : InjOn (F ∘ f) Source.space := fun x hx y hy hxy => hfi hx hy (F.injective hxy)
  refine ⟨F, W, hW, hfix, hMW, bUO, hPL, hInv, hfF, hFi, gc7,
    f4c, ksb, ?_⟩
  apply iOv he Source K axH hK hfF hg hFi hgi
    (K.space \ interior K.space)
  · intro x hx
    exact f4c x hx.2
  · intro x hx
    exact ksb x (by by_contra hn; exact hx.2 ⟨hx.1, hn⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe w z
open Set Metric Topology Geometry
open PoincareMT.aY PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciB
    {M : Type w} {ι : Type z} [Qc M] [T2Space M] [LocallyCompactSpace M]
    {e : ι → Qb M V3} {R : Set M} (he : j3 e R)
    {f : (V1 × V2) → M}
    (hf : e5 e f afx.source)
    (hfR : MapsTo f afx.source R)
    (cW : ∀ u : Q2, f (afx.endpoint false, u) ∈ frontier R) :
    ∃ S : SimplicialComplex ℝ (V1 × V2),
      S.faces.Finite ∧ S.space = afx.source ∧
      ∃ (r : M → ℝ) (C : Set M) (s0 t : Stage e S f r C),
        IsOpenEmbedding s0.projection ∧ Reaches s0 t ∧
        Nonempty (bY0 t R) ∧
        ∀ (Y : Type w) [Qc Y] [T2Space Y] [ConnectedSpace Y]
          (p : Y → t.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ negative : C(Q2, Y),
            (∀ u, p (negative u) = t.af8 (afx.endpoint false, u)) → False := by
  obtain ⟨S, hS, hsource, r, W, s, q, C, s0, t, _, _, _, hCW, hr, aYp,
    _, _, _, _, hs0, hreach, hterm, j8⟩ :=
    q4I he.compatible he.cover hf hfR he.halfspace
  have wD := t.aciC hS hsource
    (hsource.symm ▸ hfR) he.closed hr aYp
    (fun x hx => (j8 x (hCW hx)).1)
    (fun x hx => (j8 x (hCW hx)).2.1) he.halfspace cW hterm
  exact ⟨S, hS, hsource, r, C, s0, t, hs0, hreach, wD, hterm⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
  {T : aoJ e R j}
open Classical in
structure rp5 (P : d0l T)
    (p : (T.marked 2).vertices) where
  map : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  afd : fF map
    ((T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I)
  injective : InjOn map
    ((T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I)
  image_eq : map ''
      ((T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I) =
    (T.aiQ p).space ∩ (T.marked 1).space
  central : ∀ x ∈ T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space,
    map (x, 0) = x
  rim : ∀ x ∈ (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I,
    map x ∈ ((T.aiQ p).link p).space ↔
      x.1 ∈ ((T.aiQ p).link p).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ x ∈ (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I,
    0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.apH {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ×ˢ I,
    T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  dYB : ∀ s ∈ (T.marked 2).faces, s ∈ (T.marked 1).faces →
    (p : T.index → ℝ × V3) ∈ s → s.card = 2 → ∀ t ∈ I,
      map (s.centroid ℝ id, t) = P.map s (s.centroid ℝ id, t)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X] [T2Space X]
  {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem iWM : Nonempty (d0l T) := by
  classical
  obtain ⟨F⟩ := T.iWt
  let S := {s : Finset (T.index → ℝ × V3) // s ∈ (T.marked 2).faces ∧ 2 ≤ s.card}
  have aiE (s : S) : ∃ P : kqw T s,
      (∀ t ∈ (T.marked 2).faces, t.card = 3 → (s : Finset (T.index → ℝ × V3)) ⊆ t →
        ∀ x ∈ T.apH t ×ˢ I, P.map x = F.map t x.2) ∧
      ((s : Finset (T.index → ℝ × V3)).card = 2 →
        (s : Finset (T.index → ℝ × V3)) ∈ (T.marked 1).faces →
        (fun r : ℝ => P.map ((s : Finset (T.index → ℝ × V3)).centroid ℝ id, r)) '' I =
          T.ad3 s ∩ (T.marked 1).space) := by
    have hbound := T.cE2 s.property.1
    by_cases hc : (s : Finset (T.index → ℝ × V3)).card = 2
    · obtain ⟨P, hP, hPB⟩ := F.ft4 s.property.1 hc
      exact ⟨P, hP, fun _ => hPB⟩
    · have hsc : (s : Finset (T.index → ℝ × V3)).card = 3 := by omega
      obtain ⟨P, hP⟩ := F.iWz s.property.1 hsc
      refine ⟨P, ?_, fun h => False.elim (hc h)⟩
      intro t _ htc hst x _
      have he : (s : Finset (T.index → ℝ × V3)) = t :=
        Finset.eq_of_subset_of_card_le hst (by omega)
      exact (hP x).trans
        (congrArg (fun v : Finset (T.index → ℝ × V3) => F.map v x.2) he)
  choose P htri cW using aiE
  let g : Finset (T.index → ℝ × V3) → (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3) :=
    fun s => if h : s ∈ (T.marked 2).faces ∧ 2 ≤ s.card then (P ⟨s, h⟩).map else fun _ => 0
  have hval (s : S) : g s = (P s).map := by
    simp only [g, dif_pos s.property]
    rfl
  have arT {s t : Finset (T.index → ℝ × V3)}
      (hs : s ∈ (T.marked 2).faces) (hsc : 2 ≤ s.card)
      (ht : t ∈ (T.marked 2).faces) (hst : s ⊆ t) :
      EqOn (g s) (g t) (T.apH t ×ˢ I) := by
    have htc : 2 ≤ t.card := hsc.trans (Finset.card_le_card hst)
    by_cases he : s = t
    · subst t
      exact fun _ _ => rfl
    · have hc3 : t.card = 3 := by
        have hstrict := Finset.card_lt_card (hst.ssubset_of_ne he)
        have hbound := T.cE2 ht
        omega
      intro x hx
      rw [hval ⟨s, hs, hsc⟩, hval ⟨t, ht, htc⟩]
      exact (htri ⟨s, hs, hsc⟩ t ht hc3 hst x hx).trans
        (htri ⟨t, ht, htc⟩ t ht hc3 Subset.rfl x hx).symm
  have fwV (s t : Finset (T.index → ℝ × V3)) :
      T.apH s ∩ T.apH t = T.apH (s ∪ t) := by
    change (T.ad3 s ∩ (T.marked 2).space) ∩
      (T.ad3 t ∩ (T.marked 2).space) = T.ad3 (s ∪ t) ∩ (T.marked 2).space
    rw [← T.duU]
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
  have hempty {s t : Finset (T.index → ℝ × V3)}
      (hs : s ∈ (T.marked 2).faces) (ht : t ∈ (T.marked 2).faces)
      (hu : s ∪ t ∉ (T.marked 2).faces) : T.ad3 (s ∪ t) = ∅ := by
    apply T.gbY
      (((T.marked 2).nonempty_of_mem_faces hs).mono Finset.subset_union_left) ?_ hu
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (T.marked 2).ala hs hx
    · exact (T.marked 2).ala ht hx
  have fwW {s t : Finset (T.index → ℝ × V3)}
      (hs : s ∈ (T.marked 2).faces) (ht : t ∈ (T.marked 2).faces)
      (hu : s ∪ t ∉ (T.marked 2).faces) : T.apH (s ∪ t) = ∅ := by
    change T.ad3 (s ∪ t) ∩ (T.marked 2).space = ∅
    rw [hempty hs ht hu, empty_inter]
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).afd
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).injective
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).image_eq
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).central
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).proper
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).rim
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).positive
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact (P ⟨s, hs, hc⟩).negative
  · intro s hs hc t ht hst x hx
    exact arT hs hc ht hst hx
  · intro s hs hsc t ht htc x hx
    have hxU : x ∈ T.apH (s ∪ t) ×ˢ I :=
      ⟨(fwV s t).subset hx.1, hx.2⟩
    by_cases hu : s ∪ t ∈ (T.marked 2).faces
    · exact (arT hs hsc hu Finset.subset_union_left hxU).trans
        (arT ht htc hu Finset.subset_union_right hxU).symm
    · exact False.elim ((fwW hs ht hu).subset hxU.1)
  · intro s hs hsc t ht htc
    rw [fwV, T.duU]
    by_cases hu : s ∪ t ∈ (T.marked 2).faces
    · have huc : 2 ≤ (s ∪ t).card :=
        hsc.trans (Finset.card_le_card Finset.subset_union_left)
      calc
        g s '' (T.apH (s ∪ t) ×ˢ I) =
            g (s ∪ t) '' (T.apH (s ∪ t) ×ˢ I) :=
          image_congr (arT hs hsc hu Finset.subset_union_left)
        _ = T.ad3 (s ∪ t) := by
          rw [hval ⟨s ∪ t, hu, huc⟩]
          exact (P ⟨s ∪ t, hu, huc⟩).image_eq
    · rw [fwW hs ht hu, empty_prod, image_empty, hempty hs ht hu]
  · intro s hs hc hsB
    have hsc : 2 ≤ s.card := by omega
    rw [hval ⟨s, hs, hsc⟩]
    exact cW ⟨s, hs, hsc⟩ hc hsB
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qc X]
  {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
open Classical in
structure gdR (T : aoJ e R j) where
  map : (T.marked 2).vertices → (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  afd : ∀ p : (T.marked 2).vertices,
    fF (map p) (T.apH {(p : T.index → ℝ × V3)} ×ˢ I)
  injective : ∀ p : (T.marked 2).vertices,
    InjOn (map p) (T.apH {(p : T.index → ℝ × V3)} ×ˢ I)
  image_eq : ∀ p : (T.marked 2).vertices,
    map p '' (T.apH {(p : T.index → ℝ × V3)} ×ˢ I) =
      T.ad3 {(p : T.index → ℝ × V3)}
  central : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.apH {(p : T.index → ℝ × V3)} → map p (x, 0) = x
  proper : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.apH {(p : T.index → ℝ × V3)} ×ˢ I →
    (map p x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space)
  agrees : ∀ (p q : (T.marked 2).vertices) x,
    x ∈ (T.apH {(p : T.index → ℝ × V3)} ∩
      T.apH {(q : T.index → ℝ × V3)}) ×ˢ I → map p x = map q x
  cEu : ∀ p q : (T.marked 2).vertices,
    map p '' ((T.apH {(p : T.index → ℝ × V3)} ∩
      T.apH {(q : T.index → ℝ × V3)}) ×ˢ I) =
        T.ad3 {(p : T.index → ℝ × V3)} ∩ T.ad3 {(q : T.index → ℝ × V3)}
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.arQ
local notation "V3" => (Fin 3 → ℝ)
theorem acGA
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {N N' F F' : Set X}
    (M : arQ e N F) (M' : arQ e N' F')
    (D : Set (Fin M.count))
    (hF : F' = F \ ⋃ i ∈ D, M.components i) :
    ∃ f : Fin M'.count ↪ Fin M.count,
      (∀ j, f j ∉ D) ∧ ∀ j, M'.components j = M.components (f j) := by
  classical
  have hsub : F' ⊆ F := hF.subset.trans sdiff_subset
  have aas (i : Fin M.count) (hi : i ∉ D) : M.components i ⊆ F' := by
    intro x hx
    rw [hF]
    refine ⟨(M.component i).2.2.1 hx, ?_⟩
    rintro ⟨_, ⟨j, rfl⟩, hj⟩
    obtain ⟨_, ⟨hjD, rfl⟩, hxj⟩ := hj
    have hij : i ≠ j := fun hij => hi (hij.symm ▸ hjD)
    exact disjoint_left.mp (M.disjoint hij) hx hxj
  have hex (j : Fin M'.count) :
      ∃ i : Fin M.count, i ∉ D ∧ M'.components j = M.components i := by
    obtain ⟨x, hx⟩ := (M'.component j).2.1.nonempty
    have rEY := (M'.component j).2.2.1 hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (M.cover.symm.subset (hsub rEY))
    have hi : i ∉ D := by
      intro hi
      exact (hF.subset rEY).2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxi⟩⟩)
    refine ⟨i, hi, Subset.antisymm ?_ ?_⟩
    · rw [← (M'.component j).2.2.2 x hx, ← (M.component i).2.2.2 x hxi]
      exact connectedComponentIn_mono x hsub
    · rw [← (M'.component j).2.2.2 x hx]
      exact (M.component i).2.1.isPreconnected.subset_connectedComponentIn hxi (aas i hi)
  choose f hfD hf using hex
  have hfi : Function.Injective f := by
    intro i j hij
    obtain ⟨x, hx⟩ := (M'.component i).2.1.nonempty
    have hxj : x ∈ M'.components j := by rw [hf j, ← hij, ← hf i]; exact hx
    by_contra hne
    exact disjoint_left.mp (M'.disjoint hne) hx hxj
  exact ⟨⟨f, hfi⟩, hfD, hf⟩
theorem acGB
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {N N' F F' D : Set X}
    (M : arQ e N F) (M' : arQ e N' F')
    (hD : IsClosed D) (cW : Disjoint F (frontier D))
    (hF : F' = F \ D) :
    ∃ f : Fin M'.count ↪ Fin M.count,
      ∀ j, M'.components j = M.components (f j) := by
  classical
  let J : Set (Fin M.count) := {i | M.components i ⊆ D}
  have blA : F' = F \ ⋃ i ∈ J, M.components i := by
    rw [hF]
    ext x
    constructor
    · rintro ⟨hxF, hxD⟩
      refine ⟨hxF, ?_⟩
      intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨hiJ, hxi⟩ := mem_iUnion.mp hi
      exact hxD (hiJ hxi)
    · rintro ⟨hxF, hx⟩
      refine ⟨hxF, ?_⟩
      intro hxD
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (M.cover.symm.subset hxF)
      rcases Poincare.Topology.dXM
        (M.component i).2.1.isPreconnected hD
        (cW.mono_left (M.component i).2.2.1) with hin | hout
      · exact hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hin.trans interior_subset, hxi⟩⟩)
      · exact disjoint_left.mp hout hxi hxD
  obtain ⟨f, _, hf⟩ := M.acGA M' J blA
  exact ⟨f, hf⟩
theorem rqT
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {N F D : Set X}
    (M : arQ e N F) (hD : IsClosed D)
    (cW : Disjoint F (frontier D)) (hne : (F \ D).Nonempty) :
    ∃ cde : arQ e N (F \ D),
      cde.count ≤ M.count ∧ ((F ∩ D).Nonempty → cde.count < M.count) ∧
      ∃ f : Fin cde.count ↪ Fin M.count,
        ∀ j, cde.components j = M.components (f j) := by
  have heq : F \ interior D = F \ D := by
    ext x
    constructor
    · rintro ⟨hxF, hx⟩
      refine ⟨hxF, ?_⟩
      intro hxD
      exact disjoint_left.mp cW hxF
        (by rw [frontier, hD.closure_eq]; exact ⟨hxD, hx⟩)
    · exact fun hx => ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
  have hh := M.nbJ hD cW (heq.symm ▸ hne)
  rw [heq] at hh
  obtain ⟨cde, _, hle, hlt⟩ := hh
  exact ⟨cde, hle, hlt, M.acGB cde hD cW rfl⟩
end PoincareMT.aY.arQ
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
end PoincareMT.aY.ash.aLA
namespace Geometry.SimplicialComplex
private theorem acEP
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (hL : L.faces.Finite)
    (hcv : Convex ℝ L.space) (hne : (interior L.space).Nonempty)
    {a b x : ℝ × ℝ} (he : ({a, b} : Finset (ℝ × ℝ)) ∈ L.faces)
    (hx : x ∈ frontier L.space) (hxab : x ∈ openSegment ℝ a b) :
    convexHull ℝ (({a, b} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ frontier L.space := by
  obtain ⟨ell, hell⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hx.2
  have hle (y) (hy : y ∈ L.space) : ell y ≤ ell x := by
    apply le_on_closure (fun z hz ↦ (hell z hz).le)
      ell.continuous.continuousOn continuousOn_const
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne,
      (L.adC hL).isClosed.closure_eq]
    exact hy
  have ha := hle a (L.subset_space he (by simp))
  have hb := hle b (L.subset_space he (by simp))
  obtain ⟨r, s, hr, hs, hrs, hxx⟩ := hxab
  have hlin : r * ell a + s * ell b = ell x := by
    simpa only [map_add, map_smul, smul_eq_mul] using congrArg ell hxx
  have hea : ell a = ell x := by
    apply le_antisymm ha
    by_contra h
    have hlt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_not_ge h) hr)
      (mul_le_mul_of_nonneg_left hb hs.le)
    rw [hlin, ← add_mul, hrs, one_mul] at hlt
    exact (lt_irrefl _ hlt)
  have heb : ell b = ell x := by
    apply le_antisymm hb
    by_contra h
    have hlt := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha hr.le)
      (mul_lt_mul_of_pos_left (lt_of_not_ge h) hs)
    rw [hlin, ← add_mul, hrs, one_mul] at hlt
    exact (lt_irrefl _ hlt)
  intro y hy
  have acEQ := L.convexHull_subset_space he hy
  have hye : ell y = ell x := by
    have acW : y ∈ segment ℝ a b := by
      simpa only [Finset.coe_pair, convexHull_pair] using hy
    obtain ⟨u, v, _, _, huv, rfl⟩ := acW
    simp only [map_add, map_smul, smul_eq_mul, hea, heb]
    rw [← add_mul, huv, one_mul]
  refine ⟨subset_closure acEQ, ?_⟩
  intro hyi
  exact (ne_of_lt (hell y hyi)) hye
theorem acER
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (hL : L.faces.Finite)
    (hLs : L.space = PoincareMT.aY.aqa.aMN 1)
    {x : ℝ × ℝ} (hx : x ∈ frontier L.space) (hxv : x ∉ L.vertices) :
    ∃ a b : ℝ × ℝ, ∃ t : Finset (ℝ × ℝ),
      a ≠ b ∧ ({a, b} : Finset (ℝ × ℝ)) ∈ (L.aVZ L.space).faces ∧
      a ∈ frontier L.space ∧ b ∈ frontier L.space ∧
      x ∈ openSegment ℝ a b ∧ t ∈ L.faces ∧ t.card = 3 ∧ {a, b} ⊆ t := by
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hcv : Convex ℝ L.space := hLs.symm ▸
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hne : (interior L.space).Nonempty := by
    rw [hLs]
    refine ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), ?_⟩
    change ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    rw [interior_prod_eq, interior_Icc]
    norm_num
  rcases L.rgL hL hdim hcv hne hx with h | h
  · exact (hxv h).elim
  · obtain ⟨a, b, hab, he, haf, hbf, hxab⟩ := h
    obtain ⟨t, ht, het, htc⟩ := L.fxg hL hcv hne he
    refine ⟨a, b, t, hab, ⟨he, ?_⟩, haf, hbf, hxab, ht, ?_, het⟩
    · exact acEP L hL hcv hne he hx hxab
    · simpa [hdim] using htc
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.ash
theorem acEN
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (a b : E) (hab : a ≠ b) :
    ∃ ell : E →L[ℝ] ℝ, ell (b - a) = 1 ∧
      (∀ r : ℝ, ell (AffineMap.lineMap a b r) = ell a + r) ∧
      InjOn ell (range (AffineMap.lineMap a b : ℝ → E)) := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hab.symm)
  let ell : E →L[ℝ] ℝ := L.toContinuousLinearMap
  have hv : ell (b - a) = 1 := hL
  have hval (r : ℝ) : ell (AffineMap.lineMap a b r) = ell a + r := by
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, hv]
    simp [add_comm]
  refine ⟨ell, hv, hval, ?_⟩
  rintro x ⟨r, rfl⟩ y ⟨s, rfl⟩ he
  rw [hval, hval] at he
  exact congrArg (AffineMap.lineMap a b) (add_left_cancel he)
theorem acEO
    {f : ℝ → ℝ} {a b r s : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (hrs : r < s) :
    SignType.sign (f b - f a) = SignType.sign (f s - f r) := by
  rcases hc.strictMonoOn_of_injOn_Icc' hab.le hi with hm | hm
  · rw [sign_pos (sub_pos.mpr (hm (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le) hab)), sign_pos (sub_pos.mpr (hm hr hs hrs))]
  · rw [sign_neg (sub_neg.mpr (hm (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le) hab)), sign_neg (sub_neg.mpr (hm hr hs hrs))]
theorem acBY
    {g : ℝ → ℝ} (h : ℝ →ᵃ[ℝ] ℝ) {a b r s q : ℝ}
    (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (heq : EqOn g h (Icc r s))
    (hq : q ∈ Ioo a b) (hq' : q ∈ Ioo r s) :
    SignType.sign (g b - g a) = SignType.sign (h s - h r) := by
  let u : ℝ := (max a r + q) / 2
  let v : ℝ := (q + min b s) / 2
  have hlo : max a r < q := max_lt hq.1 hq'.1
  have hhi : q < min b s := lt_min hq.2 hq'.2
  have hau : a ≤ u := by dsimp [u]; have := le_max_left a r; linarith
  have hru : r ≤ u := by dsimp [u]; have := le_max_right a r; linarith
  have huq : u < q := by dsimp [u]; linarith
  have hqv : q < v := by dsimp [v]; linarith
  have hvb : v ≤ b := by dsimp [v]; have := min_le_left b s; linarith
  have hvs : v ≤ s := by dsimp [v]; have := min_le_right b s; linarith
  have huv : u < v := huq.trans hqv
  have hdiff (x y : ℝ) : h y - h x = (y - x) * h.linear 1 := by
    calc
      h y - h x = h.linear (y - x) := (h.linearMap_vsub y x).symm
      _ = h.linear ((y - x) • (1 : ℝ)) := by simp
      _ = (y - x) * h.linear 1 := by rw [map_smul]; rfl
  rw [acEO (hq.1.trans hq.2) hc hi
    ⟨hau, huq.le.trans hq.2.le⟩ ⟨hq.1.le.trans hqv.le, hvb⟩ huv,
    heq ⟨hq'.1.le.trans hqv.le, hvs⟩, heq ⟨hru, huq.le.trans hq'.2.le⟩,
    hdiff, hdiff, sign_mul, sign_mul, sign_pos (sub_pos.mpr huv),
    sign_pos (sub_pos.mpr (hq'.1.trans hq'.2))]
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Classical
open AbstractSimplicialComplex PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qd E] [Qe ℝ E]
theorem acCy (ell : E →ᵃ[ℝ] ℝ) (a b c x : E)
    (ha : ell a = 0) (hb : ell b = 0)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set E)) (hne : ell x ≠ 0) :
    SignType.sign (ell x) = SignType.sign (ell c) := by
  have aeu : ({a, b, c} : Set E) ⊆
      ell ⁻¹' Icc (min 0 (ell c)) (max 0 (ell c)) := by
    rintro y (rfl | rfl | rfl)
    · rw [mem_preimage, ha]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [mem_preimage, hb]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hbound := convexHull_min aeu ((convex_Icc _ _).affine_preimage ell) hx
  rcases lt_trichotomy (ell c) 0 with hneg | heq | hpos
  · have crL : ell x ≤ 0 := by simpa [max_eq_left hneg.le] using hbound.2
    rw [sign_neg (lt_of_le_of_ne crL hne), sign_neg hneg]
  · have amE : ell x = 0 := by simpa [heq] using hbound
    exact (hne amE).elim
  · have crL : 0 ≤ ell x := by simpa [min_eq_left hpos.le] using hbound.1
    rw [sign_pos (lt_of_le_of_ne crL (Ne.symm hne)), sign_pos hpos]
theorem rDc (R : E →ᴬ[ℝ] (ℝ × ℝ))
    (a b x : E) (t : ℝ) (hx : x - a = t • (b - a)) :
    R x - R a = t • (R b - R a) := by
  have h := congrArg R.contLinear hx
  rw [map_smul] at h
  simpa only [← vsub_eq_sub, R.contLinear_map_vsub] using h
theorem ng6 (R : E →ᴬ[ℝ] (ℝ × ℝ))
    (a b c x y z : E) (t u : ℝ)
    (hx : x - a = t • (b - a)) (hy : y - a = u • (b - a))
    (hz : z ∈ convexHull ℝ ({a, b, c} : Set E))
    (hne : axS (R y - R x) (R z - R x) ≠ 0) :
    SignType.sign (axS (R y - R x) (R z - R x)) =
      SignType.sign (u - t) * SignType.sign (axS (R b - R a) (R c - R a)) := by
  let ell : E →ᵃ[ℝ] ℝ := (axS (R b - R a)).toAffineMap.comp R.toAffineMap -
    AffineMap.const ℝ E (axS (R b - R a) (R a))
  have hvalue (w : E) : ell w = axS (R b - R a) (R w - R a) := by
    change axS (R b - R a) (R w) - axS (R b - R a) (R a) = _
    rw [map_sub]
  have ha : ell a = 0 := by rw [hvalue, sub_self, map_zero]
  have hb : ell b = 0 := by rw [hvalue, i3h]
  have hRx := rDc R a b x t hx
  have hRy := rDc R a b y u hy
  have heq : axS (R y - R x) (R z - R x) = (u - t) * ell z := by
    rw [hvalue]
    have hx' : R x = t • (R b - R a) + R a := (sub_eq_iff_eq_add).mp hRx
    have hy' : R y = u • (R b - R a) + R a := (sub_eq_iff_eq_add).mp hRy
    rw [hx', hy']
    dsimp [axS]
    ring
  have hzn : ell z ≠ 0 := by intro he; apply hne; rw [heq, he, mul_zero]
  rw [heq, sign_mul, acCy ell a b c z ha hb hz hzn, hvalue]
theorem ng7 (a b : SignType) (ha : a ≠ 0) (hb : b ≠ 0) :
    aS3 (a * b) = aS3 a + aS3 b := by
  cases a <;> cases b <;> norm_num [aS3] at *
  decide
private theorem rDd (d : ℝ) (hd : d ≠ 0) (i : Fin 3) :
    aS3 (SignType.sign ((-1 : ℝ) ^ i.val * d)) =
      aS3 (SignType.sign d) + (i.val : ZMod 2) := by
  rcases lt_or_gt_of_ne hd with h | h
  · have hn := sign_neg h
    have hp := sign_pos (neg_pos.mpr h)
    fin_cases i <;> norm_num [aS3, hn, hp]
    decide
  · have hp := sign_pos h
    have hn := sign_neg (neg_neg_of_pos h)
    fin_cases i <;> norm_num [aS3, hn, hp]
theorem ktb [Qo E]
    (number : E → ℕ) (p : Fin 3 → E)
    (hp : Function.Injective p) (aBt : StrictMono (number ∘ p))
    (f : E → ℝ × ℝ)
    (hd : axS (f (p 1) - f (p 0)) (f (p 2) - f (p 0)) ≠ 0) (i : Fin 3) :
    aS3 (SignType.sign
      (axS (f (p (i.succAbove 1)) - f (p (i.succAbove 0)))
        (f (p i) - f (p (i.succAbove 0))))) =
      aS3 (SignType.sign
        (axS (f (p 1) - f (p 0)) (f (p 2) - f (p 0)))) +
        dO.aSr number (Finset.univ.image p)
          (p (i.succAbove 0)) (p (i.succAbove 1)) := by
  have he : (Finset.univ.erase i).image p = {p (i.succAbove 0), p (i.succAbove 1)} := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      fin_cases k <;> simp
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨i.succAbove 0,
          Finset.mem_erase.mpr ⟨Fin.succAbove_ne i 0, Finset.mem_univ _⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨i.succAbove 1,
          Finset.mem_erase.mpr ⟨Fin.succAbove_ne i 1, Finset.mem_univ _⟩, rfl⟩
  have hpar := gWM number p hp aBt i
  rw [he] at hpar
  have hord : number (p (i.succAbove 0)) < number (p (i.succAbove 1)) :=
    aBt ((Fin.strictMono_succAbove i) (by decide : (0 : Fin 2) < 1))
  have mD := ktc (f ∘ p) i
  change axS (f (p (i.succAbove 1)) - f (p (i.succAbove 0)))
    (f (p i) - f (p (i.succAbove 0))) = _ at mD
  simp only [Function.comp_apply] at mD
  rw [mD, rDd _ hd i]
  simp only [dO.aSr, hpar, if_neg (not_lt_of_gt hord), add_zero]
private theorem ng8 [Qo E]
    (number : E → ℕ) (p : Fin 3 → E)
    (hp : Function.Injective p) (aBt : StrictMono (number ∘ p))
    (f : E → ℝ × ℝ)
    (hd : axS (f (p 1) - f (p 0)) (f (p 2) - f (p 0)) ≠ 0) (i : Fin 3) :
    aS3 (SignType.sign
      (axS (f (p (i.succAbove 0)) - f (p (i.succAbove 1)))
        (f (p i) - f (p (i.succAbove 1))))) =
      aS3 (SignType.sign
        (axS (f (p 1) - f (p 0)) (f (p 2) - f (p 0)))) +
        dO.aSr number (Finset.univ.image p)
          (p (i.succAbove 1)) (p (i.succAbove 0)) := by
  have hbase := ktb number p hp aBt f hd i
  have mD : axS (f (p (i.succAbove 0)) - f (p (i.succAbove 1)))
      (f (p i) - f (p (i.succAbove 1))) =
      -axS (f (p (i.succAbove 1)) - f (p (i.succAbove 0)))
        (f (p i) - f (p (i.succAbove 0))) := by
    dsimp [axS]
    ring
  have hnonzero : axS (f (p (i.succAbove 1)) - f (p (i.succAbove 0)))
      (f (p i) - f (p (i.succAbove 0))) ≠ 0 := by
    change axS ((f ∘ p) (i.succAbove 1) - (f ∘ p) (i.succAbove 0))
      ((f ∘ p) i - (f ∘ p) (i.succAbove 0)) ≠ 0
    rw [ktc]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hd
  have hneg := rDd _ hnonzero (1 : Fin 3)
  norm_num only [Fin.val_one, pow_one, neg_one_mul, Nat.cast_one] at hneg
  have hord : number (p (i.succAbove 0)) < number (p (i.succAbove 1)) :=
    aBt ((Fin.strictMono_succAbove i) (by decide : (0 : Fin 2) < 1))
  have hrev := dO.mSZ number (Finset.univ.image p) hord.ne
  rw [mD, hneg, hbase]
  linear_combination (norm := ring_nf) hrev
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, sub_zero]
theorem ktd [Qo E]
    (number : E → ℕ) (p : Fin 3 → E)
    (hp : Function.Injective p) (aBt : StrictMono (number ∘ p))
    (f : E → ℝ × ℝ)
    (hd : axS (f (p 1) - f (p 0)) (f (p 2) - f (p 0)) ≠ 0)
    (a b x : E) (ha : a ∈ Finset.univ.image p) (hb : b ∈ Finset.univ.image p)
    (hx : x ∈ Finset.univ.image p) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x) :
    aS3 (SignType.sign (axS (f b - f a) (f x - f a))) =
      aS3 (SignType.sign
        (axS (f (p 1) - f (p 0)) (f (p 2) - f (p 0)))) +
        dO.aSr number (Finset.univ.image p) a b := by
  obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
  have dsC : ia ≠ ib := fun h ↦ hab (congrArg p h)
  have kte : ia ≠ ix := fun h ↦ hax (congrArg p h)
  have ktf : ib ≠ ix := fun h ↦ hbx (congrArg p h)
  fin_cases ia <;> fin_cases ib <;> fin_cases ix
  all_goals first | exact (dsC rfl).elim | exact (kte rfl).elim | exact (ktf rfl).elim | skip
  all_goals first
    | exact ktb number p hp aBt f hd 0
    | exact ktb number p hp aBt f hd 1
    | exact ktb number p hp aBt f hd 2
    | exact ng8 number p hp aBt f hd 0
    | exact ng8 number p hp aBt f hd 1
    | exact ng8 number p hp aBt f hd 2
theorem acCz [FiniteDimensional ℝ E] [Qo E]
    (K : SimplicialComplex ℝ E) (number : E → ℕ) (aBt : InjOn number K.vertices)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3) :
    ∃ R : E →ᴬ[ℝ] (ℝ × ℝ), InjOn R (convexHull ℝ (t : Set E)) ∧
      ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c →
        aS3 (SignType.sign (axS (R b - R a) (R c - R a))) =
          dO.aSr number t a b := by
  have hv (x : t) : (x : E) ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr x.property) (by simp)
  let nt : t ↪ ℕ := ⟨fun x ↦ number x, fun x y h ↦
    Subtype.ext (aBt (hv x) (hv y) h)⟩
  obtain ⟨q, hqi, bg8, hqn⟩ := km1
    nt Finset.univ (by simpa using htc)
  let p : Fin 3 → E := fun i ↦ q i
  have hpi : Function.Injective p := fun i j h ↦ hqi (Subtype.ext h)
  have hpt : Finset.univ.image p = t := by
    change Finset.univ.image (Subtype.val ∘ q) = t
    rw [Finset.image_comp, bg8]
    ext x
    simp
  have hpn : StrictMono (number ∘ p) := hqn
  have hset : ({p 0, p 1, p 2} : Finset E) = t := by
    rw [← hpt]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> tauto
  obtain ⟨F, R, hRF, hFR, hF0, hF1, hF2, _⟩ :=
    K.gRl (hpi.ne (by decide : (0 : Fin 3) ≠ 1))
      (hpi.ne (by decide : (0 : Fin 3) ≠ 2))
      (hpi.ne (by decide : (1 : Fin 3) ≠ 2)) (by
        convert ht using 1
        ext z
        simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hset z)
  have hR0 : R (p 0) = (0, 0) := hF0 ▸ hRF (0, 0)
  have hR1 : R (p 1) = (1, 0) := hF1 ▸ hRF (1, 0)
  have hR2 : R (p 2) = (0, 1) := hF2 ▸ hRF (0, 1)
  have bOY : EqOn (F ∘ R) id (convexHull ℝ (t : Set E)) := by
    intro x hx
    apply hFR
    apply convexHull_subset_affineSpan
    simpa only [← hset, Finset.coe_insert, Finset.coe_singleton] using hx
  have hdet : axS (R (p 1) - R (p 0)) (R (p 2) - R (p 0)) = 1 := by
    rw [hR0, hR1, hR2]
    norm_num [axS]
  refine ⟨R, fun x hx y hy he ↦ (bOY hx).symm.trans ((congrArg F he).trans (bOY hy)), ?_⟩
  intro a ha b hb c hc hab hac hbc
  have hpar := ktd number p hpi hpn R
    (by rw [hdet]; norm_num) a b c (hpt.symm ▸ ha) (hpt.symm ▸ hb) (hpt.symm ▸ hc)
    hab hac hbc
  rw [hpt, hdet] at hpar
  simpa [aS3] using hpar
theorem rCV (a b x y : E)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    ∃ t u : ℝ, x - a = t • (b - a) ∧ y - a = u • (b - a) := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨t, _, rfl⟩ := hx
  obtain ⟨u, _, rfl⟩ := hy
  exact ⟨t, u, by simp [AffineMap.lineMap_apply_module'],
    by simp [AffineMap.lineMap_apply_module']⟩
theorem acCA [Qo E]
    (number : E → ℕ) (T U : Finset E) (st su : ZMod 2)
    (R S : E →ᴬ[ℝ] (ℝ × ℝ)) (a b c d x y z w : E)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b)
    (hz : z ∈ convexHull ℝ ({a, b, c} : Set E))
    (hw : w ∈ convexHull ℝ ({a, b, d} : Set E))
    (hR : aS3 (SignType.sign
      (axS (R b - R a) (R c - R a))) = dO.aSr number T a b)
    (hS : aS3 (SignType.sign
      (axS (S b - S a) (S d - S a))) = dO.aSr number U a b)
    (hRn : axS (R y - R x) (R z - R x) ≠ 0)
    (hSn : axS (S y - S x) (S w - S x) ≠ 0)
    (hcancel : (st + aqM number T {a, b}) +
      (su + aqM number U {a, b}) = 1) :
    (st + aS3 (SignType.sign (axS (R y - R x) (R z - R x)))) +
      (su + aS3 (SignType.sign (axS (S y - S x) (S w - S x)))) = 1 := by
  obtain ⟨t, u, hxt, hyu⟩ := rCV a b x y hx hy
  have hsR := ng6 R a b c x y z t u hxt hyu hz hRn
  have hsS := ng6 S a b d x y w t u hxt hyu hw hSn
  have hnR : SignType.sign (u - t) *
      SignType.sign (axS (R b - R a) (R c - R a)) ≠ 0 := by
    rw [← hsR]
    exact sign_ne_zero.mpr hRn
  have hnS : SignType.sign (u - t) *
      SignType.sign (axS (S b - S a) (S d - S a)) ≠ 0 := by
    rw [← hsS]
    exact sign_ne_zero.mpr hSn
  rw [hsR, hsS, ng7 _ _ (mul_ne_zero_iff.mp hnR).1
    (mul_ne_zero_iff.mp hnR).2, ng7 _ _
      (mul_ne_zero_iff.mp hnS).1 (mul_ne_zero_iff.mp hnS).2, hR, hS]
  have hc := dO.iSm number T U a b st su hcancel
  linear_combination (norm := ring_nf) hc
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, sub_zero]
theorem acCB
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ × ℝ)
    (hf : L.n9 f) (a b x y : ℝ × ℝ)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y)
    (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (ht : {a, x, b} ∈ L.faces) (hu : {a, b, y} ∈ L.faces)
    (hi : InjOn f (convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({a, b, y} : Set (ℝ × ℝ)))) :
    axS (f b - f a) (f x - f a) * axS (f b - f a) (f y - f a) < 0 := by
  let J : SimplicialComplex ℝ (ℝ × ℝ) :=
    { faces := {s | s ∈ L.faces ∧ (s ⊆ {a, x, b} ∨ s ⊆ {a, b, y})}
      indep := fun hs ↦ L.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        exact ⟨L.nonempty_of_mem_faces hs.1, fun t hts htne ↦
          ⟨L.down_closed hs.1 hts htne, hs.2.imp (hts.trans ·) (hts.trans ·)⟩⟩
      inter_subset_convexHull := fun hs ht ↦ L.inter_subset_convexHull hs.1 ht.1 }
  have hJsub : J.space ⊆ convexHull ℝ ({a, x, b} : Set (ℝ × ℝ)) ∪
      convexHull ℝ ({a, b, y} : Set (ℝ × ℝ)) := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    exact hs.2.elim (fun h ↦ Or.inl (by
        simpa only [Finset.coe_insert, Finset.coe_singleton] using convexHull_mono h hzs))
      (fun h ↦ Or.inr (by
        simpa only [Finset.coe_insert, Finset.coe_singleton] using convexHull_mono h hzs))
  have hJf : J.n9 f := fun s hs ↦ hf s hs.1
  have hJi : InjOn f J.space := hi.mono hJsub
  have htJ : {a, x, b} ∈ J.faces := ⟨ht, Or.inl Finset.Subset.rfl⟩
  have huJ : {a, b, y} ∈ J.faces := ⟨hu, Or.inr Finset.Subset.rfl⟩
  let M := hJf.afc hJi
  have htM : {f a, f x, f b} ∈ M.faces := by
    rw [hJf.aq0 hJi]
    exact ⟨{a, x, b}, htJ, by simp⟩
  have huM : {f a, f b, f y} ∈ M.faces := by
    rw [hJf.aq0 hJi]
    exact ⟨{a, b, y}, huJ, by simp⟩
  have haJ : a ∈ J.space := J.subset_space htJ (by simp)
  have hbJ : b ∈ J.space := J.subset_space htJ (by simp)
  have hxJ : x ∈ J.space := J.subset_space htJ (by simp)
  have hyJ : y ∈ J.space := J.subset_space huJ (by simp)
  exact rDe M (f a) (f b) (f x) (f y)
    (fun h ↦ hab (hJi haJ hbJ h)) (fun h ↦ hax (hJi haJ hxJ h))
    (fun h ↦ hay (hJi haJ hyJ h)) (fun h ↦ hbx (hJi hbJ hxJ h))
    (fun h ↦ hby (hJi hbJ hyJ h)) (fun h ↦ hxy (hJi hxJ hyJ h)) htM huM
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qo E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => aqa.aMN 1
include hbound
theorem acEI
    (hrev : ∀ i : Fin 4, (A.af8) (A.a8v (A.aYt i)) =
      (A.af8) (A.bdb i)) :
    ∃ (C : Sq ≃ₜ A.carrier)
      (H : A.aIx 0 ≃ₜ A.aIx 2)
      (G : A.aIx 3 ≃ₜ A.aIx 1)
      (e : I ≃ₜ A.aIx 0) (d : I ≃ₜ A.aIx 3),
      C.f8 ∧
      (∀ p, (A.af8) (H p) = (A.af8) p) ∧
      (∀ p, (A.af8) (G p) = (A.af8) p) ∧
      (∀ t : I, (C ⟨(t, 0), t.property, by norm_num⟩).val = e t) ∧
      (∀ t : I, (C ⟨(t, 1), t.property, by norm_num⟩).val = H (e t)) ∧
      (∀ t : I, (C ⟨(0, t), by norm_num, t.property⟩).val = d t) ∧
      (∀ t : I, (C ⟨(1, t), by norm_num, t.property⟩).val = G (d t)) := by
  have hop := A.rEb hrev
  have hp0 : A.aYt 0 = 2 := hop 0
  have hp3 : A.aYt 3 = 1 := hop 3
  have rEc := A.rD0 hbound 0 (hrev 0)
  have rEe := A.rD0 hbound 3 (hrev 3)
  rw [hp0] at rEc
  rw [hp3] at rEe
  obtain ⟨H, hH, hvH, hsH, htH, _⟩ := rEc
  obtain ⟨G, hG, hvG, hsG, htG, _⟩ := rEe
  have hcover : (A.aIx 0 ∪ A.aIx 2) ∪
      (A.aIx 3 ∪ A.aIx 1) = A.rim := by
    rw [← A.geG]
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((h | h) | (h | h))
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> tauto
  have hM : c8 (ℝ × ℝ) A.carrier
      ((A.aIx 0 ∪ A.aIx 2) ∪
        (A.aIx 3 ∪ A.aIx 1)) := hcover.symm ▸ A.disk
  have hW := A.geH hbound 0
  have hL := A.geH hbound 3
  have hWL := A.c6b hbound 3
  have hWR := A.c6b hbound 0
  have hZL := A.c6b hbound 2
  have hZR := A.c6b hbound 1
  have hWZ := A.i3c hbound 0
  have hLR := A.i3c hbound 3
  simp only [show (0 : Fin 4) - 1 = 3 from rfl,
    show (3 : Fin 4) - 1 = 2 from rfl, show (3 : Fin 4) + 1 = 0 from rfl,
    show (0 : Fin 4) + 1 = 1 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (0 : Fin 4) + 2 = 2 from rfl,
    show (3 : Fin 4) + 2 = 1 from rfl] at hW hL hWL hWR hZL hZR hWZ hLR
  have hL' : c8 ℝ (A.aIx 3)
      {A.bic 3, A.bic 2} := by rw [Set.pair_comm]; exact hL
  obtain ⟨C, e, d, hC, _, _, hw, hz, hl, hr⟩ := acBK
    (p₀ := A.bic 3) (p₁ := A.bic 0)
    (q₀ := A.bic 2) (q₁ := A.bic 1)
    hM hW hL' (A.gZC.ne (by decide : (3 : Fin 4) ≠ 0))
    (A.gZC.ne (by decide : (3 : Fin 4) ≠ 2)) H G hH hG
    (congrArg Subtype.val hsH) (congrArg Subtype.val htH)
    (congrArg Subtype.val htG) (congrArg Subtype.val hsG)
    hWZ hLR (by simpa only [inter_comm] using hWL) hWR hZL
    (by simpa only [inter_comm] using hZR)
  exact ⟨C, H, G, e, d, hC, hvH, hvG, hw, hz, hl, hr⟩
end PoincareMT.aY.ash.aLA
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash.aLA
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qo E]
  {K : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  {P : SimpleGraph K.vertices}
  {D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex)}
  {hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P}
  {k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2}
  {hP : P ≤ K.lJ.pZ}
  [Fintype (ayD K P D)]
  {labels : ayD K P D ≃ Fin 2}
  (A : aLA K P D hD k9 hP labels)
  (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
local notation "Sq" => aqa.aMN 1
theorem acCT
    (C : Sq ≃ₜ A.carrier)
    (acR : ∀ x, (C x).val ∈ A.aIx 0 ↔ x.val.2 = 0)
    (htop : ∀ x, (C x).val ∈ A.aIx 2 ↔ x.val.2 = 1)
    (hleft : ∀ x, (C x).val ∈ A.aIx 3 ↔ x.val.1 = 0)
    (hright : ∀ x, (C x).val ∈ A.aIx 1 ↔ x.val.1 = 1)
    {x : ℝ × ℝ} (hx : x ∈ interior Sq) :
    (C ⟨x,interior_subset hx⟩).val ∉ A.rim := by
  have hx' : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    simpa only [aqa.aMN,interior_prod_eq,interior_Icc] using hx
  intro hr
  rw [← A.geG] at hr
  obtain ⟨i,hi⟩ := mem_iUnion.mp hr
  fin_cases i
  · exact (ne_of_gt hx'.2.1) ((acR _).mp hi)
  · exact (ne_of_lt hx'.1.2) ((hright _).mp hi)
  · exact (ne_of_lt hx'.2.2) ((htop _).mp hi)
  · exact (ne_of_gt hx'.1.1) ((hleft _).mp hi)
include hbound
theorem acCU
    (C : Sq ≃ₜ A.carrier)
    (acR : ∀ x, (C x).val ∈ A.aIx 0 ↔ x.val.2 = 0)
    (htop : ∀ x, (C x).val ∈ A.aIx 2 ↔ x.val.2 = 1)
    (hleft : ∀ x, (C x).val ∈ A.aIx 3 ↔ x.val.1 = 0)
    (hright : ∀ x, (C x).val ∈ A.aIx 1 ↔ x.val.1 = 1)
    (L : SimplicialComplex ℝ (ℝ × ℝ)) (oD : L.space = Sq)
    (f : (ℝ × ℝ) → ((E × (aDK K P D → ℝ)) × (Fin 4 → ℝ)))
    (hvalue : ∀ x : Sq, (C x).val = f x)
    (hf : L.n9 f)
    (s t u : Finset (ℝ × ℝ)) (hs2 : s.card = 2)
    (ht : t ∈ L.faces) (hu : u ∈ L.faces) (ht3 : t.card = 3) (hu3 : u.card = 3)
    (hst : s ⊆ t) (hsu : s ⊆ u) (hne : t ≠ u) :
    InjOn (A.af8 ∘ f) (convexHull ℝ (t : Set (ℝ × ℝ)) ∪
      convexHull ℝ (u : Set (ℝ × ℝ))) := by
  have hsne : (s : Set (ℝ × ℝ)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by intro he; simp [he] at hs2)
  obtain ⟨c,hc⟩ := hsne.convexHull.intrinsicInterior (convex_convexHull ℝ _)
  have hcL : c ∈ interior L.space :=
    L.fte (by simpa using hs2) ht hu
      (by simpa using ht3) (by simpa using hu3) hst hsu hne hc
  have nhs : c ∈ interior Sq := oD ▸ hcL
  have hmap : MapsTo f L.space A.carrier := by
    intro x hx
    rw [← hvalue ⟨x,oD ▸ hx⟩]
    exact (C ⟨x,oD ▸ hx⟩).property
  have hfi : InjOn f L.space := by
    intro x hx y hy he
    have he' : C ⟨x,oD ▸ hx⟩ = C ⟨y,oD ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hvalue] using he
    exact congrArg Subtype.val (C.injective he')
  have hfc : f c ∈ A.carrier \ A.rim := by
    rw [← hvalue ⟨c,interior_subset nhs⟩]
    exact ⟨(C ⟨c,interior_subset nhs⟩).property,
      A.acCT C acR htop hleft hright nhs⟩
  have hi := A.acCV hbound L f hf hfi hmap s hfc
    (intrinsicInterior_subset hc)
  apply hi.mono
  apply union_subset
  · apply (L.ags s).convexHull_subset_space
    exact ⟨ht,by simpa only [Finset.union_eq_right.mpr hst] using ht⟩
  · apply (L.ags s).convexHull_subset_space
    exact ⟨hu,by simpa only [Finset.union_eq_right.mpr hsu] using hu⟩
end PoincareMT.aY.ash.aLA
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open afP
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 2)
local notation "Cyl" => ap1 J
local notation "pi" => aU8 (Fin 1) (Fin 2) L
theorem abKe
    (h : Qb (V1 × V2) V3)
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {N0 : Set (V1 × V2)} (hN0 : IsOpen N0)
    (fxH : sphere (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ N0)
    (hPL : k7 h (h.source ∩ N0))
    (wall : ∀ (U : TopologicalSpace.Opens X)
      (charts : Set (Qb U V3)),
      b2X (fun c : charts => (c : Qb U V3)))
    (brown : dhy)
    (cWJ : gTu)
    (prime : ∀ charts : Set (Qb X V3),
      ccO (Fin 1) (Fin 2) L
        (fun c : charts => (c : Qb X V3)))
    (approximation : ∀ (charts : Set (Qb X V3))
      (d : (V1 × V2) → Qb X V3),
      dhz
        (fun c : charts => (c : Qb X V3)) d R)
    (rigidity : ∀ (charts : Set (Qb X V3))
      (d : (V1 × V2) → Qb X V3),
      cMU (Fin 1) (Fin 2) L
          (fun c : charts => (c : Qb X V3)) d) :
    ∃ B : V ≃ₜ V,
      fF
        ((fun x : V => h ((fun i => x (Sum.inl i)), fun i => x (Sum.inr i))) ∘ B)
        (closedBall (0 : V) 1) ∧
      Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id V) ⟨B, B.continuous⟩
        (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
          ∀ x ∈ Cylᶜ ∪ frontier Cyl, f x = x)) := by
  classical
  obtain ⟨I⟩ := abJv
  obtain ⟨r0, _, fTa, d, charts, hd, he, ⟨retained⟩, aPF⟩ :=
    I.rjl (by simp) h hsource hN0 fxH hPL wall brown
  let e : charts → Qb X V3 := fun i => i
  have boM : frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ⊆ N0 := by
    simpa only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] using fxH
  have aYz : mOA L e :=
    cWJ.1.1 L inferInstance charts e
  obtain ⟨T, ⟨region⟩⟩ := aYz he h hsource N0 hN0 boM hPL ⟨retained⟩
  obtain ⟨ball⟩ := region.riH he h retained (Or.inl (by simp))
  obtain ⟨geometry⟩ := retained.abFI L e T region
  let O : Set X := {x | r0 < ‖x.1‖}
  have hO : IsOpen O := isOpen_lt continuous_const continuous_fst.norm
  have fq := hd.rjd
    (Fin 1) (Fin 2) L d charts he hO aPF
  have hBO : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      (Subtype.val : R → X) ⁻¹' O := by
    intro x hx
    have hn : ‖(x : X).1‖ = 1 := by
      have hf : frontier R = sphere (0 : V1) 1 ×ˢ
          (univ : Set (V2 ⧸ (afI (Fin 2)).toAddSubgroup)) := by
        simp only [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
      exact mem_sphere_zero_iff_norm.mp (hf.subset hx).1
    change r0 < ‖(x : X).1‖
    rwa [hn]
  obtain ⟨replacement, N, _, hPN, _, yI, wL, g, abw,
    G, hG, _, _, _, _, p, hps, _, _, fSw, bG1, dJQ, A, hA, ⟨HA⟩⟩ :=
    m4H (Fin 1) (Fin 2) L
      e d (by simp) (by simp) he hd (prime charts)
      (fun replacement => approximation replacement d)
      (fun replacement => rigidity replacement d) region.region ⟨ball⟩
      ((Subtype.val : R → X) ⁻¹' O) hBO fq
      geometry.iYh geometry.iYi
  let e' : replacement → Qb X V3 := fun i => i
  have ba3 : EqOn p id geometry.aFi := fun x hx =>
    fSw x (geometry.ei3 hx) (geometry.norm_le x hx)
  have iYV (x : V) (hx : x ∈ geometry.aFi) : pi x ∈ N := by
    apply hPN
    left
    rw [← geometry.gbV ⟨x, hx⟩]
    exact (geometry.dJO ⟨x, hx⟩).property
  have bJS (x : V) (hx : 2 ≤ ‖x‖) : A x = x := by
    have hfix := (HA.prop 1).2.1 x hx
    change HA (1, x) = x at hfix
    rwa [HA.apply_one] at hfix
  have bKI (x : V) (hx : x ∈ Cylᶜ ∪ frontier Cyl) : A x = x := by
    have hfix := (HA.prop 1).2.2 x hx
    change HA (1, x) = x at hfix
    rwa [HA.apply_one] at hfix
  obtain ⟨image⟩ := geometry.abKf ball e' d hd N yI
    g abw G hG p hps bG1 A hA ba3 iYV bJS bKI
  obtain ⟨Q, akn, cMV, ei7, bBh⟩ :=
    image.abIP cWJ.2
  let original : V → V3 := fun x => h ((fun i => x (Sum.inl i)), fun i => x (Sum.inr i))
  have hC2 (x : V) (hx : x ∈ geometry.aFi) :
      ((fun i => x (Sum.inl i)), fun i => x (Sum.inr i)) ∈
        closedBall (0 : V1) 1 ×ˢ closedBall (0 : V2) 2 := by
    rw [geometry.iYg] at hx
    exact hx.1
  have lC (x : V) (hx : x ∈ geometry.aFi) : pi x ∈ (e retained.index).source :=
    retained.contains _ (hC2 x hx)
  have oA (x : V) (hx : x ∈ geometry.aFi) :
      original x = (ContinuousAffineMap.id ℝ V3) (e retained.index (pi x)) :=
    (retained.formula _ (hC2 x hx)).symm
  obtain ⟨data, z4⟩ := m5j
    original e d hd p hps dJQ A G hA geometry.aFi ba3 geometry.ei3
      retained.index (ContinuousAffineMap.id ℝ V3) lC oA
      Q akn cMV ei7 bBh
  obtain ⟨B, _, hB, hBH⟩ := m4I
    original e e' d ((Subtype.val : R → X) ⁻¹' N) wL g abw G hG
      p hps A hA bJS bKI data (by
        intro x hx
        change pi x ∈ N
        apply iYV x
        rwa [← z4])
  exact ⟨B, hB, hBH⟩
theorem abKg
    {E : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (J0 : Finset (Fin 3)) (hJ0 : J0.card = 1)
    (wall : ∀ (U : TopologicalSpace.Opens X)
      (charts : Set (Qb U V3)),
      b2X (fun c : charts => (c : Qb U V3)))
    (brown : dhy)
    (cWJ : gTu)
    (prime : ∀ charts : Set (Qb X V3),
      ccO (Fin 1) (Fin 2) L
        (fun c : charts => (c : Qb X V3)))
    (approximation : ∀ (charts : Set (Qb X V3))
      (d : (V1 × V2) → Qb X V3),
      dhz
        (fun c : charts => (c : Qb X V3)) d R)
    (rigidity : ∀ (charts : Set (Qb X V3))
      (d : (V1 × V2) → Qb X V3),
      cMU (Fin 1) (Fin 2) L
          (fun c : charts => (c : Qb X V3)) d) :
    bwH E J0 := by
  apply rkd hdim (by norm_num : 0 < 1) J0 hJ0
  intro h hsource N hN fq hPL
  exact abKe
    h hsource hN fq hPL wall brown cWJ prime approximation rigidity
end PoincareMT.aY
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M74
open M25.abJ
local notation "ICollar" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "ITrack" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)
noncomputable def bAx (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a) / (b - a))
theorem dRh (a b : ℝ) : Qp ℝ ∞ (bAx a b) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))
theorem gxQ (a b s : ℝ) : bAx a b s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem ePe {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    bAx a b s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr hab).le
theorem esX {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    bAx a b s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div (sub_pos.mpr hab)).mpr
  exact sub_le_sub_right hs a
noncomputable def mzo
    {F : ℝ → aZ → aZ}
    (hF : Qj ITrack (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Ql (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q)
    (χ : ℝ → ℝ) (hχ : Qp ℝ ∞ χ) :
    Ql ICollar ICollar e8 e8 ∞ := by
  let T := ePy hF hFt
  let input : e8 → ℝ × aZ := fun p => (χ p.2, p.1)
  have anc : Qj ICollar ITrack ∞ input :=
    (hχ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst
  refine {
    toFun := fun p => (F (χ p.2) p.1, p.2)
    invFun := fun p => ((T.symm (input p)).2, p.2)
    left_inv := ?_
    right_inv := ?_
    contMDiff_toFun := (hF.comp anc).prodMk contMDiff_snd
    contMDiff_invFun :=
      (contMDiff_snd.comp (T.symm.contMDiff.comp anc)).prodMk contMDiff_snd }
  · rintro ⟨q, s⟩
    apply Prod.ext
    · exact congrArg Prod.snd (T.symm_apply_apply (χ s, q))
    · rfl
  · rintro ⟨q, s⟩
    apply Prod.ext
    · have h := congrArg Prod.snd (T.apply_symm_apply (χ s, q))
      change F (T.symm (χ s, q)).1 (T.symm (χ s, q)).2 = q at h
      rw [lnE] at h
      exact h
    · rfl
@[simp] theorem afwW
    {F : ℝ → aZ → aZ}
    (hF : Qj ITrack (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Ql (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q)
    (χ : ℝ → ℝ) (hχ : Qp ℝ ∞ χ) (p : e8) :
    mzo hF hFt χ hχ p = (F (χ p.2) p.1, p.2) := rfl
@[simp] theorem afwX
    {F : ℝ → aZ → aZ}
    (hF : Qj ITrack (𝓡 2) ∞
      (fun p : ℝ × aZ => F p.1 p.2))
    (hFt : ∀ t : ℝ, ∃ g : Ql (𝓡 2) (𝓡 2)
      aZ aZ ∞, ∀ q, g q = F t q)
    (χ : ℝ → ℝ) (hχ : Qp ℝ ∞ χ) (p : e8) :
    ((mzo hF hFt χ hχ).symm p).2 = p.2 := rfl
noncomputable def d8g {f : aZ → aZ}
    (D : cgm f) (a b : ℝ) :
    Ql ICollar ICollar e8 e8 ∞ :=
  mzo D.jCf D.jCg
    (bAx a b) (dRh a b)
@[simp] theorem jCl {f : aZ → aZ}
    (D : cgm f) (a b : ℝ) (p : e8) :
    d8g D a b p = (D.isotopy (bAx a b p.2) p.1, p.2) := rfl
theorem lnF {f : aZ → aZ}
    (D : cgm f) {a b : ℝ} (hab : a < b)
    (p : e8) (hp : p.2 ≤ a) :
    d8g D a b p = (azv D.isometry p.1, p.2) := by
  rw [jCl, ePe hab hp, D.jCh]
@[simp] theorem vcB {f : aZ → aZ}
    (D : cgm f) (a b : ℝ) (p : e8) :
    ((d8g D a b).symm p).2 = p.2 := rfl
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
variable {A : l5.{u}} (B : ahm A)
  (d : Ql (𝓡 3) (𝓡 3) A.carrier aBi ∞)
theorem z7a {r : ℝ} (hr2 : r < 2) :
    IsClosed (B.map '' Metric.closedBall (0 : cZ) r) :=
  ((isCompact_closedBall (0 : cZ) r).image_of_continuousOn
    (B.agA.continuousOn.mono (closedBall_subset_ball hr2))).isClosed
theorem mzl {r : ℝ} (hr : 0 < r) :
    (B.map '' Metric.closedBall (0 : cZ) r)ᶜ ⊆ (B.aDb d).source := by
  intro x hx
  apply B.qDV d hr
  exact fun apn => hx (image_mono ball_subset_closedBall apn)
theorem z5n {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    IsOpen ((B.aDb d) '' (B.map '' Metric.closedBall (0 : cZ) r)ᶜ) :=
  (B.aDb d).isOpen_image_of_subset_source (B.z7a hr2).isOpen_compl
    (B.mzl d hr)
private theorem qEp {r : ℝ} (hr2 : r < 2)
    {x : cZ} (hx : x ∈ sphere 0 r) : x ∈ ball 0 2 := by
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]
  exact hr2
theorem qEq {r : ℝ} (hr : 0 < r) (hr2 : r < 2)
    {x : cZ} (hx : x ∈ sphere 0 r) :
    B.map x ∈ (B.aDb d).source := by
  apply (B.eAV d (qEp hr2 hx)).mpr
  apply norm_pos_iff.mp
  rwa [mem_sphere_zero_iff_norm.mp hx]
theorem z5o {r : ℝ} (hr : 0 < r) :
    Disjoint ((B.aDb d) ''
      ((B.map '' ball (0 : cZ) r) \ {B.map 0}))
      ((B.aDb d) '' (B.map '' Metric.closedBall (0 : cZ) r)ᶜ) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨a, ⟨ha, hane⟩, hay⟩ ⟨b, hb, hby⟩
  have has : a ∈ (B.aDb d).source := by
    simpa only [B.dWY d, mem_compl_iff] using hane
  have hab := (B.aDb d).injOn has
    (B.mzl d hr hb) (hay.trans hby.symm)
  subst b
  exact hb (image_mono ball_subset_closedBall ha)
theorem qDv {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    ((B.aDb d) ''
      ((B.map '' ball (0 : cZ) r) \ {B.map 0})) ∪
      ((B.aDb d) '' (B.map '' Metric.closedBall (0 : cZ) r)ᶜ) =
        ((B.aDb d) '' (B.map '' sphere (0 : cZ) r))ᶜ := by
  ext y
  constructor
  · rintro (⟨a, ⟨⟨x, hx, hxa⟩, hane⟩, hay⟩ | ⟨a, ha, hay⟩) hy
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hy
      have has : a ∈ (B.aDb d).source := by
        simpa only [B.dWY d, mem_compl_iff] using hane
      have haz := (B.aDb d).injOn has (B.qEq d hr hr2 hz)
        (hay.trans hzy.symm)
      have hxz := B.tA.injOn (ball_subset_ball hr2.le hx)
        (qEp hr2 hz) (hxa.trans haz)
      subst z
      have := mem_ball_zero_iff.mp hx
      rw [mem_sphere_zero_iff_norm.mp hz] at this
      exact lt_irrefl _ this
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := hy
      have haz := (B.aDb d).injOn
        (B.mzl d hr ha)
        (B.qEq d hr hr2 hz) (hay.trans hzy.symm)
      exact ha (haz ▸ mem_image_of_mem B.map (sphere_subset_closedBall hz))
  · intro hy
    have hyt : y ∈ (B.aDb d).target := by simp
    have has := (B.aDb d).map_target hyt
    have hay := (B.aDb d).right_inv hyt
    by_cases ha : (B.aDb d).symm y ∈ B.map '' Metric.closedBall (0 : cZ) r
    · obtain ⟨x, hx, hxa⟩ := ha
      have hn : ‖x‖ < r := by
        apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
        intro heq
        apply hy
        exact ⟨B.map x, ⟨x, mem_sphere_zero_iff_norm.mpr heq, rfl⟩,
          (congrArg (B.aDb d) hxa).trans hay⟩
      left
      refine ⟨(B.aDb d).symm y, ⟨⟨x, mem_ball_zero_iff.mpr hn, hxa⟩, ?_⟩, hay⟩
      simpa only [B.dWY d, mem_compl_iff] using has
    · exact Or.inr ⟨_, ha, hay⟩
theorem z5l {r : ℝ} (hr2 : r < 2)
    {x : cZ} (hx : x ∈ ball 0 2) :
    B.map x ∈ (B.map '' Metric.closedBall (0 : cZ) r)ᶜ ↔ r < ‖x‖ := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨x, mem_closedBall_zero_iff.mpr (le_of_not_gt hn), rfl⟩
  · rintro h ⟨y, hy, heq⟩
    have hxy : y = x := B.tA.injOn (closedBall_subset_ball hr2 hy) hx heq
    subst y
    exact (not_le_of_gt h) (mem_closedBall_zero_iff.mp hy)
end PoincareMT.ahm
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ahm
open M74 M25.abJ
variable {A : l5.{u}} (B : ahm A)
  (d : Ql (𝓡 3) (𝓡 3) A.carrier aBi ∞)
noncomputable def bpm : e8 → cZ :=
  B.brE d ∘ c4b
theorem z5M :
    bIR (B.bpm d) :=
  z5N (B.z5O d)
private theorem qDK {p : e8}
    (hp : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1) :
    ‖(1 + ccJ p.2) • p.1.1‖ = 1 + ccJ p.2 := by
  have hs := j9B hp.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]),
    mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
theorem myB :
    B.bpm d '' (univ ×ˢ Ioo (-1) 0) =
      B.aDb d '' ((B.map '' ball (0 : cZ) (3 / 2)) \ {B.map 0}) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp1 : p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
    have hs := j9B hp1.2
    have hh : ccJ p.2 < 1 / 2 :=
      (div_lt_iff₀ (by linarith [hp.2.1] : 0 < 2 + p.2)).mpr (by linarith [hp.2.2])
    have apn : (1 + ccJ p.2) • p.1.1 ∈ ball (0 : cZ) (3 / 2) := by
      rw [mem_ball_zero_iff, qDK hp1]
      linarith
    have hx2 := ball_subset_ball (by norm_num : (3 / 2 : ℝ) ≤ 2) apn
    have aF3 : (1 + ccJ p.2) • p.1.1 ≠ 0 := by
      apply norm_pos_iff.mp
      rw [qDK hp1]
      linarith [hs.1]
    refine ⟨B.map ((1 + ccJ p.2) • p.1.1), ⟨⟨_, apn, rfl⟩, ?_⟩, rfl⟩
    have hsource := (B.eAV d hx2).mpr aF3
    simpa only [B.dWY d, mem_compl_iff] using hsource
  · rintro ⟨a, ⟨⟨x, hx, rfl⟩, hx0⟩, rfl⟩
    have aF3 : x ≠ 0 := by
      intro h
      apply hx0
      simp [h]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr aF3
    have hnlt : ‖x‖ < 3 / 2 := mem_ball_zero_iff.mp hx
    let q : aZ := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ (ne_of_gt hn)]⟩
    have ht : ‖x‖ - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hu := z5P ht
    have frS : dHk (‖x‖ - 1) < 0 :=
      (div_lt_iff₀ (by linarith : 0 < 2 - (‖x‖ - 1))).mpr (by linarith)
    refine ⟨(q, dHk (‖x‖ - 1)), ⟨mem_univ _, hu.1, frS⟩, ?_⟩
    change B.aDb d
      (B.map ((1 + ccJ (dHk (‖x‖ - 1))) • (‖x‖⁻¹ • x))) = _
    rw [qDL ht, show 1 + (‖x‖ - 1) = ‖x‖ by ring,
      smul_smul, mul_inv_cancel₀ (ne_of_gt hn), one_smul]
theorem z5Q :
    ¬Bornology.IsBounded (B.bpm d '' (univ ×ˢ Ioo (-1) 0)) := by
  rw [B.myB d]
  exact B.qDM d (by norm_num) (by norm_num)
theorem j9C {δ : ℝ}
    (D : aY1 (B.bpm d) δ) : D.side = -1 := by
  have hcases : D.side = 1 ∨ D.side = -1 := by
    have xg : (D.side - 1) * (D.side + 1) = 0 := by nlinarith [D.dBP]
    rcases mul_eq_zero.mp xg with h | h
    · left; linarith
    · right; linarith
  rcases hcases with h | h
  · exfalso
    apply B.z5Q d
    apply D.jCi.subset
    simpa only [h, one_mul, Prod.eta] using D.d8f
  · exact h
theorem qDN
    (D : aY1 (B.bpm d) (1 / 4)) (q : aZ) :
    D.chart (D.radial (1 / 2) • (D.amf q).1) = B.brE d (q, 0) := by
  have h := D.cRC q (1 / 2) (by norm_num)
  rw [B.j9C d D] at h
  norm_num [bpm, c4b, ccJ, Function.comp_apply] at h
  exact h
end PoincareMT.ahm
end
