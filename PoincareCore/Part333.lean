/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PoincareCore.Part320
import PoincareCore.Part321
import PoincareCore.Part323
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ContDiffAt
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
private noncomputable local instance cIM :
    Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA5 :
    Qg ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private noncomputable local instance c1t :
    Qe
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance cA6 :
    Qg ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem vJK {K : Set G.Point} (hK : IsCompact K)
    (hlift : Qh lift K) (x₀ : G.jN.wA b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ q ∈ K, ∀ v : Qa ℝ (Fin n),
      κ * ‖v‖ ^ 2 ≤ ((G.jN.metric b).metric (lift q).1.val).inner (lift q).2 v v := by
  let B := fun q : G.Point =>
    Proofs.M11.bTp (G.jN.metric b).metric x₀
      ((lift q).1.val, (lift q).2.val)
  have hB : Qh B K := by
    apply (Proofs.M11.dCs (G.jN.metric b).metric
      (G.jN.interval b).domain (G.jN.metric b).smooth x₀).continuousOn.comp
        ((continuous_subtype_val.comp_continuousOn hlift.fst).prodMk
          (continuous_subtype_val.comp_continuousOn hlift.snd))
    intro q _
    refine ⟨(lift q).1.property, ?_⟩
    change (lift q).2.val ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).target
    rw [(G.jN.wA b).dov]
    exact (lift q).2.property
  have hpos : ∀ q ∈ K, ∀ v : Qa ℝ (Fin n), v ≠ 0 → 0 < B q v v := by
    intro q _ v hv
    dsimp only [B]
    rw [dSa]
    exact ((G.jN.metric b).metric (lift q).1.val).pos (lift q).2 v hv
  obtain ⟨κ, hκ, hbound⟩ := M08.eQU hK B hB hpos
  refine ⟨κ, hκ, fun q hq v => ?_⟩
  simpa only [B, dSa] using hbound q hq v
theorem vJJ
    {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
    {U : Set G.Point}
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    {a c : ℝ} (hAa : Real.sqrt τ₁ ≤ a) (hcB : c ≤ Real.sqrt τ₂)
    (hsrc : ∀ s ∈ Icc a c, p.curve (s ^ 2) ∈ U)
    {s : ℝ} (hs : s ∈ Ioo a c) :
    ((G.jN.metric b).metric (lift (p.curve (s ^ 2))).1.val).inner
      (lift (p.curve (s ^ 2))).2
      (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s)
      (deriv (fun r => (lift (p.curve (r ^ 2))).2.val) s) = aFz p s := by
  let θ := fun r => (lift (p.curve (r ^ 2))).1
  let v := fun r => (lift (p.curve (r ^ 2))).2
  have hsub : Ioo a c ⊆ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂) := Ioo_subset_Ioo hAa hcB
  have csX := (hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
    ((gAD p).mono hsub) (fun r hr => hsrc r (Ioo_subset_Icc_self hr))
  have htime := ((csX s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).fst.mdifferentiableAt
    (by simp)
  have oD := ((csX s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).snd.mdifferentiableAt
    (by simp)
  have hbase : (fun r => p.curve (r ^ 2)) =ᶠ[𝓝 s]
      (fun r => (G.jN.cylinder b).tol9 (θ r, v r)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact (hright _ (hsrc r (Ioo_subset_Icc_self hr))).symm
  have hpoint : (G.jN.cylinder b).tol9 (θ s, v s) = p.curve (s ^ 2) :=
    hright _ (hsrc s (Ioo_subset_Icc_self hs))
  have hdensity := d86 (G := G) hbase
  rw [iiv b θ v htime oD, aD5,
    fQJ p (hsub hs), hpoint] at hdensity
  have yT : Real.sqrt s ≠ 0 :=
    (Real.sqrt_pos.mpr ((Real.sqrt_nonneg τ₁).trans_lt (hsub hs).1)).ne'
  exact (add_left_cancel (mul_left_cancel₀ yT hdensity)).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem pAp
    {g : RiemannianMetric 3 V} {h : RiemannianMetric 2 E2}
    (D : aO g) (Dh : aO h)
    (d7 : ∀ x u v : V,
      g.inner x u v = h.inner (wP x).1
        (wP u).1 (wP v).1 +
        (wP u).2 * (wP v).2)
    (x u v : V) :
    D.e4 x u v = Dh.e4 (wP x).1
      (wP u).1 (wP v).1 := by
  classical
  let a := (wP x).1
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : E2 → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) a) = 2 := finrank_euclideanSpace_fin
  let b2 := (h.orthonormalBasis a).reindex (finCongr hdim)
  let b : Module.Basis (Fin 2 ⊕ Unit) ℝ (TangentSpace (𝓡 3) x) :=
    (b2.toBasis.prod (Module.Basis.singleton Unit ℝ)).map
      wP.symm.toLinearEquiv
  have hbL (i : Fin 2) : wP (b (Sum.inl i)) = (b2 i, 0) := by
    dsimp only [b]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      OrthonormalBasis.coe_toBasis]
    exact wP.apply_symm_apply _
  have hbR (i : Unit) : wP (b (Sum.inr i)) = (0, 1) := by
    dsimp only [b]
    rw [Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Module.Basis.singleton_apply]
    exact wP.apply_symm_apply _
  have acN : Matrix.of (fun i j => g.inner x (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, d7]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [hbL, zero_mul, add_zero]
        change h.inner a (b2 i) (b2 j) = _
        have hi : h.inner a (b2 i) (b2 j) = if i = j then 1 else 0 :=
          b2.inner_eq_ite i j
        simpa only [Matrix.one_apply, Sum.inl.injEq] using hi
      | inr j => simp [hbL, hbR]
    | inr i =>
      cases j with
      | inl j => simp [hbL, hbR]
      | inr j => simp [hbR]
  obtain ⟨A, hA⟩ := D.bRY x
  rw [D.fmf x b A hA u v, acN, inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_sum_type]
  simp only [xbh D Dh d7, hbL, hbR, Fintype.sum_unique]
  have hz : Dh.jW a (wP u).1 0
      (wP v).1 0 = 0 := by
    rw [← M13.eoA]
    simp only [map_zero, LinearMap.zero_apply]
  change (∑ i : Fin 2, Dh.jW a (wP u).1
    (b2 i) (wP v).1 (b2 i)) +
      Dh.jW a (wP u).1 0
        (wP v).1 0 = _
  rw [hz, add_zero]
  exact (M13.cPb Dh a b2 _ _).symm
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN.Uniqueness
theorem w32
    (P : kD.{0}) {g₀ : k5}
    (H : aHV g₀) (G : ao0 g₀)
    {T : ℝ} (hT : 0 < T) (aFN : T < G.lifetime) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ x : cZ,
      (G.flow.connection t).aah k x ≤ C := by
  classical
  have hsub : Icc 0 T ⊆ Ico 0 G.lifetime := fun _ ht => ⟨ht.1, ht.2.trans_lt aFN⟩
  let F := Poincare.Geometry.bY.ad8.asr G.flow hsub
    (ordConnected_Icc : (Icc (0 : ℝ) T).OrdConnected)
    (show (Icc (0 : ℝ) T).Nontrivial from
      ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, hT.ne⟩)
  obtain ⟨K₀, hK₀, kq⟩ := G.bf1 T hT.le aFN
  choose C hC hCb using H.fUt
  let K := max K₀ (∑ j ∈ Finset.range (k + 1), C j) + 1
  have brl : K₀ ≤ K := by
    dsimp only [K]
    linarith [le_max_left K₀ (∑ j ∈ Finset.range (k + 1), C j)]
  have hK : 0 < K := by
    dsimp only [K]
    linarith [le_max_left K₀ (∑ j ∈ Finset.range (k + 1), C j)]
  have hCK (j : ℕ) (hj : j ≤ k) : C j ≤ K := by
    have b5h : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsum := Finset.single_le_sum (fun i (_ : i ∈ Finset.range (k + 1)) => hC i) b5h
    dsimp only [K]
    linarith [le_max_right K₀ (∑ j ∈ Finset.range (k + 1), C j)]
  have oC (j : ℕ) (hj : j ≤ k) (x : cZ) :
      (F.connection 0).aah j x ≤ K := by
    have aeF (g h : RiemannianMetric 3 cZ)
        (D : aO g) (D' : aO h) (heq : g = h) (hD : HEq D D') :
        D.aah j x = D'.aah j x := by
      subst h
      cases eq_of_heq hD
      rfl
    change (G.flow.connection 0).aah j x ≤ K
    rw [aeF _ _ _ _ G.aPW G.b6J]
    exact (hCb j x).trans (hCK j hj)
  obtain ⟨B, hB, axL⟩ := P.gwj 3 k k K (K * T) 1
    hK (mul_pos hK hT) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro t ht x
  have hcompact : IsCompact (closure ((F.metric 0).ball x 1)) :=
    Proofs.M09.bri (F.metric 0)
      (G.complete P ⟨le_rfl, G.ayl⟩) x 1
  have hx : x ∈ (F.metric 0).ball x (1 / 2) := by
    change (F.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    rw [← RiemannianMetric.toEMetricSpace_edist]
    have hz := @edist_self cZ
      (F.metric 0).toEMetricSpace.toPseudoEMetricSpace x
    rw [hz]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have htime : T ≤ (K * T) / K := by
    rw [le_div_iff₀ hK]
    exact le_of_eq (mul_comm T K)
  have hbound := axL cZ T hT htime F x hcompact
    (fun s hs y => ((le_abs_self _).trans (kq s hs y)).trans brl)
    oC t ht (Or.inr le_rfl) x hx
  change (F.connection t).aah k x ≤ B
  simpa only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, div_one] using hbound
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
open M04
abbrev dda := a7S 3
noncomputable def dEH {g₀ : k5}
    (G : ao0 g₀) (t : ℝ)
    (z : cZ × dda) : ℝ :=
  (G.flow.connection t).oH z.1 z.2.val.1 z.2.val.2
private theorem w3A {n : ℕ} {J : Set ℝ}
    (F : bY n (Qa ℝ (Fin n)) J) :
    Qh (fun p : (ℝ × Qa ℝ (Fin n)) ×
        (Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
      (F.connection p.1.1).oH p.1.2 p.2.1 p.2.2)
      ((J ×ˢ univ) ×ˢ a7S n) := by
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (TangentSpace (𝓡 n)) (0 : V)
  have hbase : e.baseSet = univ := rfl
  have he (y v : V) : e.symmL ℝ y v = v := by
    simp only [e, TangentBundle.symmL_model_space]
    rfl
  have h := fMS F (0 : V)
  change ContinuousOn (fun p : (ℝ × V) × (V × V) =>
    (F.connection p.1.1).jW p.1.2
      (e.symmL ℝ p.1.2 p.2.1) (e.symmL ℝ p.1.2 p.2.2)
      (e.symmL ℝ p.1.2 p.2.1) (e.symmL ℝ p.1.2 p.2.2) /
      aj1 (F.metric p.1.1) p.1.2
        (e.symmL ℝ p.1.2 p.2.1) (e.symmL ℝ p.1.2 p.2.2))
    ((J ×ˢ e.baseSet) ×ˢ a7S n) at h
  simp only [he, hbase] at h
  exact h
theorem w3B {g₀ : k5}
    (G : ao0 g₀) :
    Qh (Function.uncurry (dEH G)) (Ico 0 G.lifetime ×ˢ univ) := by
  have h := w3A G.flow
  have hc : Continuous (fun z : ℝ × (cZ × dda) =>
      ((z.1, z.2.1), z.2.2.val)) := by fun_prop
  have hm : MapsTo (fun z : ℝ × (cZ × dda) =>
      ((z.1, z.2.1), z.2.2.val)) (Ico 0 G.lifetime ×ˢ univ)
      ((Ico 0 G.lifetime ×ˢ univ) ×ˢ a7S 3) :=
    fun z hz => ⟨⟨hz.1, mem_univ _⟩, z.2.2.property⟩
  convert! h.comp hc.continuousOn hm using 1
theorem w3C {g₀ : k5}
    (G : ao0 g₀) (z : cZ × dda) :
    0 ≤ dEH G 0 z := by
  have aeF (g h : RiemannianMetric 3 cZ)
      (D : aO g) (D' : aO h) (hg : g = h) (hD : HEq D D') :
      D.jW z.1 z.2.val.1 z.2.val.2 z.2.val.1 z.2.val.2 =
        D'.jW z.1 z.2.val.1 z.2.val.2 z.2.val.1 z.2.val.2 := by
    subst h
    cases eq_of_heq hD
    rfl
  apply div_nonneg
  · rw [aeF _ _ _ _ G.aPW G.b6J]
    exact g₀.bk5 z.1 z.2.val.1 z.2.val.2
  · exact (jQZ (G.flow.metric 0) z.1 z.2.property).le
theorem pxZ {g₀ : k5}
    (G : ao0 g₀) (t : ℝ) (z : cZ × dda) :
    |dEH G t z| ≤ (G.flow.connection t).iQ z.1 :=
  (G.flow.connection t).dMz z.1 z.2.val.1 z.2.val.2
theorem w3D {g₀ : k5}
    (G : ao0 g₀) {K t : ℝ}
    (hK : ∀ x, (G.flow.connection t).iQ x ≤ K)
    (z : cZ × dda) :
    (G.flow.connection t).aF z.1 - 2 * dEH G t z ≤ 11 * K := by
  have hq := (abs_le.mp ((pxZ G t z).trans (hK z.1))).1
  have hs := (le_abs_self _).trans (M10.cS3
    (G.flow.metric t) (G.flow.connection t) z.1)
  norm_num at hs
  linarith [hK z.1]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem lRd
    (g : RiemannianMetric 3 cZ) {r : ℝ} (hr : 0 < r) :
    Qf ℝ ∞ (bP5 g) r ∧
      Qf ℝ ∞ (cB6 g) r ∧
      Qf ℝ ∞ (cTe g) r := by
  have ha := (dEG g).contDiffAt (x := r)
  have hb := (b2l g).contDiffAt (x := r)
  have dUj : Qf ℝ ∞ (chB g) r :=
    (hb.sub ha).div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr.ne')
  have hda : Qf ℝ ∞ (deriv (aEZ g)) r :=
    ha.derivWithin (by simp)
  have hA : Qf ℝ ∞ (bP5 g) r :=
    hda.div ((contDiffAt_const.mul ha).mul contDiffAt_id)
      (mul_ne_zero (mul_ne_zero (by norm_num)
        (a1W g r).ne') hr.ne')
  have hB : Qf ℝ ∞ (cB6 g) r :=
    (dUj.sub (hda.div (contDiffAt_const.mul contDiffAt_id)
      (by positivity : (2 : ℝ) * r ≠ 0))).div hb
      (az8 g r).ne'
  have w22 : Qf ℝ ∞ (deriv (chB g)) r :=
    dUj.derivWithin (by simp)
  have hC : Qf ℝ ∞ (cTe g) r :=
    ((w22.div (contDiffAt_const.mul contDiffAt_id)
      (by positivity : (2 : ℝ) * r ≠ 0)).sub
        ((contDiffAt_const.mul dUj).mul hA)).div hb
          (az8 g r).ne'
  exact ⟨hA, hB, hC⟩
private theorem jQR {x : cZ} (hx : x ≠ 0) :
    HasFDerivAt (fun y : cZ => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
  convert! h using 1
  ext w
  simp [smul_eq_mul]
  ring
theorem w2S
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {x : cZ} (hx : x ≠ 0) (u v w : cZ) :
    fderiv ℝ (D.aeZ u v) x w =
      (deriv (bP5 g) ‖x‖ / ‖x‖ * inner ℝ x w) •
          (inner ℝ x u • v + inner ℝ x v • u) +
        bP5 g ‖x‖ •
          (inner ℝ w u • v + inner ℝ w v • u) +
        (deriv (cB6 g) ‖x‖ / ‖x‖ * inner ℝ x w * inner ℝ u v +
          deriv (cTe g) ‖x‖ / ‖x‖ *
            inner ℝ x w * inner ℝ x u * inner ℝ x v +
          cTe g ‖x‖ *
            (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v)) • x +
        (cB6 g ‖x‖ * inner ℝ u v +
          cTe g ‖x‖ * inner ℝ x u * inner ℝ x v) • w := by
  obtain ⟨hA, hB, hC⟩ := lRd g (norm_pos_iff.mpr hx)
  have hn := jQR hx
  have hda := ((hA.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt x hn
  have hdb := ((hB.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt x hn
  have hdc := ((hC.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt x hn
  have hu := (innerSL ℝ u).hasFDerivAt (x := x)
  have hv := (innerSL ℝ v).hasFDerivAt (x := x)
  have hd := (hda.smul ((hu.smul_const v).add (hv.smul_const u))).add
    (((hdb.mul_const (inner ℝ u v)).add ((hdc.mul hu).mul hv)).smul (hasFDerivAt_id x))
  have heq : D.aeZ u v =ᶠ[𝓝 x]
      (fun y => bP5 g ‖y‖ •
          (inner ℝ u y • v + inner ℝ v y • u) +
        (cB6 g ‖y‖ * inner ℝ u v +
          cTe g ‖y‖ * inner ℝ u y * inner ℝ v y) • y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have h := itz D nY hy u v
    simpa only [aO.aeZ, real_inner_comm y u,
      real_inner_comm y v] using h
  erw [heq.fderiv_eq, hd.fderiv]
  ext i
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.mul_apply, id_eq,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, innerSL_apply_apply,
    Function.comp_apply, PiLp.add_apply, PiLp.smul_apply, real_inner_comm u x,
    real_inner_comm v x, real_inner_comm u w, real_inner_comm v w]
  ring
end PoincareMT.lN.Uniqueness
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
local notation:max D ".laplacian_nonneg_of_isLocalMin" =>
  PoincareMT.aO.eIN D
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.Uniqueness
theorem w30
    (P : kD.{0}) {g₀ : k5}
    (G : ao0 g₀) {T B L : ℝ}
    (hT : 0 < T) (aFN : T < G.lifetime) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (f : ℝ → cZ → ℝ)
    (hcont : Qh (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hsmooth : ∀ t ∈ Ioc 0 T, ∀ x, Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t) x)
    (oC : ∀ x, 0 ≤ f 0 x)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, -B ≤ f t x)
    (alz : ∀ t ∈ Ioc 0 T, ∀ x, ∃ v : ℝ,
      HasDerivWithinAt (fun s => f s x) v (Icc 0 T) t ∧
        (G.flow.connection t).laplacian (f t) x + L * f t x ≤ v) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ f t x := by
  obtain ⟨C, hC, hsupp⟩ := pyw P G hT.le aFN
  let A := C + L
  have hA : 0 ≤ A := add_nonneg hC hL
  let μ := bAZ G (0 : cZ)
  have hμ (s : ℝ) (y : cZ) : 0 < μ s y := by
    dsimp [μ, bAZ]
    positivity
  have lRJ := pyx G hT aFN (0 : cZ)
  have bZ3 : Continuous (fun z : ℝ × cZ => Real.exp (A * z.1)) := by
    fun_prop
  have hε (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : t ∈ Icc 0 T) (x : cZ) :
      0 ≤ f t x + ε * Real.exp (A * t) * μ t x := by
    obtain ⟨S, hS, hxS, aJ2⟩ := pyy
      P G hT.le aFN (0 : cZ) x (A := B / ε) (by positivity)
    let w : ℝ → cZ → ℝ := fun s y =>
      f s y + ε * Real.exp (A * s) * μ s y
    have xeC (y : cZ) (_hy : y ∈ S) : 0 ≤ w 0 y := by
      exact add_nonneg (oC y) (mul_nonneg (by positivity) (hμ 0 y).le)
    have lRK (s : ℝ) (hs : s ∈ Icc 0 T) (y : cZ)
        (hy : y ∈ S \ interior S) : 0 ≤ w s y := by
      have hm := aJ2 s hs y hy.2
      have he : 1 ≤ Real.exp (A * s) := Real.one_le_exp_iff.mpr (mul_nonneg hA hs.1)
      have hmul := mul_le_mul_of_nonneg_left hm hε.le
      rw [mul_div_cancel₀ B hε.ne'] at hmul
      have w4K : ε * μ s y ≤ ε * Real.exp (A * s) * μ s y := by
        exact mul_le_mul_of_nonneg_right
          (by nlinarith : ε ≤ ε * Real.exp (A * s)) (hμ s y).le
      have nW := hbound s hs y
      change 0 ≤ f s y + ε * Real.exp (A * s) * μ s y
      linarith
    have b4L : Qh (Function.uncurry w) (Icc 0 T ×ˢ S) := by
      exact (hcont.add ((continuous_const.mul bZ3).continuousOn.mul lRJ)).mono
        (prod_mono Subset.rfl (subset_univ S))
    have gGr (s : ℝ) (hs : s ∈ Ioc 0 T) (y : cZ)
        (hy : y ∈ interior S) (hmin : ∀ z ∈ S, w s y ≤ w s z) (_hneg : w s y < 0)
        (δ : ℝ) (hδ : 0 < δ) :
        ∃ χ : ℝ → ℝ, ∃ v : ℝ,
          χ s = w s y ∧ (∀ᶠ r in 𝓝[Icc 0 s] s, w r y ≤ χ r) ∧
          HasDerivWithinAt χ v (Icc 0 s) s ∧ -(-L) * w s y - δ ≤ v := by
      let c := ε * Real.exp (A * s)
      have hc : 0 < c := mul_pos hε (Real.exp_pos _)
      obtain ⟨ψ, vμ, eqp, fmh, fc2, eaN, itL, lRu⟩ :=
        hsupp s ⟨hs.1.le, hs.2⟩ 0 y (δ / c) (by positivity)
      obtain ⟨vf, hfderiv, xeD⟩ := alz s hs y
      let χ : ℝ → cZ → ℝ := fun r z =>
        f r z + ε * Real.exp (A * r) * ψ r z
      have ayF : χ s y = w s y := by dsimp [χ, w]; rw [fmh]
      have fWz : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ (χ s) y :=
        (hsmooth s hs y).add (contMDiffAt_const.mul eqp)
      have hlocal : IsLocalMin (χ s) y := by
        filter_upwards [fc2, mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset]
          with z hz hzS
        calc
          χ s y = w s y := ayF
          _ ≤ w s z := hmin z hzS
          _ ≤ χ s z := add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hc.le)
      have ab7 := (G.flow.connection s).laplacian_nonneg_of_isLocalMin fWz hlocal
      have lOi : (G.flow.connection s).laplacian (χ s) y =
          (G.flow.connection s).laplacian (f s) y +
            c * (G.flow.connection s).laplacian (ψ s) y := by
        have lTE : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => c * ψ s z) y :=
          contMDiffAt_const.mul eqp
        rw [show χ s = fun z => f s z + c * ψ s z from rfl,
          pBi _ (hsmooth s hs y) lTE,
          aO.beZ]
      rw [lOi] at ab7
      have htime : ∀ᶠ r in 𝓝[Icc 0 s] s, w r y ≤ χ r y := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (eaN r hr) (by positivity))
      have cyD : HasDerivAt (fun r => ε * Real.exp (A * r)) (c * A) s := by
        convert! (((hasDerivAt_id s).const_mul A).exp.const_mul ε) using 1
        dsimp [c]
        ring
      have hderiv : HasDerivWithinAt (fun r => χ r y)
          (vf + c * (A * ψ s y + vμ)) (Icc 0 s) s := by
        convert! (hfderiv.mono (Icc_subset_Icc le_rfl hs.2)).add
          (cyD.mul itL).hasDerivWithinAt using 1
        ring
      refine ⟨fun r => χ r y, vf + c * (A * ψ s y + vμ), ayF, htime, hderiv, ?_⟩
      have c0C : c * (δ / c) = δ := mul_div_cancel₀ δ hc.ne'
      have abK := mul_le_mul_of_nonneg_left lRu hc.le
      rw [mul_sub, c0C] at abK
      rw [fmh]
      change -(-L) * (f s y + c * μ s y) - δ ≤ vf + c * (A * μ s y + vμ)
      dsimp only [A]
      change c * (-C * μ s y) - δ ≤
        c * (vμ - (G.flow.connection s).laplacian (ψ s) y) at abK
      nlinarith [xeD]
    exact M04.fMI hS hT w
      xeC lRK b4L gGr t ht x hxS
  intro t ht x
  by_contra hbad
  have hneg : f t x < 0 := lt_of_not_ge hbad
  let b := Real.exp (A * t) * μ t x
  have hb : 0 < b := mul_pos (Real.exp_pos _) (hμ t x)
  have hh := hε (-f t x / (2 * b))
    (div_pos (neg_pos.mpr hneg) (mul_pos zero_lt_two hb)) t ht x
  have heq : (-f t x / (2 * b)) * Real.exp (A * t) * μ t x = -f t x / 2 := by
    rw [mul_assoc]
    change (-f t x / (2 * b)) * b = -f t x / 2
    field_simp [hb.ne']
  rw [heq] at hh
  linarith
end PoincareMT.lN.Uniqueness
end
section
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
private abbrev Jet (n : ℕ) := E (3 * n)
private abbrev aXT (n : ℕ) := E n × E n
private abbrev Base (n : ℕ) := aW × E n
private abbrev Point (n : ℕ) := Base n × aXT n
local instance aeYQ {F : Type*}
    [Qe F] [Qg ℝ F] :
    Qe (F →L[ℝ] F →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYR {F : Type*}
    [Qe F] [Qg ℝ F] :
    Qg ℝ (F →L[ℝ] F →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeYS {n : ℕ} :
    Qe (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYT {n : ℕ} :
    Qg ℝ (E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeYU {n : ℕ} :
    Qe (aXT n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYV {n : ℕ} :
    Qg ℝ (aXT n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeYW {n : ℕ} :
    Qe (aXT n →L[ℝ] aXT n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYX {n : ℕ} :
    Qg ℝ (aXT n →L[ℝ] aXT n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def aVr {n : ℕ} (z : aW × Jet n) : Point n :=
  ((z.1, ajH (0 : Fin 3) z.2),
    (ajH (1 : Fin 3) z.2, ajH (2 : Fin 3) z.2))
def fEM {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n) : aXT n →L[ℝ] ℝ :=
  aZp g b alpha p.1 p.2
def fEN {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n) : E n →L[ℝ] ℝ :=
  bsB g b alpha p.1 p.2
def gnE {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n) :
    aXT (3 * n) →L[ℝ] aXT (3 * n) →L[ℝ] ℝ :=
  let p := aVr z
  dkr (k := 3) (fderiv ℝ (aZp g b alpha p.1) p.2)
def gnF {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n) :
    aXT (3 * n) →L[ℝ] ℝ :=
  let p := aVr z
  let A := fderiv ℝ (aZp g b alpha p.1) p.2
  ((fEM g b alpha p - A p.2).comp
    ((ajH (0 : Fin 3)).prodMap (ajH (0 : Fin 3)))) +
    ∑ k : Fin 2, (fderiv ℝ (fEM g b alpha) p
      ((EuclideanSpace.single k 1, ajH k.succ z.2), 0)).comp
        ((ajH k.succ).prodMap (ajH k.succ))
def gnG {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n) :
    aXT (3 * n) →L[ℝ] Jet n →L[ℝ] ℝ :=
  let p := aVr z
  ∑ k : Fin 2,
    ((ContinuousLinearMap.compL ℝ (Jet n) (E n) ℝ).flip (ajH k.succ)).comp
      ((fderiv ℝ (fEN g b alpha) p).comp
        ((ContinuousLinearMap.inr ℝ (Base n) (aXT n)).comp
          ((ajH k.succ).prodMap (ajH k.succ))))
def gnH {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n) :
    Jet n →L[ℝ] ℝ :=
  let p := aVr z
  (fEN g b alpha p).comp (ajH (0 : Fin 3)) +
    ∑ k : Fin 2, (fderiv ℝ (fEN g b alpha) p
      ((EuclideanSpace.single k 1, ajH k.succ z.2), 0)).comp (ajH k.succ)
def g9X {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n)
    (q : aXT (3 * n)) : aXT (3 * n) →L[ℝ] ℝ :=
  gnE g b alpha z q + gnF g b alpha z
def g9Y {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n)
    (q : aXT (3 * n)) : Jet n →L[ℝ] ℝ :=
  gnG g b alpha z q + gnH g b alpha z
theorem dxV {m : ℕ} (u : aW → E m) (x : aW) :
    ajH (0 : Fin 3) (a3Z u x) = u x := by
  ext a
  change a3Z u x (finProdFinEquiv ((0 : Fin 3), a)) = u x a
  dsimp only [a3Z]
  simp only [Equiv.symm_apply_apply, Fin.cases_zero]
theorem fEH {m : ℕ} (u : aW → E m) (k : Fin 2) (x : aW) :
    ajH k.succ (a3Z u x) = fderiv ℝ u x (EuclideanSpace.single k 1) := by
  ext a
  change a3Z u x (finProdFinEquiv (k.succ, a)) = _
  dsimp only [a3Z]
  simp only [Equiv.symm_apply_apply, Fin.cases_succ]
theorem faJ {m : ℕ}
    (V : Fin 2 → aW → E m) (H : Fin 2 → Fin 2 → aW → E m)
    (i : Fin 2) (x : aW) :
    ajH (0 : Fin 3) (bp6 V H i x) = V i x := by
  ext a
  change bp6 V H i x (finProdFinEquiv ((0 : Fin 3), a)) = V i x a
  dsimp only [bp6]
  simp only [Equiv.symm_apply_apply, Fin.cases_zero]
theorem faK {m : ℕ}
    (V : Fin 2 → aW → E m) (H : Fin 2 → Fin 2 → aW → E m)
    (i k : Fin 2) (x : aW) :
    ajH k.succ (bp6 V H i x) = H k i x := by
  ext a
  change bp6 V H i x (finProdFinEquiv (k.succ, a)) = H k i x a
  dsimp only [bp6]
  simp only [Equiv.symm_apply_apply, Fin.cases_succ]
theorem fEO
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) :
    Qf ℝ ∞ (fEM g b alpha) p ∧
      Qf ℝ ∞ (fEN g b alpha) p := by
  let G := g.c7 (chartAt (E n) b).symm
  let B (z : Point n) := (alG z.1.1)⁻¹ • bu3 (G z.1.2)
  let D (z : Point n) := jiA (fderiv ℝ G z.1.2)
  have aaY (x : aW) : 0 < alG x := by
    dsimp [alG]
    positivity
  have hls : ContDiff ℝ ∞ alG := by
    unfold alG
    exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (fun x => by positivity)
  have hG : ContDiffOn ℝ ∞ G (extChartAt (𝓡 n) b).target := g.apf b
  have hDG : ContDiffOn ℝ ∞ (fderiv ℝ G) (extChartAt (𝓡 n) b).target :=
    hG.fderiv_of_isOpen (isOpen_extChartAt_target b) (by simp)
  have ckz := (nWe hG).contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hy)
  have sUE := (nWf hDG).contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hy)
  have hB : Qf ℝ ∞ B p :=
    ((hls.contDiffAt.inv (aaY p.1.1).ne').comp p contDiffAt_fst.fst).smul
      (ckz.comp p contDiffAt_fst.snd)
  have hD : Qf ℝ ∞ D p := sUE.comp p contDiffAt_fst.snd
  obtain ⟨kappa, _, aaS, _, _, _, d7⟩ := cOI g b
    (K := {p.1.2}) isCompact_singleton (by simpa only [singleton_subset_iff] using hy)
  have hnonneg (v : E n) : 0 ≤ G p.1.2 v v :=
    (mul_nonneg aaS.le (sq_nonneg _)).trans (d7 p.1.2 (mem_singleton _) v)
  have hpos : 0 < 1 + B p p.2 p.2 := by
    change 0 < 1 + (alG p.1.1)⁻¹ *
      (G p.1.2 p.2.1 p.2.1 + G p.1.2 p.2.2 p.2.2)
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (inv_nonneg.mpr (aaY p.1.1).le) (add_nonneg (hnonneg _) (hnonneg _)))
  have hbase : ContDiffAt ℝ ∞ (fun z : Point n => 1 + B z z.2 z.2) p := by fun_prop
  have aiL := hbase.rpow_const_of_ne (p := alpha - 1) hpos.ne'
  refine ⟨?_, ?_⟩
  · exact (hls.contDiffAt.comp p (by fun_prop)).smul
      ((contDiffAt_const.mul aiL).smul (hB.clm_apply (by fun_prop)))
  · exact (contDiffAt_const.mul aiL).smul
      ((hD.clm_apply (by fun_prop)).clm_apply (by fun_prop))
theorem en5 {n : ℕ} : ContDiff ℝ ∞ (@aVr n) := by
  unfold aVr
  fun_prop
theorem sUF
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n)
    (hy : ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target) :
    Qf ℝ ∞ (fun w : aW × Jet n =>
      fderiv ℝ (aZp g b alpha (aVr w).1)
        (aVr w).2) z := by
  apply ContDiffAt.fderiv (f := fun w =>
    aZp g b alpha (aVr w).1)
    (g := fun w => (aVr w).2)
  · have hF := (fEO g b alpha (aVr z) hy).1
    exact hF.comp (z, (aVr z).2)
      ((en5.contDiffAt.comp _ contDiffAt_fst).fst.prodMk contDiffAt_snd)
  · exact en5.contDiffAt.snd
  · simp
theorem nWY {k m : ℕ} :
    ContDiff ℝ ∞ (@dkr k m) := by
  classical
  let L : (aXT m →L[ℝ] aXT m →L[ℝ] ℝ) →ₗ[ℝ]
      (aXT (k * m) →L[ℝ] aXT (k * m) →L[ℝ] ℝ) := {
    toFun := dkr
    map_add' := by
      intro A B
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      simp [dkr, ContinuousLinearMap.bilinearComp_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      simp [dkr, ContinuousLinearMap.bilinearComp_apply, Finset.mul_sum]
  }
  exact L.toContinuousLinearMap.contDiff
theorem nWW
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (z : aW × Jet n)
    (hy : ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target) :
    Qf ℝ ∞ (gnE g b alpha) z ∧
      Qf ℝ ∞ (gnF g b alpha) z ∧
      Qf ℝ ∞ (gnG g b alpha) z ∧
      Qf ℝ ∞ (gnH g b alpha) z := by
  classical
  have hp := (@en5 n).contDiffAt (x := z)
  have hO := fEO g b alpha (aVr z) hy
  have hF := hO.1.comp z hp
  have hB := hO.2.comp z hp
  have hDF := (hO.1.fderiv_right (m := ∞) (by simp)).comp z hp
  have hDB := (hO.2.fderiv_right (m := ∞) (by simp)).comp z hp
  have hA := sUF g b alpha z hy
  refine ⟨nWY.contDiffAt.comp z hA, ?_, ?_, ?_⟩
  · unfold gnF
    dsimp only
    apply ContDiffAt.add
    · exact (hF.sub (hA.clm_apply hp.snd)).clm_comp contDiffAt_const
    · apply ContDiffAt.sum
      intro k _
      exact (hDF.clm_apply
        ((contDiffAt_const.prodMk ((ajH k.succ).contDiff.contDiffAt.comp z
          contDiffAt_snd)).prodMk
          contDiffAt_const)).clm_comp contDiffAt_const
  · unfold gnG
    dsimp only
    apply ContDiffAt.sum
    intro k _
    exact contDiffAt_const.clm_comp (hDB.clm_comp contDiffAt_const)
  · unfold gnH
    dsimp only
    apply ContDiffAt.add
    · exact hB.clm_comp contDiffAt_const
    · apply ContDiffAt.sum
      intro k _
      exact (hDB.clm_apply
        ((contDiffAt_const.prodMk ((ajH k.succ).contDiff.contDiffAt.comp z
          contDiffAt_snd)).prodMk
          contDiffAt_const)).clm_comp contDiffAt_const
def cYy
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) : a8P (3 * n) where
  principal := gnE g b alpha
  be5 := gnF g b alpha
  boe := gnG g b alpha
  bB6 := gnH g b alpha
theorem g9Q {k m : ℕ} (j l : Fin k) (a : Fin m) :
    ajH j (EuclideanSpace.single (finProdFinEquiv (l, a)) 1) =
      if j = l then EuclideanSpace.single a 1 else 0 := by
  classical
  ext c
  change EuclideanSpace.single (finProdFinEquiv (l, a)) (1 : ℝ)
    (finProdFinEquiv (j, c)) = _
  by_cases hj : j = l
  · subst j
    simp [finProdFinEquiv.injective.eq_iff]
  · simp [hj, finProdFinEquiv.injective.eq_iff]
theorem gny {k m : ℕ} (j l : Fin k) (a : Fin m) (i : Fin 2) :
    ((ajH j).prodMap (ajH j)) (aVq (finProdFinEquiv (l, a)) i) =
      if j = l then aVq a i else 0 := by
  classical
  by_cases hi : i = 0 <;> by_cases hj : j = l <;>
    simp [aVq, hi, hj, g9Q]
theorem sUy {n : ℕ} (z w : aW × Jet n) :
    fderiv ℝ (@aVr n) z w = aVr w := by
  let P := ContinuousLinearMap.snd ℝ aW (Jet n)
  let L : (aW × Jet n) →L[ℝ] Point n :=
    ((ContinuousLinearMap.fst ℝ aW (Jet n)).prod
      ((ajH (0 : Fin 3)).comp P)).prod
        (((ajH (1 : Fin 3)).comp P).prod ((ajH (2 : Fin 3)).comp P))
  change fderiv ℝ L z w = L w
  rw [L.fderiv]
theorem sUA
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW × Jet n) (q : aXT (3 * n))
    (hq : ((ajH (0 : Fin 3)).prodMap (ajH (0 : Fin 3))) q =
      (aVr z).2) (a : Fin n) (i : Fin 2) :
    g9X g b alpha z q (aVq (finProdFinEquiv ((0 : Fin 3), a)) i) =
      fEM g b alpha (aVr z) (aVq a i) := by
  classical
  simp only [g9X, gnE, dkr,
    sum_apply, ContinuousLinearMap.bilinearComp_apply, add_apply, sub_apply,
    gnF, ContinuousLinearMap.comp_apply, gny]
  simp only [Fin.sum_univ_succ, Fin.succ_ne_zero, ↓reduceIte, map_zero, hq]
  ring
theorem sUB
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW × Jet n) (q : aXT (3 * n)) (a : Fin n) :
    g9Y g b alpha z q (EuclideanSpace.single (finProdFinEquiv
      ((0 : Fin 3), a)) 1) =
      fEN g b alpha (aVr z) (EuclideanSpace.single a 1) := by
  classical
  simp [g9Y, gnG, gnH,
    g9Q, ContinuousLinearMap.compL_apply]
theorem sUG
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) (v : aXT n) :
    fderiv ℝ (fEM g b alpha) p (0, v) =
      fderiv ℝ (aZp g b alpha p.1) p.2 v := by
  have hF := (fEO g b alpha p hy).1.differentiableAt (by simp)
  have hi : HasFDerivAt (fun q : aXT n => (p.1, q))
      (ContinuousLinearMap.inr ℝ (Base n) (aXT n)) p.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd := hF.hasFDerivAt.comp p.2 hi
  have he := hd.fderiv
  exact (congrArg (fun L => L v) he).symm
theorem sUC
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW × Jet n) (q : aXT (3 * n))
    (hy : ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target)
    (k : Fin 2) (a : Fin n) (i : Fin 2) :
    g9X g b alpha z q (aVq (finProdFinEquiv (k.succ, a)) i) =
      fderiv ℝ (fEM g b alpha) (aVr z)
        ((EuclideanSpace.single k 1, ajH k.succ z.2),
          ((ajH k.succ).prodMap (ajH k.succ)) q) (aVq a i) := by
  classical
  have hsum : ((EuclideanSpace.single k (1 : ℝ), ajH k.succ z.2),
      ((ajH k.succ).prodMap (ajH k.succ)) q) =
      ((0 : Base n), ((ajH k.succ).prodMap (ajH k.succ)) q) +
        ((EuclideanSpace.single k (1 : ℝ), ajH k.succ z.2), (0 : aXT n)) := by simp
  rw [hsum, map_add, add_apply,
    sUG g b alpha _ hy]
  fin_cases k <;> simp [g9X, gnE, dkr,
    gnF, ContinuousLinearMap.bilinearComp_apply,
    gny, Fin.sum_univ_succ]
theorem sUD
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW × Jet n) (q : aXT (3 * n)) (k : Fin 2) (a : Fin n) :
    g9Y g b alpha z q (EuclideanSpace.single (finProdFinEquiv (k.succ, a)) 1) =
      fderiv ℝ (fEN g b alpha) (aVr z)
        ((EuclideanSpace.single k 1, ajH k.succ z.2),
          ((ajH k.succ).prodMap (ajH k.succ)) q) (EuclideanSpace.single a 1) := by
  classical
  have hsum : ((EuclideanSpace.single k (1 : ℝ), ajH k.succ z.2),
      ((ajH k.succ).prodMap (ajH k.succ)) q) =
      ((0 : Base n), ((ajH k.succ).prodMap (ajH k.succ)) q) +
        ((EuclideanSpace.single k (1 : ℝ), ajH k.succ z.2), (0 : aXT n)) := by simp
  rw [hsum, map_add, add_apply]
  fin_cases k <;> simp [g9Y, gnG,
    gnH, g9Q, ContinuousLinearMap.compL_apply]
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal Manifold
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
def bB5 {n : ℕ} : Qa ℝ (Fin ((2 + n) + (n + n))) ≃L[ℝ]
    ((aW × Qa ℝ (Fin n)) ×
      (Qa ℝ (Fin n) × Qa ℝ (Fin n))) :=
  EuclideanSpace.finAddEquivProd.trans
    (EuclideanSpace.finAddEquivProd.prodCongr EuclideanSpace.finAddEquivProd)
def crl {n : ℕ} (u : aW → Qa ℝ (Fin n))
    (V : Fin 2 → aW → Qa ℝ (Fin n))
    (x : aW) : Qa ℝ (Fin ((2 + n) + (n + n))) :=
  bB5.symm ((x, u x), (V 0 x, V 1 x))
def c7W {n : ℕ}
    (V : Fin 2 → aW → Qa ℝ (Fin n))
    (H : Fin 2 → Fin 2 → aW → Qa ℝ (Fin n))
    (i : Fin 2) (x : aW) : Qa ℝ (Fin ((2 + n) + (n + n))) :=
  bB5.symm ((EuclideanSpace.single i 1, V i x), (H 0 i x, H 1 i x))
theorem bB4.nWS {n : ℕ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {a : aW} {R : ℝ}
    (G : bB4 u V a R) :
    MemLp (crl u V) 4 (volume.restrict (Metric.ball a G.radius)) ∧
      (∀ i, MemLp (c7W V G.k8 i) 2
        (volume.restrict (Metric.ball a G.radius))) ∧
      ∀ i b, aaK i (fun x => c7W V G.k8 i x b)
        (fun x => crl u V x b) (Metric.ball a G.radius) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball a G.radius)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a G.radius) < ⊤)⟩
  have hV4 (i : Fin 2) : MemLp (V i) 4 (volume.restrict (Metric.ball a G.radius)) := by
    simpa using G.bgN 4 (by norm_num) i
  have hV2 (i : Fin 2) : MemLp (V i) 2 (volume.restrict (Metric.ball a G.radius)) := by
    simpa using G.bgN 2 (by norm_num) i
  refine ⟨?_, ?_, ?_⟩
  · exact bB5.symm.toContinuousLinearMap.comp_memLp'
      (memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr
        ⟨bxA continuousOn_id, bxA G.a8N⟩,
        memLp_prod_iff.mpr ⟨hV4 0, hV4 1⟩⟩)
  · intro i
    exact bB5.symm.toContinuousLinearMap.comp_memLp'
      (memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨memLp_const _, hV2 i⟩,
        memLp_prod_iff.mpr ⟨G.k8_memLp 0 i, G.k8_memLp 1 i⟩⟩)
  · intro i b
    have he (x : aW) : crl u V x =
        EuclideanSpace.finAddEquivProd.symm
          (EuclideanSpace.finAddEquivProd.symm (x, u x),
            EuclideanSpace.finAddEquivProd.symm (V 0 x, V 1 x)) := rfl
    have heW (x : aW) : c7W V G.k8 i x =
        EuclideanSpace.finAddEquivProd.symm
          (EuclideanSpace.finAddEquivProd.symm (EuclideanSpace.single i 1, V i x),
            EuclideanSpace.finAddEquivProd.symm (G.k8 0 i x, G.k8 1 i x)) := rfl
    cases b using Fin.addCases with
    | left k =>
      simp only [he, heW, jhr]
      cases k using Fin.addCases with
      | left j =>
        simp only [jhr]
        have ht := aaK.of_contDiff (i := i)
          (Ω := Metric.ball a G.radius) Metric.isOpen_ball
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff : ContDiff ℝ 1 _)
        simpa only [aaK, ContinuousLinearMap.fderiv, PiLp.proj_apply] using ht
      | right j =>
        simpa only [jhs] using G.aUg i j
    | right k =>
      simp only [he, heW, jhs]
      cases k using Fin.addCases with
      | left j =>
        simpa only [jhr] using G.dxU 0 i j
      | right j =>
        simpa only [jhs] using G.dxU 1 i j
local instance {E : Type*} [Qe E] [Qg ℝ E] :
    Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qe E] [Qg ℝ E] :
    Qg ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem sUQ
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : alpha ≤ 3 / 2)
    {K : Set (aW × Qa ℝ (Fin n))} (hK : IsCompact K)
    (hKt : ∀ x ∈ K, x.2 ∈ (extChartAt (𝓡 n) b).target)
    (w : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    ∃ (F : Qa ℝ (Fin ((2 + n) + (n + n))) → ℝ) (C : ℝ),
      ContDiff ℝ 1 F ∧ 0 < C ∧
      (∀ z, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖ ^ 2)) ∧
      ∀ x ∈ K, ∀ q : Qa ℝ (Fin n) × Qa ℝ (Fin n),
        F =ᶠ[𝓝 (bB5.symm (x, q))] fun z =>
          aZp g b alpha (bB5 z).1 (bB5 z).2 w := by
  let E := Qa ℝ (Fin n)
  let P := Qa ℝ (Fin (2 + n))
  let Q := Qa ℝ (Fin (n + n))
  let ep : P ≃L[ℝ] aW × E := EuclideanSpace.finAddEquivProd
  let eq : Q ≃L[ℝ] E × E := EuclideanSpace.finAddEquivProd
  let ee : Qa ℝ (Fin ((2 + n) + (n + n))) ≃L[ℝ] P × Q :=
    EuclideanSpace.finAddEquivProd
  let metric := g.c7 (chartAt E b).symm
  let O : Set P := ep ⁻¹' (univ ×ˢ (extChartAt (𝓡 n) b).target)
  let B : P → Q →L[ℝ] Q →L[ℝ] ℝ := fun z =>
    ((alG (ep z).1)⁻¹ • bu3 (metric (ep z).2)).bilinearComp
      eq.toContinuousLinearMap eq.toContinuousLinearMap
  let l : P → ℝ := fun z => alG (ep z).1
  have hO : IsOpen O := (isOpen_univ.prod (isOpen_extChartAt_target b)).preimage ep.continuous
  have bsA (z : P) : 0 < l z := by dsimp [l, alG]; positivity
  have hl : ContDiff ℝ 1 l := by
    have aeV : ContDiff ℝ 1 alG := by
      unfold alG
      exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
        (fun z => by positivity)
    exact aeV.comp (contDiff_fst.comp ep.contDiff)
  have d7 : ContDiffOn ℝ 1 (fun z : P => metric (ep z).2) O :=
    (g.apf b).of_le (by simp) |>.comp
      (contDiff_snd.comp ep.contDiff).contDiffOn (fun _ hz => hz.2)
  have hB : ContDiffOn ℝ 1 B O := by
    apply contDiffOn_clm_apply.mpr
    intro q
    apply contDiffOn_clm_apply.mpr
    intro r
    change ContDiffOn ℝ 1 (fun z => (l z)⁻¹ *
      (metric (ep z).2 (eq q).1 (eq r).1 + metric (ep z).2 (eq q).2 (eq r).2)) O
    exact (hl.inv (fun z => (bsA z).ne')).contDiffOn.mul
      (((d7.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
        ((d7.clm_apply contDiffOn_const).clm_apply contDiffOn_const))
  have am1 (z : P) (hz : z ∈ O) (q : Q) (hq : q ≠ 0) : 0 < B z q q := by
    obtain ⟨k, _, hk, _, _, _, d7⟩ := cOI g b
      (isCompact_singleton (x := (ep z).2)) (singleton_subset_iff.mpr hz.2)
    have hp := gnl (metric (ep z).2) hk.le
      (d7 _ (mem_singleton _)) (eq q)
    have hq' : eq q ≠ 0 := fun he => hq (eq.injective (by simpa using he))
    have hpos : 0 < bu3 (metric (ep z).2) (eq q) (eq q) :=
      (mul_pos hk (sq_pos_of_pos (norm_pos_iff.mpr hq'))).trans_le hp
    exact mul_pos (inv_pos.mpr (bsA z)) hpos
  obtain ⟨A, C, hA, hC, hDA, he⟩ := sUx hO
    (hK.image ep.symm.continuous) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_univ _, by simpa only [ep.apply_symm_apply] using hKt x hx⟩)
    B (fun _ => 1) l ha hB contDiffOn_const hl.contDiffOn
    (fun _ _ => zero_lt_one) am1
  let L : (Q →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (eq.symm w)
  let F := L ∘ A ∘ ee
  obtain ⟨D, hD, hDb⟩ := nWQ hA hC hDA ee.toContinuousLinearMap
  have hAe : ContDiff ℝ 1 (A ∘ ee) := hA.comp ee.contDiff
  refine ⟨F, D * (‖L‖ + 1), L.contDiff.comp hAe, by positivity, ?_, ?_⟩
  · intro z
    change ‖fderiv ℝ (L ∘ (A ∘ ee)) z‖ ≤ _
    rw [fderiv_comp z L.differentiableAt (hAe.differentiable (by norm_num) z), L.fderiv]
    calc
      _ ≤ ‖L‖ * ‖fderiv ℝ (A ∘ ee) z‖ := opNorm_comp_le _ _
      _ ≤ ‖L‖ * (D * (1 + ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left (hDb z) (norm_nonneg L)
      _ ≤ _ := by nlinarith [mul_nonneg hD.le (sq_nonneg ‖z‖)]
  · intro x hx q
    have hpoint : ee (bB5.symm (x, q)) = (ep.symm x, eq.symm q) :=
      ee.apply_symm_apply _
    have ht : Tendsto ee (𝓝 (bB5.symm (x, q))) (𝓝 (ep.symm x, eq.symm q)) := by
      simpa only [hpoint] using
        (ee.continuous.continuousAt.tendsto (x := bB5.symm (x, q)))
    have hc := (he (ep.symm x) (mem_image_of_mem _ hx) (eq.symm q)).comp_tendsto
      ht
    filter_upwards [hc] with z hz
    simp only [Function.comp_apply] at hz
    change L (A (ee z)) = _
    rw [hz]
    change l (ee z).1 * (2 * alpha *
      (1 + B (ee z).1 (ee z).2 (ee z).2) ^ (alpha - 1) *
        B (ee z).1 (ee z).2 (eq.symm w)) = _
    simp only [B, bilinearComp_apply]
    have hw : eq.toContinuousLinearMap (eq.symm w) = w := eq.apply_symm_apply w
    rw [hw]
    rfl
def d3T
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (a : Fin n) (i : Fin 2)
    (z : Qa ℝ (Fin ((2 + n) + (n + n)))) : ℝ :=
  aZp g b alpha (bB5 z).1 (bB5 z).2
    (if i = 0 then (EuclideanSpace.single a 1, 0) else (0, EuclideanSpace.single a 1))
theorem aRJ.sUR
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (a : Fin n) (i : Fin 2) (x : aW) :
    d3T g b alpha a i (crl u V x) = S.asX a i x := by
  unfold d3T crl
  rw [bB5.apply_symm_apply, kM5]
  fin_cases i <;> simp [aRJ.asX, Fin.sum_univ_two]
theorem bB4.nW4
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (S : aRJ g b alpha u V center R)
    (ha : alpha ≤ 3 / 2) (a : Fin n) (k i : Fin 2) :
    IntegrableOn (fun x => fderiv ℝ (d3T g b alpha a k) (crl u V x)
      (c7W V G.k8 i x)) (Metric.ball center (G.radius / 2)) ∧
      aaK i
        (fun x => fderiv ℝ (d3T g b alpha a k) (crl u V x)
          (c7W V G.k8 i x)) (S.asX a k)
        (Metric.ball center (G.radius / 2)) := by
  let K := (fun x => (x, u x)) '' Metric.closedBall center G.radius
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (continuousOn_id.prodMk G.a8N)
  have hKt : ∀ x ∈ K, x.2 ∈ (extChartAt (𝓡 n) b).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact S.b9b (Metric.closedBall_subset_closedBall G.bgR.le hx)
  obtain ⟨F, C, hF, hC, hb, he⟩ := sUQ g b ha hK hKt
    (if k = 0 then (EuclideanSpace.single a 1, 0) else (0, EuclideanSpace.single a 1))
  have heq (x : aW) (hx : x ∈ Metric.closedBall center G.radius) :
      F =ᶠ[𝓝 (crl u V x)] d3T g b alpha a k :=
    he (x, u x) (mem_image_of_mem _ hx) (V 0 x, V 1 x)
  obtain ⟨hJ, hW, hw⟩ := G.nWS
  have hr : 0 < G.radius / 2 := by linarith [G.radius_pos]
  have hrR : G.radius / 2 < G.radius := by linarith [G.radius_pos]
  have hsub := Metric.ball_subset_ball (x := center) hrR.le
  let : IsFiniteMeasure (volume.restrict (Metric.ball center G.radius)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball center G.radius) < ⊤)⟩
  have hi := (nWT hJ (hW i) hF hC hb).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hd := gmB hr hrR hJ hW hw hF hC hb i
  have hg : (fun x => fderiv ℝ F (crl u V x) (c7W V G.k8 i x))
      =ᵐ[volume.restrict (Metric.ball center (G.radius / 2))]
        fun x => fderiv ℝ (d3T g b alpha a k) (crl u V x)
          (c7W V G.k8 i x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [(heq x (Metric.ball_subset_closedBall (hsub hx))).fderiv_eq]
  refine ⟨hi.congr hg, gmC hd ?_ hg.symm⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [← S.sUR a k x]
  exact (heq x (Metric.ball_subset_closedBall (hsub hx))).self_of_nhds.symm
theorem bB4.sTB
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (G : bB4 u V center R) (S : aRJ g b alpha u V center R)
    (ha : 1 ≤ alpha) (ha' : alpha ≤ 3 / 2) :
    ∀ᵐ x ∂volume.restrict (Metric.ball center (G.radius / 2)), ∀ a : Fin n,
      (∑ i : Fin 2, fderiv ℝ (d3T g b alpha a i) (crl u V x)
        (c7W V G.k8 i x)) + S.bHV a x = 0 := by
  let r := G.radius / 2
  have hrR : r ≤ R := (half_le_self G.radius_pos.le).trans G.bgR.le
  have hsub := Metric.ball_subset_ball (x := center) hrR
  let : IsFiniteMeasure (volume.restrict (Metric.ball center R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball center R) < ⊤)⟩
  obtain ⟨aqc, hsource⟩ := S.jiD ha
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * alpha / (2 * alpha - 1)) := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by linarith : 0 < 2 * alpha - 1)).mpr
    linarith
  rw [ae_all_iff]
  intro a
  apply nWU Metric.isOpen_ball
    (fun i => ((aqc a i).integrable hp).mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun i => (G.nW4 S ha' a i i).1)
    ((hsource a).mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun i => (G.nW4 S ha' a i i).2)
  intro phi jw hc hs
  have heq := S.gnp ha a jw hc (hs.trans hsub)
  have hD (x : aW) (hx : x ∉ Metric.ball center r) (i : Fin 2) :
      fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
      (fun h => hx (hs (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h)))
  have hp0 (x : aW) (hx : x ∉ Metric.ball center r) : phi x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  rwa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hsub
      (fun x hx => by simp only [hD x hx.2, mul_zero, Finset.sum_const_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hsub
      (fun x hx => by rw [hp0 x hx.2, mul_zero])] at heq
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
theorem nTC : Function.Involutive dxF := by
  intro p
  apply Subtype.ext
  exact (ℝ ∙ aF6.val)ᗮ.reflection_reflection p.val
theorem kLp : aeJ 0 = -aF6 := by
  let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
  apply Subtype.ext
  simp [aeJ, arU, stereographic'_symm_apply]
theorem kLq : dxF aF6 = -aF6 := by
  apply Subtype.ext
  exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
private theorem sKR (z : aW) : aeJ z ≠ aF6 := by
  have h : aeJ z ∈ arU.source :=
    arU.map_target (by simp [arU])
  simpa only [arU, stereographic'_source, mem_compl_iff, mem_singleton_iff] using h
def dxG {M : Type u} (f : aW → M) (p : M) : aZ → M :=
  fun x => if x = aF6 then p else f (arU x)
theorem g8U {M : Type u} (f : aW → M) (p : M) :
    dxG f p ∘ aeJ = f := by
  funext z
  simp only [Function.comp_apply, dxG, if_neg (sKR z)]
  exact congrArg f (arU.right_inv (by simp [arU]))
theorem sKS {M : Type u} (f : aW → M) (p : M) :
    dxG f p ∘ (dxF ∘ aeJ) =
      Function.update (f ∘ bj9) 0 p := by
  funext z
  by_cases hz : z = 0
  · subst z
    have hzero : dxF (aeJ 0) = aF6 := by
      rw [kLp, ← kLq]
      exact nTC _
    simp [Function.comp_apply, hzero, dxG]
  · have g8V : dxF (aeJ z) =
        aeJ (bj9 z) := by
      have hi : bj9 z = (4 / ‖z‖ ^ 2) • z := by
        norm_num [bj9, EuclideanGeometry.inversion, div_pow]
      rw [hi]
      exact nTD hz
    rw [Function.comp_apply, Function.comp_apply, g8V,
      Function.update_of_ne hz]
    exact congrFun (g8U f p) (bj9 z)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
omit [Qd (𝓡 n) ∞ M] in
theorem sKT (f : aW → M) (p : M)
    (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (hzero : Qi (𝓡 2) (𝓡 n) ∞
      (Function.update (f ∘ bj9) 0 p) 0) :
    ContMDiff (𝓡 2) (𝓡 n) ∞ (dxG f p) := by
  have lC {x : aZ} (hx : x ∈ arU.source) :
      Qi (𝓡 2) (𝓡 2) ∞ arU x := by
    have hh : ContMDiffOn (𝓡 2) (𝓡 2) ∞ arU arU.source := by
      rw [cOB]
      exact contMDiffOn_chart
    exact hh.contMDiffAt (arU.open_source.mem_nhds hx)
  intro x
  by_cases hx : x = aF6
  · subst x
    let Q := arU ∘ dxF
    have hQ0 : Q aF6 = 0 := by
      change arU (dxF aF6) = 0
      rw [kLq, ← kLp]
      exact arU.right_inv (by simp [arU])
    have hsource : dxF aF6 ∈ arU.source := by
      rw [kLq, ← kLp]
      exact arU.symm.map_source (by simp [arU])
    have hQ : Qi (𝓡 2) (𝓡 2) ∞ Q aF6 :=
      (lC hsource).comp _ (kLr _)
    have hzQ : Qi (𝓡 2) (𝓡 n) ∞
        (Function.update (f ∘ bj9) 0 p) (Q aF6) := by
      rwa [hQ0]
    have h := hzQ.comp aF6 hQ
    apply h.congr_of_eventuallyEq
    filter_upwards [kLr.continuous.continuousAt
      (arU.open_source.mem_nhds hsource)] with x hxs
    change dxG f p x = Function.update (f ∘ bj9) 0 p (Q x)
    rw [← congrFun (sKS f p) (Q x)]
    change dxG f p x =
      dxG f p (dxF (aeJ (Q x)))
    have hi : aeJ (Q x) = dxF x :=
      arU.left_inv hxs
    rw [hi, nTC]
  · have hxs : x ∈ arU.source := by simpa [arU] using hx
    apply ((hf _).comp x (lC hxs)).congr_of_eventuallyEq
    filter_upwards [arU.open_source.mem_nhds hxs] with y hy
    have hyp : y ≠ aF6 := by simpa [arU] using hy
    simp only [dxG, if_neg hyp, Function.comp_apply]
theorem sKU (g : RiemannianMetric n M) (f : aW → M) (p : M) :
    aOV g (dxG f p) = ∫ z, agl g f z := by
  simp only [aOV, bBX, g8U]
theorem sKV (g : RiemannianMetric n M) (f : aW → M) (p : M)
    (hh : enL g f) : ceB g (dxG f p) := by
  intro q z hz
  have hv := congrFun (g8U f p) z
  change dxG f p (aeJ z) = f z at hv
  rw [hv] at hz
  have h := hh q z hz
  simpa only [g8U, Fin.sum_univ_two] using h
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem nTI
    (g : RiemannianMetric n M)
    (regular : fDZ g)
    (equation : ∀ (p : M) (u : aW → E) (V : Fin 2 → aW → E)
      (center : aW) (radius : ℝ),
      aRJ g p 1 u V center radius → ContDiffAt ℝ ∞ u center →
      ∑ i : Fin 2, aco
        (aaZ (g.c7 (extChartAt (𝓡 n) p).symm)) u
        (fun y => fderiv ℝ u y (b i)) (b i) center = 0)
    {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d)) (f : C(aW, M))
    (aaj : ∀ a : aW,
      ∃ (p : M) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (R : ℝ), 0 < R ∧
        (∀ z ∈ Metric.closedBall a R, f z ∈ (extChartAt (𝓡 n) p).source ∧
          (fun q => L (e q)) =ᶠ[𝓝 (f z)] extChartAt (𝓡 n) p) ∧
        let u := fun z => L (e (f z))
        aRJ g p 1 u (fun i z => fderiv ℝ u z (b i)) a R) :
    ContMDiff (𝓡 2) (𝓡 n) ∞ f ∧ enL g f := by
  have hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f := by
    intro a
    obtain ⟨p, L, R, hR, lC, S⟩ := aaj a
    let u := fun z => L (e (f z))
    have hc := lC a (Metric.mem_closedBall_self hR.le)
    have hu : ContDiffAt ℝ ∞ u a := regular p u _ a R S
    have hvalue : u a = (extChartAt (𝓡 n) p) (f a) := hc.2.self_of_nhds
    have hi : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm (u a) := by
      rw [hvalue]
      exact (contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds ((extChartAt (𝓡 n) p).map_source hc.1))
    apply (hi.comp a (contMDiffAt_iff_contDiffAt.mpr hu)).congr_of_eventuallyEq
    filter_upwards [hc.2.comp_tendsto f.continuous.continuousAt,
      f.continuous.continuousAt ((isOpen_extChartAt_source p).mem_nhds hc.1)] with z hz hzs
    change L (e (f z)) = (extChartAt (𝓡 n) p) (f z) at hz
    change f z = (extChartAt (𝓡 n) p).symm (u z)
    rw [show u z = (extChartAt (𝓡 n) p) (f z) from hz,
      (extChartAt (𝓡 n) p).left_inv hzs]
  refine ⟨hf, ?_⟩
  intro q a hq
  obtain ⟨p, L, R, hR, lC, S⟩ := aaj a
  let u := fun z => L (e (f z))
  have hc := lC a (Metric.mem_closedBall_self hR.le)
  have hu : ContDiffAt ℝ ∞ u a := regular p u _ a R S
  have he := equation p u _ a R S hu
  have hg : u =ᶠ[𝓝 a] extChartAt (𝓡 n) p ∘ f :=
    hc.2.comp_tendsto f.continuous.continuousAt
  have hcol (i : Fin 2) : (fun y => fderiv ℝ u y (b i)) =ᶠ[𝓝 a]
      (fun y => fderiv ℝ (extChartAt (𝓡 n) p ∘ f) y (b i)) := by
    filter_upwards [hg.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  apply sK1 g f hf p q a hc.1 hq
  change (∑ i : Fin 2, aco
    (aaZ (g.c7 (extChartAt (𝓡 n) p).symm))
    (extChartAt (𝓡 n) p ∘ f)
    (fun y => fderiv ℝ (extChartAt (𝓡 n) p ∘ f) y (b i)) (b i) a) = 0
  have hterm (i : Fin 2) := e98
    (aaZ (g.c7 (extChartAt (𝓡 n) p).symm))
    (fun y => fderiv ℝ u y (b i)) hg (b i)
  simp_rw [hterm, b4D _ _ (hcol _)] at he
  exact he
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8 aRH
  Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeXF : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXG : Qg ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXH :
    Qe (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXI :
    Qg ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem sL7
    {g : RiemannianMetric n M} {p : M} {u : aW → E}
    {V : Fin 2 → aW → E} {center : aW} {R r alpha : ℝ}
    (S : aRJ g p alpha u V center R) (ha : 1 ≤ alpha)
    (hsub : Metric.ball center r ⊆ Metric.ball center R)
    (hu : ∀ z ∈ Metric.closedBall center r, Qf ℝ 2 u z) :
    ∀ i, V i =ᵐ[volume.restrict (Metric.ball center r)]
      fun z => fderiv ℝ u z (e i) := by
  let O := Metric.ball center r
  let mu := volume.restrict O
  let : IsFiniteMeasure (volume.restrict (Metric.ball center R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hq : 1 ≤ ENNReal.ofReal (2 * alpha) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hD (i : Fin 2) : Qh (fun z => fderiv ℝ u z (e i))
      (Metric.closedBall center r) := by
    intro z hz
    exact (((hu z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have huc : ContDiffOn ℝ 1 u O := fun z hz =>
    ((hu z (Metric.ball_subset_closedBall hz)).of_le (by norm_num)).contDiffWithinAt
  intro i
  have hcomp (a : Fin n) : (fun z => V i z a) =ᵐ[mu]
      fun z => (fderiv ℝ u z (e i)) a := by
    have alR : aaK i (fun z => (fderiv ℝ u z (e i)) a)
        (fun z => u z a) O := by
      intro phi hp hc hs
      have ht := enI Metric.isOpen_ball
        ((EuclideanSpace.proj a).contDiff.comp_contDiffOn huc) hp hc hs (e i)
      have hd (z : aW) (hz : z ∈ O) :
          fderiv ℝ (fun y => u y a) z (e i) = (fderiv ℝ u z (e i)) a := by
        exact congrArg (fun A : aW →L[ℝ] ℝ => A (e i))
          (((EuclideanSpace.proj a).hasFDerivAt.comp z
            ((huc.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt
              (by norm_num)).hasFDerivAt).fderiv)
      have he : (∫ z in O, phi z * fderiv ℝ (fun y => u y a) z (e i)) =
          ∫ z in O, (fderiv ℝ u z (e i)) a * phi z := by
        apply setIntegral_congr_fun measurableSet_ball
        intro z hz
        change phi z * fderiv ℝ (fun y => u y a) z (e i) = _
        rw [hd z hz, mul_comm]
      simp only [smul_eq_mul] at ht
      change (∫ z in O, phi z * fderiv ℝ (fun y => u y a) z (e i)) =
        -(∫ z in O, fderiv ℝ phi z (e i) * u z a) at ht
      rw [he] at ht
      simpa only [neg_neg, mul_comm, EuclideanSpace.basisFun_apply] using
        (congrArg Neg.neg ht).symm
    apply ((S.aUg i a).restrict Metric.isOpen_ball hsub).ae_eq
      Metric.isOpen_ball alR
    · have hI : IntegrableOn (fun z => V i z a) (Metric.ball center R) :=
        (EuclideanSpace.proj a : E →L[ℝ] ℝ).integrable_comp
          ((S.bgN i).integrable hq)
      exact (hI.mono_set hsub).locallyIntegrable
    · exact (((EuclideanSpace.proj a).continuous.comp_continuousOn (hD i)
        |>.integrableOn_compact (isCompact_closedBall center r)).mono_set
          Metric.ball_subset_closedBall).locallyIntegrable
  filter_upwards [ae_all_iff.mpr hcomp] with z hz
  exact PiLp.ext fun a => hz a
set_option maxHeartbeats 2400000 in
theorem sL8
    {g : RiemannianMetric n M} {p : M} {u : aW → E}
    {V : Fin 2 → aW → E} {center : aW} {R alpha : ℝ}
    (S : aRJ g p alpha u V center R) (ha : 1 ≤ alpha)
    (hs : ContDiffAt ℝ ∞ u center) :
    let G := g.c7 (extChartAt (𝓡 n) p).symm
    let w := fun z => (1 + (∑ i : Fin 2, G (u z)
      (fderiv ℝ u z (e i)) (fderiv ℝ u z (e i))) / alG z) ^ (alpha - 1)
    ∑ i : Fin 2, aco (aaZ G) u
      (fun y => w y • fderiv ℝ u y (e i)) (e i) center = 0 := by
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let Gamma := aaZ G
  let W := fun i z => fderiv ℝ u z (e i)
  let w := fun z => (1 + (∑ i : Fin 2, G (u z) (W i z) (W i z)) /
    alG z) ^ (alpha - 1)
  let tau := fun z => ∑ i : Fin 2, aco Gamma u (fun y => w y • W i y) (e i) z
  have iJ := (hs.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually
    (by norm_num)
  obtain ⟨r, hr, cQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (iJ.and (Metric.ball_mem_nhds center S.radius_pos))
  let O := Metric.ball center r
  have hu (z : aW) (hz : z ∈ Metric.closedBall center r) : ContDiffAt ℝ 2 u z :=
    (cQ hz).1
  have hsub : Metric.closedBall center r ⊆ Metric.ball center R := fun z hz => (cQ hz).2
  have hV := sL7 S ha (Metric.ball_subset_closedBall.trans hsub) hu
  have hrange (z : aW) (hz : z ∈ O) :=
    S.b9b (Metric.ball_subset_closedBall (hsub (Metric.ball_subset_closedBall hz)))
  have hG (z : aW) (hz : z ∈ O) : ContDiffAt ℝ ∞ G (u z) :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hrange z hz))
  have huc : ContDiffOn ℝ 2 u O := fun z hz =>
    (hu z (Metric.ball_subset_closedBall hz)).contDiffWithinAt
  have hW (i : Fin 2) : ContDiffOn ℝ 1 (W i) O :=
    (huc.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).clm_apply contDiffOn_const
  have hw : ContDiffOn ℝ 1 w O := by
    intro z hz
    have hu1 := (hu z (Metric.ball_subset_closedBall hz)).of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
    have hQ : ContDiffAt ℝ 1 (fun y => ∑ i : Fin 2, G (u y) (W i y) (W i y)) z := by
      apply ContDiffAt.sum
      intro i _
      exact ((((hG z hz).of_le (by simp)).comp z hu1).clm_apply
        ((hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hz))).clm_apply
          ((hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    have hl : 0 < alG z := by dsimp [alG]; positivity
    have hQ0 : 0 ≤ ∑ i : Fin 2, G (u z) (W i z) (W i z) := by
      apply Finset.sum_nonneg
      intro i _
      change 0 ≤ g.inner ((extChartAt (𝓡 n) p).symm (u z))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (u z) (W i z))
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (u z) (W i z))
      by_cases hv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (u z) (W i z) = 0
      · rw [hv]; simp
      · exact (g.pos _ _ hv).le
    have hlD : ContDiffAt ℝ 1 alG z := by
      exact buW.1.contDiffAt.of_le (by simp)
    exact (((contDiffAt_const (c := (1 : ℝ))).add (hQ.div hlD hl.ne')).rpow_const_of_ne
      (by positivity : 1 + (∑ i : Fin 2, G (u z) (W i z) (W i z)) /
        alG z ≠ 0)).contDiffWithinAt
  have hpair (v : E) : G (u center) (tau center) v = 0 := by
    let F := fun i z => w z * G (u z) (W i z) v
    let A := fun z => w z * ∑ i : Fin 2, fderiv ℝ G (u z) v (W i z) (W i z)
    let T := fun z => 2 * (∑ i : Fin 2, fderiv ℝ (F i) z (e i)) - A z
    have hF (i : Fin 2) : ContDiffOn ℝ 1 (F i) O := by
      intro z hz
      have hleft := (((hG z hz).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp z
        ((hu z (Metric.ball_subset_closedBall hz)).of_le (by norm_num))).clm_apply
          ((hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
      exact ((hw.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).mul
        (hleft.clm_apply (contDiffAt_const (c := v)))).contDiffWithinAt
    have hA : ContinuousOn A O := by
      apply hw.continuousOn.mul
      apply continuousOn_finsetSum
      intro i _ z hz
      have hd : ContDiffAt ℝ 1 (fderiv ℝ G) (u z) :=
        (hG z hz).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
      have hu1 : ContDiffAt ℝ 1 u z := (hu z (Metric.ball_subset_closedBall hz)).of_le (by norm_num)
      have hWi := (hW i).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
      have hleft := ((hd.comp z hu1).clm_apply (contDiffAt_const (c := v))).clm_apply hWi
      exact (hleft.clm_apply hWi).continuousAt.continuousWithinAt
    have hT : ContinuousOn T O :=
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        (((hF i).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
          continuousOn_const))).sub hA
    have hzero : T center = 0 := by
      apply jhw (μ := volume)
        Metric.isOpen_ball hT ?_ (Metric.mem_ball_self hr)
      intro psi hp hc hsupport
      let phi := fun z => psi z • v
      have jw : ContDiff ℝ ∞ phi := hp.smul contDiff_const
      have hpc : HasCompactSupport phi := hc.smul_right
      have hps : tsupport phi ⊆ O := (tsupport_smul_subset_left psi (fun _ => v)).trans hsupport
      have kL := S.variation_zero phi jw hpc
        (hps.trans (Metric.ball_subset_closedBall.trans hsub))
      have hvi : (∫ z in O, a6l g p alpha u V phi z) = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at kL ⊢
        · exact kL
        all_goals
          intro z hz
          have hnot : z ∉ tsupport phi := fun hh => hz (by
            first | exact hps hh | exact (hps.trans (Metric.ball_subset_closedBall.trans hsub)) hh)
          simp [a6l, image_eq_zero_of_notMem_tsupport hnot,
            fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
      have alR : (∫ z in O,
          psi z * A z + 2 * ∑ i : Fin 2, F i z * fderiv ℝ psi z (e i)) = 0 := by
        apply (mul_left_cancel₀ (show alpha ≠ 0 by linarith))
        rw [mul_zero, ← integral_const_mul, ← hvi]
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hV] with z hz
        have hd := (hp.differentiable (by simp) z).hasFDerivAt.smul_const v
        simp only [a6l, hz, phi, hd.fderiv, smul_apply,
          ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply]
        simp only [A, F, G, W, w, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
          extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
        ring
      have hi (i : Fin 2) := kLl Metric.isOpen_ball (hF i) hp hc hsupport (e i)
      have hAi := enJ Metric.isOpen_ball hp.continuous hc hsupport hA
      have hFi (i : Fin 2) := enJ Metric.isOpen_ball
        (((hp.continuous_fderiv (by simp)).clm_apply continuous_const))
        (hc.fderiv_apply ℝ (e i)) ((tsupport_fderiv_apply_subset ℝ (e i)).trans hsupport)
        (hF i).continuousOn
      have hDi (i : Fin 2) := enJ Metric.isOpen_ball hp.continuous hc hsupport
        (((hF i).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).clm_apply
          (continuousOn_const (c := e i)))
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at alR
      · simp only [smul_eq_mul] at hi hAi hFi hDi ⊢
        have gmL (z : aW) : psi z * T z =
            2 * (psi z * fderiv ℝ (F 0) z (e 0) + psi z * fderiv ℝ (F 1) z (e 1)) -
              psi z * A z := by simp only [T, Fin.sum_univ_two]; ring
        have eIn : Integrable (fun z => psi z * fderiv ℝ (F 0) z (e 0) +
            psi z * fderiv ℝ (F 1) z (e 1)) := (hDi 0).add (hDi 1)
        have kLm : Integrable (fun z => 2 * (psi z * fderiv ℝ (F 0) z (e 0) +
            psi z * fderiv ℝ (F 1) z (e 1))) := eIn.const_mul 2
        simp_rw [gmL]
        rw [integral_sub kLm hAi, integral_const_mul, integral_add (hDi 0) (hDi 1), hi 0, hi 1]
        have heq (z : aW) : psi z * A z +
            2 * ∑ i : Fin 2, F i z * fderiv ℝ psi z (e i) =
            psi z * A z + 2 * (fderiv ℝ psi z (e 0) * F 0 z +
              fderiv ℝ psi z (e 1) * F 1 z) := by rw [Fin.sum_univ_two]; ring
        simp_rw [heq] at alR
        have kLn : Integrable (fun z => fderiv ℝ psi z (e 0) * F 0 z +
            fderiv ℝ psi z (e 1) * F 1 z) := (hFi 0).add (hFi 1)
        have kLo : Integrable (fun z => 2 * (fderiv ℝ psi z (e 0) * F 0 z +
            fderiv ℝ psi z (e 1) * F 1 z)) := kLn.const_mul 2
        rw [integral_add hAi kLo, integral_const_mul, integral_add (hFi 0) (hFi 1)] at alR
        linarith
      · intro z hz
        have hn : z ∉ tsupport psi := fun h => hz (hsupport h)
        simp [image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]
    have hc0 : center ∈ O := Metric.mem_ball_self hr
    have hm := cYl g p (hrange center hc0)
    have hterm (i : Fin 2) :
        2 * fderiv ℝ (F i) center (e i) -
          w center * fderiv ℝ G (u center) v (W i center) (W i center) =
        2 * G (u center) (aco Gamma u (fun y => w y • W i y) (e i) center) v := by
      have hwi := ((hW i).contDiffAt
        (Metric.isOpen_ball.mem_nhds hc0)).differentiableAt (by norm_num)
      have hwd := (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hc0)).differentiableAt (by norm_num)
      have hh := enK hm ((hG center hc0).differentiableAt (by simp))
        (hs.differentiableAt (by simp)) hwi (differentiableAt_const v) (e i)
      change fderiv ℝ (fun y => G (u y) (W i y) v) center (e i) = _ at hh
      have hprod := (hwd.hasFDerivAt.mul
        ((((hG center hc0).differentiableAt (by simp)).comp center
          (hs.differentiableAt (by simp))).clm_apply hwi |>.clm_apply
            (differentiableAt_const v)).hasFDerivAt).fderiv
      change fderiv ℝ (F i) center = _ at hprod
      rw [hprod]
      have nUa := (hwd.hasFDerivAt.smul hwi.hasFDerivAt).fderiv
      change fderiv ℝ (fun y => w y • W i y) center = _ at nUa
      simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
      rw [hh, hm v (W i center) (W i center)]
      have hsym : ∀ a b : E, G (u center) a b = G (u center) b a := fun a b => g.symm _ _ _
      rw [c7E g p (u center) v (W i center),
        hsym (Gamma (u center) (W i center) v) (W i center)]
      simp only [bp4, nUa, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, map_add, fderiv_const_apply,
        zero_apply, zero_add]
      dsimp only [W]
      ring
    have h0 := hterm 0
    have h1 := hterm 1
    change 2 * (∑ i : Fin 2, fderiv ℝ (F i) center (e i)) - A center = 0 at hzero
    simp only [A, Fin.sum_univ_two, mul_add] at hzero
    change G (u center) (∑ i : Fin 2,
      aco Gamma u (fun y => w y • W i y) (e i) center) v = 0
    simp only [Fin.sum_univ_two, map_add, add_apply]
    linarith
  apply (g.aDh p
    (S.b9b (Metric.mem_closedBall_self S.radius_pos.le))).injective
  ext v
  simpa only [map_zero, zero_apply] using hpair v
end PoincareMT.q6
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.q6
open Poincare.Geometry.Riemannian.akh
theorem sN5 (D : _root_.PoincareMT.aO auC)
    (x : aZ) : D.aF x = 2 := by
  change _root_.PoincareMT.aO (ady 2) at D
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : aZ → Type _) :=
    ⟨(ady 2).toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    simp
  let b := ((ady 2).orthonormalBasis x).reindex (finCongr hdim)
  rw [D.jhN x b, kIf]
  have hb (i j : Fin 2) : (ady 2).inner x (b i) (b j) =
      if i = j then 1 else 0 := b.inner_eq_ite i j
  norm_num [hb]
theorem sNH (g : RiemannianMetric 2 aZ)
    (D : _root_.PoincareMT.aO g) :
    (∫ x, D.aF x ∂g.e6) = 8 * Real.pi := by
  obtain ⟨D0⟩ := enN auC
  obtain ⟨T⟩ := Topology.Surface.jhQ
    (M := aZ)
  have heq := (T.g88 D T.length_lt_one).trans
    (T.g88 D0 T.length_lt_one).symm
  rw [heq]
  simp only [sN5, integral_const, smul_eq_mul,
    jhj]
  ring
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency true
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
theorem jeT
    {S : Type u} [Qb S] [MeasurableSpace S] [BorelSpace S]
    [T3Space S] [Qc (Qa ℝ (Fin 2)) S]
    [Qd (𝓡 2) ∞ S] [CompactSpace S] [ConnectedSpace S]
    {g : RiemannianMetric 2 S} (D : aO g) :
    (∫ x, D.aF x ∂g.e6) ≤ 8 * Real.pi := by
  obtain ⟨T⟩ := Topology.Surface.jhQ
    (M := S)
  exact T.s6U D T.length_lt_one
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
namespace PoincareMT.M04
export PoincareMT.aaH
  (cz7 gFI fMI lhM gwt avC dzv jyJ cf2 gwI contMDiff_tensorNorm_sq dMY eOj aHm bWh awa ayW fdg liU lik jzh aSO c0v aXd ibq bcl dA9 aBA isSmoothCovariantTensor_ricciEvaluation isSmoothCovariantTensor_riemannEvaluation d7C ljG aj1 cAr bFF a7S c0D ffU ricci_symm ffM ffN dMZ fMm)
end PoincareMT.M04
namespace PoincareMT.M08
export PoincareMT.acL
  (dFj fnH l1U chR idj axb)
end PoincareMT.M08
namespace PoincareMT.M09
export PoincareMT.xT
  (bri cve)
end PoincareMT.M09
namespace PoincareMT.M10
export PoincareMT.abG
  (cS3 cBa)
end PoincareMT.M10
namespace PoincareMT.M13
export PoincareMT.Homothety
  (crx dNB eJL homothety_ball_image b4W b0d cGE bgV dkO homothety_volume_image b4U a9V cGF aol ado bHZ dkM)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.aNR
  (aNS fNN)
end PoincareMT.M13
namespace PoincareMT.Proofs.M02
export Poincare.Topology
  (c2N)
end PoincareMT.Proofs.M02
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local
  (cmH cR3)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M09
export PoincareMT.xT
  (l1N l1O bri cve lVJ aM7 gIx ix1)
end PoincareMT.Proofs.M09
namespace PoincareMT.Proofs.M12
export PoincareMT.aDq.l9
  (ap5 bT8 eO2 dBz ato dUR eVm ecJ eO3 eO4 clZ)
end PoincareMT.Proofs.M12
namespace PoincareMT.Proofs.M13
export PoincareMT.aDq.aXs
  (eVl dFd)
end PoincareMT.Proofs.M13
namespace PoincareMT.Proofs.M15
export PoincareMT.Generalized.asS
  (jAV auP idk)
end PoincareMT.Proofs.M15
namespace PoincareMT.Proofs.M15
export PoincareMT.aDq.asS
  (fYn)
end PoincareMT.Proofs.M15
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
def efe (data : ayn M P p e)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (i : Fin 3) (x : E2) : E3 :=
  data.toalJ.aa7.symm
    (data.toalJ.flatten.symm
      (H (data.toalJ.flatten (g (data.aUY i x)))))
theorem mvV
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (i : Fin 3) :
    ContDiffOn Real ∞ (efe data H i) (data.aUY i).source := by
  let A := data.toalJ.flatten.trans
    (H.trans (data.toalJ.flatten.symm.trans
      data.toalJ.aa7.symm))
  exact (A.contMDiff.comp_contMDiffOn
    ((M.tree.bhS hg).contMDiff.comp_contMDiffOn
      (data.dWk i))).contDiffOn
theorem qye
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) (i : Fin 3)
    {x : E2} (hx : x ∈ (data.aUY i).source) :
    Injective (fderiv Real (efe data H i) x) := by
  let A := data.toalJ.flatten.trans
    (H.trans (data.toalJ.flatten.symm.trans
      data.toalJ.aa7.symm))
  let m : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ :=
    { data.aUY i with
      contMDiffOn_toFun := data.dWk i
      contMDiffOn_invFun := data.ezU i }
  have hm := m.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ hx
  have hs := M.tree.bhS hg
  rw [← mfderiv_eq_fderiv]
  change Injective (mfderiv (𝓡 2) (𝓡 3) (A ∘ g ∘ (m : E2 → S2)) x)
  rw [mfderiv_comp x (A.contMDiff.mdifferentiable (by simp) _)
    ((hs.contMDiff.contMDiffAt.comp x hm.contMDiffAt).mdifferentiableAt (by simp))]
  apply (A.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
  rw [mfderiv_comp x (hs.contMDiff.mdifferentiable (by simp) _) (hm.mdifferentiableAt (by simp))]
  exact (ccE hs _).comp
    (hm.mfderivToContinuousLinearEquiv (by simp)).injective
theorem qyf
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (i : Fin 3) :
    ∃ r : Real, 1 < r ∧ closedBall 0 r ⊆ (data.aUY i).source ∧
      MapsTo (efe data H i)
        (closedBall (0 : E2) r \ ball 0 1) (sphere (0 : E3) 1) ∧
      ∀ q ∈ sphere (0 : E2) 1,
        Injective (mfderiv (𝓡 2) (𝓡 2)
          (bYp ∘ efe data H i) q) := by
  obtain ⟨r, hr, hsource, o9⟩ := zNN data hg i
  have sW := eY1 data Φ χ H hH hχ apm
  have hsubset : data.toalJ.aqh ⊆
      data.toalJ.flatten ''
        (data.toalJ.aa7 '' sphere (0 : E3) 1) := by
    rw [data.dGU]
    exact subset_union_left
  have aaW : MapsTo (efe data H i)
      (closedBall (0 : E2) r \ ball 0 1) (sphere (0 : E3) 1) := by
    intro x hx
    have hmem := hsubset (sW ▸ mem_image_of_mem H (o9 (mem_image_of_mem _ hx)))
    obtain ⟨y, ⟨z, hz, rfl⟩, heq⟩ := hmem
    simp only [comp_apply] at heq
    change data.toalJ.aa7.symm
      (data.toalJ.flatten.symm
        (H (data.toalJ.flatten (g (data.aUY i x))))) ∈ _
    rw [← heq, Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]
    exact hz
  refine ⟨r, hr, hsource, aaW, ?_⟩
  intro q hq
  have hqs := data.dGS i (sphere_subset_closedBall hq)
  exact zQJ hr aaW hq
    ((mvV data hg H i).contDiffAt
      ((data.aUY i).open_source.mem_nhds hqs))
    (qye data hg H i hqs)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
