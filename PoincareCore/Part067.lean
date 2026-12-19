/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Field
import PoincareCore.Part059
import PoincareCore.Part060
import PoincareCore.Part058
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => ContDiffOn
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ContMDiffAt
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => ContinuousMultilinearMap
local notation:max "Qr" => IsCompact
local notation:max "Qs" => Diffeomorph
local notation:max "Qt" => ContDiffAt
local notation:max "Qu" => IsContinuousRiemannianBundle
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => MetricSpace
local notation:max "Qx" => DifferentiableAt
local notation:max "Qy" => TendstoUniformlyOn
local notation:max "Qz" => PreconnectedSpace
local notation:max "Ja" => PartialDiffeomorph
local notation:max "Jb" => ContinuousAt
local notation:max "Jc" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type v} [Qg P] [Qj ℝ P]
structure cbk (f : ℝ × P → G.Point) (U : Set P) (T a b c : ℝ) (p₀ : P)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) where
  family : ℝ × (P × Qa ℝ (Fin n)) → G.Point
  parameters : Set (P × Qa ℝ (Fin n))
  cgK : IsOpen parameters
  aCc : (p₀, (lift (f (c, p₀))).2.val) ∈ parameters
  gz7 : ∀ z ∈ parameters, z.1 ∈ U
  smooth : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P × Qa ℝ (Fin n))))
    (gI n) ∞ family (Icc a b ×ˢ parameters)
  clock : ∀ s ∈ Icc a b, ∀ z ∈ parameters,
    G.e9.rW (family (s, z)) = T - s ^ 2
  initial : ∀ z ∈ parameters, family (a, z) = f (a, z.1)
  final : ∀ z ∈ parameters, family (b, z) = f (b, z.1)
  marked : ∀ z ∈ parameters, ∃ hy : z.2 ∈ G.jN.wA j,
    family (c, z) = (G.jN.cylinder j).tol9
      ((lift (f (c, p₀))).1, ⟨z.2, hy⟩)
  recovery : ∀ z ∈ parameters, ∀ s ∈ Icc a b,
    family (s, (z.1, (lift (f (c, z.1))).2.val)) = f (s, z.1)
  av5 : Qt ℝ ∞ (fun r => (lift (f (c, r))).2.val) p₀
theorem oZv (f : ℝ × P → G.Point) {U : Set P}
    {T a b c : ℝ} {p₀ : P} (hU : IsOpen U) (hp : p₀ ∈ U) (hc : c ∈ Ioo a b)
    (hf : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) (gI n) ∞ f (Icc a b ×ˢ U))
    (lB : ∀ s ∈ Icc a b, ∀ r ∈ U, G.e9.rW (f (s, r)) = T - s ^ 2)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {V : Set G.Point} (hV : IsOpen V)
    (hlift : Qd (gI n) (gI n) ∞ lift V)
    (hright : ∀ q ∈ V, (G.jN.cylinder j).tol9 (lift q) = q)
    (hcenter : f (c, p₀) ∈ V) : Nonempty (cbk f U T a b c p₀ j lift) := by
  have hcC : c ∈ Icc a b := Ioo_subset_Icc_self hc
  have iJ : Icc a b ×ˢ U ∈ 𝓝 (c, p₀) :=
    mem_of_superset ((isOpen_Ioo.prod hU).mem_nhds ⟨hc, hp⟩)
      (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  obtain ⟨N₀, hN₀, vBX, χ, hχ, hχc, hsupport, sW⟩ :=
    vBY ((hf (c, p₀) ⟨hcC, hp⟩).continuousWithinAt.continuousAt iJ)
      hV hcenter isOpen_Ioo hc
  let D := U ∩ N₀
  have hD : IsOpen D := hU.inter hN₀
  have hpD : p₀ ∈ D := ⟨hp, vBX⟩
  have hcS : c ∈ tsupport χ := subset_tsupport χ (by
    change χ c ≠ 0
    rw [hχc]
    exact one_ne_zero)
  have hFc : Qd (𝓘(ℝ, P)) (gI n) ∞ (fun r => f (c, r)) D :=
    hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hr => ⟨hcC, hr.1⟩)
  have hL : Qd (𝓘(ℝ, P)) (gI n) ∞ (fun r => lift (f (c, r))) D :=
    hlift.comp hFc (fun r hr => sW c hcS r hr.2)
  let A := fun r => (lift (f (c, r))).2.val
  have hA : Qi ℝ ∞ A D :=
    (contMDiff_subtype_val.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hL)).contDiffOn
  let F := fun z : ℝ × (P × Qa ℝ (Fin n)) => f (z.1, z.2.1)
  let d := fun z : P × Qa ℝ (Fin n) => z.2 - A z.1
  let B := D ×ˢ (univ : Set (Qa ℝ (Fin n)))
  have hB : IsOpen B := hD.prod isOpen_univ
  have hk : Ql ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P × Qa ℝ (Fin n))))
      ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P))) ∞
      (fun z : ℝ × (P × Qa ℝ (Fin n)) => (z.1, z.2.1)) := by
    rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod,
      chartedSpaceSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk contDiff_snd.fst).contMDiff
  have hF : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P × Qa ℝ (Fin n))))
      (gI n) ∞ F (Icc a b ×ˢ B) :=
    hf.comp hk.contMDiffOn (fun _ hz => ⟨hz.1, hz.2.1.1⟩)
  have hd : Qi ℝ ∞ d B :=
    contDiffOn_snd.sub (hA.comp contDiffOn_fst (fun _ hz => hz.1))
  have hsrc : ∀ z ∈ Icc a b ×ˢ B, z.1 ∈ tsupport χ → F z ∈ V :=
    fun z hz hs => sW z.1 hs z.2.1 hz.2.1.2
  obtain ⟨N, hN, hpN, hNB, hshift⟩ := oZw F j lift χ d
    isCompact_Icc hB hF.continuousOn hlift.continuousOn hχ.continuous hd.continuousOn hsrc
    (show (p₀, A p₀) ∈ B from ⟨hpD, mem_univ _⟩) (by exact sub_self _)
  let H := dbO F j lift χ d
  have eQS : ∀ z ∈ Icc a b ×ˢ N, z.1 ∈ tsupport χ → F z ∈ V :=
    fun z hz hs => hsrc z ⟨hz.1, hNB hz.2⟩ hs
  have hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, P × Qa ℝ (Fin n))))
      (gI n) ∞ H (Icc a b ×ˢ N) :=
    oZx F j lift χ d
      (hF.mono (fun _ hz => ⟨hz.1, hNB hz.2⟩)) hV hlift hright hχ (hd.mono hNB) eQS hshift
  have htime (r : P) (hr : r ∈ D) : (lift (f (c, r))).1.val = T - c ^ 2 :=
    ((G.jN.cylinder j).asE (lift (f (c, r)))).symm.trans
      ((congrArg G.e9.rW (hright _ (sW c hcS r hr.2))).trans
        (lB c hcC r hr.1))
  refine ⟨{
    family := H
    parameters := N
    cgK := hN
    aCc := hpN
    gz7 := fun _ hz => (hNB hz).1.1
    smooth := hH
    clock := ?_
    initial := ?_
    final := ?_
    marked := ?_
    recovery := ?_
    av5 := (hA p₀ hpD).contDiffAt (hD.mem_nhds hpD) }⟩
  · intro s hs z hz
    exact (oZy F j lift χ d
      (fun ht => hright _ (eQS (s, z) ⟨hs, hz⟩ ht))).trans
        (lB s hs z.1 (hNB hz).1.1)
  · intro z _
    exact gz8 F j lift χ d
      (fun hs => (lt_irrefl a) (hsupport hs).1)
  · intro z _
    exact gz8 F j lift χ d
      (fun hs => (lt_irrefl b) (hsupport hs).2)
  · intro z hz
    have hy := hshift (c, z) ⟨hcC, hz⟩ hcS
    change (lift (f (c, z.1))).2.val + χ c • (z.2 - (lift (f (c, z.1))).2.val) ∈
      G.jN.wA j at hy
    rw [hχc, one_smul, add_comm, sub_add_cancel] at hy
    have ht : (lift (f (c, z.1))).1 = (lift (f (c, p₀))).1 :=
      Subtype.ext ((htime z.1 (hNB hz).1).trans (htime p₀ hpD).symm)
    refine ⟨hy, ?_⟩
    have hmark := vBZ F j lift χ d
      (hright _ (eQS (c, z) ⟨hcC, hz⟩ hcS)) hχc ⟨z.2, hy⟩ (by rfl)
    exact hmark.trans (congrArg (fun t => (G.jN.cylinder j).tol9 (t, ⟨z.2, hy⟩)) ht)
  · intro z hz s _
    by_cases hs : s ∈ tsupport χ
    · exact oZz F j lift χ d
        (hright _ (sW s hs z.1 (hNB hz).1.2)) (sub_self _)
    · exact gz8 F j lift χ d hs
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
theorem cmy
    (v8 : aR5.{u, 0} G.wC G.oZ) :
    Nonempty (aZN G.wC
      (G.jN.cylinder b) (G.jN.metric b)) := by
  apply v8.gxi (G.jN.wA b)
    (G.jN.interval b) (G.jN.cylinder b) (G.jN.metric b)
  exact fun q _ => G.d7S q
def dCo
    (W : aZN G.wC
      (G.jN.cylinder b) (G.jN.metric b)) :
    aX3 (G.jN.cylinder b).toaFv where
  metric := W.flow.metric
  smooth := by
    rw [W.ahN]
    exact (G.jN.metric b).smooth
  abS := (G.jN.metric b).abS
  abS_eq := (G.jN.metric b).abS_eq
  ahN := W.amg
theorem dop
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC
      (G.jN.cylinder b) (G.jN.metric b)) :
    c0J G.wC (dCo b W) W.flow.connection :=
  v8.fge (G.jN.wA b) (G.jN.interval b)
    (G.jN.cylinder b).toaFv (dCo b W) W.flow.connection
theorem vBR
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (W : aZN G.wC
      (G.jN.cylinder b) (G.jN.metric b))
    (t : (G.oZ.interval (G.jN.interval b)).Point)
    (x : G.jN.wA b) :
    aRh (dCo b W) t x = 0 :=
  v8.oND (G.jN.wA b) (G.jN.interval b)
    (G.jN.cylinder b) (G.jN.metric b) t x
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
structure luI (R : agU G p) where
  gauge : G.jN.index
  domain : Set G.Point
  lift : G.Point → (G.oZ.interval (G.jN.interval gauge)).Point ×
    G.jN.wA gauge
  aHN : IsOpen domain
  et9 : Qd (gI n) (gI n) ∞ lift domain
  z7 : ∀ q ∈ domain, (G.jN.cylinder gauge).tol9 (lift q) = q
  dR6 : Set ℝ
  luJ : IsOpen dR6
  luK : ∀ s ∈ nU a b ∩ dR6, R.curve s ∈ domain
theorem vz8 (R : agU G p) {s : ℝ}
    (hs : s ∈ nU a b) :
    ∃ D : luI R, s ∈ D.dR6 := by
  obtain ⟨j, U, lift, hU, hsU, hlift, hright, _⟩ := cbj G (R.curve s)
  have hpre : R.curve ⁻¹' U ∈ 𝓝[nU a b] s :=
    (R.smooth.continuousOn.mono R.adn s hs).preimage_mem_nhdsWithin
      (hU.mem_nhds hsU)
  obtain ⟨N, hN, hsN, hsub⟩ := mem_nhdsWithin.mp hpre
  exact ⟨⟨j, U, lift, hU, hlift, hright, N, hN, fun _ hr => hsub ⟨hr.2, hr.1⟩⟩, hsN⟩
theorem vz9 (R : agU G p) :
    ∃ (m : ℕ) (D : Fin m → luI R),
      nU a b ⊆ ⋃ i, (D i).dR6 := by
  classical
  let C := nU a b
  choose D hD using fun s : C => vz8 R s.property
  have hcover : C ⊆ ⋃ s : C, (D s).dR6 := fun s hs =>
    mem_iUnion.mpr ⟨⟨s, hs⟩, hD ⟨s, hs⟩⟩
  obtain ⟨S, hS⟩ := (show IsCompact C from isCompact_Icc).elim_finite_subcover
    (fun s : C => (D s).dR6) (fun s => (D s).luJ) hcover
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i => D (e i).val, ?_⟩
  intro s hs
  obtain ⟨t, htS, hst⟩ := mem_iUnion₂.mp (hS hs)
  obtain ⟨i, hi⟩ := e.surjective ⟨t, htS⟩
  exact mem_iUnion.mpr ⟨i, by simpa only [hi] using hst⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem jE9
    (V : ℝ → as6 G.e9)
    (s : ℝ) (p : G.Point)
    (hV : Qm ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) (E := G.e9.Horizontal) z.2 (V z.1 z.2))
        (s, p)) : ∃ d : G.Horizontal p,
      Qk (fun r => V r p) d s := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let e := trivializationAt (Qa ℝ (Fin n)) G.Horizontal p
  have hp : p ∈ e.baseSet :=
    mem_baseSet_trivializationAt (Qa ℝ (Fin n)) G.Horizontal p
  have hf := hV.comp s (contMDiffAt_id.prodMk (contMDiffAt_const (c := p)))
  have hc := ((e.contMDiffOn.contMDiffAt
    (e.open_source.mem_nhds (e.mem_source.mpr hp))).comp s hf).snd
  let y : ℝ → Qa ℝ (Fin n) := fun r =>
    (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
      (E := G.e9.Horizontal) p (V r p))).2
  have hy : Qt ℝ ∞ y s := hc.contDiffAt
  have heq : (fun r => V r p) = (e.symmL ℝ p) ∘ y := by
    funext r
    simp only [Function.comp_apply, e.symmL_apply hp, y]
    exact (e.symm_apply_apply_mk hp (V r p)).symm
  rw [heq]
  exact ⟨_, (e.symmL ℝ p).hasFDerivAt.comp_hasDerivAt s
    (hy.differentiableAt (by simp)).hasDerivAt⟩
theorem vzR
    (V : ℝ → as6 G.e9)
    (hV : Ql ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) (E := G.e9.Horizontal) z.2 (V z.1 z.2)))
    (s : ℝ) (p : G.Point) : ∃ d : G.Horizontal p,
      Qk (fun r => V r p) d s :=
  jE9 V s p (hV (s, p))
noncomputable def vzS
    {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
    (V : ℝ → as6 G.e9)
    (hV : Ql ((𝓘(ℝ, ℝ)).prod (gI n))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun z : ℝ × G.Point => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) (E := G.e9.Horizontal) z.2 (V z.1 z.2)))
    (hY : ∀ s ∈ J, V s (γ s) = Y s) : ahK G γ J Y where
  extension := V
  domain := Set.univ
  aHN := isOpen_univ
  arY := fun _ _ => Set.mem_univ _
  wA_smooth r :=
    (hV.comp ((contMDiff_const (c := r)).prodMk contMDiff_id)).contMDiffOn
  aoa := ⟨Set.univ, isOpen_univ, fun _ _ => Set.mem_univ _, hV.contMDiffOn⟩
  agrees := hY
  b5X s _ := vzR V hV s (γ s)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ γ' : ℝ → G.Point} {J : Set ℝ}
  {Y : ∀ s, G.Horizontal (γ s)} {Y' : ∀ s, G.Horizontal (γ' s)}
def eQN (E : ahK G γ J Y)
    (hγ : γ = γ') (hY : ∀ s ∈ J, HEq (Y s) (Y' s)) :
    ahK G γ' J Y' := by
  subst γ'
  exact { E with agrees := fun s hs => (E.agrees s hs).trans (eq_of_heq (hY s hs)) }
theorem iiL
    (E : ahK G γ J Y) (hγ : γ = γ')
    (hY : ∀ s ∈ J, HEq (Y s) (Y' s)) (s : ℝ) :
    HEq (as7 G γ J Y E s)
      (as7 G γ' J Y' (eQN E hγ hY) s) := by
  subst γ'
  rfl
private theorem vDj (S : as6 G.e9)
    {q r : G.Point} (h : q = r) : HEq (S q) (S r) := by
  cases h
  rfl
def d89 (E : ahK G γ J Y)
    (hγ : Set.EqOn γ γ' J) (hY : ∀ s ∈ J, HEq (Y s) (Y' s)) :
    ahK G γ' J Y' where
  extension := E.extension
  domain := E.domain
  aHN := E.aHN
  arY := fun s hs => hγ hs ▸ E.arY s hs
  wA_smooth := E.wA_smooth
  aoa := by
    obtain ⟨U, hU, r7, hsmooth⟩ := E.aoa
    exact ⟨U, hU, fun s hs => hγ hs ▸ r7 s hs, hsmooth⟩
  agrees := by
    intro s hs
    exact eq_of_heq ((vDj (E.extension s) (hγ hs).symm).trans
      ((heq_of_eq (E.agrees s hs)).trans (hY s hs)))
  b5X := by
    intro s hs
    rw [← hγ hs]
    exact E.b5X s hs
private theorem vDk (S : ℝ → as6 G.e9)
    {q r : G.Point} (h : q = r) {v : Qb (gI n) q}
    {w : Qb (gI n) r} (hv : HEq v w) (s : ℝ) :
    HEq (deriv (fun t => S t q) s + aYW G.wC (S s) q v)
      (deriv (fun t => S t r) s + aYW G.wC (S s) r w) := by
  cases h
  cases hv
  rfl
theorem eQO
    (E : ahK G γ J Y) (hγ : Set.EqOn γ γ' J)
    (hY : ∀ s ∈ J, HEq (Y s) (Y' s)) {s : ℝ} (hs : s ∈ J) :
    HEq (as7 G γ J Y E s)
      (as7 G γ' J Y' (d89 E hγ hY) s) := by
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ))
    (I' := gI n) hγ hs
  dsimp only [as7, d89]
  apply vDk (G := G) E.extension (hγ hs) (s := s)
  exact heq_of_eq (congrArg (fun A => A (1 : ℝ)) hd)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J K : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
def bXg (E : ahK G γ J Y) (hK : K ⊆ J) :
    ahK G γ K Y where
  extension := E.extension
  domain := E.domain
  aHN := E.aHN
  arY s hs := E.arY s (hK hs)
  wA_smooth := E.wA_smooth
  aoa := by
    obtain ⟨U, hU, r7, hE⟩ := E.aoa
    exact ⟨U, hU, fun s hs => r7 s (hK hs), hE⟩
  agrees s hs := E.agrees s (hK hs)
  b5X s hs := E.b5X s (hK hs)
theorem lu9 (E : ahK G γ J Y)
    (hK : K ⊆ J) {s : ℝ} (hs : K ∈ 𝓝 s) :
    as7 G γ J Y E s =
      as7 G γ K Y (bXg E hK) s := by
  unfold as7
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hs hK), mfderivWithin_of_mem_nhds hs]
  rfl
theorem oZA (E : ahK G γ J Y)
    {s : ℝ} (hK : K ∈ 𝓝 s) :
    as7 G γ J Y E s =
      as7 G γ (J ∩ K) Y
        (bXg E inter_subset_left) s := by
  unfold as7
  rw [mfderivWithin_inter hK]
  rfl
theorem cRV (E : ahK G γ J Y)
    (hK : K ⊆ J) {s : ℝ} (hKs : UniqueDiffWithinAt ℝ K s)
    (hγ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (gI n) γ J s) :
    as7 G γ J Y E s =
      as7 G γ K Y (bXg E hK) s := by
  unfold as7
  rw [mfderivWithin_subset hK hKs.uniqueMDiffWithinAt hγ]
  rfl
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {γ : ℝ → G.Point} {J : Set ℝ} {Y : ∀ s, G.Horizontal (γ s)}
theorem vBx
    (E : ahK G γ J Y) {s : ℝ} (hs : s ∈ J)
    (hJ : UniqueDiffWithinAt ℝ J s)
    (hγ : Set.EqOn γ (fun _ => γ s) J)
    (hY : ∀ r ∈ J, Y r = 0) :
    as7 G γ J Y E s = 0 := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  have hext : ∀ r ∈ J, E.extension r (γ s) = 0 := by
    intro r hr
    have he : E.extension r (γ r) = 0 := (E.agrees r hr).trans (hY r hr)
    have hp : γ r = γ s := hγ hr
    exact hp ▸ he
  obtain ⟨d, hd⟩ := E.b5X s hs
  have hzero : Jc (fun r => E.extension r (γ s))
      (0 : G.Horizontal (γ s)) J s :=
    (hasDerivWithinAt_const s J (0 : G.Horizontal (γ s))).congr_of_mem hext hs
  have hpar : deriv (fun r => E.extension r (γ s)) s = 0 :=
    hd.deriv.trans ((hd.hasDerivWithinAt.derivWithin hJ).symm.trans
      (hzero.derivWithin hJ))
  have hder : (mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s :
      ℝ →L[ℝ] ahC n) = 0 :=
    (mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n) hγ hs).trans
      mfderivWithin_const
  have abx : mfderivWithin (𝓘(ℝ, ℝ)) (gI n) γ J s (1 : ℝ) =
      (0 : Qb (gI n) (γ s)) :=
    congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) hder
  simp only [as7, hpar, abx, map_zero, add_zero]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
variable {G : wN n X time I}
def oYe
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y),
    ajV p →
      ∃ E : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP,
        b6c G p E
def oYf
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p),
    ajV p →
    ∃ E : ahK G R.curve
        (nU τ₁ τ₂) R.zP,
      ∀ s ∈ nU τ₁ τ₂,
        ∀ W : G.Horizontal (R.curve s),
        aCy G R E s W = 0
def oYg
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (E₀ : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP),
    b6c G p E₀ →
    ∃ R : agU G p,
      ∃ E : ahK G R.curve
          (nU τ₁ τ₂) R.zP,
        ∀ s ∈ nU τ₁ τ₂,
          ∀ W : G.Horizontal (R.curve s),
            aCy G R E s W = 0
def vzf
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) : Prop :=
  V.cms
def b1C
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) : Prop :=
  vzf V ∧
    V.iip
def oYh
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p)
    (V : aoo G p R),
    ∃ D : a0L V, jE0 V D
def oYi
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p)
    (V : aoo G p R)
    (E₀ : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP),
    b6c G p E₀ →
      ∃ D : a0L V, iiq V D
def oYj
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p)
    (V : aoo G p R),
    ajV p → b1C V →
      ∃ D : a0L V,
        (∀ s ∈ nU τ₁ τ₂,
          ∀ W : G.Horizontal (R.curve s),
            aCy G R D.bXf s W = 0) ∧
        0 ≤ ct7 V D
def oYk
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p)
    (V : aoo G p R),
    ajV p → b1C V →
      ∃ D : a0L V,
        iiq V D ∧
        eQz V D = 0 ∧
        (∀ s ∈ nU τ₁ τ₂,
          ∀ W : G.Horizontal (R.curve s),
            aCy G R D.bXf s W = 0) ∧
        0 ≤ ct7 V D ∧
        (ct7 V D = 0 ↔
          luv V D)
def oYl
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p)
    (W : G.Horizontal (R.curve (Real.sqrt τ₁)))
    (E₀ : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP),
    b6c G p E₀ →
    ∃ Q : cbg G R.curve
      (nU τ₁ τ₂),
      Q.field (Real.sqrt τ₁) = 0 ∧
      bjg Q (Real.sqrt τ₁) = W ∧
      ∀ s ∈ nU τ₁ τ₂,
        ∀ Z : G.Horizontal (R.curve s), bAC G R Q s Z = 0
def oYm
    (G : wN n X time I) : Prop :=
  ∀ (T τ₁ τ₂ : ℝ) (x y : G.Point)
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p)
    (W : G.Horizontal (R.curve (Real.sqrt τ₁)))
    (E₀ : ahK G p.curve (Set.Ioo τ₁ τ₂) p.zP),
    b6c G p E₀ →
      ∃ Q : cbg G R.curve
        (nU τ₁ τ₂),
        Q.field (Real.sqrt τ₁) = 0 ∧
        bjg Q (Real.sqrt τ₁) = W ∧
        (∀ s ∈ nU τ₁ τ₂,
          ∀ Z : G.Horizontal (R.curve s), bAC G R Q s Z = 0) ∧
        (∀ Q' : cbg G R.curve
            (nU τ₁ τ₂),
          Q'.field (Real.sqrt τ₁) = 0 →
          bjg Q' (Real.sqrt τ₁) = W →
          (∀ s ∈ nU τ₁ τ₂,
            ∀ Z : G.Horizontal (R.curve s), bAC G R Q' s Z = 0) →
          ∀ s ∈ nU τ₁ τ₂, Q'.field s = Q.field s)
structure d8V
    (G : wN n X time I) : Prop where
  idl : oYe G
  vzg : oYf G
  idm : oYg G
  iir : oYh G
  iis : oYi G
  vzh : oYj G
  vzi : oYk G
  jacobi : oYl G
  vzj : oYm G
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma plN
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X : Fin 3 → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).j7
        (F.connection p.1).v9 p.2 (fun i => X i p.2)) (t, x) := by
  apply F.plO ht
    (fun s => (hC.acO n M (F.metric s) (F.connection s)).2.1) _ hX
  intro Y hY
  exact F.er5 ht (hY 0) (hY 1)
lemma jLN
    (hC : ai0.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X : Fin 3 → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => akR (F.connection p.1) p.2
        (X 0 p.2) (X 1 p.2) (X 2 p.2)) (t, x) := by
  have ha := plN hC F ht hX
  have hb := plN hC F ht
    (X := fun i => X (Equiv.swap 0 1 i)) (fun i => hX _)
  have heq (p : ℝ × M) :
      (fun i : Fin 3 => X i p.2) = ![X 0 p.2, X 1 p.2, X 2 p.2] := by
    ext i; fin_cases i <;> rfl
  have hswap (p : ℝ × M) :
      (fun i : Fin 3 => X (Equiv.swap 0 1 i) p.2) = ![X 1 p.2, X 0 p.2, X 2 p.2] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [heq, hswap, akR] using ha.sub hb
end Poincare.bY.ad8
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qz M]
omit [T3Space M] [Qz M] in
theorem pje
    (g : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n)))
    (Φ : ℕ → Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {K : Set (Qa ℝ (Fin n))} (hK : Qr K)
    (hconv : Qy (fun k => (g k).c7 (Φ k))
      h.jd atTop K) {C : ℝ} (hC : 1 < C) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qa ℝ (Fin n),
      (g k).cV (Φ k x) (mfderiv (𝓡 n) (𝓡 n) (Φ k) x v) ≤
          C * h.cV x v ∧
        h.cV x v ≤
          C * (g k).cV (Φ k x) (mfderiv (𝓡 n) (𝓡 n) (Φ k) x v) := by
  obtain ⟨c, hc, jG⟩ := bVW hK
    (show ContinuousOn h.jd K from
      fun x _ => (h.afL x).continuousAt.continuousWithinAt)
    (fun x _ v hv => h.pos x v hv)
  let δ := (C - 1) / C
  have hδ : 0 < δ := div_pos (sub_pos.mpr hC) (zero_lt_one.trans hC)
  filter_upwards [(Metric.tendstoUniformlyOn_iff (f := h.jd)).mp
    hconv (c * δ) (mul_pos hc hδ)] with k hk x hx v
  apply h.jMc (g k) (Φ k) hC
  intro u hu
  have hcoeff : ‖(g k).c7 (Φ k) x - h.jd x‖ < c * δ := by
    calc
      ‖(g k).c7 (Φ k) x - h.jd x‖ =
          dist (h.jd x) ((g k).c7 (Φ k) x) := by
        exact (norm_sub_rev ((g k).c7 (Φ k) x)
          (h.jd x)).trans
          (dist_eq_norm (h.jd x)
            ((g k).c7 (Φ k) x)).symm
      _ < c * δ := hk x hx
  have hinner : h.inner x u u ≤ 1 := by
    have hn : 0 ≤ h.inner x u u := by
      by_cases hz : u = 0
      · simp [hz]
      · exact (h.pos x u hz).le
    have hsq := Real.sq_sqrt hn
    change Real.sqrt (h.inner x u u) ≤ 1 at hu
    nlinarith [Real.sqrt_nonneg (h.inner x u u)]
  have hbound := jG x hx u
  let B := (g k).c7 (Φ k) x - h.jd x
  have hB : |B u u| ≤ ‖B‖ * ‖u‖ ^ 2 := by
    calc
      |B u u| = ‖B u u‖ := rfl
      _ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
      _ ≤ (‖B‖ * ‖u‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg u)
      _ = ‖B‖ * ‖u‖ ^ 2 := by ring
  have hlast : ‖B‖ * ‖u‖ ^ 2 ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff.le (sq_nonneg ‖u‖)
    have hmul' := mul_le_mul_of_nonneg_left hbound hδ.le
    have ae6Y := mul_le_mul_of_nonneg_left hinner hδ.le
    change c * ‖u‖ ^ 2 ≤ h.inner x u u at hbound
    nlinarith
  exact hB.trans hlast
omit [T3Space M] [Qz M] in
theorem pjf
    (g : RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : M)
    (Φ : Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S R r C : ℝ} (hr : 0 < r) (hC : 0 < C) (hRS : R ≤ S) (h3r : 3 * r < R)
    (hsource : Φ.source = Metric.ball 0 S) (htarget : Φ.target = g.ball q S)
    (ads : ∀ x ∈ Metric.ball 0 S, g.edist q (Φ x) = ENNReal.ofReal ‖x‖)
    (fkG : h.ball 0 (3 * r) ⊆ Metric.closedBall 0 R)
    (hnorm : ∀ x ∈ Metric.closedBall 0 R, ∀ v : Qa ℝ (Fin n),
      g.cV (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v) ≤ C * h.cV x v ∧
        h.cV x v ≤ C * g.cV (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v))
    (hstrict : R < S)
    {x y : Qa ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 r ∩ h.ball 0 r) (hy : y ∈ Metric.ball 0 r ∩ h.ball 0 r) :
    g.edist (Φ x) (Φ y) ≤ ENNReal.ofReal C * h.edist x y ∧
      h.edist x y ≤ ENNReal.ofReal C * g.edist (Φ x) (Φ y) := by
  have bAm : Metric.closedBall (0 : Qa ℝ (Fin n)) R ⊆ Φ.source := by
    rw [hsource]
    exact closedBall_subset_ball hstrict
  have he : Φ.toOpenPartialHomeomorph.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
  have hinv (z : M) (hz : z ∈ g.ball q (3 * r)) :
      z ∈ Φ.target ∧ Φ.symm z ∈ Metric.closedBall 0 R := by
    have hzS : z ∈ Φ.target := by
      rw [htarget]
      exact hz.trans_le (ENNReal.ofReal_le_ofReal (h3r.le.trans hRS))
    have hrad := ads (Φ.symm z) (by rw [← hsource]; exact Φ.map_target hzS)
    have hright : Φ (Φ.symm z) = z := Φ.right_inv hzS
    rw [hright] at hrad
    have hn : ‖Φ.symm z‖ < 3 * r := by
      change g.edist q z < ENNReal.ofReal (3 * r) at hz
      rw [hrad] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r)).mp hz
    refine ⟨hzS, ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hn.trans h3r).le
  have wL : ∀ z ∈ g.ball q (3 * r), ∀ v : Qb (𝓡 n) z,
      h.cV (Φ.symm z) (mfderiv (𝓡 n) (𝓡 n) Φ.symm z v) ≤ C * g.cV z v := by
    intro z hz v
    have hright : mfderiv (𝓡 n) (𝓡 n) Φ (Φ.symm z)
        (mfderiv (𝓡 n) (𝓡 n) Φ.symm z v) = v :=
      congrArg (fun A => A v) (he.comp_symm_deriv (hinv z hz).1)
    have hb := (hnorm (Φ.symm z) (hinv z hz).2
      (mfderiv (𝓡 n) (𝓡 n) Φ.symm z v)).2
    change h.cV (Φ.symm z) _ ≤
      C * g.cV (Φ (Φ.symm z)) _ at hb
    have eSO : Φ (Φ.symm z) = z := Φ.right_inv (hinv z hz).1
    rw [hright, eSO] at hb
    exact hb
  have cQ (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 r) :
      z ∈ Φ.source ∧ Φ z ∈ g.ball q r := by
    have hrS : r < S := by linarith
    have hzS : z ∈ Metric.ball 0 S := (Metric.ball_subset_ball hrS.le) hz
    refine ⟨by rwa [hsource], ?_⟩
    change g.edist q (Φ z) < ENNReal.ofReal r
    rw [ads z hzS]
    apply ENNReal.ofReal_lt_ofReal_iff hr |>.mpr
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  constructor
  · exact h.eSj g Φ 0 hr hC
      (fun z hz => (Φ.contMDiffOn.contMDiffAt
        (Φ.open_source.mem_nhds (bAm (fkG hz)))).of_le (by simp))
      (fun z hz v => (hnorm z (fkG hz) v).1) hx.2 hy.2
  · have hh := g.eSj h Φ.symm q hr hC
      (fun z hz => (Φ.symm.contMDiffOn.contMDiffAt
        (Φ.open_target.mem_nhds (hinv z hz).1)).of_le (by simp)) wL
      (cQ x hx.1).2 (cQ y hy.1).2
    have wrf : Φ.symm (Φ x) = x := Φ.left_inv (cQ x hx.1).1
    have jMd : Φ.symm (Φ y) = y := Φ.left_inv (cQ y hy.1).1
    rwa [wrf, jMd] at hh
theorem lHN
    (g : ℕ → RiemannianMetric n M)
    (h : RiemannianMetric n (Qa ℝ (Fin n))) (q : ℕ → M)
    (Φ : ℕ → Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {S : ℝ} (hS : 0 < S)
    (hsource : ∀ k, (Φ k).source = Metric.ball 0 S)
    (htarget : ∀ k, (Φ k).target = (g k).ball (q k) S)
    (ads : ∀ k x, x ∈ Metric.ball 0 S →
      (g k).edist (q k) (Φ k x) = ENNReal.ofReal ‖x‖)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V) (hzero : 0 ∈ V)
    (hconv : ∀ K : Set (Qa ℝ (Fin n)), Qr K → K ⊆ V →
      Qy (fun k => (g k).c7 (Φ k))
        h.jd atTop K) :
    ∃ W : Set (Qa ℝ (Fin n)), IsOpen W ∧ 0 ∈ W ∧ W ⊆ V ∧
      W ⊆ Metric.ball 0 S ∧
      Qy
        (fun k (z : Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
          ((g k).edist (Φ k z.1) (Φ k z.2)).toReal)
        (fun z => (h.edist z.1 z.2).toReal) atTop (W ×ˢ W) := by
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
  let R := min ρ S / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRρ : R < ρ := by
    have := min_le_left ρ S
    dsimp [R]
    linarith
  have hRS : R < S := by
    have := min_le_right ρ S
    dsimp [R]
    linarith
  have hKV : Metric.closedBall (0 : Qa ℝ (Fin n)) R ⊆ V :=
    (closedBall_subset_ball hRρ).trans hρV
  have cQ : ∃ a : ℝ, 0 < a ∧ h.ball 0 a ⊆ Metric.closedBall 0 R := by
    have hnb : Metric.ball (0 : Qa ℝ (Fin n)) R ∈ 𝓝 0 :=
      Metric.ball_mem_nhds _ hR
    obtain ⟨a, ha, hsub⟩ := (@Metric.mem_nhds_iff _
      h.toMetricSpace.toPseudoMetricSpace 0 _).mp hnb
    refine ⟨a, ha, ?_⟩
    rw [h.toMetricSpace_ball] at hsub
    exact hsub.trans ball_subset_closedBall
  obtain ⟨a, ha, eRB⟩ := cQ
  let r := min a R / 6
  have hr : 0 < r := by dsimp [r]; positivity
  have lst : 3 * r < R := by
    have := min_le_right a R
    dsimp [r]
    linarith
  have wrg : 3 * r ≤ a := by
    have := min_le_left a R
    dsimp [r]
    linarith
  have fkG : h.ball 0 (3 * r) ⊆ Metric.closedBall 0 R := by
    intro x hx
    exact eRB (hx.trans_le (ENNReal.ofReal_le_ofReal wrg))
  let W := Metric.ball (0 : Qa ℝ (Fin n)) r ∩ h.ball 0 r
  have hWo : IsOpen W := by
    apply isOpen_ball.inter
    rw [← h.toMetricSpace_ball]
    exact @isOpen_ball _ h.toMetricSpace.toPseudoMetricSpace 0 r
  have hW0 : (0 : Qa ℝ (Fin n)) ∈ W := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rw [← h.toMetricSpace_ball]
    exact @Metric.mem_ball_self _ h.toMetricSpace.toPseudoMetricSpace 0 r hr
  have hWr : W ⊆ Metric.closedBall (0 : Qa ℝ (Fin n)) R := by
    intro x hx
    exact ball_subset_closedBall ((Metric.ball_subset_ball (by linarith : r ≤ R)) hx.1)
  refine ⟨W, hWo, hW0, hWr.trans hKV,
    hWr.trans (closedBall_subset_ball hRS), ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let C := 1 + min (1 / 2) (ε / (4 * r))
  have hC : 1 < C := by
    have hh : 0 < min (1 / 2 : ℝ) (ε / (4 * r)) := lt_min (by norm_num) (by positivity)
    dsimp [C]
    linarith
  have yJ : (C - 1) * (2 * r) < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * r)).mp
      (min_le_right (1 / 2 : ℝ) (ε / (4 * r)))
    dsimp [C]
    nlinarith
  filter_upwards [pje g h Φ (isCompact_closedBall _ _)
    (hconv _ (isCompact_closedBall _ _) hKV) hC] with k hk z hz
  obtain ⟨yI, wL⟩ := pjf (g k) h (q k) (Φ k)
    hr (zero_lt_one.trans hC) hRS.le lst (hsource k) (htarget k)
    (ads k) fkG hk hRS hz.1 hz.2
  have fE2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.edist_ne_top z.1 z.2)) yI
  have lHY := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((g k).edist_ne_top (Φ k z.1) (Φ k z.2))) wL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_lt_one.trans hC).le] at fE2 lHY
  have abE : (h.edist z.1 z.2).toReal < 2 * r := by
    have hx : (h.edist 0 z.1).toReal < r :=
      (ENNReal.lt_ofReal_iff_toReal_lt (h.edist_ne_top 0 z.1)).mp hz.1.2
    have hy : (h.edist 0 z.2).toReal < r :=
      (ENNReal.lt_ofReal_iff_toReal_lt (h.edist_ne_top 0 z.2)).mp hz.2.2
    have ht := @dist_triangle _ h.toMetricSpace.toPseudoMetricSpace z.1 0 z.2
    rw [@dist_comm _ h.toMetricSpace.toPseudoMetricSpace z.1 0] at ht
    change (h.edist z.1 z.2).toReal ≤ (h.edist 0 z.1).toReal + (h.edist 0 z.2).toReal at ht
    linarith
  change |(h.edist z.1 z.2).toReal - ((g k).edist (Φ k z.1) (Φ k z.2)).toReal| < ε
  have hprod := mul_le_mul_of_nonneg_left abE.le (sub_pos.mpr hC).le
  apply abs_lt.mpr
  constructor
  · nlinarith
  · by_cases hh : ((g k).edist (Φ k z.1) (Φ k z.2)).toReal ≤ (h.edist z.1 z.2).toReal
    · have hm := mul_le_mul_of_nonneg_left hh (sub_pos.mpr hC).le
      nlinarith
    · linarith
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
theorem wuN
    {n : ℕ} {M : ℕ → Type*} [∀ k, Qc (M k)] [∀ k, T3Space (M k)]
    [∀ k, Qz (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)] [∀ k, Qf (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (q : ∀ k, ℕ → M k)
    (Φ : ∀ k, ℕ → Ja (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) (M k) ∞)
    {S r : ℝ} (hr : 0 < r) (hrS : 3 * r ≤ S)
    (hsource : ∀ k j, (Φ k j).source = Metric.ball 0 S)
    (htarget : ∀ k j, (Φ k j).target = (g k).ball (q k j) S)
    (ads : ∀ k j x, x ∈ Metric.ball 0 S →
      (g k).edist (q k j) (Φ k j x) = ENNReal.ofReal ‖x‖)
    (aBS : ∀ k j, ∀ x ∈ Metric.ball 0 (3 * r), ∀ v,
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (g k).c7 (Φ k j) x v v ∧
      (g k).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2)
    (akf : ∀ i j, ∃ A : ℝ, ∀ k, ((g k).edist (q k i) (q k j)).toReal ≤ A) :
    let X := Metric.ball (0 : Qa ℝ (Fin n)) r
    letI : Nonempty X := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : ℕ → ℕ → C(X × X, ℝ),
      (∀ i j, TendstoLocallyUniformly
        (fun k (z : X × X) => ((g (σ k)).edist (Φ (σ k) i z.1) (Φ (σ k) j z.2)).toReal)
        (D i j) atTop) ∧
      ∃ T : ℕ → ℕ → OpenPartialHomeomorph X X,
        (∀ i j (x y : X), x ∈ (T i j).source ∧ T i j x = y ↔ D i j (x, y) = 0) ∧
        (∀ i, (T i i).source = univ) ∧
        (∀ i x, T i i x = x) ∧
        (∀ i j l x, x ∈ (T i j).source → T i j x ∈ (T j l).source →
          x ∈ (T i l).source ∧ T j l (T i j x) = T i l x) ∧
        (∀ i j, IsClosed {z : X × X | z.1 ∈ (T i j).source ∧ T i j z.1 = z.2}) ∧
        ∀ i j x, x ∈ (T i j).source →
          Tendsto (fun k => Function.invFun (fun z : X => Φ (σ k) j z) (Φ (σ k) i x))
            atTop (𝓝 (T i j x)) := by
  let X := Metric.ball (0 : Qa ℝ (Fin n)) r
  let : ∀ k, Qw (M k) := fun k => (g k).toMetricSpace
  let : Nonempty X := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  let : LocallyCompactSpace X := Metric.isOpen_ball.locallyCompactSpace
  let e : ∀ k, ℕ → X → M k := fun k j x => Φ k j x
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball (by linarith)
  have hdist (k j : ℕ) (x y : X) :
      (1 / 2 : ℝ) * dist x y ≤ dist (e k j x) (e k j y) ∧
        dist (e k j x) (e k j y) ≤ (3 / 2 : ℝ) * dist x y := by
    have hh := (g k).toReal_edist_bounds_of_normal_pullback_bounds (q k j) (Φ k j)
      hr hrS (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 9 / 4)
      (hsource k j) (htarget k j) (ads k j) (aBS k j) x.property y.property
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Real.sqrt_div, h4, h9] at hh
    exact hh
  have zO (k j : ℕ) : LipschitzWith (3 / 2 : ℝ≥0) (e k j) :=
    LipschitzWith.of_dist_le_mul (fun x y => by simpa using (hdist k j x y).2)
  have hopen (k j : ℕ) : Topology.IsOpenEmbedding (e k j) := by
    have hs : (X : Set (Qa ℝ (Fin n))) ⊆ (Φ k j).source := by
      rw [hsource k j]
      exact hsub
    exact (Φ k j).toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp
      (Topology.IsOpenEmbedding.inclusion hs (Metric.isOpen_ball.preimage continuous_subtype_val))
  have hconn (k : ℕ) (p : M k) (s : ℝ) : IsPreconnected (Metric.ball p s) := by
    rw [(g k).toMetricSpace_ball]
    exact (g k).isPreconnected_ball p s
  have hb (i j : ℕ) (x y : X) : ∃ B : ℝ, ∀ k, dist (e k i x) (e k j y) ≤ B := by
    obtain ⟨A, hA⟩ := akf i j
    refine ⟨‖(x : Qa ℝ (Fin n))‖ + A + ‖(y : Qa ℝ (Fin n))‖, ?_⟩
    intro k
    have hx : dist (e k i x) (q k i) = ‖(x : Qa ℝ (Fin n))‖ := by
      rw [dist_comm]
      change ((g k).edist (q k i) (Φ k i x)).toReal = _
      rw [ads k i x (hsub x.property),
        ENNReal.toReal_ofReal (norm_nonneg _)]
    have hy : dist (q k j) (e k j y) = ‖(y : Qa ℝ (Fin n))‖ := by
      change ((g k).edist (q k j) (Φ k j y)).toReal = _
      rw [ads k j y (hsub y.property), ENNReal.toReal_ofReal (norm_nonneg _)]
    calc
      dist (e k i x) (e k j y) ≤
          dist (e k i x) (q k i) + dist (q k i) (q k j) + dist (q k j) (e k j y) :=
        (dist_triangle (e k i x) (q k j) (e k j y)).trans
          (add_le_add (dist_triangle (e k i x) (q k i) (q k j)) le_rfl)
      _ ≤ ‖(x : Qa ℝ (Fin n))‖ + A + ‖(y : Qa ℝ (Fin n))‖ := by
        rw [hx, hy]
        exact add_le_add (add_le_add le_rfl (hA k)) le_rfl
  exact adN.wuO (X := fun _ => X) e (fun _ => 3 / 2) zO
    (fun _ => 1 / 2) (fun _ => by norm_num) (fun k j x y => (hdist k j x y).1)
    hopen hconn hb
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, Qw (X i)]
  {D : ∀ i j, C(X i × X j, ℝ)}
  (O : avO X)
  (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
  {B : Type*} [Qw B] (f : ∀ i, X i → B)
  (hf : ∀ i j x y, dist (f i x) (f j y) = D i j (x, y))
def fkM : Quotient O.setoid → B :=
  Quotient.lift (fun a : Σ i, X i => f a.1 a.2) (by
    intro a b hab
    apply dist_eq_zero.mp
    exact (hf a.1 b.1 a.2 b.2).trans ((hrel a.1 b.1 a.2 b.2).mp hab))
@[simp] theorem ae7f (i : ι) (x : X i) :
    fkM O hrel f hf (O.include i x) = f i x := rfl
theorem wv5 :
    Function.Injective (fkM O hrel f hf) := by
  intro q r
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      intro hab
      apply Quotient.sound
      apply (hrel a.1 b.1 a.2 b.2).mpr
      exact (hf a.1 b.1 a.2 b.2).symm.trans (dist_eq_zero.mpr hab)
theorem wv6 :
    range (fkM O hrel f hf) = ⋃ i, range (f i) := by
  ext b
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Quotient.inductionOn with
    | h a => exact mem_iUnion.mpr ⟨a.1, ⟨a.2, rfl⟩⟩
  · intro hb
    obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hb
    exact ⟨O.include i x, rfl⟩
theorem wv7 (afe : ∀ i, Continuous (f i)) :
    Continuous (fkM O hrel f hf) :=
  (continuous_sigma fun i => afe i).quotient_lift _
theorem wv8 (S : Set (Quotient O.setoid)) :
    fkM O hrel f hf '' S = ⋃ i, f i '' (O.include i ⁻¹' S) := by
  ext b
  constructor
  · rintro ⟨q, hq, rfl⟩
    induction q using Quotient.inductionOn with
    | h a => exact mem_iUnion.mpr ⟨a.1, ⟨a.2, hq, rfl⟩⟩
  · intro hb
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hb
    exact ⟨O.include i x, hx, rfl⟩
theorem wv9 (hopen : ∀ i, IsOpenMap (f i)) :
    IsOpenMap (fkM O hrel f hf) := by
  intro S hS
  rw [wv8]
  exact isOpen_iUnion fun i => hopen i _
    (hS.preimage (O.buM i).continuous)
theorem wwa
    (hopen : ∀ i, Topology.IsOpenEmbedding (f i)) :
    Topology.IsOpenEmbedding (fkM O hrel f hf) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (wv7 O hrel f hf fun i => (hopen i).continuous)
    (wv5 O hrel f hf)
    (wv9 O hrel f hf fun i => (hopen i).isOpenMap)
end PoincareMT.adN
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.adL
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem wxw
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j) :
    letI := G.f9.aTE (G.m4.w9 0)
    ProperSpace G.f9.carrier := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : Qw G.f9.carrier :=
    G.f9.aTE (G.m4.w9 0)
  apply ProperSpace.of_seq_closedBall (x := G.m4.base)
    (r := fun i : ℕ => (i : ℝ)) tendsto_natCast_atTop_atTop
  apply Eventually.of_forall
  intro i
  have hcompact := G.lI4 hT hcover
    ((i : ℝ) + 1) (by positivity)
  have hball : G.m4.azx ((i : ℝ) + 1) =
      Metric.ball G.m4.base ((i : ℝ) + 1) :=
    (d5.dDV G.f9 (G.m4.w9 0)
      G.m4.base ((i : ℝ) + 1)).symm
  rw [hball] at hcompact
  apply hcompact.of_isClosed_subset isClosed_closedBall
  exact (closedBall_subset_ball (by linarith : (i : ℝ) < i + 1)).trans subset_closure
theorem lJd
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j)
    (arc : ∀ k, ℝ → (S.carrier (G.subsequence k)).carrier)
    (hbase : ∀ k, arc k 0 = (S.flow (G.subsequence k)).base)
    (hdist : ∀ s t : ℝ, Tendsto (fun k =>
      (((S.carrier (G.subsequence k)).bck
        ((S.flow (G.subsequence k)).w9 0)).edist (arc k s) (arc k t)).toReal)
      atTop (𝓝 |s - t|)) :
    letI := G.f9.aTE (G.m4.w9 0)
    ∃ gamma : ℝ → G.f9.carrier,
      Isometry gamma ∧ gamma 0 = G.m4.base ∧
      ∀ t : ℝ, Tendsto (fun k => ((G.embedding k).inverse (0, arc k t)).2)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (gamma t)) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : Qw G.f9.carrier :=
    G.f9.aTE (G.m4.w9 0)
  let : ProperSpace G.f9.carrier :=
    G.wxw hT hcover
  let plu := fun k t => ((G.embedding k).inverse (0, arc k t)).2
  have hbounded (t : ℝ) {A : ℝ} (hA : |t| < A) :
      ∀ᶠ k in atTop, arc k t ∈ (S.flow (G.subsequence k)).azx A := by
    have hd : Tendsto (fun k =>
        (((S.carrier (G.subsequence k)).bck
          ((S.flow (G.subsequence k)).w9 0)).edist
            (S.flow (G.subsequence k)).base (arc k t)).toReal) atTop (𝓝 |t|) := by
      simpa only [hbase, zero_sub, abs_neg] using hdist 0 t
    filter_upwards [hd.eventually (eventually_lt_nhds hA)] with k hk
    let Q := S.carrier (G.subsequence k)
    let : Qc Q.carrier := Q.topologicalSpace
    let : Qe (Qa ℝ (Fin n)) Q.carrier := Q.chartedSpace
    let : Qf (𝓡 n) ∞ Q.carrier := Q.isManifold
    let : T3Space Q.carrier := Q.t3Space
    let : Qz Q.carrier := ⟨Q.connected.isPreconnected⟩
    let g := (S.flow (G.subsequence k)).w9 0
    change g.edist (S.flow (G.subsequence k)).base (arc k t) < ENNReal.ofReal A
    exact (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top _ _)).mpr hk
  have wxA (k : ℕ) : plu k 0 = G.m4.base := by
    have hfp : ((G.embedding k).toFun (0, G.m4.base)).2 =
        (S.flow (G.subsequence k)).base := congrArg Prod.snd (G.ay7 k)
    dsimp [plu]
    rw [hbase, ← hfp]
    exact (G.embedding k).gD3 hT (G.a1H k)
  apply Poincare.air.Splitting.wxB wxA
  intro s t
  have hh := G.ww7 hT hcover
    (fun k => arc k s) (fun k => arc k t)
    (A := |s| + |t| + 1) (by positivity)
    (hbounded s (by linarith [abs_nonneg t]))
    (hbounded t (by linarith [abs_nonneg s])) (hdist s t)
  exact hh
end PoincareMT.adL
end
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem fQ7
    {g : RiemannianMetric n M} (D : aO g) (x : M) :
    let dR := fun
        (A B C E : (y : M) → Qb (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    ∃ K : Qb (𝓡 n) x →ₗ[ℝ]
        Qb (𝓡 n) x →ₗ[ℝ]
        Qb (𝓡 n) x →ₗ[ℝ]
        Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x,
      ∀ {U : Set M}, IsOpen U →
      ∀ (A B C E : (y : M) → Qb (𝓡 n) y),
        Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U →
        Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U →
        Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% C) U →
        Qd (𝓡 n)
          ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% E) U →
        x ∈ U → K (A x) (B x) (C x) (E x) = dR A B C E x := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
    D.connection B y (A y)
  let R := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (A B C W : (y : M) → Qb (𝓡 n) y) y =>
    N A (R B C W) y - R (N A B) C W y -
      R B (N A C) W y - R B C (N A W) y
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b := e.basisAt b0 he
  let E := e.localFrame b0
  let J3 (i j k : Fin n) :
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
    b.constr ℝ fun l => K (E i) (E j) (E k) (E l) x
  let J2 (i j : Fin n) : Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
    b.constr ℝ (J3 i j)
  let J1 (i : Fin n) : Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
    b.constr ℝ (J2 i)
  let J0 : Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
    b.constr ℝ J1
  refine ⟨J0, ?_⟩
  intro U hU A B C W hA hB hC hW hx
  change J0 (A x) (B x) (C x) (W x) = K A B C W x
  let V := U ∩ e.baseSet
  have hV : IsOpen V := hU.inter e.open_baseSet
  have hxV : x ∈ V := ⟨hx, he⟩
  let S := fun Q : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) V
  have hAV : S A := hA.mono inter_subset_left
  have hBV : S B := hB.mono inter_subset_left
  have hCV : S C := hC.mono inter_subset_left
  have hWV : S W := hW.mono inter_subset_left
  have hE (i : Fin n) : S (E i) :=
    (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i).mono inter_subset_right
  have hmd (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q)
      {y : M} (hy : y ∈ V) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Q) y :=
    (hQ.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (P Q : (y : M) → Qb (𝓡 n) y)
      (hP : S P) (hQ : S Q) : S (N P Q) :=
    D.baN hV P Q hP hQ
  have hR (P Q T : (y : M) → Qb (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hT : S T) : S (R P Q T) := by
    have hL : S (VectorField.mlieBracket (𝓡 n) P Q) := by
      intro y hy
      exact ((hP.contMDiffAt (hV.mem_nhds hy)).mlieBracket_vectorField
        (hQ.contMDiffAt (hV.mem_nhds hy)) (m := ⊤) (n := ⊤)
        (by simp)).contMDiffWithinAt
    exact ((hN P _ hP (hN Q T hQ hT)).sub_section
      (hN Q _ hQ (hN P T hP hT))).sub_section (hN _ T hL hT)
  choose T hT using fun y : M => cmH D y
  have heval (P Q W : (y : M) → Qb (𝓡 n) y)
      (hP : S P) (hQ : S Q) (hW : S W) {y : M} (hy : y ∈ V) :
      R P Q W y = T y (P y) (Q y) (W y) :=
    ((hT y (P y) (Q y) (W y)).trans
      (bSd D hV P Q W hP hQ hW hy)).symm
  let q := fun (i : Fin n) (Q : (y : M) → Qb (𝓡 n) y) y =>
    e.localFrameCoeff (𝓡 n) b0 i y (Q y)
  have hq (i : Fin n) (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q i Q) V :=
    contMDiffOn_localFrameCoeff b0 hV inter_subset_right hQ i
  have cFY (i : Fin n) (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (q i Q) x :=
    ((hq i Q hQ).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
  have gn9 (Q : (y : M) → Qb (𝓡 n) y) (i : Fin n)
      {y : M} (hy : y ∈ e.baseSet) :
      q i Q y = (e.basisAt b0 hy).repr (Q y) i :=
    e.localFrameCoeff_apply_of_mem_baseSet b0 hy Q i
  have bXk (i : Fin n) {y : M} (hy : y ∈ e.baseSet) :
      E i y = e.basisAt b0 hy i := e.localFrame_apply_of_mem_baseSet b0 hy
  have hrec (Q : (y : M) → Qb (𝓡 n) y)
      {y : M} (hy : y ∈ V) : Q y = ∑ i, q i Q y • E i y := by
    simpa only [gn9 Q _ hy.2, bXk _ hy.2] using
      ((e.basisAt b0 hy.2).sum_repr (Q y)).symm
  have hqx (Q : (y : M) → Qb (𝓡 n) y) (i : Fin n) :
      b.equivFun (Q x) i = q i Q x := by
    simpa only [Module.Basis.equivFun_apply] using (gn9 Q i he).symm
  have hlin (L : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x)
      (Q : (y : M) → Qb (𝓡 n) y) :
      L (Q x) = ∑ i, q i Q x • L (E i x) := by
    rw [hrec Q hxV, map_sum]
    simp only [map_smul]
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have cIV (Q : Fin n → (y : M) → Qb (𝓡 n) y)
      (hQ : ∀ i, Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (Q i)) x)
      (v : Qb (𝓡 n) x) :
      D.connection (fun y => ∑ i, Q i y) x v = ∑ i, D.connection (Q i) x v := by
    have aux (s : Finset (Fin n)) :
        D.connection (fun y => ∑ i ∈ s, Q i y) x v =
          ∑ i ∈ s, D.connection (Q i) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change D.connection (Q i + fun y => ∑ j ∈ s, Q j y) x v = _
        rw [hc.add (hQ i) (MDifferentiableAt.sum_section fun j _ => hQ j),
          add_apply, ih]
    exact aux Finset.univ
  have hframe (P Q : (y : M) → Qb (𝓡 n) y)
      (Z : Fin n → (y : M) → Qb (𝓡 n) y)
      (f : Fin n → M → ℝ) (hQ : S Q) (hZ : ∀ i, S (Z i))
      (hf : ∀ i, Qh (𝓡 n) 𝓘(ℝ, ℝ) (f i) x)
      (heq : ∀ y ∈ V, Q y = ∑ i, f i y • Z i y) :
      N P Q x = ∑ i, (f i x • N P (Z i) x +
        mvfderiv (𝓡 n) (f i) x (P x) • Z i x) := by
    have hs (i : Fin n) : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% ((f i) • Z i)) x := (hf i).smul_section (hmd _ (hZ i) hxV)
    have hloc := hc.congr_of_eventuallyEq (hmd Q hQ hxV)
      (MDifferentiableAt.sum_section fun i _ => hs i) Filter.univ_mem
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq)
    calc
      _ = D.connection (fun y => ∑ i, f i y • Z i y) x (P x) :=
        congrArg (fun L => L (P x)) hloc
      _ = ∑ i, D.connection ((f i) • Z i) x (P x) :=
        cIV (fun i => (f i) • Z i) hs (P x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [N, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
          congrArg (fun L => L (P x)) (hc.leibniz (hmd _ (hZ i) hxV) (hf i))
  have hdiff
      (F : ((y : M) → Qb (𝓡 n) y) → (y : M) → Qb (𝓡 n) y)
      (L : (y : M) → Qb (𝓡 n) y →ₗ[ℝ] Qb (𝓡 n) y)
      (hF : ∀ Q, S Q → S (F Q))
      (hFL : ∀ Q, S Q → ∀ y ∈ V, F Q y = L y (Q y))
      (P Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
      N P (F Q) x - L x (N P Q x) =
        ∑ i, q i Q x • (N P (F (E i)) x - L x (N P (E i) x)) := by
    have hFeq (y : M) (hy : y ∈ V) :
        F Q y = ∑ i, q i Q y • F (E i) y := by
      rw [hFL Q hQ y hy, hrec Q hy, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hFL (E i) (hE i) y hy]
    rw [hframe P (F Q) (fun i => F (E i)) (fun i => q i Q)
      (hF Q hQ) (fun i => hF (E i) (hE i)) (fun i => cFY i Q hQ) hFeq,
      hframe P Q E (fun i => q i Q) hQ hE (fun i => cFY i Q hQ)
        (fun y hy => hrec Q hy), map_sum]
    simp only [map_add, map_smul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hFL (E i) (hE i) x hxV, smul_sub]
    module
  have hKA (A B C W : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) :
      K A B C W x = ∑ i, q i A x • K (E i) B C W x := by
    let L : Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x :=
      (D.connection (R B C W) x).toLinearMap -
        (((T x).flip (C x)).flip (W x)).comp (D.connection B x).toLinearMap -
        ((T x (B x)).flip (W x)).comp (D.connection C x).toLinearMap -
        (T x (B x) (C x)).comp (D.connection W x).toLinearMap
    have zF (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
        K Q B C W x = L (Q x) := by
      dsimp only [K]
      rw [heval (N Q B) C W (hN Q B hQ hB) hC hW hxV,
        heval B (N Q C) W hB (hN Q C hQ hC) hW hxV,
        heval B C (N Q W) hB hC (hN Q W hQ hW) hxV]
      rfl
    rw [zF A hA, hlin L A]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
  have hKB (A B C W : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) :
      K A B C W x = ∑ i, q i B x • K A (E i) C W x := by
    let L := fun y => ((T y).flip (C y)).flip (W y)
    let Lc := ((T x).flip (N A C x)).flip (W x)
    let Lw := ((T x).flip (C x)).flip (N A W x)
    have zF (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
        K A Q C W x =
          (N A (R Q C W) x - L x (N A Q x)) - Lc (Q x) - Lw (Q x) := by
      dsimp only [K]
      rw [heval (N A Q) C W (hN A Q hA hQ) hC hW hxV,
        heval Q (N A C) W hQ (hN A C hA hC) hW hxV,
        heval Q C (N A W) hQ hC (hN A W hA hW) hxV]
      rfl
    rw [zF B hB,
      hdiff (fun Q => R Q C W) L (fun Q hQ => hR Q C W hQ hC hW)
        (fun Q hQ y hy => heval Q C W hQ hC hW hy) A B hB,
      hlin Lc B, hlin Lw B, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have hKC (A B C W : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) :
      K A B C W x = ∑ i, q i C x • K A B (E i) W x := by
    let L := fun y => (T y (B y)).flip (W y)
    let Lb := (T x (N A B x)).flip (W x)
    let Lw := (T x (B x)).flip (N A W x)
    have zF (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
        K A B Q W x =
          (N A (R B Q W) x - L x (N A Q x)) - Lb (Q x) - Lw (Q x) := by
      dsimp only [K]
      rw [heval (N A B) Q W (hN A B hA hB) hQ hW hxV,
        heval B (N A Q) W hB (hN A Q hA hQ) hW hxV,
        heval B Q (N A W) hB hQ (hN A W hA hW) hxV]
      dsimp only [L, Lb, Lw, LinearMap.flip_apply]
      module
    rw [zF C hC,
      hdiff (fun Q => R B Q W) L (fun Q hQ => hR B Q W hB hQ hW)
        (fun Q hQ y hy => heval B Q W hB hQ hW hy) A C hC,
      hlin Lb C, hlin Lw C, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have hKW (A B C W : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) (hW : S W) :
      K A B C W x = ∑ i, q i W x • K A B C (E i) x := by
    let L := fun y => T y (B y) (C y)
    let Lb := T x (N A B x) (C x)
    let Lc := T x (B x) (N A C x)
    have zF (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
        K A B C Q x =
          (N A (R B C Q) x - L x (N A Q x)) - Lb (Q x) - Lc (Q x) := by
      dsimp only [K]
      rw [heval (N A B) C Q (hN A B hA hB) hC hQ hxV,
        heval B (N A C) Q hB (hN A C hA hC) hQ hxV,
        heval B C (N A Q) hB hC (hN A Q hA hQ) hxV]
      dsimp only [L, Lb, Lc]
      module
    rw [zF W hW,
      hdiff (fun Q => R B C Q) L (fun Q hQ => hR B C Q hB hC hQ)
        (fun Q hQ y hy => heval B C Q hB hC hQ hy) A W hW,
      hlin Lb W, hlin Lc W, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [zF (E i) (hE i)]
    simp only [smul_sub]
  have hJ3 (i j k : Fin n)
      (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      J3 i j k (W x) = K (E i) (E j) (E k) W x := by
    dsimp only [J3]
    rw [Module.Basis.constr_apply_fintype]
    simp only [hqx W]
    exact (hKW (E i) (E j) (E k) W (hE i) (hE j) (hE k) hW).symm
  have hJ2 (i j : Fin n)
      (C W : (y : M) → Qb (𝓡 n) y) (hC : S C) (hW : S W) :
      J2 i j (C x) (W x) = K (E i) (E j) C W x := by
    calc
      _ = ∑ k, q k C x • J3 i j k (W x) := by
        dsimp only [J2]
        rw [Module.Basis.constr_apply_fintype]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, hqx C]
      _ = ∑ k, q k C x • K (E i) (E j) (E k) W x := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hJ3 i j k W hW]
      _ = _ := (hKC (E i) (E j) C W (hE i) (hE j) hC hW).symm
  have hJ1 (i : Fin n)
      (B C W : (y : M) → Qb (𝓡 n) y)
      (hB : S B) (hC : S C) (hW : S W) :
      J1 i (B x) (C x) (W x) = K (E i) B C W x := by
    calc
      _ = ∑ j, q j B x • J2 i j (C x) (W x) := by
        dsimp only [J1]
        rw [Module.Basis.constr_apply_fintype]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, hqx B]
      _ = ∑ j, q j B x • K (E i) (E j) C W x := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hJ2 i j C W hC hW]
      _ = _ := (hKB (E i) B C W (hE i) hB hC hW).symm
  calc
    _ = ∑ i, q i A x • J1 i (B x) (C x) (W x) := by
      dsimp only [J0]
      rw [Module.Basis.constr_apply_fintype]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hqx A]
    _ = ∑ i, q i A x • K (E i) B C W x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hJ1 i B C W hBV hCV hWV]
    _ = _ := (hKA A B C W hAV hBV hCV hWV).symm
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u v
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem jHB {g : RiemannianMetric n M}
    (D : aO g) (x : M) :
    ∃ R : Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x,
      ∀ u v w, R u v w = D.curvature x u v w := by
  have : T2Space (Qb (𝓡 n) x) :=
    FiberBundle.t2Space (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  obtain ⟨L, hL⟩ := cmH D x
  let e₁ : (Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x) ≃ₗ[ℝ]
      (Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x) :=
    LinearMap.toContinuousLinearMap
  let e₂ : (Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x) ≃ₗ[ℝ]
      (Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x) :=
    ((LinearEquiv.refl ℝ (Qb (𝓡 n) x)).arrowCongr e₁).trans
      LinearMap.toContinuousLinearMap
  refine ⟨(e₂.toLinearMap.comp L).toContinuousLinearMap, ?_⟩
  intro u v w
  exact hL u v w
theorem cRZ
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (D : (t : ℝ) → aO (g t)) :
    letI : Qg
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
    letI : Qj ℝ
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
    letI : Qg (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
    letI : Qj ℝ (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
    ∃ R : (t : ℝ) → (x : M) → Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x,
      (∀ t x u v w, R t x u v w = (D t).curvature x u v w) ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
        (fun p : ℝ × M => Bundle.TotalSpace.mk'
          (Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
          (E := fun x : M => Qb (𝓡 n) x →L[ℝ]
            Qb (𝓡 n) x →L[ℝ]
            Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
          p.2 (R p.1 p.2)) (J ×ˢ Set.univ) := by
  classical
  let : Qg
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
  let : Qj ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
  let : Qg (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
  let : Qj ℝ (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) := inferInstance
  choose R hR using fun t x => jHB (D t) x
  refine ⟨R, hR, ?_⟩
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p.2
  have hep : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
  let frame (a : Qa ℝ (Fin n)) (x : M) : Qb (𝓡 n) x :=
    e.symmL ℝ x a
  have hframe (a : Qa ℝ (Fin n)) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (frame a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro x hx
    simpa [frame, Trivialization.symmL_apply _ hx] using
      congrArg Prod.snd (e.apply_mk_symm hx a)
  let C (q : ℝ × M) : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n))
      (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
      (fun x => Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
      p.2 q.2 p.2 q.2 (R q.1 q.2)
  have hbase : ∀ᶠ q in 𝓝[J ×ˢ (Set.univ : Set M)] p, q.2 ∈ e.baseSet :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hep))
  have cQ : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ (Set.univ : Set M)] p := by
    filter_upwards [self_mem_nhdsWithin, hbase] with q hq hqe
    exact ⟨hq.1, hqe⟩
  have hC : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      C (J ×ˢ Set.univ) p := by
    apply dSw.mpr
    intro a
    apply dSw.mpr
    intro b
    apply dSw.mpr
    intro c
    have hs := o4j hg D e.open_baseSet
      (frame a) (frame b) (frame c) (hframe a) (hframe b) (hframe c)
    have hc := (Bundle.contMDiffWithinAt_totalSpace.mp
      ((hs p ⟨hp.1, hep⟩).mono_of_mem_nhdsWithin cQ)).2
    apply hc.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [hbase] with q hq
    have hqh : q.2 ∈ (trivializationAt
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x) p.2).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨hq, hq⟩
    dsimp [C]
    rw [inCoordinates_apply_eq₂
      (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n))
      (F₃ := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun x => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x)
      hq hq hqh]
    rw [← Trivialization.symmL_apply (R := ℝ) e hq a,
      ← Trivialization.symmL_apply (R := ℝ) e hq b]
    rw [Trivialization.linearMapAt_apply, if_pos hqh, hom_trivializationAt_apply]
    change e.linearMapAt ℝ q.2
      (R q.1 q.2 (frame a q.2) (frame b q.2) (frame c q.2)) = _
    rw [hR, Trivialization.linearMapAt_apply, if_pos hq]
  let F : ℝ × M → TotalSpace (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
      (fun x => Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ]
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x) :=
    fun q => TotalSpace.mk' (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) q.2 (R q.1 q.2)
  exact (contMDiffWithinAt_hom_bundle F (s := J ×ˢ Set.univ) (x₀ := p)).mpr
    ⟨contMDiffWithinAt_snd, hC⟩
theorem vP7
    {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) {U : Set M} (hU : IsOpen U) (k : ℕ)
    (X : Fin (k + 3) → ℝ → (y : M) → Qb (𝓡 n) y)
    (hX : ∀ j, Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        (X j p.1 p.2)) (J ×ˢ U))
    {x : M} (hx : x ∈ U) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    Qk
      (fun s => arL (F.connection s) k (fun j => X j s) x)
      (deriv (fun s => arL (F.connection s) k
        (fun j => X j t) x) t +
      ∑ j : Fin (k + 3), arL (F.connection t) k
        (Function.update (fun i => X i t) j (fun y => deriv (fun s => X j s y) t)) x) t := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  let : Qg (Qq ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) ℝ) := inferInstance
  let : Qj ℝ (Qq ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) ℝ) := inferInstance
  let : Qg (Qq ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) (Qb (𝓡 n) x)) := inferInstance
  let : Qj ℝ (Qq ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) (Qb (𝓡 n) x)) := inferInstance
  let K := fun s => arL (F.connection s) k
  let fRb := fun (j : Fin (k + 3)) (y : M) => deriv (fun s => X j s y) t
  let S := fun V : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) U
  have htJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hXs (j : Fin (k + 3)) (s : ℝ) (hs : s ∈ J) : S (X j s) :=
    (hX j).comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => ⟨hs, hy⟩)
  have aFr (j : Fin (k + 3)) :
      (∀ y ∈ U, Qk (fun s => X j s y) (fRb j y) t) ∧ S (fRb j) :=
    c1C (F.metric 0) hU (X j) (hX j) ht
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b0 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b := e.basisAt b0 he
  let E := e.localFrame b0
  have hE (i : Fin n) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i
  have hEx (i : Fin n) : E i x = b i := e.localFrame_apply_of_mem_baseSet b0 he
  let c (a : Fin (k + 3) → Fin n) :
      Qq ℝ (fun _ : Fin (k + 3) => Qb (𝓡 n) x) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (k + 3)) ℝ).compContinuousLinearMap
      (fun j => (b.coord (a j)).toContinuousLinearMap)
  have hc (a : Fin (k + 3) → Fin n) (v : Fin (k + 3) → Qb (𝓡 n) x) :
      c a v = ∏ j, b.repr (v j) (a j) := by
    simp only [c, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
  let T : ℝ → Qq ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) (Qb (𝓡 n) x) := fun s =>
    ∑ a : Fin (k + 3) → Fin n, (c a).smulRight (K s (fun j => E (a j)) x)
  have heval (s : ℝ) (V : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
      (hV : ∀ j, S (V j)) : T s (fun j => V j x) = K s V x := by
    obtain ⟨L, hL⟩ := cR1
      (F.connection s) k x
    have hcoeff (a : Fin (k + 3) → Fin n) :
        L (fun j => b (a j)) = K s (fun j => E (a j)) x := by
      simpa only [hEx] using hL e.open_baseSet (fun j => E (a j)) (fun j => hE (a j)) he
    calc
      T s (fun j => V j x) = ∑ a : Fin (k + 3) → Fin n,
          (∏ j, b.repr (V j x) (a j)) • L (fun j => b (a j)) := by
        simp only [T, sum_apply, ContinuousMultilinearMap.smulRight_apply, hc, hcoeff]
      _ = L (fun j => V j x) := by
        have hh := L.map_sum (fun (j : Fin (k + 3)) (i : Fin n) => b.repr (V j x) i • b i)
        simp only [L.map_smul_univ] at hh
        have hrec : (fun j => ∑ i : Fin n, b.repr (V j x) i • b i) = (fun j => V j x) :=
          funext (fun j => b.sum_repr (V j x))
        rw [hrec] at hh
        exact hh.symm
      _ = K s V x := hL hU V hV hx
  have hcoef (a : Fin (k + 3) → Fin n) :
      Qk (fun s => K s (fun j => E (a j)) x)
        (deriv (fun s => K s (fun j => E (a j)) x) t) t := by
    have acg := fQ1
      F.smooth F.connection e.open_baseSet k (fun j _ => E (a j))
      (fun j => (hE (a j)).comp (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) contMDiffOn_snd
        (fun _ hp => hp.2))
    exact (c1C (F.metric 0) e.open_baseSet
      (fun s => K s (fun j => E (a j))) acg ht).1 x he
  let lzj : Qq ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) (Qb (𝓡 n) x) :=
    ∑ a : Fin (k + 3) → Fin n, (c a).smulRight
      (deriv (fun s => K s (fun j => E (a j)) x) t)
  have hTd : Qk T lzj t := by
    apply HasDerivAt.fun_sum
    intro a _
    exact ((ContinuousMultilinearMap.smulRightL ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) (Qb (𝓡 n) x) (c a)).hasFDerivAt).comp_hasDerivAt
        t (hcoef a)
  have fOB : Qk (fun s => K s (fun j => X j t) x)
      (lzj (fun j => X j t x)) t := by
    have hh := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin (k + 3) => Qb (𝓡 n) x) (Qb (𝓡 n) x)
      (fun j => X j t x)).hasFDerivAt.comp_hasDerivAt t hTd
    apply hh.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun s =>
      (heval s (fun j => X j t) (fun j => hXs j t (interior_subset ht))).symm)
  have fRc : Qk (fun s => T s (fun j => X j s x))
      (lzj (fun j => X j t x) +
        ∑ j, T t (Function.update (fun i => X i t x) j (fRb j x))) t := by
    have hh := (hTd.hasFDerivAt.continuousMultilinearMap_apply
      (fun j => ((aFr j).1 x hx).hasFDerivAt)).hasDerivAt
    simpa using hh
  have aFt (j : Fin (k + 3)) :
      T t (Function.update (fun i => X i t x) j (fRb j x)) =
        K t (Function.update (fun i => X i t) j (fRb j)) x := by
    have hV : ∀ i, S (Function.update (fun i => X i t) j (fRb j) i) := by
      intro i
      by_cases hij : i = j
      · subst i
        simpa only [Function.update_self] using (aFr j).2
      · simpa only [Function.update_of_ne hij] using hXs i t (interior_subset ht)
    have hh := heval t (Function.update (fun i => X i t) j (fRb j)) hV
    convert hh using 1
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hij]
  have aak : (fun s => K s (fun j => X j s) x) =ᶠ[𝓝 t]
      (fun s => T s (fun j => X j s x)) := by
    filter_upwards [htJ] with s hs
    exact (heval s (fun j => X j s) (fun j => hXs j s hs)).symm
  have hh := fRc.congr_of_eventuallyEq aak
  rw [← fOB.deriv] at hh
  simpa only [aFt] using hh
set_option maxHeartbeats 2400000 in
theorem lyH
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ) (x0 : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let K := arL D k
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend V (b i)
    let kf := fun α : Fin (k + 3) → Fin n => K (fun r => E (α r)) x
    let kb := fun γ : Fin (k + 3) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
      K (fun r => ext (γ r)) x
    (∑ α, ∑ β, (∏ r, a (α r) (β r)) * g.inner x (kf α) (kf β)) =
      ∑ γ, g.inner x (kb γ) (kb γ) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  let K := arL D k
  let b := g.orthonormalBasis x
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let ext := fun i : ι => FiberBundle.extend V (b i)
  let kf := fun α : Fin (k + 3) → Fin n => K (fun r => E (α r)) x
  let kb := fun γ : Fin (k + 3) → ι => K (fun r => ext (γ r)) x
  change (∑ α, ∑ β, (∏ r, a (α r) (β r)) * g.inner x (kf α) (kf β)) =
    ∑ γ, g.inner x (kb γ) (kb γ)
  obtain ⟨T, hT⟩ := cR1 D k x
  have hE (i : Fin n) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have hET (α : Fin (k + 3) → Fin n) : T (fun r => E (α r) x) = kf α :=
    hT e.open_baseSet (fun r => E (α r)) (fun r => hE (α r)) hx
  let e0 := trivializationAt V (Qb (𝓡 n)) x
  have hx0 : x ∈ e0.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have biN (i : ι) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (ext i)) e0.baseSet := by
    have hc : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun _y : M => (e0 ⟨x, b i⟩).2) e0.baseSet := contMDiffOn_const
    have hec : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun y => (e0 ⟨y, ext i y⟩).2) e0.baseSet := by
      apply hc.congr
      intro y hy
      change (e0 ⟨y, e0.symm y (e0 ⟨x, b i⟩).2⟩).2 = (e0 ⟨x, b i⟩).2
      simpa only using congrArg Prod.snd (e0.apply_mk_symm hy (e0 ⟨x, b i⟩).2)
    intro y hy
    rw [e0.contMDiffWithinAt_section _ hy]
    exact hec y hy
  have hBT (γ : Fin (k + 3) → ι) : T (fun r => b (γ r)) = kb γ := by
    simpa only [ext, FiberBundle.extend_apply_self] using
      hT e0.open_baseSet (fun r => ext (γ r)) (fun r => biN (γ r)) hx0
  have hrec (z : Qb (𝓡 n) x) :
      z = ∑ i : Fin n, theta i x z • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V z) hx
  have caO (γ : Fin (k + 3) → ι) : kb γ =
      ∑ α : Fin (k + 3) → Fin n, (∏ r, theta (α r) x (b (γ r))) • kf α := by
    calc
      _ = T (fun r => b (γ r)) := (hBT γ).symm
      _ = T (fun r => ∑ i : Fin n, theta i x (b (γ r)) • E i x) :=
        congrArg T (funext fun r => hrec (b (γ r)))
      _ = ∑ α : Fin (k + 3) → Fin n,
          T (fun r => theta (α r) x (b (γ r)) • E (α r) x) :=
        T.map_sum (fun r i => theta i x (b (γ r)) • E i x)
      _ = _ := by simp only [MultilinearMap.map_smul_univ, hET]
  have htrace (i j : Fin n) : a i j =
      ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  calc
    _ = ∑ γ : Fin (k + 3) → ι,
        g.inner x (∑ α, (∏ r, theta (α r) x (b (γ r))) • kf α)
          (∑ β, (∏ r, theta (β r) x (b (γ r))) • kf β) :=
      o3q (g.inner x) a (fun p i => theta i x (b p))
        htrace kf kf
    _ = _ := by simp only [← caO]
set_option maxHeartbeats 2400000 in
theorem o3r
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ)
    {U : Set M} (hU : IsOpen U)
    (X : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
    (hX : ∀ r, Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X r)) U)
    {x : M} (hx : x ∈ U) :
    let K := arL D k
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    let kb := fun γ : Fin (k + 3) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
      K (fun r => ext (γ r)) x
    g.cV x (K X x) ≤ Real.sqrt (∑ γ, g.inner x (kb γ) (kb γ)) *
      ∏ r, g.cV x (X r x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let K := arL D k
  let b := g.orthonormalBasis x
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let ext := fun i : ι => FiberBundle.extend V (b i)
  let kb := fun γ : Fin (k + 3) → ι => K (fun r => ext (γ r)) x
  let q := ∑ γ : Fin (k + 3) → ι, g.inner x (kb γ) (kb γ)
  have hpair (z : Qb (𝓡 n) x) : g.inner x z z = ‖z‖ ^ 2 :=
    real_inner_self_eq_norm_sq z
  have hnorm (z : Qb (𝓡 n) x) : g.cV x z = ‖z‖ := by
    rw [RiemannianMetric.cV, hpair, Real.sqrt_sq (norm_nonneg _)]
  change g.cV x (K X x) ≤ Real.sqrt q * ∏ r, g.cV x (X r x)
  simp only [hnorm]
  obtain ⟨T, hT⟩ := cR1 D k x
  let v : Fin (k + 3) → Qb (𝓡 n) x := fun r => X r x
  have hTv : T v = K X x := hT hU X hX hx
  let e := trivializationAt V (Qb (𝓡 n)) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have biN (i : ι) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (ext i)) e.baseSet := by
    have hc : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun _y : M => (e ⟨x, b i⟩).2) e.baseSet := contMDiffOn_const
    have hec : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun y => (e ⟨y, ext i y⟩).2) e.baseSet := by
      apply hc.congr
      intro y hy
      change (e ⟨y, e.symm y (e ⟨x, b i⟩).2⟩).2 = (e ⟨x, b i⟩).2
      simpa only using congrArg Prod.snd (e.apply_mk_symm hy (e ⟨x, b i⟩).2)
    intro y hy
    rw [e.contMDiffWithinAt_section _ hy]
    exact hec y hy
  let tb := fun γ : Fin (k + 3) → ι => T (fun r => b (γ r))
  have htb (γ : Fin (k + 3) → ι) : tb γ = kb γ := by
    simpa only [ext, FiberBundle.extend_apply_self] using
      hT e.open_baseSet (fun r => ext (γ r)) (fun r => biN (γ r)) hxe
  let c := fun γ : Fin (k + 3) → ι => ∏ r, b.repr (v r) (γ r)
  have caO : T v = ∑ γ : Fin (k + 3) → ι, c γ • tb γ := by
    calc
      _ = T (fun r => ∑ i : ι, b.repr (v r) i • b i) :=
        congrArg T (funext fun r => (b.sum_repr (v r)).symm)
      _ = ∑ γ : Fin (k + 3) → ι, T (fun r => b.repr (v r) (γ r) • b (γ r)) :=
        T.map_sum (fun r i => b.repr (v r) i • b i)
      _ = _ := by simp only [MultilinearMap.map_smul_univ, c, tb]
  let H := ∏ r : Fin (k + 3), ‖v r‖
  have azW (z : Qb (𝓡 n) x) :
      ∑ i : ι, b.repr z i ^ 2 = ‖z‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_sq_inner_right z
  have aiL : (∑ γ : Fin (k + 3) → ι, |c γ| ^ 2) = H ^ 2 := by
    calc
      _ = ∑ γ : Fin (k + 3) → ι, ∏ r, b.repr (v r) (γ r) ^ 2 := by
        simp only [c, sq_abs, Finset.prod_pow]
      _ = ∏ r : Fin (k + 3), ∑ i : ι, b.repr (v r) i ^ 2 :=
        (Fintype.prod_sum (fun r i => b.repr (v r) i ^ 2)).symm
      _ = ∏ r : Fin (k + 3), ‖v r‖ ^ 2 := by simp only [azW]
      _ = H ^ 2 := by dsimp only [H]; rw [Finset.prod_pow]
  have hq : q = ∑ γ : Fin (k + 3) → ι, ‖tb γ‖ ^ 2 := by
    simp only [q, htb, hpair]
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  let S := ∑ γ : Fin (k + 3) → ι, |c γ| * ‖tb γ‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 3) → ι))
    (fun γ => |c γ|) (fun γ => ‖tb γ‖)
  change S ^ 2 ≤ _ at hcs
  rw [aiL, ← hq] at hcs
  have hbound : S ≤ Real.sqrt q * H := by
    have hS0 : 0 ≤ S := by dsimp only [S]; positivity
    have hright : 0 ≤ Real.sqrt q * H := by dsimp only [H]; positivity
    have aek : S ^ 2 ≤ (Real.sqrt q * H) ^ 2 := by
      calc
        _ ≤ H ^ 2 * q := hcs
        _ = _ := by rw [mul_pow (Real.sqrt q) H 2, Real.sq_sqrt hq0]; ring
    exact (sq_le_sq₀ hS0 hright).mp aek
  calc
    ‖K X x‖ = ‖T v‖ := congrArg norm hTv.symm
    _ = ‖∑ γ : Fin (k + 3) → ι, c γ • tb γ‖ := congrArg norm caO
    _ ≤ ∑ γ : Fin (k + 3) → ι, ‖c γ • tb γ‖ := norm_sum_le _ _
    _ = S := by simp only [S, norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt q * H := hbound
theorem o4p
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ)
    {U : Set M} (hU : IsOpen U)
    (X : Fin (k + 3) → (y : M) → Qb (𝓡 n) y)
    (hX : ∀ r, Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X r)) U)
    {x : M} (hx : x ∈ U) (w : Qb (𝓡 n) x) :
    let K := arL D k
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    let kb := fun γ : Fin (k + 3) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
      K (fun r => ext (γ r)) x
    |g.inner x (K X x) w| ≤ Real.sqrt (∑ γ, g.inner x (kb γ) (kb γ)) *
      (∏ r, g.cV x (X r x)) * g.cV x w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm (z : Qb (𝓡 n) x) : g.cV x z = ‖z‖ := by
    rw [RiemannianMetric.cV, show g.inner x z z = ‖z‖ ^ 2 from
      real_inner_self_eq_norm_sq z, Real.sqrt_sq (norm_nonneg _)]
  have hpair (z : Qb (𝓡 n) x) :
      |g.inner x z w| ≤ g.cV x z * g.cV x w := by
    rw [hnorm, hnorm]
    exact abs_real_inner_le_norm z w
  have hvec := o3r D k hU X hX hx
  dsimp only at hvec ⊢
  exact (hpair _).trans (mul_le_mul_of_nonneg_right hvec (Real.sqrt_nonneg _))
theorem vQ4
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x0 x : M)
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet)
    (T : MultilinearMap ℝ (fun _ : Fin 4 => Qb (𝓡 n) x) ℝ) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let b := g.orthonormalBasis x
    (∑ γ : Fin 4 → Fin n,
      a (γ 0) (γ 1) * a (γ 2) (γ 3) * T (fun r => E (γ r) x)) =
      ∑ p, ∑ q, T ![b p, b p, b q, b q] := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ) x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let c := fun (p : ι) (i : Fin n) => theta i x (b p)
  let f := fun γ : Fin 4 → Fin n => T (fun r => E (γ r) x)
  change (∑ γ : Fin 4 → Fin n, a (γ 0) (γ 1) * a (γ 2) (γ 3) * f γ) =
    ∑ p : ι, ∑ q : ι, T ![b p, b p, b q, b q]
  have hrec (z : Qb (𝓡 n) x) :
      z = ∑ i : Fin n, theta i x z • E i x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V z) hx
  have htrace (i j : Fin n) : a i j = ∑ p : ι, c p i * c p j :=
    cR0 g x0 x hx i j
  have hexpand (p q : ι) : T ![b p, b p, b q, b q] =
      ∑ γ : Fin 4 → Fin n,
        (c p (γ 0) * c p (γ 1) * c q (γ 2) * c q (γ 3)) * f γ := by
    let Z : Fin 4 → Qb (𝓡 n) x := ![b p, b p, b q, b q]
    change T Z = _
    calc
      T Z = T (fun r => ∑ i : Fin n, theta i x (Z r) • E i x) :=
        congrArg T (funext fun r => hrec (Z r))
      _ = ∑ γ : Fin 4 → Fin n,
          T (fun r => theta (γ r) x (Z r) • E (γ r) x) :=
        T.map_sum (fun (r : Fin 4) (i : Fin n) => theta i x (Z r) • E i x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [MultilinearMap.map_smul_univ, Fin.prod_univ_four]
        rfl
  symm
  calc
    _ = ∑ p : ι, ∑ q : ι, ∑ γ : Fin 4 → Fin n,
        (c p (γ 0) * c p (γ 1) * c q (γ 2) * c q (γ 3)) * f γ := by
      simp_rw [hexpand]
    _ = ∑ p : ι, ∑ γ : Fin 4 → Fin n, ∑ q : ι,
        (c p (γ 0) * c p (γ 1) * c q (γ 2) * c q (γ 3)) * f γ := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_comm
    _ = ∑ γ : Fin 4 → Fin n, ∑ p : ι, ∑ q : ι,
        (c p (γ 0) * c p (γ 1) * c q (γ 2) * c q (γ 3)) * f γ :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [htrace, htrace]
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      ring
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vOi
    {g : RiemannianMetric n M} (D : aO g) (p q : ℕ)
    {σ : Type v} [Fintype σ]
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (σ ⊕ Fin 4)) (x0 : M) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let K := arL D
    let low := fun r (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) y =>
      g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
    let fill := fun (X : σ → (y : M) → Qb (𝓡 n) y)
      (γ : Fin 4 → Fin n) s => Sum.elim X (fun j => E (γ j)) (slots s)
    let Q := fun (X : σ → (y : M) → Qb (𝓡 n) y) y =>
      ∑ γ : Fin 4 → Fin n, (a y (γ 0) (γ 1) * a y (γ 2) (γ 3)) *
        (low p (fun j => fill X γ (Sum.inl j)) y *
          low q (fun j => fill X γ (Sum.inr j)) y)
    ∀ (X : σ → (y : M) → Qb (𝓡 n) y),
      (∀ s, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X s)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      (∀ s, g.cV x (X s x) ≤ 1) →
      let b := g.orthonormalBasis x
      let ext := fun i => FiberBundle.extend V (b i)
      let ell := fun r =>
        Real.sqrt (∑ γ : Fin (r + 3) → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
          g.inner x (K r (fun j => ext (γ j)) x) (K r (fun j => ext (γ j)) x))
      |Q X x| ≤ (n : ℝ) ^ 2 * ell p * ell q := by
  classical
  dsimp only
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let K := arL D
  let low := fun r (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) y =>
    g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  let fill := fun (X : σ → (y : M) → Qb (𝓡 n) y)
    (γ : Fin 4 → Fin n) s => Sum.elim X (fun j => E (γ j)) (slots s)
  let Q := fun (X : σ → (y : M) → Qb (𝓡 n) y) y =>
    ∑ γ : Fin 4 → Fin n, (a y (γ 0) (γ 1) * a y (γ 2) (γ 3)) *
      (low p (fun j => fill X γ (Sum.inl j)) y *
        low q (fun j => fill X γ (Sum.inr j)) y)
  intro X hX x hx hunit
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let ext := fun i : ι => FiberBundle.extend V (b i)
  let ell := fun r =>
    Real.sqrt (∑ γ : Fin (r + 3) → ι,
      g.inner x (K r (fun j => ext (γ j)) x) (K r (fun j => ext (γ j)) x))
  change |Q X x| ≤ (n : ℝ) ^ 2 * ell p * ell q
  let T := fun r => Classical.choose
    (cR1 D r x)
  have hT (r : ℕ) {U : Set M} (hU : IsOpen U)
      (Z : Fin (r + 3) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Z j)) U)
      (hxU : x ∈ U) : T r (fun j => Z j x) = K r Z x :=
    Classical.choose_spec
      (cR1 D r x) hU Z hZ hxU
  let L : (r : ℕ) → MultilinearMap ℝ
      (fun _ : Fin (r + 4) => Qb (𝓡 n) x) ℝ := fun r => MultilinearMap.mk'
    (fun z : Fin (r + 4) → Qb (𝓡 n) x =>
      g.inner x (T r (Fin.init z)) (z (Fin.last (r + 3))))
    (by
      intro z j u v
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.init_update_last, Function.update_self, map_add]
      · simp only [Fin.init_update_castSucc,
          Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          (T r).map_update_add, map_add, add_apply])
    (by
      intro z j c u
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.init_update_last, Function.update_self, map_smul]
      · simp only [Fin.init_update_castSucc,
          Function.update_of_ne (Fin.castSucc_ne_last i).symm,
          (T r).map_update_smul, map_smul, smul_apply])
  have hL (r : ℕ) {U : Set M} (hU : IsOpen U)
      (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Z j)) U)
      (hxU : x ∈ U) : L r (fun j => Z j x) = low r Z x := by
    change g.inner x (T r (fun j => Fin.init Z j x)) (Z (Fin.last (r + 3)) x) = _
    rw [hT r hU (Fin.init Z) (fun j => hZ j.castSucc) hxU]
  let A : MultilinearMap ℝ
      (fun _ : Fin (p + 4) ⊕ Fin (q + 4) => Qb (𝓡 n) x) ℝ :=
    ((L p).smulRight (L q)).uncurrySum
  let W : MultilinearMap ℝ (fun _ : Fin 4 => Qb (𝓡 n) x) ℝ :=
    (A.domDomCongr slots).currySum (fun s => X s x)
  have hW (z : Fin 4 → Qb (𝓡 n) x) :
      W z =
        L p (fun j => Sum.elim (fun s => X s x) z (slots (Sum.inl j))) *
          L q (fun j => Sum.elim (fun s => X s x) z (slots (Sum.inr j))) := rfl
  have o4q {U : Set M} (hU : IsOpen U)
      (Y : Fin 4 → (y : M) → Qb (𝓡 n) y)
      (hXU : ∀ s, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X s)) U)
      (hY : ∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Y j)) U)
      (hxU : x ∈ U) :
      W (fun j => Y j x) =
        low p (fun j => Sum.elim X Y (slots (Sum.inl j))) x *
          low q (fun j => Sum.elim X Y (slots (Sum.inr j))) x := by
    have hval (s : σ ⊕ Fin 4) :
        Sum.elim (fun s => X s x) (fun j => Y j x) s = Sum.elim X Y s x := by
      cases s <;> rfl
    have hXY (s : σ ⊕ Fin 4) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Sum.elim X Y s)) U := by
      cases s with
      | inl s => exact hXU s
      | inr j => exact hY j
    rw [hW]
    simp only [hval]
    rw [hL p hU _ (fun j => hXY _) hxU, hL q hU _ (fun j => hXY _) hxU]
  have hE (i : Fin n) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have hQ : Q X x = ∑ γ : Fin 4 → Fin n,
      (a x (γ 0) (γ 1) * a x (γ 2) (γ 3)) * W (fun r => E (γ r) x) := by
    apply Finset.sum_congr rfl
    intro γ _
    rw [o4q e.open_baseSet (fun r => E (γ r)) hX (fun r => hE _) hx]
  have htrace := vQ4 g x0 x hx W
  change (∑ γ : Fin 4 → Fin n,
      (a x (γ 0) (γ 1) * a x (γ 2) (γ 3)) * W (fun r => E (γ r) x)) =
    ∑ i : ι, ∑ j : ι, W ![b i, b i, b j, b j] at htrace
  have hnonneg (z : Qb (𝓡 n) x) : 0 ≤ g.cV x z :=
    Real.sqrt_nonneg _
  have hnorm (z : Qb (𝓡 n) x) : g.cV x z = ‖z‖ := by
    rw [RiemannianMetric.cV,
      show g.inner x z z = ‖z‖ ^ 2 from real_inner_self_eq_norm_sq z,
      Real.sqrt_sq (norm_nonneg _)]
  have o4r (r : ℕ) {U : Set M} (hU : IsOpen U)
      (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Z j)) U)
      (hxU : x ∈ U) (jGV : ∀ j, g.cV x (Z j x) ≤ 1) :
      |low r Z x| ≤ ell r := by
    have hh := o4p D r hU
      (Fin.init Z) (fun j => hZ j.castSucc) hxU (Z (Fin.last (r + 3)) x)
    change |low r Z x| ≤ ell r * (∏ j : Fin (r + 3),
      g.cV x (Z j.castSucc x)) * g.cV x (Z (Fin.last (r + 3)) x) at hh
    have hp : (∏ j : Fin (r + 3), g.cV x (Z j.castSucc x)) ≤ 1 :=
      Finset.prod_le_one (fun j _ => hnonneg _) (fun j _ => jGV j.castSucc)
    have hall : (∏ j : Fin (r + 3), g.cV x (Z j.castSucc x)) *
        g.cV x (Z (Fin.last (r + 3)) x) ≤ 1 := by
      simpa only [one_mul] using
        mul_le_mul hp (jGV (Fin.last (r + 3))) (hnonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    calc
      _ ≤ ell r * (∏ j : Fin (r + 3), g.cV x (Z j.castSucc x)) *
          g.cV x (Z (Fin.last (r + 3)) x) := hh
      _ = ell r * ((∏ j : Fin (r + 3), g.cV x (Z j.castSucc x)) *
          g.cV x (Z (Fin.last (r + 3)) x)) := mul_assoc _ _ _
      _ ≤ ell r * 1 := mul_le_mul_of_nonneg_left hall (Real.sqrt_nonneg _)
      _ = ell r := mul_one _
  let ex := trivializationAt V (Qb (𝓡 n)) x
  have hxx : x ∈ ex.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have biN (i : ι) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (ext i)) ex.baseSet := by
    have hc : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun _y : M => (ex ⟨x, b i⟩).2) ex.baseSet := contMDiffOn_const
    have hec : Qd (𝓡 n) 𝓘(ℝ, V) ∞
        (fun y => (ex ⟨y, ext i y⟩).2) ex.baseSet := by
      apply hc.congr
      intro y hy
      change (ex ⟨y, ex.symm y (ex ⟨x, b i⟩).2⟩).2 = (ex ⟨x, b i⟩).2
      simpa only using congrArg Prod.snd (ex.apply_mk_symm hy (ex ⟨x, b i⟩).2)
    intro y hy
    rw [ex.contMDiffWithinAt_section _ hy]
    exact hec y hy
  let U := e.baseSet ∩ ex.baseSet
  have hU : IsOpen U := e.open_baseSet.inter ex.open_baseSet
  have hxU : x ∈ U := ⟨hx, hxx⟩
  have hterm (i j : ι) : |W ![b i, b i, b j, b j]| ≤ ell p * ell q := by
    let Y := fun r : Fin 4 => ext (![i, i, j, j] r)
    have hY : ∀ r, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Y r)) U :=
      fun r => (biN _).mono inter_subset_right
    have hXY (s : σ ⊕ Fin 4) :
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (Sum.elim X Y s)) U := by
      cases s with
      | inl s => exact (hX s).mono inter_subset_left
      | inr r => exact hY r
    have o4s (s : σ ⊕ Fin 4) : g.cV x (Sum.elim X Y s x) ≤ 1 := by
      cases s with
      | inl s => exact hunit s
      | inr r =>
        simp only [Sum.elim_inr, Y, ext, FiberBundle.extend_apply_self, hnorm]
        exact (b.norm_eq_one _).le
    have hYx : (fun r => Y r x) = ![b i, b i, b j, b j] := by
      funext r
      fin_cases r <;> simp [Y, ext]
    rw [← hYx, o4q hU Y (fun s => (hX s).mono inter_subset_left) hY hxU, abs_mul]
    exact mul_le_mul
      (o4r p hU _ (fun r => hXY _) hxU (fun r => o4s _))
      (o4r q hU _ (fun r => hXY _) hxU (fun r => o4s _))
      (abs_nonneg _) (Real.sqrt_nonneg _)
  have hdim : Fintype.card ι = n := by
    dsimp only [ι]
    rw [Fintype.card_fin, VectorBundle.finrank_eq ℝ V (TangentSpace (𝓡 n)) x,
      finrank_euclideanSpace_fin]
  rw [hQ, htrace]
  calc
    _ ≤ ∑ i : ι, |∑ j : ι, W ![b i, b i, b j, b j]| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |W ![b i, b i, b j, b j]| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, ell p * ell q :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = (n : ℝ) ^ 2 * ell p * ell q := by
      simp only [Finset.sum_const, Finset.card_univ, hdim, nsmul_eq_mul]
      ring
theorem o3s
    {g : RiemannianMetric n M} (D : aO g) (k : ℕ) (x : M) :
    let K := arL D k
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    let kb := fun γ : Fin (k + 3) →
        Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
      K (fun r => ext (γ r)) x
    let Q := ∑ γ, g.inner x (kb γ) (kb γ)
    0 ≤ Q ∧ Q = (Real.sqrt Q) ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K := arL D k
  let b := g.orthonormalBasis x
  let ext := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let kb := fun γ : Fin (k + 3) →
      Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
    K (fun r => ext (γ r)) x
  let Q := ∑ γ, g.inner x (kb γ) (kb γ)
  change 0 ≤ Q ∧ Q = (Real.sqrt Q) ^ 2
  have hQ : 0 ≤ Q := by
    apply Finset.sum_nonneg
    intro γ _
    rw [show g.inner x (kb γ) (kb γ) = ‖kb γ‖ ^ 2 from
      real_inner_self_eq_norm_sq (kb γ)]
    exact sq_nonneg _
  exact ⟨hQ, (Real.sq_sqrt hQ).symm⟩
theorem o3u
    {g : RiemannianMetric n M} (D : aO g) (x : M) :
    let K := arL D 0
    let b := g.orthonormalBasis x
    let ext := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    let kb := fun γ : Fin (0 + 3) →
        Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
      K (fun r => ext (γ r)) x
    Real.sqrt (∑ γ, g.inner x (kb γ) (kb γ)) =
      D.iQ x := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let ι := Fin (Module.finrank ℝ (Qb (𝓡 n) x))
  let b := g.orthonormalBasis x
  let R := fun i j k : ι => D.curvature x (b i) (b j) (b k)
  change Real.sqrt (∑ γ : Fin 3 → ι, g.inner x (R (γ 0) (γ 1) (γ 2))
      (R (γ 0) (γ 1) (γ 2))) =
    Real.sqrt (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      D.jW x (b i) (b j) (b k) (b l) ^ 2)
  apply congrArg Real.sqrt
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    Equiv.ofBijective (fun p => ![p.1, p.2.1, p.2.2]) (by
      constructor
      · intro p q h
        apply Prod.ext
        · exact congrFun h 0
        · apply Prod.ext
          · exact congrFun h 1
          · exact congrFun h 2
      · intro f
        exact ⟨(f 0, f 1, f 2), by funext i; fin_cases i <;> rfl⟩)
  have hsum : (∑ p : ι × ι × ι, g.inner x (R p.1 p.2.1 p.2.2)
      (R p.1 p.2.1 p.2.2)) =
      ∑ γ : Fin 3 → ι, g.inner x (R (γ 0) (γ 1) (γ 2))
        (R (γ 0) (γ 1) (γ 2)) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [← hsum]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have eRn (k : ι) : g.inner x (R i j k) (R i j k) =
      ∑ l : ι, D.jW x (b i) (b j) (b l) (b k) ^ 2 := by
    rw [show g.inner x (R i j k) (R i j k) = ‖R i j k‖ ^ 2 from
      real_inner_self_eq_norm_sq (R i j k)]
    have hh := (b.sum_sq_inner_left (R i j k)).symm
    change ‖R i j k‖ ^ 2 = ∑ l : ι, g.inner x (R i j k) (b l) ^ 2 at hh
    simpa only [R, aO.jW] using hh
  simp_rw [eRn]
  exact Finset.sum_comm
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Set
universe u v
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem o3X
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (A B C : (x : M) → Qb (𝓡 n) x)
    (hA : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
    (hB : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U)
    (hC : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% C) U)
    {x : M} (hx : x ∈ U)
    {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    let dR := fun
        (A B C E : (y : M) → Qb (𝓡 n) y) (y : M) =>
      D.connection (fun z => D.abO B C E z) y (A y) -
        D.abO
          (fun z => D.connection B z (A z)) C E y -
        D.abO B
          (fun z => D.connection C z (A z)) E y -
        D.abO B C
          (fun z => D.connection E z (A z)) y
    let a4r := fun
        (A B C : (y : M) → Qb (𝓡 n) y) (y : M) =>
      mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
        D.e4 y (D.connection B y (A y)) (C y) -
        D.e4 y (B y) (D.connection C y (A y))
    a4r A B C x =
      ∑ i, b.repr
        (dR A (FiberBundle.extend (Qa ℝ (Fin n)) (b i)) B C x) i := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out (m := (2 : ℕ∞ω))))
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b0 := b.map (e.linearEquivAt (R := ℝ) x he)
  let V := U ∩ e.baseSet
  have hV : IsOpen V := hU.inter e.open_baseSet
  have hxV : x ∈ V := ⟨hx, he⟩
  let E := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let θ := e.localFrameCoeff (𝓡 n) b0
  let q := fun (i : ι) (W : (y : M) → Qb (𝓡 n) y) y => θ i y (W y)
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
    D.connection B y (A y)
  let L := VectorField.mlieBracket (𝓡 n) (M := M)
  let R := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    D.abO A B C y
  let K := fun (A B C W : (y : M) → Qb (𝓡 n) y) y =>
    N A (R B C W) y - R (N A B) C W y -
      R B (N A C) W y - R B C (N A W) y
  let H := fun (A B C : (y : M) → Qb (𝓡 n) y) y =>
    mvfderiv (𝓡 n) (fun z => D.e4 z (B z) (C z)) y (A y) -
      D.e4 y (N A B y) (C y) - D.e4 y (B y) (N A C y)
  let S := fun W : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) V
  have hAV : S A := hA.mono inter_subset_left
  have hBV : S B := hB.mono inter_subset_left
  have hCV : S C := hC.mono inter_subset_left
  have hmd (W : (y : M) → Qb (𝓡 n) y) (hW : S W)
      {y : M} (hy : y ∈ V) :
      Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% W) y :=
    (hW.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (N A B) :=
    D.baN hV A B hA hB
  have hL (A B : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) : S (L A B) := by
    intro y hy
    exact ((hA.contMDiffAt (hV.mem_nhds hy)).mlieBracket_vectorField
      (hB.contMDiffAt (hV.mem_nhds hy)) (m := ⊤) (n := ⊤) (by simp)).contMDiffWithinAt
  have hR (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) : S (R A B C) :=
    ((hN A _ hA (hN B C hB hC)).sub_section
      (hN B _ hB (hN A C hA hC))).sub_section
        (hN _ C (hL A B hA hB) hC)
  have bXk (i : ι) {y : M} (hy : y ∈ e.baseSet) :
      E i y = e.basisAt b0 hy i := by
    simp only [E, FiberBundle.extend, Bundle.Trivialization.basisAt, b0,
      Module.Basis.map_apply, Bundle.Trivialization.linearEquivAt_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply]
    rfl
  have hE (i : ι) : S (E i) := by
    apply ((e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b0 i).mono
      (inter_subset_right : V ⊆ e.baseSet)).congr
    intro y hy
    change (⟨y, E i y⟩ : Bundle.TotalSpace (Qa ℝ (Fin n))
      (Qb (𝓡 n))) = ⟨y, e.localFrame b0 i y⟩
    rw [bXk i hy.2, e.localFrame_apply_of_mem_baseSet b0 hy.2]
  have dk2 (W : (y : M) → Qb (𝓡 n) y) (i : ι)
      {y : M} (hy : y ∈ e.baseSet) :
      θ i y (W y) = (e.basisAt b0 hy).repr (W y) i :=
    e.localFrameCoeff_apply_of_mem_baseSet b0 hy W i
  have hq (i : ι) (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q i W) V :=
    contMDiffOn_localFrameCoeff b0 hV inter_subset_right hW i
  have cFY (i : ι) (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (q i W) x :=
    ((hq i W hW).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
  have hrec (W : (y : M) → Qb (𝓡 n) y)
      {y : M} (hy : y ∈ V) : W y = ∑ i, q i W y • E i y := by
    simpa only [q, dk2 W _ hy.2, bXk _ hy.2] using
      ((e.basisAt b0 hy.2).sum_repr (W y)).symm
  have ikN (i j : ι) : θ i x (E j x) = if j = i then 1 else 0 := by
    rw [dk2 (E j) i he, bXk j he]
    exact Module.Basis.repr_self_apply _ _ _
  have hc := D.connection.isCovariantDerivativeOn (s := univ)
  have cIV (W : ι → (y : M) → Qb (𝓡 n) y)
      (hW : ∀ i, Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (W i)) x)
      (v : Qb (𝓡 n) x) :
      D.connection (fun y => ∑ i, W i y) x v = ∑ i, D.connection (W i) x v := by
    have aux (s : Finset ι) :
        D.connection (fun y => ∑ i ∈ s, W i y) x v =
          ∑ i ∈ s, D.connection (W i) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change D.connection 0 x v = 0
        rw [hc.zero, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        change D.connection (W i + fun y => ∑ j ∈ s, W j y) x v = _
        rw [hc.add (hW i) (MDifferentiableAt.sum_section fun j _ => hW j),
          add_apply, ih]
    exact aux Finset.univ
  have erh (f : ι → M → ℝ)
      (hf : ∀ i, Qh (𝓡 n) 𝓘(ℝ, ℝ) (f i) x)
      (v : Qb (𝓡 n) x) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ i, f i y) x ∧
      mvfderiv (𝓡 n) (fun y => ∑ i, f i y) x v =
        ∑ i, mvfderiv (𝓡 n) (f i) x v := by
    have aux (s : Finset ι) :
        Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ s, f i y) x ∧
        mvfderiv (𝓡 n) (fun y => ∑ i ∈ s, f i y) x v =
          ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x v := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨mdifferentiableAt_const, by rw [mvfderiv_const, zero_apply]⟩
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ⟨(hf i).add ih.1, by
          rw [mvfderiv_fun_add (hf i) ih.1, add_apply, ih.2]⟩
    exact aux Finset.univ
  have hNW (A W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      N A W x = ∑ j, (q j W x • N A (E j) x +
        mvfderiv (𝓡 n) (q j W) x (A x) • E j x) := by
    have hs (j : ι) : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% ((q j W) • E j)) x :=
      (cFY j W hW).smul_section (hmd _ (hE j) hxV)
    have heq := hc.congr_of_eventuallyEq (hmd W hW hxV)
      (MDifferentiableAt.sum_section fun j _ => hs j) Filter.univ_mem
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) fun y hy => hrec W hy)
    calc
      _ = D.connection (fun y => ∑ j, q j W y • E j y) x (A x) :=
        congrArg (fun T => T (A x)) heq
      _ = ∑ j, D.connection ((q j W) • E j) x (A x) :=
        cIV (fun j => (q j W) • E j) hs (A x)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [N, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using
          congrArg (fun T => T (A x))
            (hc.leibniz (hmd _ (hE j) hxV) (cFY j W hW))
  have hcoeff (A W : (y : M) → Qb (𝓡 n) y) (hW : S W) (i : ι) :
      θ i x (N A W x) = mvfderiv (𝓡 n) (q i W) x (A x) +
        ∑ j, q j W x * θ i x (N A (E j) x) := by
    rw [hNW A W hW]
    simp only [map_sum, map_add, map_smul, smul_eq_mul, ikN,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_univ i)]
    exact add_comm _ _
  have htrace (B C : (y : M) → Qb (𝓡 n) y) (hB : S B) (hC : S C)
      {y : M} (hy : y ∈ V) :
      D.e4 y (B y) (C y) = ∑ i, q i (R (E i) B C) y := by
    rw [cR3 D y (B y) (C y)
      (e.basisAt b0 hy.2)]
    apply Finset.sum_congr rfl
    intro i _
    change _ = θ i y (R (E i) B C y)
    rw [dk2 _ i hy.2, ← bXk i hy.2]
    exact congrArg (fun v => (e.basisAt b0 hy.2).repr v i)
      (bSd D hV (E i) B C (hE i) hB hC hy)
  have hderiv (A B C : (y : M) → Qb (𝓡 n) y) (hB : S B) (hC : S C) :
      mvfderiv (𝓡 n) (fun y => D.e4 y (B y) (C y)) x (A x) =
        ∑ i, mvfderiv (𝓡 n) (q i (R (E i) B C)) x (A x) := by
    have heq : (fun y => D.e4 y (B y) (C y)) =ᶠ[𝓝 x]
        (fun y => ∑ i, q i (R (E i) B C) y) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) fun y hy => htrace B C hB hC hy
    calc
      _ = mvfderiv (𝓡 n) (fun y => ∑ i, q i (R (E i) B C) y) x (A x) := by
        dsimp only [mvfderiv]
        rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), heq.eq_of_nhds]
        rfl
      _ = _ := (erh _ (fun i => cFY i _ (hR _ B C (hE i) hB hC)) (A x)).2
  obtain ⟨T, hT⟩ := cmH D x
  have heval (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      R A B C x = T (A x) (B x) (C x) :=
    ((hT (A x) (B x) (C x)).trans
      (bSd D hV A B C hA hB hC hxV)).symm
  have bHJ (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      (∑ i, θ i x (R (N A (E i)) B C x)) =
        ∑ i, ∑ j, q j (R (E i) B C) x * θ i x (N A (E j) x) := by
    have hrow (i : ι) : θ i x (R (N A (E i)) B C x) =
        ∑ j, θ j x (N A (E i) x) * q i (R (E j) B C) x := by
      conv_lhs => rw [heval _ B C (hN A _ hA (hE i)) hB hC,
        hrec (N A (E i)) hxV]
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [q]
      rw [heval _ B C (hE j) hB hC]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have ajC (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      (∑ i, θ i x (N A (R (E i) B C) x)) =
        (∑ i, mvfderiv (𝓡 n) (q i (R (E i) B C)) x (A x)) +
          ∑ i, θ i x (R (N A (E i)) B C x) := by
    calc
      _ = ∑ i, (mvfderiv (𝓡 n) (q i (R (E i) B C)) x (A x) +
          ∑ j, q j (R (E i) B C) x * θ i x (N A (E j) x)) :=
        Finset.sum_congr rfl fun i _ => hcoeff A _ (hR _ B C (hE i) hB hC) i
      _ = _ := by rw [Finset.sum_add_distrib, bHJ A B C hA hB hC]
  have eRq (A B C : (y : M) → Qb (𝓡 n) y)
      (hA : S A) (hB : S B) (hC : S C) :
      H A B C x = ∑ i, θ i x (K A (E i) B C x) := by
    dsimp only [H]
    rw [hderiv A B C hB hC, htrace (N A B) C (hN A B hA hB) hC hxV,
      htrace B (N A C) hB (hN A C hA hC) hxV]
    simp only [K, map_sub, Finset.sum_sub_distrib]
    rw [ajC A B C hA hB hC]
    dsimp only [q]
    ring
  have hbx : e.basisAt b0 he = b := by
    ext i
    simp only [Bundle.Trivialization.basisAt, b0, Module.Basis.map_apply,
      LinearEquiv.symm_apply_apply]
  have hθx (v : Qb (𝓡 n) x) (i : ι) :
      θ i x v = b.repr v i := by
    simpa only [FiberBundle.extend_apply_self, hbx] using
      dk2 (FiberBundle.extend (Qa ℝ (Fin n)) v) i he
  simpa only [hθx, E, K, H, N, R] using eRq A B C hAV hBV hCV
theorem o3O
    {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} (hU : IsOpen U) (k : ℕ)
    (P : (y : M) → Qb (𝓡 n) y)
    (X : Fin (k + 4) → (y : M) → Qb (𝓡 n) y)
    (_hP : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
    (hX : ∀ j, Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X j)) U)
    {x : M} (hx : x ∈ U) :
    let N := fun (A B : (y : M) → Qb (𝓡 n) y) y =>
      D.connection B y (A y)
    let K := arL D
    let L := fun (Z : Fin (k + 4) → (y : M) → Qb (𝓡 n) y) y =>
      g.inner y
        (K k (fun j : Fin (k + 3) => Z (Fin.castSucc j)) y)
        (Z (Fin.last (k + 3)) y)
    mvfderiv (𝓡 n) (L X) x (P x) -
        ∑ j : Fin (k + 4), L (Function.update X j (N P (X j))) x =
      g.inner x
        (K (k + 1) (Fin.cons P
          (fun j : Fin (k + 3) => X (Fin.castSucc j))) x)
        (X (Fin.last (k + 3)) x) := by
  classical
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y => D.connection B y (A y)
  let K := arL D
  let Y := fun j : Fin (k + 3) => X j.castSucc
  let z := X (Fin.last (k + 3))
  let L := fun (Z : Fin (k + 4) → (y : M) → Qb (𝓡 n) y) y =>
    g.inner y (K k (Fin.init Z) y) (Z (Fin.last (k + 3)) y)
  let S := fun Q : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U
  have hmd (Q : (y : M) → Qb (𝓡 n) y) (hQ : S Q) :
      Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Q) x :=
    (hQ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hKY : S (K k Y) := cBg
    D hU k Y (fun j => hX j.castSucc)
  have hd := D.cbs P (K k Y) z (hmd _ hKY) (hmd _ (hX (Fin.last (k + 3))))
  have hcast (j : Fin (k + 3)) :
      L (Function.update X j.castSucc (N P (X j.castSucc))) x =
        g.inner x (K k (Function.update Y j (N P (Y j))) x) (z x) := by
    dsimp only [L]
    rw [Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j).symm]
    rfl
  have hlast : L (Function.update X (Fin.last (k + 3)) (N P z)) x =
      g.inner x (K k Y x) (N P z x) := by
    dsimp only [L]
    rw [Fin.init_update_last, Function.update_self]
    rfl
  have hstep : K (k + 1) (Fin.cons P Y) x =
      N P (K k Y) x - ∑ j, K k (Function.update Y j (N P (Y j))) x := by
    rfl
  change mvfderiv (𝓡 n) (L X) x (P x) -
    (∑ j : Fin (k + 4), L (Function.update X j (N P (X j))) x) =
    g.inner x (K (k + 1) (Fin.cons P Y) x) (z x)
  rw [Fin.sum_univ_castSucc, hlast]
  simp only [hcast]
  change mvfderiv (𝓡 n) (fun y => g.inner y (K k Y y) (z y)) x (P x) - _ = _
  rw [hd, hstep]
  simp only [map_sub, sub_apply, map_sum, sum_apply]
  change g.inner x (N P (K k Y) x) (z x) + g.inner x (K k Y x) (N P z x) -
    ((∑ j, g.inner x (K k (Function.update Y j (N P (Y j))) x) (z x)) +
      g.inner x (K k Y x) (N P z x)) =
    g.inner x (N P (K k Y) x) (z x) -
      ∑ j, g.inner x (K k (Function.update Y j (N P (Y j))) x) (z x)
  ring
open Bundle Manifold
theorem vQB {n : ℕ} (r : Fin 4)
    (f : (Fin 4 → Fin n) → Fin n → ℝ) :
    (∑ γ, ∑ m, f γ m) =
      ∑ γ, ∑ m, f (Function.update γ r m) (γ r) := by
  classical
  let swap := fun z : (Fin 4 → Fin n) × Fin n =>
    (Function.update z.1 r z.2, z.1 r)
  have hs : Function.Involutive swap := by
    intro z
    apply Prod.ext
    · funext j
      by_cases hj : j = r
      · subst j
        simp [swap]
      · simp [swap, Function.update_of_ne hj]
    · simp [swap]
  let e : ((Fin 4 → Fin n) × Fin n) ≃ ((Fin 4 → Fin n) × Fin n) :=
    { toFun := swap, invFun := swap, left_inv := hs, right_inv := hs }
  have hh := (e.sum_comp (fun z => f z.1 z.2)).symm
  change (∑ z : (Fin 4 → Fin n) × Fin n, f z.1 z.2) =
    ∑ z : (Fin 4 → Fin n) × Fin n, f (Function.update z.1 r z.2) (z.1 r) at hh
  simpa only [Fintype.sum_prod_type] using hh
theorem vQC {n : ℕ}
    (a G : Fin n → Fin n → ℝ) (f : (Fin 4 → Fin n) → ℝ) :
    (∑ γ : Fin 4 → Fin n,
      ((-(∑ m, (G m (γ 0) * a m (γ 1) + G m (γ 1) * a (γ 0) m))) *
          a (γ 2) (γ 3) + a (γ 0) (γ 1) *
          (-(∑ m, (G m (γ 2) * a m (γ 3) + G m (γ 3) * a (γ 2) m)))) * f γ) +
      (∑ γ : Fin 4 → Fin n, (a (γ 0) (γ 1) * a (γ 2) (γ 3)) *
        (∑ r : Fin 4, ∑ m, G (γ r) m * f (Function.update γ r m))) = 0 := by
  classical
  let w := fun γ : Fin 4 → Fin n => a (γ 0) (γ 1) * a (γ 2) (γ 3)
  have aFt (r : Fin 4) :
      (∑ γ, w γ * (∑ m, G (γ r) m * f (Function.update γ r m))) =
        ∑ γ, ∑ m, w (Function.update γ r m) * G m (γ r) * f γ := by
    simp only [Finset.mul_sum]
    rw [vQB r]
    apply Finset.sum_congr rfl
    intro γ _
    apply Finset.sum_congr rfl
    intro m _
    simp [mul_assoc]
  have c9l :
      (∑ γ, w γ * (∑ r : Fin 4, ∑ m, G (γ r) m * f (Function.update γ r m))) =
        ∑ γ, ∑ m,
          (((G m (γ 0) * a m (γ 1) + G m (γ 1) * a (γ 0) m) *
              a (γ 2) (γ 3) + a (γ 0) (γ 1) *
              (G m (γ 2) * a m (γ 3) + G m (γ 3) * a (γ 2) m)) * f γ) := by
    simp only [Fin.sum_univ_four, mul_add, Finset.sum_add_distrib]
    rw [aFt 0, aFt 1, aFt 2, aFt 3]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    apply Finset.sum_congr rfl
    intro m _
    simp only [w]
    norm_num [Function.update_apply, Fin.ext_iff]
    ring
  change _ + (∑ γ, w γ * (∑ r : Fin 4, ∑ m, G (γ r) m * f (Function.update γ r m))) = 0
  rw [c9l, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro γ _
  simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul,
    mul_neg, neg_mul, mul_assoc]
  ring
set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vQD
    {g : RiemannianMetric n M} (D : aO g) (p q : ℕ)
    {σ : Type v} [Fintype σ]
    (slots : (Fin (p + 4) ⊕ Fin (q + 4)) ≃ (σ ⊕ Fin 4)) (x0 : M) :
    letI : DecidableEq σ := Classical.decEq σ
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun y : M => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
    let N := fun (A B : (y : M) → Qb (𝓡 n) y) y => D.connection B y (A y)
    let low := fun r (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) y =>
      g.inner y (arL D r (Fin.init Z) y)
        (Z (Fin.last (r + 3)) y)
    let fill := fun (X : σ → (y : M) → Qb (𝓡 n) y)
      (γ : Fin 4 → Fin n) s => Sum.elim X (fun j => E (γ j)) (slots s)
    let Q := fun (X : σ → (y : M) → Qb (𝓡 n) y) y =>
      ∑ γ : Fin 4 → Fin n, (a y (γ 0) (γ 1) * a y (γ 2) (γ 3)) *
        (low p (fun j => fill X γ (Sum.inl j)) y *
          low q (fun j => fill X γ (Sum.inr j)) y)
    ∀ (P : (y : M) → Qb (𝓡 n) y)
      (X : σ → (y : M) → Qb (𝓡 n) y),
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% P) e.baseSet →
      (∀ s, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (X s)) e.baseSet) →
      ∀ {x : M}, x ∈ e.baseSet →
      mvfderiv (𝓡 n) (Q X) x (P x) -
          ∑ s : σ, Q (Function.update X s (N P (X s))) x =
        ∑ γ : Fin 4 → Fin n, (a x (γ 0) (γ 1) * a x (γ 2) (γ 3)) *
          (low (p + 1) (Fin.cons P (fun j => fill X γ (Sum.inl j))) x *
              low q (fun j => fill X γ (Sum.inr j)) x +
            low p (fun j => fill X γ (Sum.inl j)) x *
              low (q + 1) (Fin.cons P (fun j => fill X γ (Sum.inr j))) x) := by
  classical
  dsimp only
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : ContMDiffMul 𝓘(ℝ, ℝ) ∞ ℝ :=
    { contMDiff_mul := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contDiff_mul.contMDiff }
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let G := fun y : M => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun z => Qb (𝓡 n) z →L[ℝ] ℝ) x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) => (G y).inverse (EuclideanSpace.proj j) i
  let N := fun (A B : (y : M) → Qb (𝓡 n) y) y => D.connection B y (A y)
  let K := arL D
  let low := fun r (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) y =>
    g.inner y (K r (Fin.init Z) y) (Z (Fin.last (r + 3)) y)
  let S := fun W : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  let C := fun f : M → ℝ => Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet
  let d := fun (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) y =>
    mvfderiv (𝓡 n) f y (P y)
  let Gamma := fun y i j m => theta m y (N (E i) (E j) y)
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hN (A B : (y : M) → Qb (𝓡 n) y) (hA : S A) (hB : S B) :
      S (N A B) := D.baN e.open_baseSet A B hA hB
  have hK (r : ℕ) (Z : Fin (r + 3) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) : S (K r Z) :=
    cBg D e.open_baseSet r Z hZ
  have nW (r : ℕ) (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) : C (low r Z) :=
    (hK r (Fin.init Z) (fun j => hZ j.castSucc)).inner_bundle (hZ (Fin.last (r + 3)))
  have cs3 (f : M → ℝ) (hf : C f) {y : M} (hy : y ∈ e.baseSet) :
      Qh (𝓡 n) 𝓘(ℝ, ℝ) f y :=
    (hf.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have ha (i j : Fin n) : C (fun y => a y i j) := by
    have hf : RiemannianMetric.ahF (fun _ : ℝ => g) univ :=
      (g.contMDiff.comp contMDiff_snd).contMDiffOn
    have hi := (bI5 hf x0).2.2
    have hs := hi.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact (contMDiffOn_const (c := EuclideanSpace.proj i)).clm_apply
      (hs.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j)))
  have lC (f : M → ℝ) (hf : C f) {z : V} (hz : z ∈ c.target) (i : Fin n) :
      d (E i) f (c.symm z) =
        fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) := by
    let x := c.symm z
    have hx : x ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
    have hcs : Qh 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E i x = e.symmL ℝ x (EuclideanSpace.single i 1) := by
      calc
        E i x = e.basisAt b hx i := e.localFrame_apply_of_mem_baseSet b hx
        _ = e.symm x (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single i 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single i 1) = _
      erw [mvfderiv_comp_apply z (cs3 f hf hx) hcs (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hda {x : M} (hx : x ∈ e.baseSet) (i j k : Fin n) :
      d (E i) (fun y => a y j k) x =
        -(∑ m, (Gamma x i m j * a x m k + Gamma x i m k * a x j m)) := by
    have hxc : x ∈ c.source := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
    have hh := ikF D x0 (c x) (c.map_source hxc) i j k
    have he := lC (fun y => a y j k) (ha j k) (c.map_source hxc) i
    rw [c.left_inv hxc] at hh he
    exact he.trans hh
  have hrec (W : (y : M) → Qb (𝓡 n) y) {y : M} (hy : y ∈ e.baseSet) :
      W y = ∑ i, theta i y (W y) • E i y :=
    e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hy
  let GP := fun (P : (y : M) → Qb (𝓡 n) y) y i m => theta m y (N P (E i) y)
  have hGP {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (i m : Fin n) :
      GP P x i m = ∑ k, theta k x (P x) * Gamma x k i m := by
    have hh := congrArg (fun v => theta m x (D.connection (E i) x v)) (hrec P hx)
    simpa only [GP, N, Gamma, map_sum, map_smul, smul_eq_mul] using hh
  have hdir {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (f : M → ℝ) :
      d P f x = ∑ k, theta k x (P x) * d (E k) f x := by
    have hh := congrArg (mvfderiv (𝓡 n) f x) (hrec P hx)
    simpa only [d, map_sum, map_smul, smul_eq_mul] using hh
  have jHh {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (i j : Fin n) :
      d P (fun y => a y i j) x =
        -(∑ m, (GP P x m i * a x m j + GP P x m j * a x i m)) := by
    rw [hdir hx P]
    simp_rw [hda hx, hGP hx P]
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1
    congr 1
    all_goals
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro k _
      ring
  have aFt (r : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (Z : Fin (r + 3) → (y : M) → Qb (𝓡 n) y) (hZ : ∀ j, S (Z j))
      (j : Fin (r + 3)) (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      K r (Function.update Z j W) x =
        ∑ m, theta m x (W x) • K r (Function.update Z j (E m)) x := by
    obtain ⟨T, hT⟩ := cR1 D r x
    have hev (A : (y : M) → Qb (𝓡 n) y) (hA : S A) :
        T (Function.update (fun l => Z l x) j (A x)) = K r (Function.update Z j A) x := by
      have he : (fun l => Function.update Z j A l x) =
          Function.update (fun l => Z l x) j (A x) := by
        funext l
        by_cases hl : l = j
        · subst l
          simp only [Function.update_self]
        · simp only [Function.update_of_ne hl]
      rw [← he]
      apply hT e.open_baseSet _ _ hx
      intro l
      by_cases hl : l = j
      · subst l
        simpa only [Function.update_self] using hA
      · simpa only [Function.update_of_ne hl] using hZ l
    calc
      _ = T (Function.update (fun l => Z l x) j (W x)) := (hev W hW).symm
      _ = T (Function.update (fun l => Z l x) j (∑ m, theta m x (W x) • E m x)) :=
        congrArg (fun z => T (Function.update (fun l => Z l x) j z)) (hrec W hx)
      _ = ∑ m, theta m x (W x) • T (Function.update (fun l => Z l x) j (E m x)) := by
        rw [T.map_update_sum]
        simp only [T.map_update_smul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        rw [hev (E m) (hE m)]
  have jG2 (r : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) (hZ : ∀ j, S (Z j))
      (j : Fin (r + 4)) (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      low r (Function.update Z j W) x =
        ∑ m, theta m x (W x) * low r (Function.update Z j (E m)) x := by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [low, Fin.init_update_last, Function.update_self]
      have hh := congrArg (g.inner x (K r (Fin.init Z) x)) (hrec W hx)
      simpa only [map_sum, map_smul, smul_eq_mul] using hh
    · simp only [low, Fin.init_update_castSucc,
        Function.update_of_ne (Fin.castSucc_ne_last l).symm]
      rw [aFt r hx (Fin.init Z) (fun s => hZ s.castSucc) l W hW]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  have o4k (r : ℕ) {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (hP : S P)
      (Z : Fin (r + 4) → (y : M) → Qb (𝓡 n) y) (hZ : ∀ j, S (Z j)) :
      d P (low r Z) x = low (r + 1) (Fin.cons P Z) x +
        ∑ j, low r (Function.update Z j (N P (Z j))) x := by
    have hh := o3O D e.open_baseSet r P Z hP hZ hx
    have oC : Fin.init (Fin.cons (α := fun _ : Fin (r + 5) =>
        (y : M) → Qb (𝓡 n) y) P Z) =
        Fin.cons (α := fun _ : Fin (r + 4) => (y : M) → Qb (𝓡 n) y)
          P (Fin.init Z) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · rfl
      · simp only [Fin.init, Fin.castSucc_succ, Fin.cons_succ]
    have hnext : low (r + 1) (Fin.cons P Z) x =
        g.inner x (K (r + 1) (Fin.cons P (Fin.init Z)) x) (Z (Fin.last (r + 3)) x) := by
      simp only [low, oC, Fin.cons_last]
    change d P (low r Z) x - (∑ j, low r (Function.update Z j (N P (Z j))) x) =
      g.inner x (K (r + 1) (Fin.cons P (Fin.init Z)) x) (Z (Fin.last (r + 3)) x) at hh
    rw [← hnext] at hh
    exact sub_eq_iff_eq_add.mp hh
  have erh {ι : Type} [Fintype ι] {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (f : ι → M → ℝ) (hf : ∀ i, C (f i)) :
      d P (fun y => ∑ i, f i y) x = ∑ i, d P (f i) x := by
    have aux (s : Finset ι) :
        d P (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, d P (f i) x := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, d, mvfderiv_const, zero_apply]
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        dsimp only [d] at ih ⊢
        rw [mvfderiv_fun_add (cs3 _ (hf i) hx)
          (cs3 _ (contMDiffOn_finsetSum fun j _ => hf j) hx), add_apply, ih]
    exact aux Finset.univ
  have lzi {x : M} (hx : x ∈ e.baseSet)
      (P : (y : M) → Qb (𝓡 n) y) (f h : M → ℝ) (hf : C f) (hh : C h) :
      d P (fun y => f y * h y) x = d P f x * h x + f x * d P h x := by
    have hd := congrArg (fun L => L (P x)) (mvfderiv_fun_mul (cs3 f hf hx) (cs3 h hh hx))
    simpa only [d, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, mul_comm, add_comm] using hd
  let T := fun (Z : (σ ⊕ Fin 4) → (y : M) → Qb (𝓡 n) y) y =>
    low p (fun j => Z (slots (Sum.inl j))) y * low q (fun j => Z (slots (Sum.inr j))) y
  have hT (Z : (σ ⊕ Fin 4) → (y : M) → Qb (𝓡 n) y)
      (hZ : ∀ j, S (Z j)) : C (T Z) :=
    (nW p _ (fun j => hZ _)).mul (nW q _ (fun j => hZ _))
  have o4l (Z : (σ ⊕ Fin 4) → (y : M) → Qb (𝓡 n) y)
      (j : Fin (p + 4)) (W : (y : M) → Qb (𝓡 n) y) :
      T (Function.update Z (slots (Sum.inl j)) W) =
        fun y => low p (Function.update (fun l => Z (slots (Sum.inl l))) j W) y *
          low q (fun l => Z (slots (Sum.inr l))) y := by
    have hl : (fun l => Function.update Z (slots (Sum.inl j)) W (slots (Sum.inl l))) =
        Function.update (fun l => Z (slots (Sum.inl l))) j W := by
      funext l
      simp [Function.update_apply, slots.injective.eq_iff]
    have hr : (fun l => Function.update Z (slots (Sum.inl j)) W (slots (Sum.inr l))) =
        (fun l => Z (slots (Sum.inr l))) := by
      funext l
      simp [slots.injective.eq_iff]
    simp only [T, hl, hr]
  have o4m (Z : (σ ⊕ Fin 4) → (y : M) → Qb (𝓡 n) y)
      (j : Fin (q + 4)) (W : (y : M) → Qb (𝓡 n) y) :
      T (Function.update Z (slots (Sum.inr j)) W) =
        fun y => low p (fun l => Z (slots (Sum.inl l))) y *
          low q (Function.update (fun l => Z (slots (Sum.inr l))) j W) y := by
    have hl : (fun l => Function.update Z (slots (Sum.inr j)) W (slots (Sum.inl l))) =
        (fun l => Z (slots (Sum.inl l))) := by
      funext l
      simp [slots.injective.eq_iff]
    have hr : (fun l => Function.update Z (slots (Sum.inr j)) W (slots (Sum.inr l))) =
        Function.update (fun l => Z (slots (Sum.inr l))) j W := by
      funext l
      simp [Function.update_apply, slots.injective.eq_iff]
    simp only [T, hl, hr]
  have fID {x : M} (hx : x ∈ e.baseSet)
      (Z : (σ ⊕ Fin 4) → (y : M) → Qb (𝓡 n) y) (hZ : ∀ j, S (Z j))
      (s : σ ⊕ Fin 4) (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      T (Function.update Z s W) x =
        ∑ m, theta m x (W x) * T (Function.update Z s (E m)) x := by
    obtain ⟨j, rfl⟩ := slots.surjective s
    cases j with
    | inl j =>
      simp only [o4l]
      rw [jG2 p hx _ (fun l => hZ _) j W hW]
      simp only [Finset.sum_mul, mul_assoc]
    | inr j =>
      simp only [o4m]
      rw [jG2 q hx _ (fun l => hZ _) j W hW]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
  intro P X hP hX x hx
  let Z := fun (X : σ → (y : M) → Qb (𝓡 n) y) (γ : Fin 4 → Fin n) =>
    Sum.elim X (fun j => E (γ j))
  let w := fun (γ : Fin 4 → Fin n) y => a y (γ 0) (γ 1) * a y (γ 2) (γ 3)
  let Q := fun (X : σ → (y : M) → Qb (𝓡 n) y) y =>
    ∑ γ : Fin 4 → Fin n, w γ y * T (Z X γ) y
  let next := fun (γ : Fin 4 → Fin n) =>
    low (p + 1) (Fin.cons P (fun j => Z X γ (slots (Sum.inl j)))) x *
        low q (fun j => Z X γ (slots (Sum.inr j))) x +
      low p (fun j => Z X γ (slots (Sum.inl j))) x *
        low (q + 1) (Fin.cons P (fun j => Z X γ (slots (Sum.inr j)))) x
  have hZ (γ : Fin 4 → Fin n) : ∀ s, S (Z X γ s) := by
    intro s
    cases s with
    | inl s => exact hX s
    | inr j => exact hE (γ j)
  have vQE (γ : Fin 4 → Fin n) (s : σ)
      (W : (y : M) → Qb (𝓡 n) y) :
      Function.update (Z X γ) (Sum.inl s) W = Z (Function.update X s W) γ := by
    funext j
    cases j with
    | inl j => simp [Z, Function.update_apply]
    | inr j => simp [Z]
  have erH (γ : Fin 4 → Fin n) (r : Fin 4) (m : Fin n) :
      Function.update (Z X γ) (Sum.inr r) (E m) = Z X (Function.update γ r m) := by
    funext j
    cases j with
    | inl j => simp [Z]
    | inr j =>
      by_cases hj : j = r
      · subst j
        simp [Z]
      · simp [Z, hj]
  have xg (γ : Fin 4 → Fin n) :
      d P (T (Z X γ)) x = next γ +
        ∑ s : σ ⊕ Fin 4, T (Function.update (Z X γ) s (N P (Z X γ s))) x := by
    have hsum : (∑ s : σ ⊕ Fin 4,
        T (Function.update (Z X γ) s (N P (Z X γ s))) x) =
        (∑ j : Fin (p + 4),
          low p (Function.update (fun l => Z X γ (slots (Sum.inl l))) j
            (N P (Z X γ (slots (Sum.inl j))))) x *
              low q (fun l => Z X γ (slots (Sum.inr l))) x) +
        ∑ j : Fin (q + 4), low p (fun l => Z X γ (slots (Sum.inl l))) x *
          low q (Function.update (fun l => Z X γ (slots (Sum.inr l))) j
            (N P (Z X γ (slots (Sum.inr j))))) x := by
      rw [← slots.sum_comp (fun s => T (Function.update (Z X γ) s (N P (Z X γ s))) x),
        Fintype.sum_sum_type]
      simp only [o4l, o4m]
    change d P (fun y => low p (fun j => Z X γ (slots (Sum.inl j))) y *
      low q (fun j => Z X γ (slots (Sum.inr j))) y) x = _
    rw [lzi hx P _ _ (nW p _ (fun j => hZ γ _)) (nW q _ (fun j => hZ γ _)),
      o4k p hx P hP _ (fun j => hZ γ _),
      o4k q hx P hP _ (fun j => hZ γ _), hsum]
    dsimp only [next]
    simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_mul]
    ring
  have j6 (γ : Fin 4 → Fin n) (r : Fin 4) :
      T (Function.update (Z X γ) (Sum.inr r) (N P (Z X γ (Sum.inr r)))) x =
        ∑ m, GP P x (γ r) m * T (Z X (Function.update γ r m)) x := by
    change T (Function.update (Z X γ) (Sum.inr r) (N P (E (γ r)))) x = _
    rw [fID hx (Z X γ) (hZ γ) (Sum.inr r) (N P (E (γ r))) (hN _ _ hP (hE _))]
    simp only [erH, GP]
  have hfree (γ : Fin 4 → Fin n) (s : σ) :
      T (Function.update (Z X γ) (Sum.inl s) (N P (Z X γ (Sum.inl s)))) x =
        T (Z (Function.update X s (N P (X s))) γ) x := by
    change T (Function.update (Z X γ) (Sum.inl s) (N P (X s))) x = _
    rw [vQE]
  have ikO (γ : Fin 4 → Fin n) :
      d P (T (Z X γ)) x = next γ +
        (∑ s : σ, T (Z (Function.update X s (N P (X s))) γ) x) +
        ∑ r : Fin 4, ∑ m, GP P x (γ r) m * T (Z X (Function.update γ r m)) x := by
    rw [xg, Fintype.sum_sum_type]
    simp only [hfree, j6]
    ring
  have hw (γ : Fin 4 → Fin n) : C (w γ) := (ha _ _).mul (ha _ _)
  have hdw (γ : Fin 4 → Fin n) : d P (w γ) x =
      (-(∑ m, (GP P x m (γ 0) * a x m (γ 1) + GP P x m (γ 1) * a x (γ 0) m))) *
        a x (γ 2) (γ 3) + a x (γ 0) (γ 1) *
        (-(∑ m, (GP P x m (γ 2) * a x m (γ 3) + GP P x m (γ 3) * a x (γ 2) m))) := by
    rw [lzi hx P _ _ (ha _ _) (ha _ _), jHh hx P, jHh hx P]
  have hcancel : (∑ γ, d P (w γ) x * T (Z X γ) x) +
      (∑ γ, w γ x *
        (∑ r : Fin 4, ∑ m, GP P x (γ r) m * T (Z X (Function.update γ r m)) x)) = 0 := by
    simp only [hdw, w]
    exact vQC (a x) (GP P x) (fun γ => T (Z X γ) x)
  have hdQ : d P (Q X) x =
      (∑ γ, d P (w γ) x * T (Z X γ) x) +
        ∑ γ, w γ x * d P (T (Z X γ)) x := by
    change d P (fun y => ∑ γ : Fin 4 → Fin n, w γ y * T (Z X γ) y) x = _
    rw [erh (ι := Fin 4 → Fin n) hx P (fun γ y => w γ y * T (Z X γ) y)
      (fun γ => (hw γ).mul (hT _ (hZ γ)))]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    exact lzi hx P _ _ (hw γ) (hT _ (hZ γ))
  have vQF : (∑ γ, w γ x *
      (∑ s : σ, T (Z (Function.update X s (N P (X s))) γ) x)) =
      ∑ s : σ, Q (Function.update X s (N P (X s))) x := by
    simp only [Q, Finset.mul_sum]
    exact Finset.sum_comm
  have ajC : d P (Q X) x = (∑ γ, w γ x * next γ) +
      ∑ s : σ, Q (Function.update X s (N P (X s))) x := by
    rw [hdQ]
    simp only [ikO, mul_add, Finset.sum_add_distrib]
    rw [vQF]
    linarith [hcancel]
  change d P (Q X) x - (∑ s : σ, Q (Function.update X s (N P (X s))) x) =
    ∑ γ, w γ x * next γ
  rw [ajC]
  ring
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u v
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem vN1
    {f : ℝ → M → ℝ} {J : Set ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ interior J) {x : M} (hx : x ∈ U)
    (a : Qb (𝓡 n) x) :
    Qk (fun s => mvfderiv (𝓡 n) (f s) x a)
      (mvfderiv (𝓡 n) (fun y => deriv (fun s => f s y) t) x a) t := by
  change Qa ℝ (Fin n) at a
  let c := extChartAt (𝓡 n) x
  let H : ℝ × Qa ℝ (Fin n) → ℝ := fun p => f p.1 (c.symm p.2)
  let Q : M → ℝ := fun y => deriv (fun s => f s y) t
  have hcx : c x ∈ c.target := mem_extChartAt_target x
  have dbg : c.symm (c x) = x := c.left_inv (mem_extChartAt_source x)
  have hxU : c.symm (c x) ∈ U := by rw [dbg]; exact hx
  have hf' := hf.mono (show interior J ×ˢ U ⊆ J ×ˢ U from
    fun _ hp => ⟨interior_subset hp.1, hp.2⟩)
  have hfm (s : ℝ) (hs : s ∈ interior J) (y : M) (hy : y ∈ U) :
      Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f s) y := by
    have hp := (hf' (s, y) ⟨hs, hy⟩).contMDiffAt
      ((isOpen_interior.prod hU).mem_nhds ⟨hs, hy⟩)
    exact hp.comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hc (z : Qa ℝ (Fin n)) (hz : z ∈ c.target) :
      Qm 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  have hH (s : ℝ) (hs : s ∈ interior J) (z : Qa ℝ (Fin n))
      (hz : z ∈ c.target) (hzU : c.symm z ∈ U) : Qt ℝ ∞ H (s, z) := by
    have hp := (hf' (s, c.symm z) ⟨hs, hzU⟩).contMDiffAt
      ((isOpen_interior.prod hU).mem_nhds ⟨hs, hzU⟩)
    have hh := hp.comp (s, z)
      (contMDiffAt_fst.prodMk ((hc z hz).comp (s, z) contMDiffAt_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffAt
  have ia3 := hH t ht (c x) hcx hxU
  have hD : Qx ℝ (fderiv ℝ H) (t, c x) :=
    (ia3.fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  have eux (z : Qa ℝ (Fin n)) :
      Qk (fun s : ℝ => (s, z)) (1, 0) t := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) z t)).hasDerivAt
  have oD (s : ℝ) (hs : s ∈ interior J) :
      fderiv ℝ (fun z => H (s, z)) (c x) a =
        fderiv ℝ H (s, c x) (0, a) := by
    have hsH := (hH s hs (c x) hcx hxU).differentiableAt (by simp)
    have hd := hsH.hasFDerivAt.comp (c x)
      ((hasFDerivAt_const (𝕜 := ℝ) s (c x)).prodMk (hasFDerivAt_id (c x)))
    have hv := congrArg (fun L => L a) hd.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using hv
  have htime : Qk (fun s => fderiv ℝ H (s, c x) (0, a))
      (fderiv ℝ (fderiv ℝ H) (t, c x) (1, 0) (0, a)) t := by
    have hd := hD.hasFDerivAt.comp_hasDerivAt t (eux (c x))
    simpa only [Function.comp_def, map_zero, add_zero] using
      hd.clm_apply (hasDerivAt_const t (0, a))
  have fQ0 : fderiv ℝ (fun z => fderiv ℝ H (t, z) (1, 0)) (c x) a =
      fderiv ℝ (fderiv ℝ H) (t, c x) (0, a) (1, 0) := by
    have hd := hD.hasFDerivAt.comp (c x)
      ((hasFDerivAt_const (𝕜 := ℝ) t (c x)).prodMk (hasFDerivAt_id (c x)))
    have ha := hd.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (1, (0 : Qa ℝ (Fin n))) (c x))
    have hv := congrArg (fun L => L a) ha.fderiv
    simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] using hv
  have hUnhds : c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    (hc (c x) hcx).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  have ikg : (Q ∘ c.symm) =ᶠ[𝓝 (c x)]
      (fun z => fderiv ℝ H (t, z) (1, 0)) := by
    filter_upwards [extChartAt_target_mem_nhds' hcx, hUnhds] with z hz hzU
    have hd := ((hH t ht z hz hzU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (eux z)
    exact hd.deriv
  have vN2 : Qt ℝ ∞ (Q ∘ c.symm) (c x) := by
    have hpartial := (ia3.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (1, (0 : Qa ℝ (Fin n)))))
    have hs := hpartial.comp (c x) (contDiffAt_const.prodMk contDiffAt_id)
    exact hs.congr_of_eventuallyEq ikg
  have hQ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ Q x := by
    have hs := vN2.contMDiffAt.comp x
      (contMDiffAt_extChartAt (I := 𝓡 n) (x := x))
    apply hs.congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x] with y hy
    change Q y = Q (c.symm (c y))
    rw [c.left_inv hy]
  have b5z : mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) c.symm (c x) =
      ContinuousLinearMap.id ℝ (Qb (𝓡 n) (c x)) := by
    simpa only [(𝓡 n).range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have lC (q : M → ℝ) (hq : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ q x) :
      fderiv ℝ (q ∘ c.symm) (c x) a = mvfderiv (𝓡 n) q x a := by
    rw [← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (q ∘ c.symm) (c x) a = _
    rw [mvfderiv_comp_apply_of_eq (c x) (hq.mdifferentiableAt (by simp))
      ((hc (c x) hcx).mdifferentiableAt (by simp)) dbg a, b5z]
    rfl
  have sO : (fun s => mvfderiv (𝓡 n) (f s) x a) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ H (s, c x) (0, a)) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    rw [← lC (f s) (hfm s hs x hx)]
    exact oD s hs
  apply (htime.congr_of_eventuallyEq sO).congr_deriv
  have hsymm := ia3.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hsymm.eq (1, 0) (0, a), ← fQ0, ← ikg.fderiv_eq, lC Q hQ]
open Bundle Manifold in
open scoped BigOperators in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 800000 in
theorem vN3
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) {x : M}
    (hx : x ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) x0).baseSet)
    (f : M → ℝ)
    (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x0).baseSet)
    (hmax : IsLocalMax f x) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      x0 x x0 x (g.inner x)
    let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
    let N := fun (P Q : (y : M) → Qb (𝓡 n) y) y =>
      D.connection Q y (P y)
    let d := fun (P : (y : M) → Qb (𝓡 n) y) (q : M → ℝ) y =>
      mvfderiv (𝓡 n) q y (P y)
    (∑ i, ∑ j, a i j *
      (d (E i) (d (E j) f) x - d (N (E i) (E j)) f x)) ≤ 0 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
    (V →L[ℝ] ℝ) (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
    x0 x x0 x (g.inner x)
  let a := fun i j : Fin n => (G.inverse (EuclideanSpace.proj j)) i
  let N := fun (P Q : (y : M) → Qb (𝓡 n) y) y =>
    D.connection Q y (P y)
  let d := fun (P : (y : M) → Qb (𝓡 n) y) (q : M → ℝ) y =>
    mvfderiv (𝓡 n) q y (P y)
  let C := fun q : M → ℝ => Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q e.baseSet
  let z := c x
  let F : V → ℝ := fun w => f (c.symm w)
  let H := fderiv ℝ (fderiv ℝ F) z
  have hxc : x ∈ c.source := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  have hz : z ∈ c.target := c.map_source hxc
  have hbase {w : V} (hw : w ∈ c.target) : c.symm w ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hw
  have hcs {w : V} (hw : w ∈ c.target) :
      Qm 𝓘(ℝ, V) (𝓡 n) ∞ c.symm w :=
    (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
      (c.open_target.mem_nhds hw)
  have hF {w : V} (hw : w ∈ c.target) : Qt ℝ ∞ F w :=
    ((hf.contMDiffAt (e.open_baseSet.mem_nhds (hbase hw))).comp w (hcs hw)).contDiffAt
  have hFmax : IsLocalMax F z := by
    have hm : IsLocalMax f (c.symm z) := by
      simpa only [z, c.left_inv hxc] using hmax
    exact hm.comp_continuous (hcs hz).continuousAt
  have hD : Qx ℝ (fderiv ℝ F) z :=
    ((hF hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have lC (q : M → ℝ) (hq : C q) {w : V} (hw : w ∈ c.target)
      (i : Fin n) : d (E i) q (c.symm w) =
        fderiv ℝ (fun u => q (c.symm u)) w (EuclideanSpace.single i 1) := by
    let y := c.symm w
    have hy : y ∈ e.baseSet := hbase hw
    have he : e.symmL ℝ y = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm w := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hw)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ y = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c y) at hh
      rwa [c.right_inv hw] at hh
    have hframe : E i y = e.symmL ℝ y (EuclideanSpace.single i 1) := by
      calc
        E i y = e.basisAt cb hy i := e.localFrame_apply_of_mem_baseSet cb hy
        _ = e.symm y (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, cb,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ y (EuclideanSpace.single i 1) := (e.symmL_apply hy _).symm
    have hfd : fderiv ℝ (fun u => q (c.symm u)) w (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) q y (e.symmL ℝ y (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (q ∘ c.symm) w (EuclideanSpace.single i 1) = _
      erw [mvfderiv_comp_apply w
        ((hq.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp))
        ((hcs hw).mdifferentiableAt (by simp)) (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) q y) hframe).trans hfd.symm
  have dOS (j : Fin n) : C (d (E j) f) := by
    have hprod : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => f p.2) (univ ×ˢ e.baseSet) :=
      hf.comp contMDiffOn_snd (fun _ hp => hp.2)
    have hh := eRh (f := fun _ : ℝ => f)
      e.open_baseSet hprod (E j)
      (e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb j)
    exact hh.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
  have fO (i : Fin n) : mvfderiv (𝓡 n) f x (E i x) = 0 := by
    have hh := lC f hf hz i
    rw [c.left_inv hxc] at hh
    change mvfderiv (𝓡 n) f x (E i x) = fderiv ℝ F z (EuclideanSpace.single i 1) at hh
    rw [hh, hFmax.fderiv_eq_zero]
    rfl
  have hzero (v : Qb (𝓡 n) x) : mvfderiv (𝓡 n) f x v = 0 := by
    have hv := e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
      (s := FiberBundle.extend V v) hx
    rw [FiberBundle.extend_apply_self] at hv
    change v = ∑ i, theta i x v • E i x at hv
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, fO, mul_zero, Finset.sum_const_zero]
  have kJ (i j : Fin n) : d (E i) (d (E j) f) x =
      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hh := lC (d (E j) f) (dOS j) hz i
    rw [c.left_inv hxc] at hh
    have heq : (fun w => d (E j) f (c.symm w)) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ F w (EuclideanSpace.single j 1)) :=
      Filter.eventuallyEq_of_mem (c.open_target.mem_nhds hz)
        (fun w hw => lC f hf hw j)
    rw [hh, heq.fderiv_eq]
    have heval := hD.hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single j 1) z)
    have hv := congrArg (fun L => L (EuclideanSpace.single i 1)) heval.fderiv
    simpa only [H, add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
      zero_add, ContinuousLinearMap.flip_apply] using hv
  have hreal (phi : ℝ → ℝ) (hc : Jb phi 0) (hm : IsLocalMax phi 0) :
      deriv (deriv phi) 0 ≤ 0 := by
    by_contra hn
    have hp : 0 < deriv (deriv phi) 0 := lt_of_not_ge hn
    have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
    have heq : phi =ᶠ[𝓝 (0 : ℝ)] (fun _ => phi 0) :=
      eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hm
    have hz0 : deriv (deriv phi) 0 = 0 := by
      rw [heq.deriv.deriv_eq]
      simp only [deriv_const']
    exact hp.ne' hz0
  have hdiag (v : V) : H v v ≤ 0 := by
    let line : ℝ → V := fun s => z + s • v
    have hl (s : ℝ) : Qk line v s := by
      simpa only [line, one_smul, id_eq] using!
        ((hasDerivAt_id s).smul_const v).const_add z
    have hlzero : line 0 = z := by simp only [line, zero_smul, add_zero]
    have c8P : line 0 ∈ c.target := by rw [hlzero]; exact hz
    have hm : IsLocalMax (F ∘ line) 0 :=
      (show IsLocalMax F (line 0) by rw [hlzero]; exact hFmax).comp_continuous
        (hl 0).continuousAt
    have heq : deriv (F ∘ line) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => fderiv ℝ F (line s) v) := by
      filter_upwards [(hl 0).continuousAt.preimage_mem_nhds
        (c.open_target.mem_nhds c8P)] with s hs
      exact (((hF hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)).deriv
    have hd : Qx ℝ (fderiv ℝ F) (line 0) := by
      rw [hlzero]
      exact hD
    have heval := (hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
      (hasDerivAt_const 0 v)
    have doK : Qk (fun s => fderiv ℝ F (line s) v) (H v v) 0 := by
      simpa only [hlzero, H, map_zero, add_zero, Function.comp_def] using! heval
    have hsd : deriv (deriv (F ∘ line)) 0 = H v v :=
      heq.deriv_eq.trans doK.deriv
    rw [← hsd]
    exact hreal (F ∘ line) ((hF c8P).continuousAt.comp (hl 0).continuousAt) hm
  let b := g.orthonormalBasis x
  let w : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → V :=
    fun r => ∑ i : Fin n, theta i x (b r) • EuclideanSpace.single i 1
  have htrace (i j : Fin n) : a i j = ∑ r, theta i x (b r) * theta j x (b r) :=
    cR0 g x0 x hx i j
  have hexpand (r : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      H (w r) (w r) = ∑ i : Fin n, ∑ j : Fin n,
        (theta i x (b r) * theta j x (b r)) *
          H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    dsimp only [w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ate : (∑ i, ∑ j, a i j *
      H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ∑ r, H (w r) (w r) := by
    simp only [htrace, Finset.sum_mul, hexpand]
    calc
      _ = ∑ i : Fin n, ∑ r, ∑ j : Fin n,
          (theta i x (b r) * theta j x (b r)) *
            H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  change (∑ i, ∑ j, a i j *
    (d (E i) (d (E j) f) x - d (N (E i) (E j)) f x)) ≤ 0
  have bHJ (i j : Fin n) : d (N (E i) (E j)) f x = 0 := hzero _
  simp only [kJ, bHJ, sub_zero]
  rw [ate]
  exact Finset.sum_nonpos (fun r _ => hdiag (w r))
theorem vN4
    {N : Type*} [Qc N] [CompactSpace N]
    (q : ℝ → N → ℝ) {a b A L : ℝ} (hab : a ≤ b)
    (hcont : Qn (fun p : ℝ × N => q p.1 p.2)
      (Icc a b ×ˢ univ))
    (hdiff : ∀ s ∈ Ioc a b, ∀ x : N,
      Qx ℝ (fun r => q r x) s)
    (vN5 : ∀ s ∈ Ioc a b, ∀ x : N,
      IsLocalMax (q s) x →
        deriv (fun r => q r x) s ≤ L * (q s x + 1))
    (z5 : ∀ x : N, q a x ≤ A) :
    ∀ x : N, q b x + 1 ≤ (A + 1) * Real.exp (L * (b - a)) := by
  classical
  intro x
  rcases eq_or_lt_of_le hab with heq | hab
  · subst b
    simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using
      add_le_add (z5 x) (le_refl (1 : ℝ))
  let v := fun (s : ℝ) (y : N) => Real.exp (-L * (s - a)) * (q s y + 1)
  have hv : v b x ≤ A + 1 := by
    by_contra hnot
    have o8 : A + 1 < v b x := lt_of_not_ge hnot
    let eps := (v b x - (A + 1)) / (2 * (b - a))
    have oQ : 0 < eps := div_pos (sub_pos.mpr o8) (by linarith)
    have vN6 : 2 * (eps * (b - a)) = v b x - (A + 1) := by
      dsimp only [eps]
      field_simp [ne_of_gt (sub_pos.mpr hab)]
    let w := fun p : ℝ × N => v p.1 p.2 - eps * (p.1 - a)
    let slab := Icc a b ×ˢ (univ : Set N)
    have fad : A + 1 < w (b, x) := by
      change A + 1 < v b x - eps * (b - a)
      linarith only [vN6, o8]
    have bZ3 : Continuous (fun p : ℝ × N => Real.exp (-L * (p.1 - a))) := by
      fun_prop
    have vN7 : Continuous (fun p : ℝ × N => eps * (p.1 - a)) := by fun_prop
    have b4L : Qn w slab :=
      (bZ3.continuousOn.mul (hcont.add continuousOn_const)).sub vN7.continuousOn
    have abC : Qr slab := isCompact_Icc.prod isCompact_univ
    have hbx : (b, x) ∈ slab := ⟨⟨hab.le, le_rfl⟩, mem_univ x⟩
    obtain ⟨p, hp, hmax⟩ := abC.exists_isMaxOn ⟨(b, x), hbx⟩ b4L
    have gAU : A + 1 < w p := fad.trans_le (isMaxOn_iff.mp hmax (b, x) hbx)
    have hpa : a < p.1 := by
      apply lt_of_le_of_ne hp.1.1
      intro heq
      have hwa : w p = q a p.2 + 1 := by
        dsimp only [w, v]
        rw [← heq]
        simp only [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero]
      rw [hwa] at gAU
      exact (not_lt_of_ge (add_le_add (z5 p.2) (le_refl (1 : ℝ)))) gAU
    have hpt : p.1 ∈ Ioc a b := ⟨hpa, hp.1.2⟩
    have c7X : IsLocalMax (q p.1) p.2 := by
      apply Filter.Eventually.of_forall
      intro y
      have hh := isMaxOn_iff.mp hmax (p.1, y) ⟨hp.1, mem_univ y⟩
      change Real.exp (-L * (p.1 - a)) * (q p.1 y + 1) - eps * (p.1 - a) ≤
        Real.exp (-L * (p.1 - a)) * (q p.1 p.2 + 1) - eps * (p.1 - a) at hh
      exact (add_le_add_iff_right 1).mp
        ((mul_le_mul_iff_right₀ (Real.exp_pos _)).mp ((sub_le_sub_iff_right _).mp hh))
    let rate := Real.exp (-L * (p.1 - a)) *
      (deriv (fun r => q r p.2) p.1 - L * (q p.1 p.2 + 1)) - eps
    have hwd : Qk (fun r => w (r, p.2)) rate p.1 := by
      have he := (((hasDerivAt_id p.1).sub_const a).const_mul (-L)).exp
      have hl := ((hasDerivAt_id p.1).sub_const a).const_mul eps
      convert (he.mul ((hdiff p.1 hpt p.2).hasDerivAt.add_const 1)).sub hl using 1
      · rfl
      · rfl
      · rfl
      · dsimp only [rate, id_eq]
        ring
    have vN8 : 0 ≤ rate := by
      apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hwd).1
      filter_upwards [Ico_mem_nhdsLT hpa] with r hr
      have hh := isMaxOn_iff.mp hmax (r, p.2)
        ⟨⟨hr.1, hr.2.le.trans hp.1.2⟩, mem_univ p.2⟩
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr hr.2.le)
    have vN9 : rate < 0 := by
      have hh := vN5 p.1 hpt p.2 c7X
      have hm := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-L * (p.1 - a))).le
        (sub_nonpos.mpr hh)
      dsimp only [rate]
      linarith only [hm, oQ]
    exact (not_lt_of_ge vN8) vN9
  calc
    q b x + 1 = Real.exp (L * (b - a)) * v b x := by
      dsimp only [v]
      rw [← mul_assoc, ← Real.exp_add]
      have he : L * (b - a) + -L * (b - a) = 0 := by ring
      rw [he, Real.exp_zero, one_mul]
    _ ≤ Real.exp (L * (b - a)) * (A + 1) :=
      mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = (A + 1) * Real.exp (L * (b - a)) := mul_comm _ _
theorem contDiffOn_fderiv_family
    {E F : Type u} [Qg E] [Qj ℝ E]
    [Qg F] [Qj ℝ F]
    {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U)
    (f : ℝ → E → F)
    (hf : Qi ℝ ∞ (Function.uncurry f) (J ×ˢ U)) :
    Qi ℝ ∞ (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (J ×ˢ U) := by
  have hD := hf.fderiv_of_isOpen (hJ.prod hU) (m := ∞) (by simp)
  apply (hD.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr
  intro p hp
  have hd := ((hf.contDiffAt ((hJ.prod hU).mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq,
    ContinuousLinearMap.inr] using hd.fderiv
theorem hasDerivAt_fderiv_family
    {E F : Type u} [Qg E] [Qj ℝ E]
    [Qg F] [Qj ℝ F]
    {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U)
    (f : ℝ → E → F)
    (hf : Qi ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    Qk (fun s => fderiv ℝ (f s) x)
      (fderiv ℝ (fun y => deriv (fun s => f s y) t) x) t := by
  let H := Function.uncurry f
  have hH (s : ℝ) (hs : s ∈ J) (y : E) (hy : y ∈ U) :
      Qt ℝ ∞ H (s, y) :=
    hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨hs, hy⟩)
  have hD : Qx ℝ (fderiv ℝ H) (t, x) :=
    ((hH t ht x hx).fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).differentiableAt (by norm_num)
  have eux (y : E) : Qk (fun s : ℝ => (s, y)) (1, 0) t := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) y t)).hasDerivAt
  have oD (s : ℝ) (hs : s ∈ J) :
      fderiv ℝ (f s) x = (fderiv ℝ H (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hd := ((hH s hs x hx).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x))
    simpa only [H, Function.comp_def, Function.uncurry_apply_pair, id_eq,
      ContinuousLinearMap.inr] using hd.fderiv
  have htime : Qk
      (fun s => (fderiv ℝ H (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ H) (t, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero, add_zero] using
      (hD.hasFDerivAt.comp_hasDerivAt t (eux x)).clm_comp
        (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
  have fQ0 (w : E) :
      fderiv ℝ (fun y => fderiv ℝ H (t, y) (1, 0)) x w =
        fderiv ℝ (fderiv ℝ H) (t, x) (0, w) (1, 0) := by
    have hd := hD.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
    have ha := hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1, (0 : E)) x)
    have hv := congrArg (fun L => L w) ha.fderiv
    simpa only [Function.comp_def, add_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] using hv
  have hQ : (fun y => deriv (fun s => f s y) t) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ H (t, y) (1, 0)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (((hH t ht y hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (eux y)).deriv
  have sO : (fun s => fderiv ℝ (f s) x) =ᶠ[𝓝 t]
      (fun s => (fderiv ℝ H (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact oD s hs
  apply (htime.congr_of_eventuallyEq sO).congr_deriv
  ext w
  change fderiv ℝ (fderiv ℝ H) (t, x) (1, 0) (0, w) = _
  have hsymm := (hH t ht x hx).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  rw [hsymm.eq (1, 0) (0, w), ← fQ0, ← hQ.fderiv_eq]
theorem jGT
    {E F : Type u} [Qg E] [Qj ℝ E]
    [Qg F] [Qj ℝ F]
    {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U)
    (f : ℝ → E → F)
    (hf : Qi ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (k : ℕ) {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) :
    Qk (fun s => iteratedFDeriv ℝ k (f s) x)
      (iteratedFDeriv ℝ k (fun y => deriv (fun s => f s y) t) x) t := by
  induction k generalizing F with
  | zero =>
    have hs : Qx ℝ (fun s => f s x) t :=
      ((hf.contDiffAt ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt
  | succ k ih =>
    have hg := contDiffOn_fderiv_family hJ hU f hf
    have hd := ih (fun s => fderiv ℝ (f s)) hg
    have he : (fun y => deriv (fun s => fderiv ℝ (f s) y) t) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (fun z => deriv (fun s => f s z) t) y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hasDerivAt_fderiv_family hJ hU f hf ht hy).deriv
    have heq := (he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
    have hc := (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Function.comp_def, heq, iteratedFDeriv_succ_eq_comp_right] using hc
open Filter
theorem vOa
    {n : ℕ} {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {a T : ℝ} (haT : a < T)
    (f : ℝ → Qa ℝ (Fin n) → ℝ)
    (hf : ∀ s ∈ Ico a T, Qi ℝ ∞ (f s) U)
    (nQ : ∀ q : ℕ, ∀ K : Set (Qa ℝ (Fin n)),
      Qr K → K ⊆ U → ∃ L : ℝ, 0 ≤ L ∧
        ∀ s ∈ Ico a T, ∀ t ∈ Ico a T, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ q (f t) x - iteratedFDeriv ℝ q (f s) x‖ ≤
            L * |t - s|) :
    ∃ fT : Qa ℝ (Fin n) → ℝ,
      Qi ℝ ∞ fT U ∧
      ∀ q : ℕ, ∀ K : Set (Qa ℝ (Fin n)),
        Qr K → K ⊆ U →
          (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ico a T, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ q (f s) x - iteratedFDeriv ℝ q fT x‖ ≤
              L * (T - s)) ∧
          Qy (fun s x => iteratedFDeriv ℝ q (f s) x)
            (iteratedFDeriv ℝ q fT) (𝓝[<] T) K := by
  classical
  let V := Qa ℝ (Fin n)
  let l : Filter ℝ := 𝓝[<] T
  let Jq := fun (q : ℕ) (s : ℝ) (x : V) => iteratedFDeriv ℝ q (f s) x
  have hdom : ∀ᶠ s in l, s ∈ Ico a T := Ico_mem_nhdsLT haT
  have hid : Tendsto (fun s : ℝ => s) l (𝓝 T) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim (q : ℕ) (x : V) (hx : x ∈ U) :
      ∃ p : Qq ℝ (fun _ : Fin q => V) ℝ,
        Tendsto (fun s => Jq q s x) l (𝓝 p) := by
    obtain ⟨L, hL, hb⟩ := nQ q {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    let δ := ε / (2 * (L + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hc : max a (T - δ) < T := max_lt haT (by linarith)
    have hS : Ioo (max a (T - δ)) T ∈ l := Ioo_mem_nhdsLT hc
    refine ⟨(fun s => Jq q s x) '' Ioo (max a (T - δ)) T, image_mem_map hS, ?_⟩
    rintro v ⟨s, hs, rfl⟩ w ⟨t, ht, rfl⟩
    have hsJ : s ∈ Ico a T := ⟨(le_max_left _ _).trans hs.1.le, hs.2⟩
    have htJ : t ∈ Ico a T := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
    have hsδ : T - s < δ := by have := (le_max_right a (T - δ)).trans_lt hs.1; linarith
    have htδ : T - t < δ := by have := (le_max_right a (T - δ)).trans_lt ht.1; linarith
    have habs : |s - t| ≤ (T - s) + (T - t) :=
      abs_le.mpr ⟨by linarith [ht.2], by linarith [hs.2]⟩
    calc
      dist (Jq q s x) (Jq q t x) = ‖Jq q s x - Jq q t x‖ := dist_eq_norm _ _
      _ ≤ L * |s - t| := hb t htJ s hsJ x (mem_singleton x)
      _ ≤ (L + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (L + 1) * ((T - s) + (T - t)) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ < (L + 1) * (2 * δ) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by dsimp only [δ]; field_simp
  let P := fun (q : ℕ) (x : V) => if hx : x ∈ U then (hlim q x hx).choose else 0
  have hP (q : ℕ) (x : V) (hx : x ∈ U) :
      Tendsto (fun s => Jq q s x) l (𝓝 (P q x)) := by
    simpa only [P, dif_pos hx] using (hlim q x hx).choose_spec
  have adh (q : ℕ) (K : Set V) (hK : Qr K) (hKU : K ⊆ U) :
      (∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ico a T, ∀ x ∈ K,
        ‖Jq q s x - P q x‖ ≤ L * (T - s)) ∧
      Qy (fun s x => Jq q s x) (P q) l K := by
    obtain ⟨L, hL, hb⟩ := nQ q K hK hKU
    have hbound (s : ℝ) (hs : s ∈ Ico a T) (x : V) (hx : x ∈ K) :
        ‖Jq q s x - P q x‖ ≤ L * (T - s) := by
      have hn : Tendsto (fun t => ‖Jq q s x - Jq q t x‖) l
          (𝓝 ‖Jq q s x - P q x‖) :=
        (tendsto_const_nhds.sub (hP q x (hKU hx))).norm
      have hr : Tendsto (fun t => L * |t - s|) l (𝓝 (L * |T - s|)) :=
        tendsto_const_nhds.mul ((hid.sub tendsto_const_nhds).abs)
      have hh : ‖Jq q s x - P q x‖ ≤ L * |T - s| :=
        le_of_tendsto_of_tendsto hn hr (by
          filter_upwards [hdom] with t ht
          simpa only [norm_sub_rev] using hb s hs t ht x hx)
      simpa only [abs_of_nonneg (sub_nonneg.mpr hs.2.le)] using hh
    refine ⟨⟨L, hL, hbound⟩, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ := ε / (L + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [hdom, Ioo_mem_nhdsLT (show T - δ < T by linarith)] with s hs hsδ
    intro x hx
    have iJ : T - s < δ := by linarith [hsδ.1]
    calc
      dist (P q x) (Jq q s x) = ‖Jq q s x - P q x‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ ≤ L * (T - s) := hbound s hs x hx
      _ ≤ (L + 1) * (T - s) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hs.2.le)
      _ < (L + 1) * δ := mul_lt_mul_of_pos_left iJ (by positivity)
      _ = ε := by dsimp only [δ]; field_simp
  have hlocal (q : ℕ) : TendstoLocallyUniformlyOn (fun s x => Jq q s x) (P q) l U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
      (fun K hKU hK => (adh q K hK hKU).2)
  have hderiv (q : ℕ) (x : V) (hx : x ∈ U) :
      HasFDerivAt (P q) (P (q + 1) x).curryLeft x := by
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => V) ℝ
    have hu := (tendstoLocallyUniformlyOn_iff_filter.mp (hlocal (q + 1))) x hx
    rw [hU.nhdsWithin_eq hx] at hu
    have hdu : TendstoUniformlyOnFilter
        (fun s y => (Jq (q + 1) s y).curryLeft)
        (fun y => (P (q + 1) y).curryLeft) l (𝓝 x) := by
      exact curry.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOnFilter hu
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := fun s => Jq q s) hdu
    · filter_upwards [hdom.prod_mk (hU.mem_nhds hx)] with p hp
      have hd := ((hf p.1 hp.1).contDiffAt (hU.mem_nhds hp.2)).differentiableAt_iteratedFDeriv
        (show (q : ℕ∞ω) < ∞ from WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q))
      have hd' := hd.hasFDerivAt
      rw [fderiv_iteratedFDeriv] at hd'
      exact hd'
    · filter_upwards [hU.mem_nhds hx] with y hy
      exact hP q y hy
  let fT := fun x : V => (P 0 x).curry0
  have cYf : HasFTaylorSeriesUpToOn (∞ : ℕ∞ω) fT (fun x q => P q x) U := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro q _ x hx
      exact (hderiv q x hx).hasFDerivWithinAt
    · intro q _ x hx
      exact (hderiv q x hx).continuousAt.continuousWithinAt
  have a5m (q : ℕ) (x : V) (hx : x ∈ U) : P q x = iteratedFDeriv ℝ q fT x := by
    have hh := cYf.eq_iteratedFDerivWithin_of_uniqueDiffOn
      (show (q : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn hx
    simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using hh
  refine ⟨fT, cYf.contDiffOn, ?_⟩
  intro q K hK hKU
  obtain ⟨⟨L, hL, hb⟩, hu⟩ := adh q K hK hKU
  constructor
  · refine ⟨L, hL, ?_⟩
    intro s hs x hx
    simpa only [a5m q x (hKU hx)] using hb s hs x hx
  · apply hu.congr_right
    intro x hx
    exact a5m q x (hKU hx)
set_option synthInstance.maxHeartbeats 800000 in
theorem vOb
    {E F : Type u} {ι : Type v}
    [Qg E] [Qj ℝ E]
    [Qg F] [Qj ℝ F]
    {U : Set E} (hU : IsOpen U) {a T b : ℝ}
    (haT : a < T) (hTb : T < b)
    (f r : ι → ℝ → E → F)
    (ag1 : ∀ i t, t ∈ Ioo a b → Qi ℝ ∞ (f i t) U)
    (qO : ∀ i q, Qn
      (fun p : ℝ × E => iteratedFDeriv ℝ q (f i p.1) p.2)
      (Ioo a b ×ˢ U))
    (htime : ∀ i q t, t ∈ Ioo a b → t ≠ T → ∀ x ∈ U,
      Qk (fun s => iteratedFDeriv ℝ q (f i s) x)
        (iteratedFDeriv ℝ q (r i t) x) t)
    (hr : ∀ k : ℕ,
      (∀ i q, Qi ℝ k
        (fun p : ℝ × E => iteratedFDeriv ℝ q (f i p.1) p.2)
        (Ioo a b ×ˢ U)) →
      ∀ i q, Qi ℝ k
        (fun p : ℝ × E => iteratedFDeriv ℝ q (r i p.1) p.2)
        (Ioo a b ×ˢ U)) :
    (∀ i q, Qi ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ q (f i p.1) p.2)
      (Ioo a b ×ˢ U)) ∧
    (∀ i, Qi ℝ ∞ (Function.uncurry (f i)) (Ioo a b ×ˢ U)) ∧
    (∀ i x, x ∈ U → Qk (fun s => f i s x) (r i T x) T) := by
  let W : Set (ℝ × E) := Ioo a b ×ˢ U
  let J := fun (i : ι) (q : ℕ) (p : ℝ × E) => iteratedFDeriv ℝ q (f i p.1) p.2
  let Q := fun (i : ι) (q : ℕ) (p : ℝ × E) => iteratedFDeriv ℝ q (r i p.1) p.2
  have hW : IsOpen W := isOpen_Ioo.prod hU
  have hQT (i : ι) (q : ℕ) : Qn (Q i q) W :=
    (hr 0 (fun i q => contDiffOn_zero.mpr (qO i q)) i q).continuousOn
  have jGU (i : ι) (q : ℕ) (t : ℝ) (ht : t ∈ Ioo a b)
      (x : E) (hx : x ∈ U) :
      Qk (fun s => J i q (s, x)) (Q i q (t, x)) t := by
    by_cases htT : t = T
    · subst t
      have hc : Jb (fun s => J i q (s, x)) T :=
        ((qO i q).continuousAt (hW.mem_nhds ⟨⟨haT, hTb⟩, hx⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)
      have hqc : Jb (fun s => Q i q (s, x)) T :=
        ((hQT i q).continuousAt (hW.mem_nhds ⟨⟨haT, hTb⟩, hx⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)
      have hl : Jc (fun s => J i q (s, x)) (Q i q (T, x)) (Iic T) T := by
        apply hasDerivWithinAt_Iic_of_tendsto_deriv
          (s := Ioo a T)
          (fun s hs => (htime i q s ⟨hs.1, hs.2.trans hTb⟩ hs.2.ne x hx).differentiableAt.differentiableWithinAt)
          hc.continuousWithinAt (Ioo_mem_nhdsLT haT)
        apply (hqc.tendsto.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [Ioo_mem_nhdsLT haT] with s hs
        exact (htime i q s ⟨hs.1, hs.2.trans hTb⟩ hs.2.ne x hx).deriv.symm
      have hh : Jc (fun s => J i q (s, x)) (Q i q (T, x)) (Ici T) T := by
        apply hasDerivWithinAt_Ici_of_tendsto_deriv
          (s := Ioo T b)
          (fun s hs => (htime i q s ⟨haT.trans hs.1, hs.2⟩ hs.1.ne' x hx).differentiableAt.differentiableWithinAt)
          hc.continuousWithinAt (Ioo_mem_nhdsGT hTb)
        apply (hqc.tendsto.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [Ioo_mem_nhdsGT hTb] with s hs
        exact (htime i q s ⟨haT.trans hs.1, hs.2⟩ hs.1.ne' x hx).deriv.symm
      simpa using hl.union hh
    · exact htime i q t ht htT x hx
  let c1E (q : ℕ) : (E [×q]→L[ℝ] F) →L[ℝ] (ℝ →L[ℝ] (E [×q]→L[ℝ] F)) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ (E [×q]→L[ℝ] F))
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  let bPD (q : ℕ) : (E [×(q + 1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] (E [×q]→L[ℝ] F)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) F)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fun (i : ι) (q : ℕ) (p : ℝ × E) =>
    (c1E q (Q i q p)).coprod (bPD q (J i (q + 1) p))
  have oD (i : ι) (q : ℕ) (t : ℝ) (ht : t ∈ Ioo a b)
      (x : E) (hx : x ∈ U) :
      HasFDerivAt (fun y => J i q (t, y)) (bPD q (J i (q + 1) (t, x))) x := by
    have hd := ((ag1 i t ht).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (show (q : ℕ∞ω) < ∞ from WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q))
    have hh := hd.hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hh
    exact hh
  have eOZ (i : ι) (q : ℕ) : Qn (fun p => c1E q (Q i q p)) W :=
    (c1E q).continuous.comp_continuousOn (hQT i q)
  have vOc (i : ι) (q : ℕ) :
      Qn (fun p => bPD q (J i (q + 1) p)) W :=
    (bPD q).continuous.comp_continuousOn (qO i (q + 1))
  have kL (i : ι) (q : ℕ) {p : ℝ × E} (hp : p ∈ W) :
      HasFDerivAt (J i q) (D i q p) p := by
    exact (hasStrictFDerivAt_uncurry_coprod
      (f := fun t x => J i q (t, x))
      (f₁ := fun t x => c1E q (Q i q (t, x)))
      (f₂ := fun t x => bPD q (J i (q + 1) (t, x)))
      (by
        filter_upwards [hW.mem_nhds hp] with z hz
        exact (jGU i q z.1 hz.1 z.2 hz.2).hasFDerivAt)
      (by
        filter_upwards [hW.mem_nhds hp] with z hz
        exact oD i q z.1 hz.1 z.2 hz.2)
      ((eOZ i q).continuousAt (hW.mem_nhds hp))
      ((vOc i q).continuousAt (hW.mem_nhds hp))).hasFDerivAt
  have hfinite (k : ℕ) : ∀ i q, Qi ℝ k (J i q) W := by
    induction k with
    | zero => exact fun i q => contDiffOn_zero.mpr (qO i q)
    | succ k ih =>
      have hQk := hr k ih
      intro i q
      have htk : Qi ℝ k (fun p => c1E q (Q i q p)) W := by
        have hmap : ContDiff ℝ (k : ℕ∞ω) (c1E q) :=
          ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×q]→L[ℝ] F)
            (F := ℝ →L[ℝ] (E [×q]→L[ℝ] F)) (c1E q)
        have hq : Qi ℝ k (Q i q) W := hQk i q
        simpa only [Function.comp_def] using hmap.comp_contDiffOn hq
      have hxk : Qi ℝ k (fun p => bPD q (J i (q + 1) p)) W := by
        have hmap : ContDiff ℝ (k : ℕ∞ω) (bPD q) :=
          ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×(q + 1)]→L[ℝ] F)
            (F := E →L[ℝ] (E [×q]→L[ℝ] F)) (bPD q)
        simpa only [Function.comp_def] using hmap.comp_contDiffOn (ih i (q + 1))
      have hdk : Qi ℝ k (D i q) W := by
        have hh := (htk.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
          (hxk.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
        simpa only [ContinuousLinearMap.comp_fst_add_comp_snd] using hh
      have hs : Qi ℝ ((k : ℕ∞ω) + 1) (J i q) W := by
        apply (contDiffOn_succ_iff_fderiv_of_isOpen hW).mpr
        refine ⟨fun p hp => (kL i q hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        exact hdk.congr (fun p hp => (kL i q hp).fderiv)
      simpa only [Nat.cast_add, Nat.cast_one] using hs
  have hinfty (i : ι) (q : ℕ) : Qi ℝ ∞ (J i q) W :=
    contDiffOn_infty.mpr (fun k => hfinite k i q)
  refine ⟨hinfty, ?_, ?_⟩
  · intro i
    have hh := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
      |>.contDiff.comp_contDiffOn (hinfty i 0)
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Function.comp_def, continuousMultilinearCurryFin0_apply, J, iteratedFDeriv_zero_apply,
      Function.uncurry_def, W] using hh
  · intro i x hx
    have hh := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt T (jGU i 0 T ⟨haT, hTb⟩ x hx)
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Function.comp_def, continuousMultilinearCurryFin0_apply, J, Q, iteratedFDeriv_zero_apply] using hh
theorem vOd
    {E F : Type u} [Qg E] [Qj ℝ E]
    [Qg F] [Qj ℝ F]
    {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    (f : ℝ → E → F)
    (hf : Qi ℝ ∞ (Function.uncurry f) (J ×ˢ U)) :
    Qi ℝ ∞
      (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (J ×ˢ U) := by
  have haux : Qi ℝ ∞
      (Function.uncurry (fun (p : ℝ × E) (y : E) => f p.1 y))
      ((J ×ˢ U) ×ˢ U) :=
    hf.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd)
      (fun p hp => ⟨hp.1.1, hp.2⟩)
  have hd : Qi ℝ ∞
      (fun p : ℝ × E => fderivWithin ℝ (f p.1) U p.2) (J ×ˢ U) := by
    intro p hp
    exact (haux (p, p.2) ⟨hp, hp.2⟩).fderivWithin
      (g := fun p : ℝ × E => p.2) contDiffWithinAt_snd hU.uniqueDiffOn
      (by simp) hp (fun p hp => hp.2)
  exact hd.congr (fun p hp => (fderivWithin_of_isOpen hU hp.2).symm)
set_option synthInstance.maxHeartbeats 800000 in
theorem o3o
    {E F : Type u} [Qg E] [Qj ℝ E]
    [Qg F] [Qj ℝ F]
    {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    (f : ℝ → E → F)
    (hf : Qi ℝ ∞ (Function.uncurry f) (J ×ˢ U)) :
    ∀ q : ℕ, Qi ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ q (f p.1) p.2) (J ×ˢ U) := by
  intro q
  induction q with
  | zero =>
    let L : F →L[ℝ] (E [×0]→L[ℝ] F) :=
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change Qi ℝ ∞ (fun p : ℝ × E => L (f p.1 p.2)) (J ×ˢ U)
    exact L.contDiff.comp_contDiffOn hf
  | succ q ih =>
    have hd := vOd hU
      (fun t x => iteratedFDeriv ℝ q (f t) x) ih
    let L : (E →L[ℝ] (E [×q]→L[ℝ] F)) →L[ℝ] (E [×(q + 1)]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) F).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap
    change Qi ℝ ∞
      (fun p : ℝ × E => L (fderiv ℝ (iteratedFDeriv ℝ q (f p.1)) p.2)) (J ×ˢ U)
    exact L.contDiff.comp_contDiffOn hd
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem lzM
    {J : Set ℝ} (F : bY n M J)
    {U : Set M} (hU : IsOpen U)
    (Y Z : (x : M) → Qb (𝓡 n) x)
    (hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (x₀ : M) :
    let c := extChartAt (𝓡 n) x₀
    Qi ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) =>
        (F.connection p.1).e4 (c.symm p.2)
          (Y (c.symm p.2)) (Z (c.symm p.2)))
      (interior J ×ˢ (c.target ∩ c.symm ⁻¹' U)) := by
  dsimp only
  let c := extChartAt (𝓡 n) x₀
  let H : ℝ × Qa ℝ (Fin n) → ℝ := fun p =>
    (F.metric p.1).inner (c.symm p.2) (Y (c.symm p.2)) (Z (c.symm p.2))
  let R : ℝ × Qa ℝ (Fin n) → ℝ := fun p =>
    (F.connection p.1).e4 (c.symm p.2)
      (Y (c.symm p.2)) (Z (c.symm p.2))
  change Qi ℝ ∞ R (interior J ×ˢ (c.target ∩ c.symm ⁻¹' U))
  have hpair := contMDiffOn_family_metric_pair F.smooth Y Z hY hZ
  have aT8 := hpair.mono
    (show interior J ×ˢ U ⊆ J ×ˢ U from fun _ hp =>
      ⟨interior_subset hp.1, hp.2⟩)
  have hc (z : Qa ℝ (Fin n)) (hz : z ∈ c.target) :
      Qm 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).contMDiffAt
      (extChartAt_target_mem_nhds' hz)
  have hH (s : ℝ) (hs : s ∈ interior J)
      (z : Qa ℝ (Fin n)) (hz : z ∈ c.target)
      (hzU : c.symm z ∈ U) : Qt ℝ ∞ H (s, z) := by
    have hp := (aT8 (s, c.symm z) ⟨hs, hzU⟩).contMDiffAt
      ((isOpen_interior.prod hU).mem_nhds ⟨hs, hzU⟩)
    have hh := hp.comp (s, z)
      (contMDiffAt_fst.prodMk ((hc z hz).comp (s, z) contMDiffAt_snd))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffAt
  intro p hp
  rcases p with ⟨s, z⟩
  rcases hp with ⟨hs, hz⟩
  rcases hz with ⟨eNU, hzU⟩
  have hHp := hH s hs z eNU hzU
  have hFD : Qt ℝ ∞ (fun q => fderiv ℝ H q (1, 0)) (s, z) := by
    have vSS := hHp.fderiv_right (m := ∞) (by simp)
    exact vSS.clm_apply contDiffAt_const
  have hK : Qt ℝ ∞
      (fun q => (-1 / 2 : ℝ) * fderiv ℝ H q (1, 0)) (s, z) := by
    exact (contDiffAt_const (c := (-1 / 2 : ℝ))).mul hFD
  have eux (w : Qa ℝ (Fin n)) (r : ℝ) :
      Qk (fun a : ℝ => (a, w)) (1, 0) r := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) r).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) w r)).hasDerivAt
  have hEq : R =ᶠ[𝓝 (s, z)]
      (fun q => (-1 / 2 : ℝ) * fderiv ℝ H q (1, 0)) := by
    have hnJ : interior J ∈ 𝓝 s := isOpen_interior.mem_nhds hs
    have vSU : c.target ∈ 𝓝 z := extChartAt_target_mem_nhds' eNU
    have hnU : c.symm ⁻¹' U ∈ 𝓝 z :=
      (hc z eNU).continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)
    have hn := prod_mem_nhds hnJ (Filter.inter_mem vSU hnU)
    filter_upwards [hn] with q hq
    rcases hq with ⟨hqJ, lzN, hqU⟩
    have hqH := (hH q.1 hqJ q.2 lzN hqU).differentiableAt (by simp)
    have hd := hqH.hasFDerivAt.comp_hasDerivAt q.1 (eux q.2 q.1)
    have he := (F.equation q.1 (interior_subset hqJ) (c.symm q.2)
      (Y (c.symm q.2)) (Z (c.symm q.2))).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hqJ)
    have hu := hd.unique he
    dsimp [R, H]
    rw [hu]
    ring
  exact (hK.congr_of_eventuallyEq hEq).contDiffWithinAt
section lzO
open Bundle Manifold
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
theorem vSV
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := Qa ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let theta := e.localFrameCoeff (𝓡 n) cb
    let G := fun (i j : Fin n) (z : V) =>
      g.inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
    let A := fun z : V => ContinuousLinearMap.inCoordinates V
      (Qb (𝓡 n)) (V →L[ℝ] ℝ)
      (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      x0 (c.symm z) x0 (c.symm z) (g.inner (c.symm z))
    let H := fun (i j : Fin n) (z : V) =>
      (A z).inverse (EuclideanSpace.proj j) i
    let Gamma := fun (i j l : Fin n) (z : V) =>
      theta l (c.symm z) (D.connection (E j) (c.symm z) (E i (c.symm z)))
    let br := fun (i j l : Fin n) (z : V) =>
      theta l (c.symm z) (VectorField.mlieBracket (𝓡 n) (E i) (E j) (c.symm z))
    let K := fun (i j l : Fin n) (z : V) =>
      fderiv ℝ (G j l) z (EuclideanSpace.single i 1) +
      fderiv ℝ (G l i) z (EuclideanSpace.single j 1) -
      fderiv ℝ (G i j) z (EuclideanSpace.single l 1) +
      (∑ p : Fin n, br i j p z * G p l z) -
      (∑ p : Fin n, br i l p z * G j p z) -
      (∑ p : Fin n, br j l p z * G i p z)
    ∀ z ∈ c.target, ∀ i j l : Fin n,
      Gamma i j l z = (1 / 2 : ℝ) * ∑ p : Fin n, H l p z * K i j p z := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := fun (i j : Fin n) (z : V) =>
    g.inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
  let A := fun z : V => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
    x0 (c.symm z) x0 (c.symm z) (g.inner (c.symm z))
  let H := fun (i j : Fin n) (z : V) => (A z).inverse (EuclideanSpace.proj j) i
  let Gamma := fun (i j l : Fin n) (z : V) =>
    theta l (c.symm z) (D.connection (E j) (c.symm z) (E i (c.symm z)))
  let br := fun (i j l : Fin n) (z : V) =>
    theta l (c.symm z) (VectorField.mlieBracket (𝓡 n) (E i) (E j) (c.symm z))
  let K := fun (i j l : Fin n) (z : V) =>
    fderiv ℝ (G j l) z (EuclideanSpace.single i 1) +
    fderiv ℝ (G l i) z (EuclideanSpace.single j 1) -
    fderiv ℝ (G i j) z (EuclideanSpace.single l 1) +
    (∑ p : Fin n, br i j p z * G p l z) -
    (∑ p : Fin n, br i l p z * G j p z) -
    (∑ p : Fin n, br j l p z * G i p z)
  change ∀ z ∈ c.target, ∀ i j l : Fin n,
    Gamma i j l z = (1 / 2 : ℝ) * ∑ p : Fin n, H l p z * K i j p z
  intro z hz i j l
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have hE (p : Fin n) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E p)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb p
  have hmd (p : Fin n) : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) (T% (E p)) x :=
    ((hE p).contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdir (f : M → ℝ)
      (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) (p : Fin n) :
      mvfderiv (𝓡 n) f x (E p x) =
        fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single p 1) := by
    have hcs : Qh 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E p x = e.symmL ℝ x (EuclideanSpace.single p 1) := by
      calc
        E p x = e.basisAt cb hx p := e.localFrame_apply_of_mem_baseSet cb hx
        _ = e.symm x (EuclideanSpace.single p 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, cb,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single p 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single p 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single p 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single p 1) = _
      have hfm := (hf.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      erw [mvfderiv_comp_apply z hfm hcs (EuclideanSpace.single p 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have hframe (W : Qb (𝓡 n) x) :
      W = ∑ p : Fin n, theta p x W • E p x := by
    simpa only [FiberBundle.extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := FiberBundle.extend V W) hx
  have vSW (a b d : Fin n) :
      g.inner x (VectorField.mlieBracket (𝓡 n) (E a) (E b) x) (E d x) =
        ∑ p : Fin n, br a b p z * G p d z := by
    rw [hframe (VectorField.mlieBracket (𝓡 n) (E a) (E b) x)]
    simp only [br, G, x, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have o48 (a b d : Fin n) :
      g.inner x (E d x) (VectorField.mlieBracket (𝓡 n) (E a) (E b) x) =
        ∑ p : Fin n, br a b p z * G d p z := by
    rw [hframe (VectorField.mlieBracket (𝓡 n) (E a) (E b) x)]
    simp only [br, G, x, map_sum, map_smul, smul_eq_mul]
  have euG (p : Fin n) :
      2 * g.inner x (D.connection (E j) x (E i x)) (E p x) = K i j p z := by
    have hpair (a b : Fin n) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => g.inner y (E a y) (E b y)) e.baseSet :=
      (hE a).inner_bundle (hE b)
    have hk := D.eRv (E i) (E j) (E p) (hmd i) (hmd j) (hmd p)
    rw [hdir _ (hpair j p) i,
      hdir _ (hpair p i) j,
      hdir _ (hpair i j) p,
      vSW i j p, o48 i p j, o48 j p i] at hk
    exact hk
  let b := g.orthonormalBasis x
  have a99 (p q : Fin n) :
      H p q z = ∑ r, theta p x (b r) * theta q x (b r) :=
    cR0 g x0 x hx p q
  have hinner (W : Qb (𝓡 n) x) (r) :
      (∑ q : Fin n, theta q x (b r) * g.inner x W (E q x)) = g.inner x W (b r) := by
    nth_rw 2 [hframe (b r)]
    simp only [map_sum, map_smul, smul_eq_mul]
  have horth (W : Qb (𝓡 n) x) :
      (∑ r, g.inner x W (b r) • b r) = W := by
    have hh := b.sum_repr' W
    change (∑ r, g.inner x (b r) W • b r) = W at hh
    simpa only [g.symm x W] using hh
  have hcoeff (p : Fin n) (W : Qb (𝓡 n) x) :
      (∑ q : Fin n, H p q z * g.inner x W (E q x)) = theta p x W := by
    simp only [a99, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r, theta p x (b r) *
          (∑ q : Fin n, theta q x (b r) * g.inner x W (E q x)) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ r, theta p x (b r) * g.inner x W (b r) := by simp only [hinner]
      _ = theta p x (∑ r, g.inner x W (b r) • b r) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [horth]
  calc
    Gamma i j l z = ∑ p : Fin n,
        H l p z * g.inner x (D.connection (E j) x (E i x)) (E p x) :=
      (hcoeff l (D.connection (E j) x (E i x))).symm
    _ = (1 / 2 : ℝ) * ∑ p : Fin n, H l p z * K i j p z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      have hp : g.inner x (D.connection (E j) x (E i x)) (E p x) =
          (1 / 2 : ℝ) * K i j p z := by linarith only [euG p]
      rw [hp]
      ring
theorem vSX
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := Qa ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame cb
    let theta := e.localFrameCoeff (𝓡 n) cb
    let Gamma := fun (i j l : Fin n) (z : V) =>
      theta l (c.symm z) (D.connection (E j) (c.symm z) (E i (c.symm z)))
    let br := fun (i j l : Fin n) (z : V) =>
      theta l (c.symm z) (VectorField.mlieBracket (𝓡 n) (E i) (E j) (c.symm z))
    let R := fun (i j k l : Fin n) (z : V) =>
      fderiv ℝ (Gamma j k l) z (EuclideanSpace.single i 1) -
      fderiv ℝ (Gamma i k l) z (EuclideanSpace.single j 1) +
      (∑ p : Fin n, Gamma j k p z * Gamma i p l z) -
      (∑ p : Fin n, Gamma i k p z * Gamma j p l z) -
      (∑ p : Fin n, br i j p z * Gamma p k l z)
    ∀ z ∈ c.target,
      (∀ i j k l : Fin n,
        theta l (c.symm z) (D.curvature (c.symm z)
          (E i (c.symm z)) (E j (c.symm z)) (E k (c.symm z))) = R i j k l z) ∧
      (∀ i j : Fin n,
        D.e4 (c.symm z) (E i (c.symm z)) (E j (c.symm z)) =
          ∑ p : Fin n, R p i j p z) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let N := fun (i j : Fin n) (y : M) => D.connection (E j) y (E i y)
  let Gamma := fun (i j l : Fin n) (z : V) => theta l (c.symm z) (N i j (c.symm z))
  let br := fun (i j l : Fin n) (z : V) =>
    theta l (c.symm z) (VectorField.mlieBracket (𝓡 n) (E i) (E j) (c.symm z))
  let R := fun (i j k l : Fin n) (z : V) =>
    fderiv ℝ (Gamma j k l) z (EuclideanSpace.single i 1) -
    fderiv ℝ (Gamma i k l) z (EuclideanSpace.single j 1) +
    (∑ p : Fin n, Gamma j k p z * Gamma i p l z) -
    (∑ p : Fin n, Gamma i k p z * Gamma j p l z) -
    (∑ p : Fin n, br i j p z * Gamma p k l z)
  change ∀ z ∈ c.target,
    (∀ i j k l : Fin n,
      theta l (c.symm z) (D.curvature (c.symm z)
        (E i (c.symm z)) (E j (c.symm z)) (E k (c.symm z))) = R i j k l z) ∧
    (∀ i j : Fin n,
      D.e4 (c.symm z) (E i (c.symm z)) (E j (c.symm z)) = ∑ p : Fin n, R p i j p z)
  intro z hz
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have hE (i : Fin n) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (E i)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have hN (i j : Fin n) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% (N i j)) e.baseSet :=
    D.baN e.open_baseSet (E i) (E j) (hE i) (hE j)
  have fRi (i j l : Fin n) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => theta l y (N i j y)) e.baseSet :=
    contMDiffOn_localFrameCoeff cb e.open_baseSet subset_rfl (hN i j) l
  have hdir (f : M → ℝ)
      (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f e.baseSet) (i : Fin n) :
      mvfderiv (𝓡 n) f x (E i x) =
        fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) := by
    have hcs : Qh 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have he : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hframe : E i x = e.symmL ℝ x (EuclideanSpace.single i 1) := by
      calc
        E i x = e.basisAt cb hx i := e.localFrame_apply_of_mem_baseSet cb hx
        _ = e.symm x (EuclideanSpace.single i 1) := by
          simp only [Trivialization.basisAt, Module.Basis.map_apply, cb,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
            Trivialization.linearEquivAt_symm_apply]
        _ = e.symmL ℝ x (EuclideanSpace.single i 1) := (e.symmL_apply hx _).symm
    have hfd : fderiv ℝ (fun w => f (c.symm w)) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) f x (e.symmL ℝ x (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) (f ∘ c.symm) z (EuclideanSpace.single i 1) = _
      have hfm := (hf.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      erw [mvfderiv_comp_apply z hfm hcs (EuclideanSpace.single i 1), ← he]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) f x) hframe).trans hfd.symm
  have jGQ (i j k l : Fin n) :
      theta l x (D.connection (N j k) x (E i x)) =
        fderiv ℝ (Gamma j k l) z (EuclideanSpace.single i 1) +
          ∑ p : Fin n, Gamma j k p z * Gamma i p l z := by
    have hh := jG1 D x0 (N j k) (hN j k) hx i l
    rw [hdir _ (fRi j k l) i] at hh
    simpa only [Gamma, N, mul_comm] using hh
  have vSY (i j k l : Fin n) :
      theta l x (D.connection (E k) x
        (VectorField.mlieBracket (𝓡 n) (E i) (E j) x)) =
          ∑ p : Fin n, br i j p z * Gamma p k l z := by
    have hframe : VectorField.mlieBracket (𝓡 n) (E i) (E j) x =
        ∑ p : Fin n, theta p x
          (VectorField.mlieBracket (𝓡 n) (E i) (E j) x) • E p x :=
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := cb)
        (s := VectorField.mlieBracket (𝓡 n) (E i) (E j)) hx
    rw [hframe]
    simp only [br, Gamma, N, x, map_sum, map_smul, smul_eq_mul]
  have kq (i j k l : Fin n) :
      theta l x (D.curvature x (E i x) (E j x) (E k x)) = R i j k l z := by
    rw [bSd D e.open_baseSet
      (E i) (E j) (E k) (hE i) (hE j) (hE k) hx]
    change theta l x (D.connection (N j k) x (E i x) -
      D.connection (N i k) x (E j x) -
      D.connection (E k) x (VectorField.mlieBracket (𝓡 n) (E i) (E j) x)) = _
    rw [map_sub, map_sub, jGQ i j k l, jGQ j i k l, vSY i j k l]
    dsimp only [R]
    ring
  refine ⟨kq, ?_⟩
  intro i j
  have jU (p : Fin n) (W : Qb (𝓡 n) x) :
      theta p x W = (e.basisAt cb hx).repr W p := by
    simpa only [FiberBundle.extend_apply_self] using
      e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) cb hx
        (FiberBundle.extend V W) p
  calc
    D.e4 x (E i x) (E j x) =
        ∑ p : Fin n, theta p x (D.curvature x (E p x) (E i x) (E j x)) := by
      rw [cR3 D x (E i x) (E j x) (e.basisAt cb hx)]
      apply Finset.sum_congr rfl
      intro p _
      rw [jU]
      congr 2
      exact congrArg (fun W : Qb (𝓡 n) x =>
        D.curvature x W (E i x) (E j x)) (e.localFrame_apply_of_mem_baseSet cb hx).symm
    _ = ∑ p : Fin n, R p i j p z := Finset.sum_congr rfl (fun p _ => kq p i j p)
end lzO
section vSZ
open Bundle Manifold
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
theorem vS0
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    (g : ℝ → RiemannianMetric n M)
    (D : (t : ℝ) → aO (g t))
    {J : Set ℝ} (hJ : IsOpen J) (x0 : M) (k : ℕ) :
    let V := Qa ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let E := e.localFrame (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let G := fun (t : ℝ) (i j : Fin n) (z : V) =>
      (g t).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
    let R := fun (t : ℝ) (i j : Fin n) (z : V) =>
      (D t).e4 (c.symm z) (E i (c.symm z)) (E j (c.symm z))
    (∀ q i j, Qi ℝ k
      (fun p : ℝ × V => iteratedFDeriv ℝ q (G p.1 i j) p.2)
      (J ×ˢ c.target)) →
    ∀ q i j, Qi ℝ k
      (fun p : ℝ × V => iteratedFDeriv ℝ q (R p.1 i j) p.2)
      (J ×ˢ c.target) := by
  classical
  dsimp only
  intro qO
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let cb := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame cb
  let theta := e.localFrameCoeff (𝓡 n) cb
  let G := fun (t : ℝ) (i j : Fin n) (z : V) =>
    (g t).inner (c.symm z) (E i (c.symm z)) (E j (c.symm z))
  let A := fun (t : ℝ) (z : V) => ContinuousLinearMap.inCoordinates V
    (Qb (𝓡 n)) (V →L[ℝ] ℝ)
    (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
    x0 (c.symm z) x0 (c.symm z) ((g t).inner (c.symm z))
  let H := fun (t : ℝ) (i j : Fin n) (z : V) =>
    (A t z).inverse (EuclideanSpace.proj j) i
  let Gamma := fun (t : ℝ) (i j l : Fin n) (z : V) =>
    theta l (c.symm z) ((D t).connection (E j) (c.symm z) (E i (c.symm z)))
  let br := fun (i j l : Fin n) (z : V) =>
    theta l (c.symm z) (VectorField.mlieBracket (𝓡 n) (E i) (E j) (c.symm z))
  let K := fun (t : ℝ) (i j l : Fin n) (z : V) =>
    fderiv ℝ (G t j l) z (EuclideanSpace.single i 1) +
    fderiv ℝ (G t l i) z (EuclideanSpace.single j 1) -
    fderiv ℝ (G t i j) z (EuclideanSpace.single l 1) +
    (∑ p : Fin n, br i j p z * G t p l z) -
    (∑ p : Fin n, br i l p z * G t j p z) -
    (∑ p : Fin n, br j l p z * G t i p z)
  let R := fun (t : ℝ) (i j k l : Fin n) (z : V) =>
    fderiv ℝ (Gamma t j k l) z (EuclideanSpace.single i 1) -
    fderiv ℝ (Gamma t i k l) z (EuclideanSpace.single j 1) +
    (∑ p : Fin n, Gamma t j k p z * Gamma t i p l z) -
    (∑ p : Fin n, Gamma t i k p z * Gamma t j p l z) -
    (∑ p : Fin n, br i j p z * Gamma t p k l z)
  let Ric := fun (t : ℝ) (i j : Fin n) (z : V) =>
    (D t).e4 (c.symm z) (E i (c.symm z)) (E j (c.symm z))
  let Reg (B : Type) [Qg B] [Qj ℝ B]
      (f : ℝ → V → B) : Prop :=
    (∀ t ∈ J, Qi ℝ ∞ (f t) c.target) ∧
    ∀ q : ℕ, Qi ℝ k
      (fun p : ℝ × V => iteratedFDeriv ℝ q (f p.1) p.2) (J ×ˢ c.target)
  have hcomp {B C : Type} [Qg B] [Qj ℝ B]
      [Qg C] [Qj ℝ C]
      {f : ℝ → V → B} (hf : Reg B f) (dQ : B → C) (aaV : ContDiff ℝ ∞ dQ) :
      Reg C (fun t x => dQ (f t x)) := by
    refine ⟨fun t ht => aaV.comp_contDiffOn (hf.1 t ht), ?_⟩
    exact o49 c.open_target isOpen_univ k f dQ hf.1
      aaV.contDiffOn (fun _ _ _ _ => mem_univ _) hf.2
  have hprod {B C : Type} [Qg B] [Qj ℝ B]
      [Qg C] [Qj ℝ C]
      {f : ℝ → V → B} {h : ℝ → V → C} (hf : Reg B f) (hh : Reg C h) :
      Reg (B × C) (fun t x => (f t x, h t x)) :=
    ⟨fun t ht => (hf.1 t ht).prodMk (hh.1 t ht),
      o5a c.open_target k f h hf.1 hh.1 hf.2 hh.2⟩
  have nT {B : Type} [Qg B] [Qj ℝ B]
      (f : V → B) (hf : Qi ℝ ∞ f c.target) : Reg B (fun _ => f) := by
    refine ⟨fun _ _ => hf, ?_⟩
    intro q
    have hq : Qi ℝ k (iteratedFDeriv ℝ q f) c.target := by
      intro z hz
      exact ((hf.contDiffAt (c.open_target.mem_nhds hz)).iteratedFDeriv_right
        (show (k : ℕ∞ω) + q ≤ ∞ by
          exact_mod_cast (le_top : (k : ℕ∞) + q ≤ ⊤))).contDiffWithinAt
    exact hq.comp contDiffOn_snd (fun _ hp => hp.2)
  have hconst {B : Type} [Qg B] [Qj ℝ B] (v : B) :
      Reg B (fun _ _ => v) := nT (fun _ => v) contDiffOn_const
  have hadd {B : Type} [Qg B] [Qj ℝ B]
      {f h : ℝ → V → B} (hf : Reg B f) (hh : Reg B h) :
      Reg B (fun t x => f t x + h t x) :=
    hcomp (hprod hf hh) (fun p : B × B => p.1 + p.2) (contDiff_fst.add contDiff_snd)
  have hsub {B : Type} [Qg B] [Qj ℝ B]
      {f h : ℝ → V → B} (hf : Reg B f) (hh : Reg B h) :
      Reg B (fun t x => f t x - h t x) :=
    hcomp (hprod hf hh) (fun p : B × B => p.1 - p.2) (contDiff_fst.sub contDiff_snd)
  have hmul {f h : ℝ → V → ℝ} (hf : Reg ℝ f) (hh : Reg ℝ h) :
      Reg ℝ (fun t x => f t x * h t x) :=
    hcomp (hprod hf hh) (fun p : ℝ × ℝ => p.1 * p.2) (contDiff_fst.mul contDiff_snd)
  have hsum {B : Type} [Qg B] [Qj ℝ B]
      (f : Fin n → ℝ → V → B) (hf : ∀ i, Reg B (f i)) :
      Reg B (fun t x => ∑ i, f i t x) := by
    have hs (s : Finset (Fin n)) : Reg B (fun t x => ∑ i ∈ s, f i t x) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using hconst (0 : B)
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi] using hadd (hf i) ih
    exact hs Finset.univ
  have hcongr {B : Type} [Qg B] [Qj ℝ B]
      {f h : ℝ → V → B} (hf : Reg B f)
      (heq : ∀ t ∈ J, EqOn (h t) (f t) c.target) : Reg B h := by
    refine ⟨fun t ht => (hf.1 t ht).congr (heq t ht), ?_⟩
    intro q
    apply (hf.2 q).congr
    intro p hp
    have ae3 : Function.uncurry h =ᶠ[𝓝 p] Function.uncurry f := by
      filter_upwards [(hJ.prod c.open_target).mem_nhds hp] with z hz
      exact heq z.1 hz.1 hz.2
    have sO : h p.1 =ᶠ[𝓝 p.2] f p.1 :=
      ae3.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
    exact (sO.iteratedFDeriv ℝ q).eq_of_nhds
  have hderiv {B : Type} [Qg B] [Qj ℝ B]
      {f : ℝ → V → B} (hf : Reg B f) :
      Reg (V →L[ℝ] B) (fun t => fderiv ℝ (f t)) :=
    ⟨fun t ht => (hf.1 t ht).fderiv_of_isOpen c.open_target (by simp),
      o5b k f hf.2⟩
  have hpartial {f : ℝ → V → ℝ} (hf : Reg ℝ f) (v : V) :
      Reg ℝ (fun t x => fderiv ℝ (f t) x v) :=
    hcomp (hderiv hf) (fun L : V →L[ℝ] ℝ => L v)
      (contDiff_id.clm_apply contDiff_const)
  have hbase {z : V} (hz : z ∈ c.target) : c.symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have hE (i : Fin n) : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
      (T% (E i)) e.baseSet := e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ cb i
  have acg (t : ℝ) : RiemannianMetric.ahF (fun _ : ℝ => g t) univ :=
    ((g t).contMDiff.comp contMDiff_snd).contMDiffOn
  have hG (i j : Fin n) : Reg ℝ (fun t => G t i j) := by
    refine ⟨?_, fun q => qO q i j⟩
    intro t _
    have hp := (contMDiffOn_family_metric_pair (acg t) (E i) (E j) (hE i) (hE j)).comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨mem_univ (0 : ℝ), hy⟩)
    exact (hp.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0))
      (fun z hz => hbase hz)).contDiffOn
  let P : Fin n → Fin n → V →L[ℝ] V →L[ℝ] ℝ :=
    fun i j => (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)
  have bXk {y : M} (hy : y ∈ e.baseSet) (i : Fin n) :
      E i y = e.symmL ℝ y (cb i) := by
    dsimp only [E]
    rw [e.localFrame_apply_of_mem_baseSet cb hy]
    simp only [Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply]
    exact (Trivialization.symmL_apply (R := ℝ) e hy (cb i)).symm
  have aH8 (t : ℝ) {z : V} (hz : z ∈ c.target) :
      A t z = ∑ i : Fin n, ∑ j : Fin n, G t i j z • P i j := by
    have hcoeff (i j : Fin n) : A t z (cb i) (cb j) = G t i j z := by
      dsimp only [A]
      rw [inCoordinates_apply_eq₂ (F₁ := V) (F₂ := V) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) (hbase hz) (hbase hz) (by simp)]
      rw [← Trivialization.symmL_apply (R := ℝ) e (hbase hz) (cb i),
        ← Trivialization.symmL_apply (R := ℝ) e (hbase hz) (cb j)]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq, ← bXk (hbase hz)]
      rfl
    apply ContinuousLinearMap.coe_injective
    apply cb.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply cb.ext
    intro j
    change A t z (cb i) (cb j) = _
    rw [hcoeff]
    simp [P, cb, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have jg (i j : Fin n) : ContDiff ℝ ∞ (fun a : ℝ => a • P i j) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ)
      (F := V →L[ℝ] V →L[ℝ] ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (P i j))
  have hA : Reg (V →L[ℝ] V →L[ℝ] ℝ) A := by
    apply hcongr (hsum (fun i t z => ∑ j, G t i j z • P i j) (fun i =>
      hsum (fun j t z => G t i j z • P i j) (fun j =>
        hcomp (hG i j) (fun a : ℝ => a • P i j)
          (jg i j))))
    intro t _ z hz
    exact aH8 t hz
  have hAi (t : ℝ) {z : V} (hz : z ∈ c.target) : (A t z).IsInvertible :=
    (bI5 (acg t) x0).1 (0, c.symm z) (hbase hz)
  have hI : Reg ((V →L[ℝ] ℝ) →L[ℝ] V) (fun t z => (A t z).inverse) := by
    refine ⟨?_, vS1 c.open_target k A hA.1
      (fun t _ z hz => hAi t hz) hA.2⟩
    intro t ht z hz
    exact ((hAi t hz).contDiffAt_map_inverse.comp z
      ((hA.1 t ht).contDiffAt (c.open_target.mem_nhds hz))).contDiffWithinAt
  have hH (i j : Fin n) : Reg ℝ (fun t => H t i j) := by
    exact hcomp hI (fun L : (V →L[ℝ] ℝ) →L[ℝ] V =>
      (EuclideanSpace.proj i : V →L[ℝ] ℝ) (L (EuclideanSpace.proj j)))
      ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp
        (contDiff_id.clm_apply contDiff_const))
  let : Qf (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞)
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let : Qf (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hbr (i j l : Fin n) : Reg ℝ (fun _ => br i j l) := by
    have hb : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞
        (T% (VectorField.mlieBracket (𝓡 n) (E i) (E j))) e.baseSet := by
      intro y hy
      exact (((hE i).contMDiffAt (e.open_baseSet.mem_nhds hy)).mlieBracket_vectorField
        (m := ⊤) (n := ⊤)
        ((hE j).contMDiffAt (e.open_baseSet.mem_nhds hy)) (by simp)).contMDiffWithinAt
    have hc := contMDiffOn_localFrameCoeff cb e.open_baseSet subset_rfl hb l
    apply nT
    exact (hc.comp (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0))
      (fun z hz => hbase hz)).contDiffOn
  have hK (i j l : Fin n) : Reg ℝ (fun t => K t i j l) :=
    hsub (hsub (hadd
      (hsub (hadd (hpartial (hG j l) (EuclideanSpace.single i 1))
          (hpartial (hG l i) (EuclideanSpace.single j 1)))
        (hpartial (hG i j) (EuclideanSpace.single l 1)))
      (hsum (fun p t z => br i j p z * G t p l z) (fun p => hmul (hbr i j p) (hG p l))))
      (hsum (fun p t z => br i l p z * G t j p z) (fun p => hmul (hbr i l p) (hG j p))))
      (hsum (fun p t z => br j l p z * G t i p z) (fun p => hmul (hbr j l p) (hG i p)))
  have ahj (i j l : Fin n) : Reg ℝ (fun t => Gamma t i j l) := by
    apply hcongr (hmul (hconst (1 / 2 : ℝ))
      (hsum (fun p t z => H t l p z * K t i j p z) (fun p => hmul (hH l p) (hK i j p))))
    intro t _ z hz
    exact vSV (D t) x0 z hz i j l
  have hR (i j a l : Fin n) : Reg ℝ (fun t => R t i j a l) :=
    hsub (hsub (hadd
      (hsub (hpartial (ahj j a l) (EuclideanSpace.single i 1))
        (hpartial (ahj i a l) (EuclideanSpace.single j 1)))
      (hsum (fun p t z => Gamma t j a p z * Gamma t i p l z)
        (fun p => hmul (ahj j a p) (ahj i p l))))
      (hsum (fun p t z => Gamma t i a p z * Gamma t j p l z)
        (fun p => hmul (ahj i a p) (ahj j p l))))
      (hsum (fun p t z => br i j p z * Gamma t p a l z)
        (fun p => hmul (hbr i j p) (ahj p a l)))
  have m5 (i j : Fin n) : Reg ℝ (fun t => Ric t i j) := by
    apply hcongr (hsum (fun p t z => R t p i j p z) (fun p => hR p i j p))
    intro t _ z hz
    exact (vSX
      (D t) x0 z hz).2 i j
  intro q i j
  exact (m5 i j).2 q
end vSZ
end PoincareMT.bY.Local
end
section
open PoincareMT aei
namespace Poincare.aPh
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
def ba8 (hn : Module.finrank ℝ E = 3) (t : ℝ) : Set (aei E 2) :=
  a7F.symm ⁻¹' cT2 hn t
@[simp] theorem mhr (hn : Module.finrank ℝ E = 3)
    (t : ℝ) (A : E →ₗ[ℝ] E) :
    bOI A ∈ ba8 hn t ↔ A ∈ region hn t := by
  change a7F.symm (bOI A) ∈ cT2 hn t ↔ _
  have hA := kVO (LinearMap.toContinuousLinearMap A)
  simp only [LinearMap.coe_toContinuousLinearMap] at hA
  rw [hA]
  rfl
theorem yUC (hn : Module.finrank ℝ E = 3) (t : ℝ) :
    ba8 hn t = a7F '' cT2 hn t := by
  ext T
  constructor
  · intro hT
    exact ⟨a7F.symm T, hT, a7F.apply_symm_apply T⟩
  · rintro ⟨A, hA, rfl⟩
    simpa only [ba8, Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hA
theorem qaP (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : IsClosed (ba8 hn t) :=
  (yUD hn ht).preimage a7F.symm.continuous
theorem qaQ (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : Convex ℝ (ba8 hn t) :=
  (yUE hn ht).linear_preimage a7F.symm.toLinearMap
theorem qaR (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : (ba8 hn t).Nonempty := by
  rw [yUC]
  exact (yUF hn ht).image _
theorem j1y
    {F : Type*} [Qg F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hn : Module.finrank ℝ E = 3)
    (hm : Module.finrank ℝ F = 3) (e : E ≃ₗᵢ[ℝ] F)
    {t : ℝ} (ht : 0 ≤ t) (T : aei E 2) :
    aei.transport e 2 T ∈ ba8 hm t ↔ T ∈ ba8 hn t := by
  obtain ⟨A, rfl⟩ := a7F.surjective T
  rw [fHj, joy,
    mhr, mhr]
  exact yUG hn hm e ht A.toLinearMap
theorem mht
    {F : Type*} [Qg F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hn : Module.finrank ℝ E = 3)
    (hm : Module.finrank ℝ F = 3) (e : E ≃ₗᵢ[ℝ] F)
    {t : ℝ} (ht : 0 ≤ t) :
    aei.transport e 2 '' ba8 hn t = ba8 hm t := by
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact (j1y hn hm e ht S).mpr hS
  · intro hT
    obtain ⟨S, rfl⟩ := (aei.transport e 2).surjective T
    exact ⟨S, (j1y hn hm e ht S).mp hT, rfl⟩
theorem j1z (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) (T : aei E 2) :
    T ∈ ba8 hn t ↔ (1 + t) • T ∈ ba8 hn 0 := by
  change a7F.symm T ∈ cT2 hn t ↔
    a7F.symm ((1 + t) • T) ∈ cT2 hn 0
  rw [map_smul]
  exact j1A hn ht (a7F.symm T).toLinearMap
end Poincare.aPh
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ljG {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U) {f q : M → ℝ}
    (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) {x : M} (hx : x ∈ U) :
    D.laplacian (fun y ↦ f y - q y) x = D.laplacian f x - D.laplacian q x := by
  have hfd {y : M} (hy : y ∈ U) : Qh (𝓡 n) 𝓘(ℝ, ℝ) f y :=
    (hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hqd {y : M} (hy : y ∈ U) : Qh (𝓡 n) 𝓘(ℝ, ℝ) q y :=
    (hq.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hH (a b : Qb (𝓡 n) x) :
      D.k8 (fun y ↦ f y - q y) x a b = D.k8 f x a b - D.k8 q x a b := by
    let X := FiberBundle.extend (Qa ℝ (Fin n)) a
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
    let df := fun y ↦ mvfderiv (𝓡 n) f y (Y y)
    let dq := fun y ↦ mvfderiv (𝓡 n) q y (Y y)
    have hdf : Qh (𝓡 n) 𝓘(ℝ, ℝ) df x :=
      (cON (hf.contMDiffAt (hU.mem_nhds hx))
        (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
    have hdq : Qh (𝓡 n) 𝓘(ℝ, ℝ) dq x :=
      (cON (hq.contMDiffAt (hU.mem_nhds hx))
        (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
          (EuclideanSpace ℝ (Fin n)) b)).mdifferentiableAt (by simp)
    have heq : (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ f z - q z) y (Y y)) =ᶠ[𝓝 x]
        (fun y ↦ df y - dq y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      erw [mvfderiv_sub (hfd hy) (hqd hy)]
      rfl
    have he : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ f z - q z) y (Y y)) x =
        mvfderiv (𝓡 n) (fun y ↦ df y - dq y) x := heq.mfderiv_eq
    change mvfderiv (𝓡 n)
        (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ f z - q z) y (Y y)) x (X x) -
        mvfderiv (𝓡 n) (fun z ↦ f z - q z) x (D.connection Y x (X x)) =
      (mvfderiv (𝓡 n) df x (X x) - mvfderiv (𝓡 n) f x (D.connection Y x (X x))) -
        (mvfderiv (𝓡 n) dq x (X x) - mvfderiv (𝓡 n) q x (D.connection Y x (X x)))
    rw [he]
    erw [mvfderiv_sub hdf hdq, mvfderiv_sub (hfd hx) (hqd hx)]
    simp only [sub_apply]
    ring
  simp only [aO.laplacian, hH, Finset.sum_sub_distrib]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ljH [T2Space M]
    {J : Set ℝ} (F : bY n M J) {a b : ℝ} (hJ : Icc a b ⊆ J)
    {U : Set M} (hU : IsOpen U) {q : M → ℝ}
    (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U)
    {C : Set M} (hC : Qr C) (hCU : C ⊆ U) {speed : ℝ}
    (aFj : ∀ t ∈ Icc a b, ∀ x ∈ C,
      q x + speed * (t - a) = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ epsilon : ℝ, 0 ≤ epsilon → ∀ t ∈ Icc a b, ∀ x ∈ C,
      epsilon * Real.exp (-A * (t - a)) *
          (-A * expNegInvGlue (q x + speed * (t - a)) +
            speed * deriv expNegInvGlue (q x + speed * (t - a))) ≤
        (F.connection t).laplacian
          (fun y ↦ epsilon * Real.exp (-A * (t - a)) *
            expNegInvGlue (q y + speed * (t - a))) x := by
  have hK : Qr (Icc a b ×ˢ C) := isCompact_Icc.prod hC
  have hqP : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ q p.2) (Icc a b ×ˢ U) :=
    hq.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  have hQ : Qn (fun p : ℝ × M ↦ q p.2 + speed * (p.1 - a))
      (Icc a b ×ˢ C) :=
    (hqP.continuousOn.mono (prod_mono Subset.rfl hCU)).add
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hL : Qn (fun p : ℝ × M ↦ (F.connection p.1).laplacian q p.2)
      (Icc a b ×ˢ C) :=
    (lhS F hU hq).mono (prod_mono hJ hCU)
  have hG : Qn (fun p : ℝ × M ↦ aOX (F.metric p.1) q p.2)
      (Icc a b ×ˢ C) :=
    (uTW F hU hq).mono (prod_mono hJ hCU)
  have aoQ : ∀ p ∈ Icc a b ×ˢ C,
      q p.2 + speed * (p.1 - a) = 0 → 0 < aOX (F.metric p.1) q p.2 := by
    intro p hp hz
    exact (uUq (F.metric p.1) q p.2).2
      (aFj p.1 hp.1 p.2 hp.2 hz)
  obtain ⟨A, hA, hbar⟩ := uZj (X := ℝ × M)
    (q := fun p : ℝ × M ↦ q p.2 + speed * (p.1 - a))
    (L := fun p : ℝ × M ↦ (F.connection p.1).laplacian q p.2)
    (G := fun p : ℝ × M ↦ aOX (F.metric p.1) q p.2)
    hK hQ hL hG aoQ speed
  refine ⟨A, hA, ?_⟩
  intro epsilon hepsilon t ht x hx
  have hc : 0 ≤ epsilon * Real.exp (-A * (t - a)) :=
    mul_nonneg hepsilon (Real.exp_pos _).le
  have hineq := hbar (t, x) ⟨ht, hx⟩
  have hmul := mul_le_mul_of_nonneg_left hineq hc
  rw [uZc (F.connection t) hU hq A speed epsilon
    (t - a) (hCU hx)]
  nlinarith [hmul]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem uZi [T2Space M]
    {J : Set ℝ} {a b : ℝ} (hab : a < b) (F : bY n M J)
    (hJ : Icc a b ⊆ J) {U C : Set M}
    (hU : IsOpen U) (hC : Qr C) (hCU : C ⊆ U)
    {q : M → ℝ} (hq : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) {speed : ℝ}
    (aFj : ∀ t ∈ Icc a b, ∀ x ∈ C,
      q x + speed * (t - a) = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x ≠ 0)
    (f v : ℝ → M → ℝ)
    (hf : Qn (Function.uncurry f) (Icc a b ×ˢ C))
    (hderiv : ∀ t ∈ Icc a b, ∀ x ∈ C,
      Jc (fun s ↦ f s x) (v t x) (Icc a b) t)
    (hsmooth : ∀ t ∈ Icc a b, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f t) U)
    (hnonneg : ∀ t ∈ Icc a b, ∀ x ∈ C, 0 ≤ f t x)
    (aoC : ∀ t ∈ Ioc a b, ∀ x ∈ interior C,
      (F.connection t).laplacian (f t) x ≤ v t x)
    (fq : ∀ t ∈ Icc a b, ∀ x ∈ C \ interior C,
      q x + speed * (t - a) ≤ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ epsilon : ℝ, 0 ≤ epsilon →
      (∀ x ∈ C, epsilon * expNegInvGlue (q x) ≤ f a x) →
      ∀ t ∈ Icc a b, ∀ x ∈ C,
        epsilon * Real.exp (-A * (t - a)) *
          expNegInvGlue (q x + speed * (t - a)) ≤ f t x := by
  obtain ⟨A, hA, hbar⟩ := ljH F hJ hU hq hC hCU aFj
  refine ⟨A, hA, ?_⟩
  intro epsilon hepsilon oC
  let B : ℝ → M → ℝ := fun t x ↦ epsilon * Real.exp (-A * (t - a)) *
    expNegInvGlue (q x + speed * (t - a))
  let Bd : ℝ → M → ℝ := fun t x ↦ epsilon * Real.exp (-A * (t - a)) *
    (-A * expNegInvGlue (q x + speed * (t - a)) +
      speed * deriv expNegInvGlue (q x + speed * (t - a)))
  have hqC : Qn (fun p : ℝ × M ↦ q p.2) (Icc a b ×ˢ C) :=
    hq.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hCU hp.2)
  have hBC : Qn (Function.uncurry B) (Icc a b ×ˢ C) :=
    (continuousOn_const.mul
      ((continuous_const.mul (continuous_fst.sub continuous_const)).rexp.continuousOn)).mul
      ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp_continuousOn
        (hqC.add (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn))
  have hBs (t : ℝ) : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (B t) U :=
    contMDiffOn_const.mul
      (expNegInvGlue.contDiff.contMDiff.comp_contMDiffOn (hq.add contMDiffOn_const))
  have hBd (t : ℝ) (x : M) :
      Qk (fun s ↦ B s x) (Bd t x) t := by
    have h := (ljz q A speed epsilon (t - a) x).comp t
      ((hasDerivAt_id t).sub_const a)
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have hwc : Qn (fun p : ℝ × M ↦ f p.1 p.2 - B p.1 p.2)
      (Icc a b ×ˢ C) := hf.sub hBC
  have hwd : ∀ t ∈ Icc a b, ∀ x ∈ C,
      Jc (fun s ↦ f s x - B s x) (v t x - Bd t x) (Icc a b) t := by
    intro t ht x hx
    exact (hderiv t ht x hx).sub (hBd t x).hasDerivWithinAt
  have hwi : ∀ x ∈ C, 0 ≤ f a x - B a x := by
    intro x hx
    simpa only [B, sub_self, mul_zero, Real.exp_zero, mul_one, add_zero] using
      sub_nonneg.mpr (oC x hx)
  have hws : ∀ t ∈ Icc a b,
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ f t x - B t x) U := by
    intro t ht
    exact (hsmooth t ht).sub (hBs t)
  have hwb : ∀ t ∈ Icc a b, ∀ x ∈ C \ interior C, 0 ≤ f t x - B t x := by
    intro t ht x hx
    have hz := expNegInvGlue.zero_of_nonpos (fq t ht x hx)
    simpa only [B, hz, mul_zero, sub_zero] using hnonneg t ht x hx.1
  have hwe : ∀ t ∈ Ioc a b, ∀ x ∈ interior C,
      (F.connection t).laplacian (fun y ↦ f t y - B t y) x -
        0 * (f t x - B t x) ≤ v t x - Bd t x := by
    intro t ht x hx
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hx' : x ∈ C := interior_subset hx
    rw [ljG (F.connection t) hU (hsmooth t ht')
      (hBs t) (hCU hx'), zero_mul, sub_zero]
    have hb : Bd t x ≤ (F.connection t).laplacian (B t) x :=
      hbar epsilon hepsilon t ht' x hx'
    linarith [aoC t ht x hx]
  have hw := uZm
    (K := 0) hab F hJ hU hC hCU (fun t x ↦ f t x - B t x)
    (fun t x ↦ v t x - Bd t x) hwc hwd hwi hws hwb hwe
  intro t ht x hx
  exact sub_nonneg.mp (hw t ht x hx)
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yK9
    (F : bY n M (Set.Icc a b)) {p : ℝ} (C : a37 p)
    (P : bqh C n M)
    (G : ℝ → RiemannianMetric (n + 1) P.Point)
    (hG : ∀ (t : ℝ) (q : P.Point) (V W : Qb (𝓡 (n + 1)) q),
      (G t).inner q V W =
        (F.metric t).inner q.1 (P.split q V).1 (P.split q W).1 +
          C.abN.inner q.2 (P.split q V).2 (P.split q W).2) :
    RiemannianMetric.ahF G (Set.Icc a b) := by
  let := P.chartedSpace
  have hfst : Ql (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hsnd : Ql (𝓡 (n + 1)) (𝓡 1) ∞ (Prod.snd : P.Point → C.Point) :=
    contMDiff_snd.comp P.aI7
  have agL : RiemannianMetric.ahF
      (fun _ : ℝ => C.abN) (Set.Icc a b) :=
    (C.abN.contMDiff.comp contMDiff_snd).contMDiffOn
  have fO := Poincare.Gluing.nYa F.smooth hfst
  have kJ := Poincare.Gluing.nYa
    (I := 𝓡 (n + 1)) (J := 𝓡 1) (g := fun _ => C.abN)
    (S := Set.Icc a b) agL hsnd
  have zF (t : ℝ) (q : P.Point) : (G t).inner q =
      Poincare.Gluing.bZ0 (I := 𝓡 (n + 1)) (F.metric t) Prod.fst q +
        Poincare.Gluing.bZ0 (I := 𝓡 (n + 1)) C.abN Prod.snd q := by
    ext V W
    rw [hG]
    change _ = (F.metric t).inner q.1
        (mfderiv (𝓡 (n + 1)) (𝓡 n) Prod.fst q V)
        (mfderiv (𝓡 (n + 1)) (𝓡 n) Prod.fst q W) +
      C.abN.inner q.2
        (mfderiv (𝓡 (n + 1)) (𝓡 1) Prod.snd q V)
        (mfderiv (𝓡 (n + 1)) (𝓡 1) Prod.snd q W)
    rw [← P.bmo, ← P.bmo, ← P.cG2, ← P.cG2]
  intro z hz
  have h1 := fO z hz
  have h2 := kJ z hz
  rw [contMDiffWithinAt_hom_bundle] at h1 h2 ⊢
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  convert! h1.2.add h2.2 using 1
  funext y
  simp only [ContinuousLinearMap.inCoordinates, Pi.add_apply]
  rw [zF y.1 y.2]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
end PoincareMT.oY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
theorem dkt {E : Type*} [Qg E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v : E, v ≠ 0 → 0 < B v v) :
    IsUnit (InnerProductSpace.continuousLinearMapOfBilin B) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  change InnerProductSpace.continuousLinearMapOfBilin B v = 0 at hv
  have hpos := hB v hne
  have hval := InnerProductSpace.continuousLinearMapOfBilin_apply B v v
  rw [hv, inner_zero_left] at hval
  exact (ne_of_gt hpos) hval.symm
theorem p0e {X E : Type*} [Qc X]
    [Qg E] [Qj ℝ E] [CompleteSpace E]
    {S : Set X} (A : X → E →L[ℝ] E) (hA : Qn A S)
    (hunit : ∀ x ∈ S, IsUnit (A x)) : Qn (fun x ↦ Ring.inverse (A x)) S := by
  intro x hx
  obtain ⟨u, hu⟩ := hunit x hx
  exact (hu ▸ NormedRing.inverse_continuousAt u).comp_continuousWithinAt (hA x hx)
theorem cyC {E : Type*} [Qg E] [Qj ℝ E]
    (A : E →L[ℝ] E) (hunit : IsUnit A) (v : E) : Ring.inverse A (A v) = v := by
  have h := congrArg (fun L : E →L[ℝ] E ↦ L v) (Ring.inverse_mul_cancel A hunit)
  exact h
theorem d3Z {X E : Type*} [Qg X] [Qj ℝ X]
    [Qg E] [Qj ℝ E] [CompleteSpace E]
    {S : Set X} (A : X → E →L[ℝ] E) (hA : Qi ℝ ∞ A S)
    (hunit : ∀ x ∈ S, IsUnit (A x)) : Qi ℝ ∞ (fun x ↦ Ring.inverse (A x)) S := by
  intro x hx
  obtain ⟨u, hu⟩ := hunit x hx
  exact (hu ▸ contDiffAt_ringInverse ℝ u).comp_contDiffWithinAt x (hA x hx)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem iiI (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) : bBb g x y v w = bBb g x y w v := by
  rw [cCW g hy, cCW g hy]
  exact g.symm _ _ _
set_option synthInstance.maxHeartbeats 800000 in
theorem j13 {J : Set ℝ} (F : bY n M J) (x : M) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      (𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M ↦ bBb (F.metric z.1) x z.2)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) := by
  let e := trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qb (𝓡 n) z →L[ℝ] Qb (𝓡 n) z →L[ℝ] ℝ) x
  have he : MapsTo (fun z : ℝ × M ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      z.2 ((F.metric z.1).inner z.2))
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) e.source := by
    intro z hz
    apply (Bundle.Trivialization.mem_source e).mpr
    change z.2 ∈ (chartAt (Qa ℝ (Fin n)) x).source ∩
      ((chartAt (Qa ℝ (Fin n)) x).source ∩ univ)
    exact ⟨hz.2, hz.2, mem_univ _⟩
  have hsmooth := F.smooth.mono
    (prod_mono (Subset.rfl : J ⊆ J)
      (subset_univ (chartAt (Qa ℝ (Fin n)) x).source))
  simpa only [bBb, e] using
    ((Bundle.Trivialization.contMDiffOn_iff (e := e) he).mp hsmooth).2
def aVU {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Set (ℝ × Qa ℝ (Fin n)) :=
  ((fun s : ℝ ↦ T - s ^ 2) ⁻¹' interior J) ×ˢ (extChartAt (𝓡 n) x).target
theorem aTO {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    IsOpen (aVU F T x) :=
  (isOpen_interior.preimage (continuous_const.sub (continuous_id.pow 2))).prod
    (isOpen_extChartAt_target (I := 𝓡 n) x)
noncomputable def ac9 {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (z : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  bBb (F.metric (T - z.1 ^ 2)) x ((extChartAt (𝓡 n) x).symm z.2)
noncomputable def ay9 {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF ((extChartAt (𝓡 n) x).symm z.2)
theorem bhO {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Qi ℝ ∞ (ac9 F T x) (aVU F T x) := by
  have htime : Qd (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × Qa ℝ (Fin n) ↦ T - z.1 ^ 2) (aVU F T x) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hpoint : Qd (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) ↦ (extChartAt (𝓡 n) x).symm z.2)
      (aVU F T x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  apply ContMDiffOn.contDiffOn
  apply (j13 F x).comp (htime.prodMk hpoint)
  intro z hz
  refine ⟨interior_subset hz.1, ?_⟩
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
theorem cKA {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (x : M) :
    Qi ℝ ∞ (ay9 F T x) (aVU F T x) := by
  have htime : Qd (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × Qa ℝ (Fin n) ↦ T - z.1 ^ 2) (aVU F T x) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hpoint : Qd (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) ↦ (extChartAt (𝓡 n) x).symm z.2)
      (aVU F T x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  have hsc := (jo.azp n M J F).comp (htime.prodMk hpoint)
    (fun z hz ↦ ⟨interior_subset hz.1, mem_univ _⟩)
  exact (contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn.mul hsc.contDiffOn
theorem drD {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ aVU F T x)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) : 0 < ac9 F T x z v v := by
  apply eug _ _ v hv
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
theorem eXr {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ aVU F T x)
    (v w : Qa ℝ (Fin n)) :
    ac9 F T x z v w = ac9 F T x z w v := by
  apply iiI _ _ v w
  simpa only [extChartAt_source] using (extChartAt (𝓡 n) x).map_target hz.2
noncomputable def aGl {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    (z : ℝ × Qa ℝ (Fin n)) : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
  InnerProductSpace.continuousLinearMapOfBilin (ac9 F T x z)
theorem f1F {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
    {z : ℝ × Qa ℝ (Fin n)} (hz : z ∈ aVU F T x) :
    IsUnit (aGl F T x z) :=
  dkt _ (drD F T x hz)
theorem iEP {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Qi ℝ ∞ (aGl F T x) (aVU F T x) := by
  unfold aGl InnerProductSpace.continuousLinearMapOfBilin
  exact contDiffOn_const.clm_comp (bhO F T x)
theorem iEM {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M) :
    Qi ℝ ∞ (fun z ↦ Ring.inverse (aGl F T x z)) (aVU F T x) :=
  d3Z _ (iEP F T x)
    (fun _ hz ↦ f1F F T x hz)
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem iEQ {a b : ℝ} (ha : 0 ≤ a) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b))) :
    Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun τ ↦ α (Real.sqrt τ)) (Ioo a b) := by
  have yT : Qd (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1 Real.sqrt (Ioo a b) := by
    intro τ hτ
    exact (Real.contDiffAt_sqrt (ne_of_gt (ha.trans_lt hτ.1))).contMDiffAt.contMDiffWithinAt
  exact hα.comp yT (fun τ hτ ↦
    ⟨Real.sqrt_lt_sqrt ha hτ.1, Real.sqrt_lt_sqrt (ha.trans hτ.1.le) hτ.2⟩)
theorem gMg {J : Set ℝ} (F : bY n M J)
    (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b)))
    {s : ℝ} (hs : s ∈ Ioo (Real.sqrt a) (Real.sqrt b)) :
    axb F T α s =
      aBX F T (fun τ ↦ α (Real.sqrt τ)) (s ^ 2) * (2 * s) := by
  let δ : ℝ → M := fun τ ↦ α (Real.sqrt τ)
  have hpos := (b2E ha hs).1
  have hτ := (b2E ha hs).2
  have hδ := ((iEQ ha α hα) (s ^ 2) hτ).contMDiffAt
    (isOpen_Ioo.mem_nhds hτ)
  have iJ : α =ᶠ[𝓝 s] fun r ↦ δ (r ^ 2) := by
    filter_upwards [Ioi_mem_nhds hpos] with r hr
    simp only [δ, Real.sqrt_sq hr.le]
  have abx : jV (n := n) α s = (2 * s) • jV (n := n) δ (s ^ 2) := by
    have heq : jV (n := n) α s = jV (n := n) (fun r ↦ δ (r ^ 2)) s := by
      unfold jV
      rw [iJ.mfderiv_eq]
      rfl
    exact heq.trans (edJ (hδ.mdifferentiableAt one_ne_zero))
  change axb F T α s = aBX F T δ (s ^ 2) * (2 * s)
  unfold axb aBX
  rw [Real.sqrt_sq hpos.le, iJ.eq_of_nhds]
  simp only [abx, map_smul, smul_apply, smul_eq_mul]
  ring
noncomputable def dFj {J : Set ℝ} (F : bY n M J)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hT : T ∈ J)
    (htime : ∀ τ ∈ Icc a b, T - τ ∈ J)
    (α : ℝ → M) (hcont : Qn α (Icc (Real.sqrt a) (Real.sqrt b)))
    (hreg : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b)))
    (hint : IntervalIntegrable (axb F T α) volume (Real.sqrt a) (Real.sqrt b)) :
    adA F T a b where
  curve := fun τ ↦ α (Real.sqrt τ)
  nonnegative := ha
  ordered := hab
  bhj := hT
  agF := htime
  continuous := hcont.comp Real.continuous_sqrt.continuousOn
    (fun τ hτ ↦ ⟨Real.sqrt_le_sqrt hτ.1, Real.sqrt_le_sqrt hτ.2⟩)
  regular := iEQ ha α hreg
  a1G := gAr ha hab.le hint
    (fun _ hs ↦ gMg F T ha α hreg hs)
theorem fnH {J : Set ℝ} (F : bY n M J)
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hT : T ∈ J)
    (htime : ∀ τ ∈ Icc a b, T - τ ∈ J)
    (α : ℝ → M) (hcont : Qn α (Icc (Real.sqrt a) (Real.sqrt b)))
    (hreg : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo (Real.sqrt a) (Real.sqrt b)))
    (hint : IntervalIntegrable (axb F T α) volume (Real.sqrt a) (Real.sqrt b)) :
    ag4 F T a b (dFj F T a b ha hab hT htime α hcont hreg hint).curve =
      chR F T a b α := by
  rw [gL6]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt hab.le)
  intro s hs
  exact (gMg F T ha α hreg hs).symm
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle intervalIntegral Topology ENNReal
open MeasureTheory Set Filter
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qo M] [T3Space M]
noncomputable abbrev byY (g : RiemannianMetric n M) : Qw M :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qu (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  EMetricSpace.toMetricSpace (j1G g)
theorem mhF (g : RiemannianMetric n M)
    (hg : mC g) :
    letI : Qw M := byY g
    CompleteSpace M := by
  exact hg
private theorem mhG {q : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hq : Qn q (Icc s t)) (hnonneg : ∀ r, 0 ≤ q r) :
    (∫ r in Icc s t, Real.sqrt (q r)) ≤
      Real.sqrt (∫ r in s..t, q r) * Real.sqrt (t - s) := by
  have hsq : MemLp (fun r ↦ Real.sqrt (q r)) 2 (volume.restrict (Icc s t)) := by
    apply (memLp_two_iff_integrable_sq
      ((Real.continuous_sqrt.comp_continuousOn hq).aestronglyMeasurable
        measurableSet_Icc)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (hnonneg _)] using
      (show Integrable (fun r ↦ q r) (volume.restrict (Icc s t)) from hq.integrableOn_Icc)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun r ↦ Real.sqrt_nonneg (q r)))
    (ae_of_all _ (fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)))
    (by simpa using hsq) (memLp_const (1 : ℝ))
  simpa only [mul_one, Real.rpow_two, Real.sq_sqrt (hnonneg _), one_pow,
    ← Real.sqrt_eq_rpow, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le hst, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hst] using h
theorem qa9 (g : RiemannianMetric n M) {α : ℝ → M}
    {a b C : ℝ} (hab : a < b) (hα : Qn α (Icc a b))
    (hreg : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b))
    (hE : IntervalIntegrable (apu g α) volume a b)
    (hbound : (∫ r in a..b, apu g α r) ≤ C) :
    letI : Qw M := byY g
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt |t - s| := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qu (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  letI : Qw M := EMetricSpace.toMetricSpace (j1G g)
  have aj4 (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt (t - s) := by
    have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have hq := (drd g isOpen_Ioo hreg).mono hsub
    have yT : Qn (fun r ↦ Real.sqrt (apu g α r)) (Icc s t) :=
      Real.continuous_sqrt.comp_continuousOn hq
    have uj : Manifold.pathELength (𝓡 n) α s t =
        ENNReal.ofReal (∫ r in Icc s t, Real.sqrt (apu g α r)) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
        ofReal_integral_eq_lintegral_ofReal yT.integrableOn_Icc
          (ae_of_all _ (fun r ↦ Real.sqrt_nonneg _))]
      apply lintegral_congr
      intro r
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    have hdist : dist (α s) (α t) ≤
        ∫ r in Icc s t, Real.sqrt (apu g α r) := by
      apply (edist_le_ofReal (integral_nonneg (fun r ↦ Real.sqrt_nonneg _))).mp
      change Manifold.riemannianEDist (𝓡 n) (α s) (α t) ≤ _
      rw [← uj]
      exact Manifold.riemannianEDist_le_pathELength (hreg.mono hsub) rfl rfl hst
    have hpart : (∫ r in s..t, apu g α r) ≤ C :=
      (intervalIntegral.integral_mono_interval hs.1.le hst ht.2.le
        (ae_of_all _ (bX3 g α)) hE).trans hbound
    exact hdist.trans ((mhG hst hq (bX3 g α)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpart) (Real.sqrt_nonneg _)))
  have hopen (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt |t - s| := by
    rcases le_total s t with hst | hts
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using aj4 s t hs ht hst
    · simpa only [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using
        aj4 t s ht hs hts
  have hleft (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Ioo a b) :
      dist (α s) (α t) ≤ Real.sqrt C * Real.sqrt |t - s| := by
    apply le_on_closure (fun r hr ↦ hopen r hr t ht)
    · simpa only [closure_Ioo hab.ne, Function.comp_def] using
        continuous_dist.comp_continuousOn (hα.prodMk continuousOn_const)
    · exact (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id).abs)).continuousOn
    · simpa only [closure_Ioo hab.ne] using hs
  intro s hs t ht
  apply le_on_closure (fun r hr ↦ hleft s hs r hr)
  · simpa only [closure_Ioo hab.ne, Function.comp_def] using
      continuous_dist.comp_continuousOn (continuousOn_const.prodMk hα)
  · exact (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_id.sub continuous_const).abs)).continuousOn
  · simpa only [closure_Ioo hab.ne] using ht
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u v
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local instance yWA : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWB : Qj ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance variationActionBilinGroup :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWC :
    Qj ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 800000 in
theorem drA {X : Type v}
    [Qg X] [Qj ℝ X] {S : Set X} {J : Set ℝ}
    (F : bY n M J) (time : X → ℝ) (α : X → M)
    (V W : ∀ z, Qb (𝓡 n) (α z))
    (htime : Qd (𝓘(ℝ, X)) (𝓘(ℝ, ℝ)) ∞ time S)
    (hα : Qd (𝓘(ℝ, X)) (𝓡 n) ∞ α S)
    (hV : Qd (𝓘(ℝ, X)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α z) (V z)) S)
    (hW : Qd (𝓘(ℝ, X)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α z) (W z)) S)
    (hmem : MapsTo time S J) :
    Qd (𝓘(ℝ, X)) (𝓘(ℝ, ℝ)) ∞
      (fun z ↦ (F.metric (time z)).inner (α z) (V z) (W z)) S := by
  have d7 := F.smooth.comp (htime.prodMk hα) (fun z hz ↦ ⟨hmem hz, mem_univ _⟩)
  have hp := d7.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hV hW
  intro z hz
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffWithinAt_totalSpace.mp (hp z hz)).2
def qbG {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) {u : ℝ} (hu : u ∈ V.afZ) :
    a1F (eQE V hu) where
  curve := fun s ↦ V.wJ s u
  domain := (fun s : ℝ ↦ (s, u)) ⁻¹' V.awH
  acq := V.aKW.preimage (continuous_id.prodMk continuous_const)
  adn := fun s hs ↦ V.aA2 ⟨hs, hu⟩
  smooth := V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    (fun s hs ↦ hs)
  agrees := fun s hs ↦ V.azL s hs u hu
def aME {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (z : ℝ × ℝ) : ℝ :=
  axb F T (fun s ↦ V.wJ s z.2) z.1
theorem j1S {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) {u : ℝ} (hu : u ∈ V.afZ) :
    brw V u =
      ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, aME V (s, u) :=
  (idj (qbG V hu)).symm
set_option maxHeartbeats 1000000 in
theorem b6e {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p) :
    Qi ℝ ∞ (aME V)
      (abF τ₁ τ₂ ×ˢ V.afZ) := by
  let S := abF τ₁ τ₂ ×ˢ V.afZ
  let H := fun z : ℝ × ℝ ↦ V.wJ z.1 z.2
  have hH : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact V.azM.mono V.aA2
  have hA : Qd (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (jV (n := n) (fun r ↦ H (r, z.2)) z.1)) S := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (j1p V.aKW H V.azM).mono V.aA2
  have ht : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ ↦ T - z.1 ^ 2) S :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun z : ℝ × ℝ ↦ T - z.1 ^ 2) S J := by
    intro z hz
    apply p.agF
    have hz0 : 0 ≤ z.1 := (Real.sqrt_nonneg τ₁).trans hz.1.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hz.1.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hz.1.2]
  have hg := (drA F (fun z : ℝ × ℝ ↦ T - z.1 ^ 2) H
    (fun z ↦ jV (n := n) (fun r ↦ H (r, z.2)) z.1)
    (fun z ↦ jV (n := n) (fun r ↦ H (r, z.2)) z.1) ht hH hA hA hmem).contDiffOn
  have hR := ((jo.azp n M J F).comp (ht.prodMk hH)
    (fun z hz ↦ ⟨hmem hz, mem_univ _⟩)).contDiffOn
  exact ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul hR).add
    (contDiffOn_const.mul hg)
theorem mh5 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    {u : ℝ} (hu : u ∈ V.afZ) :
    Qk (brw V)
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        a2O (abF τ₁ τ₂) V.afZ
          (aME V) (s, u)) u := by
  have h := dzE (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    isOpen_Ioo (aME V) (b6e jo V) hu
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact j1S V hv
theorem yWD {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    {u : ℝ} (hu : u ∈ V.afZ) :
    Qk (fun v ↦ deriv (brw V) v)
      (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
        a2O (abF τ₁ τ₂) V.afZ
          (a2O (abF τ₁ τ₂) V.afZ
            (aME V)) (s, u)) u := by
  have hC : UniqueDiffOn ℝ (abF τ₁ τ₂) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hd := dzE (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    isOpen_Ioo (a2O (abF τ₁ τ₂) V.afZ
      (aME V))
    (b0C hC isOpen_Ioo _
      (b6e jo V)) hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact (mh5 jo V hv).deriv
def cA7 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (V.ac1 s)
    (acy (n := n) V.ac1 (abF τ₁ τ₂) s)
    (atq V s)
set_option maxHeartbeats 1000000 in
theorem gzZ {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) :
    Qi ℝ ∞ (cA7 V) (abF τ₁ τ₂) := by
  let C := abF τ₁ τ₂
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hCU : C ⊆ U := fun s hs ↦
    V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
  have hA : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s)
        (acy (n := n) V.ac1 C s)) C := by
    apply ((drB hU V.ac1 hα (1 : ℝ)).mono hCU).congr
    intro s hs
    apply congrArg (fun w : Qb (𝓡 n) (V.ac1 s) ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s) w)
    unfold acy
    rw [mfderivWithin_eq_mfderiv (hC.uniqueMDiffOn s hs)
      (((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp))]
  have ht : Qd (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun s : ℝ ↦ T - s ^ 2) C :=
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
  have hmem : MapsTo (fun s : ℝ ↦ T - s ^ 2) C J := by
    intro s hs
    apply p.agF
    have hs0 : 0 ≤ s := (Real.sqrt_nonneg τ₁).trans hs.1
    constructor
    · nlinarith [Real.sq_sqrt p.nonnegative, Real.sqrt_nonneg τ₁, hs.1]
    · nlinarith [Real.sq_sqrt (p.nonnegative.trans p.ordered.le), Real.sqrt_nonneg τ₂, hs.2]
  exact (drA F (fun s : ℝ ↦ T - s ^ 2) V.ac1
    (acy (n := n) V.ac1 C) (atq V)
    ht (hα.mono hCU) hA ((iEe V).mono hCU) hmem).contDiffOn
end PoincareMT.acL
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def iE8 (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) (s : ℝ) : ℝ :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let V := fderiv ℝ (cn7 G) (Z, s) (0, 1)
  cn6 F T p (G.wJ Z s, s ^ 2) V V
set_option backward.isDefEq.respectTransparency false in
theorem y2G
    (G : alj F T iE p) (hmax : 0 < iE)
    (Z : Qb (𝓡 n) p) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt iE))
    (hq : G.gamma Z (s ^ 2) ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (cn7 G) (Z, s) (0, 1) =
      (2 * s) • fderiv ℝ (aY9 G p) (Z, s ^ 2) (0, 1) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  have hqs : G.wJ Z s ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
    rwa [G.azL Z s ⟨hs.1.le, hs.2⟩]
  have hP := iE9 G (Z, s)
    (G.aA2 ⟨mem_univ _, hs.1.le, hs.2⟩) hqs
  have hE := eXz G p (Z, s ^ 2)
    ⟨mem_univ _, sq_pos_of_pos hs.1, aJh⟩ hq
  have hsq : Qk (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hd := (dGk (hE.differentiableAt (by simp))).scomp
    (h := fun r : ℝ ↦ r ^ 2) s hsq
  have heq : (fun r : ℝ ↦ cn7 G (Z, r)) =ᶠ[𝓝 s]
      (fun r : ℝ ↦ aY9 G p (Z, r ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact congrArg (extChartAt (𝓡 n) p) (G.azL Z r ⟨hr.1.le, hr.2⟩)
  exact (dGk (hP.differentiableAt (by simp))).unique
    (hd.congr_of_eventuallyEq heq)
set_option backward.isDefEq.respectTransparency false in
theorem y2H
    (G : alj F T iE p) (hmax : 0 < iE)
    (Z : Qb (𝓡 n) p) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt iE))
    (hq : G.gamma Z (s ^ 2) ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    iE8 G Z s = (2 * s) ^ 2 *
      (F.metric (T - s ^ 2)).inner (G.gamma Z (s ^ 2))
        (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  unfold iE8
  rw [y2G G hmax Z hs hq,
    fpW G p (Z, s ^ 2) ⟨mem_univ _, sq_pos_of_pos hs.1, aJh⟩ hq,
    G.azL Z s ⟨hs.1.le, hs.2⟩]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [eei p (G.gamma Z (s ^ 2), s ^ 2) hq]
  ring
theorem y2I
    (G : alj F T iE p) (hmax : 0 < iE)
    (Z : Qb (𝓡 n) p) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt iE))
    (hq : G.gamma Z (s ^ 2) ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    Qk (fun r : ℝ ↦ G.toapa.action Z (r ^ 2))
      (2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (G.gamma Z (s ^ 2)) +
        iE8 G Z s / 2) s := by
  have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  have hsq : Qk (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  apply ((G.d8X Z (s ^ 2) (sq_pos_of_pos hs.1) aJh).comp
    (h := fun r : ℝ ↦ r ^ 2) s hsq).congr_deriv
  rw [y2H G hmax Z hs hq]
  simp only [aBX, Real.sqrt_sq hs.1.le]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem y2J
    (G : alj F T iE p) (hmax : 0 < iE)
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J) (Z : Qb (𝓡 n) p) :
    Tendsto (iE8 G Z) (𝓝[>] (0 : ℝ))
      (𝓝 (4 * (F.metric T).inner p Z Z)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let V := fun s : ℝ ↦ fderiv ℝ (cn7 G) (Z, s) (0, 1)
  let L := (trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) p).continuousLinearMapAt ℝ p
  have hP := iE9 G (Z, 0) (j2E G hmax Z)
    (by simpa only [G.bFX] using mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
  have hP2 : ContDiffAt ℝ 2 (cn7 G) (Z, 0) := hP.of_le (by decide)
  have hV : Jb V 0 :=
    (((hP2.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const)
  have bE9 : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) • L Z)) := by
    have hv0 : V 0 = (2 : ℝ) • L Z := qdQ G hmax Z
    simpa only [hv0] using hV.tendsto.mono_left nhdsWithin_le_nhds
  have hB := qdR G hmax hT ko Z
  have heval : Continuous (fun z :
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ×
        Qa ℝ (Fin n) ↦ z.1 z.2 z.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have hlim := heval.continuousAt.tendsto.comp (hB.prodMk_nhds bE9)
  have hvalue : cn6 F T p (p, 0) ((2 : ℝ) • L Z)
      ((2 : ℝ) • L Z) = 4 * (F.metric T).inner p Z Z := by
    have heq := eei (F := F) (T := T) p (p, 0)
      (mem_chart_source _ _) Z Z
    simp only [sub_zero] at heq
    simp only [map_smul, smul_apply, smul_eq_mul]
    change 2 * (2 * cn6 F T p (p, 0) (L Z) (L Z)) = _
    rw [heq]
    ring
  change Tendsto (fun s : ℝ ↦
    cn6 F T p (G.wJ Z s, s ^ 2) (V s) (V s))
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * (F.metric T).inner p Z Z))
  simpa only [Function.comp_def, hvalue] using hlim
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y2w (hL : an6 F T iE)
    (G : alj F T iE p) (q₀ : M)
    (z : Qb (𝓡 n) p × ℝ)
    (hreg : z ∈ G.toapa.ahS)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (v : Qa ℝ (Fin n)) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    ∀ᶠ V in 𝓝 z.1,
      fderiv ℝ ((fun x ↦ aat F T p x z.2) ∘ (extChartAt (𝓡 n) q₀).symm)
          (aY9 G q₀ (V, z.2)) v =
        bGw F T q₀ (aY9 G q₀ (V, z.2), z.2)
          (fderiv ℝ (aY9 G q₀) (V, z.2) (0, 1)) v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  obtain ⟨hτ, hmax, _, _⟩ := hreg.1
  have hsrc : z ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have y2x : ∀ᶠ V in 𝓝 z.1, (V, z.2) ∈ G.toapa.ahS := by
    have h := (continuousAt_id.prodMk continuousAt_const)
      (G.aJi.open_source.mem_nhds hsrc)
    simpa only [G.cuh, Filter.mem_map, mem_preimage, id_eq] using! h
  have hγ := G.bwt.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ z.1, hτ, hmax⟩)
  have hc : Jb (fun V ↦ G.gamma V z.2) z.1 :=
    hγ.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [y2x, hc ((chartAt (Qa ℝ (Fin n)) q₀).open_source.mem_nhds hq)]
    with V hV hqV
  exact y1l hL G q₀ (V, z.2) hV hqV v
set_option backward.isDefEq.respectTransparency false in
theorem qdL
    (ko : Icc (T - iE) T ⊆ J) (hL : an6 F T iE)
    (G : alj F T iE p) (z : Qb (𝓡 n) p × ℝ)
    (hreg : z ∈ G.toapa.ahS) (h : Qb (𝓡 n) p) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    let q := G.gamma z.1 z.2
    let E := aY9 G q
    let B := bGw F T q
    let v : Qb (𝓡 n) q := fderiv ℝ E z (h, 0)
    Qk (fun t ↦ B (E (z.1, t), t)
        (fderiv ℝ E (z.1, t) (h, 0)) (fderiv ℝ E (z.1, t) (h, 0)))
      (2 * (F.connection (T - z.2)).e4 q v v +
        2 * (F.connection (T - z.2)).k8 (fun x ↦ aat F T p x z.2) q v v)
      z.2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let q := G.gamma z.1 z.2
  let E := aY9 G q
  let B := bGw F T q
  let v : Qa ℝ (Fin n) := fderiv ℝ E z (h, 0)
  let w : Qa ℝ (Fin n) := fderiv ℝ E z (0, 1)
  let k : Qa ℝ (Fin n) := fderiv ℝ (fderiv ℝ E) z (0, 1) (h, 0)
  let f := fun x ↦ aat F T p x z.2
  let l := f ∘ (extChartAt (𝓡 n) q).symm
  obtain ⟨hτ, hmax, hmin, _⟩ := hreg.1
  have hz : z ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q).source :=
    mem_chart_source _ _
  have hE : ContDiffAt ℝ 2 E z := (eXz G q z hz hq).of_le (by decide)
  have hB : Qx ℝ B (E z, z.2) :=
    (f1M ko q hτ hmax).differentiableAt (by simp)
  have hsrc : z ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have aKg : (q, z.2) ∈ G.aJi.target := by
    simpa only [G.cgM, q] using G.aJi.map_source hsrc
  have hf : Qm (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q :=
    (iE1 (G.cBc (q, z.2) aKg)).of_le (by decide)
  have hi : Qm (𝓡 n) (𝓡 n) 2 (extChartAt (𝓡 n) q).symm (E z) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt (extChartAt_target_mem_nhds (I := 𝓡 n) q)
  have hl : Qt ℝ 2 l (E z) := by
    have hf' : Qm (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q).symm (E z)) := by
      change Qm (𝓡 n) (𝓘(ℝ, ℝ)) 2 f
        ((extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q q))
      simpa only [extChartAt_to_inv] using hf
    exact (hf'.comp (E z) hi).contDiffAt
  have hw : w = jV (G.gamma z.1) z.2 := by
    dsimp only [w, E]
    rw [fpW G q z hz hq,
      TangentBundle.continuousLinearMapAt_trivializationAt hq, mfderiv_extChartAt_self]
    rfl
  have ays (a : Qb (𝓡 n) q) : mvfderiv (𝓡 n) f q a =
      (F.metric (T - z.2)).inner q w a := by
    rw [hw]
    exact iE2 hL G z.1 hτ hmax hmin
      (hf.mdifferentiableAt two_ne_zero) hreg.2.2 a
  have aPp := y2y hE hB hl h v
    (y2w hL G q z hreg hq v)
  have agQ := y1q (F.metric (T - z.2))
    (F.connection (T - z.2)) q hf v w ays
  have htime := qdA (F := F) ko hτ hmax q v v
  have mjQ := qdm (F := F) ko hτ hmax q v w v
  have qdM := qdm (F := F) ko hτ hmax q w v v
  have hsym : (fun x ↦ (F.metric (T - z.2)).inner x
      (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q) w x)
      (FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) (x := q) v x)) =
      (fun x ↦ (F.metric (T - z.2)).inner x
        (FiberBundle.extend (Qa ℝ (Fin n))
          (E := Qb (𝓡 n)) (x := q) v x)
        (FiberBundle.extend (Qa ℝ (Fin n))
          (E := Qb (𝓡 n)) (x := q) w x)) := by
    funext x
    exact (F.metric (T - z.2)).symm x _ _
  rw [hsym] at mjQ
  have acN := qdN hE hB h h
  convert acN using 1
  change 2 * (F.connection (T - z.2)).e4 q v v +
      2 * (F.connection (T - z.2)).k8 f q v v =
    fderiv ℝ B (E z, z.2) (w, 1) v v + B (E z, z.2) k v + B (E z, z.2) v k
  have hsplit : (w, (1 : ℝ)) = (w, 0) + (0, 1) := by simp
  rw [hsplit, map_add, add_apply, add_apply]
  change fderiv ℝ (fderiv ℝ l) (E z) v v =
    fderiv ℝ B (E z, z.2) (v, 0) w v + B (E z, z.2) k v at aPp
  change fderiv ℝ B (E z, z.2) (0, 1) v v = _ at htime
  change fderiv ℝ B (E z, z.2) (v, 0) w v = _ at mjQ
  change fderiv ℝ B (E z, z.2) (w, 0) v v = _ at qdM
  have hcenter (a b : Qa ℝ (Fin n)) :
      B (E z, z.2) a b = (F.metric (T - z.2)).inner q a b :=
    qdO q z.2 a b
  have y2z : B (E z, z.2) v k = B (E z, z.2) k v :=
    (hcenter v k).trans (((F.metric (T - z.2)).symm q v k).trans (hcenter k v).symm)
  have dL6 : (F.connection (T - z.2)).k8 f q v v =
      fderiv ℝ (fderiv ℝ l) (E z) v v -
        fderiv ℝ B (E z, z.2) (v, 0) w v + fderiv ℝ B (E z, z.2) (w, 0) v v / 2 := by
    rw [mjQ, qdM]
    exact agQ
  rw [y2z]
  linarith only [aPp, htime, dL6]
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [Qp M] [Qv M]
set_option backward.isDefEq.respectTransparency false in
theorem meL (g : RiemannianMetric n M)
    (e : OpenPartialHomeomorph (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    {r : ℝ≥0} (hr : (1 : ℝ) < r) :
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      ∀ A : Set (Qa ℝ (Fin n)), MeasurableSet A → A ⊆ V →
        m7 g (e '' A) ≤ (r : ℝ≥0∞) ^ (n + 1) *
          (volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))) A ∧
        (volume.withDensity (fun y ↦ ENNReal.ofReal (asc g e y))) A ≤
          (r : ℝ≥0∞) ^ (n + 1) * m7 g (e '' A) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qp (Qb (𝓡 n) (e x)) := borel _
  let : Qv (Qb (𝓡 n) (e x)) := ⟨rfl⟩
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  let L : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) (e x) := heD.mfderiv hx
  have hL : ∀ v, ‖L v‖ = g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    fun v ↦ norm_eq_sqrt_real_inner (L v)
  have hJL : ENNReal.ofReal L.toLinearMap.normDet =
      ENNReal.ofReal (asc g e x) := by
    congr 1
    exact (fpB g e x).symm
  obtain ⟨V, hVo, hxV, b54, yI, yQ⟩ :=
    me5 g e he hei hx L hL hr
  have hJ := meQ g
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (heD.mfderiv_bijective hx).injective hr
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp hJ
  refine ⟨V ∩ W, hVo.inter hWo, ⟨hxV, hxW⟩,
    inter_subset_left.trans b54, ?_⟩
  intro A hA f0V
  have hAV : A ⊆ V := f0V.trans inter_subset_left
  have hu := me3 g L hAV yI
  have hl := me4 g L hAV
    (fun y hy ↦ congrArg L (e.left_inv (b54 hy))) yQ
  rw [hJL] at hu hl
  have hd := me2 volume hA (zero_lt_one.trans hr)
    (fun y hy ↦ (hWsub (f0V hy).2).1) (fun y hy ↦ (hWsub (f0V hy).2).2)
  constructor
  · calc
      _ ≤ (r : ℝ≥0∞) ^ n *
          (ENNReal.ofReal (asc g e x) * volume A) := by
        simpa only [mul_assoc] using hu
      _ ≤ (r : ℝ≥0∞) ^ n *
          ((r : ℝ≥0∞) * (volume.withDensity
            (fun y ↦ ENNReal.ofReal (asc g e y))) A) :=
        mul_le_mul_right hd.1 _
      _ = _ := by rw [pow_succ, mul_assoc]
  · calc
      _ ≤ (r : ℝ≥0∞) *
          (ENNReal.ofReal (asc g e x) * volume A) := by
        simpa only [mul_assoc] using hd.2
      _ ≤ (r : ℝ≥0∞) *
          ((r : ℝ≥0∞) ^ n * m7 g (e '' A)) :=
        mul_le_mul_right hl _
      _ = _ := by rw [pow_succ]; ac_rfl
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem eXx (q₀ : M) (v : Qb (𝓡 n) q₀)
    {q : M} (hq : q ∈ (chartAt (Qa ℝ (Fin n)) q₀).source) :
    Qm (𝓡 n) (𝓡 n).tangent ∞
      (fun x ↦ (⟨x, FiberBundle.extend (Qa ℝ (Fin n)) v x⟩ :
        TangentBundle (𝓡 n) M)) q := by
  let tr := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) q₀
  let v' : Qa ℝ (Fin n) := v
  rw [tr.contMDiffAt_section_iff hq]
  have hc : Qm (𝓡 n) (𝓡 n) ∞
      (fun _ : M ↦ v') q := contMDiffAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [tr.open_baseSet.mem_nhds hq] with x hx
  rw [← tr.continuousLinearMapAt_apply_of_mem ℝ hx]
  exact iE6 q₀ v hx
set_option backward.isDefEq.respectTransparency false in
theorem y1w {f : M → ℝ} (q₀ : M) {q : M}
    (hq : q ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (hf : Qm (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q) (v : Qb (𝓡 n) q₀) :
    mvfderiv (𝓡 n) (fun x ↦ mvfderiv (𝓡 n) f x
      (FiberBundle.extend (Qa ℝ (Fin n)) v x)) q
      (FiberBundle.extend (Qa ℝ (Fin n)) v q) =
        fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) q₀).symm))
          (extChartAt (𝓡 n) q₀ q) v v := by
  let e := extChartAt (𝓡 n) q₀
  let l := f ∘ e.symm
  let v' : Qa ℝ (Fin n) := v
  have hqe : q ∈ e.source := by simpa only [e, extChartAt_source] using hq
  have hi : Qm (𝓡 n) (𝓡 n) 2 e.symm (e q) :=
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q₀).mem_nhds (e.map_source hqe))
  have hfl : Qt ℝ 2 l (e q) := by
    have hf' : Qm (𝓡 n) (𝓘(ℝ, ℝ)) 2 f (e.symm (e q)) := by
      simpa only [e.left_inv hqe] using hf
    exact (hf'.comp (e q) hi).contDiffAt
  have hDl := (hfl.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let K := fun y ↦ fderiv ℝ l y v'
  have hK : Qx ℝ K (e q) := hDl.clm_apply (differentiableAt_const v')
  have heq : (fun x ↦ mvfderiv (𝓡 n) f x
      (FiberBundle.extend (Qa ℝ (Fin n)) v x)) =ᶠ[𝓝 q] K ∘ e := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf,
      (chartAt (EuclideanSpace ℝ (Fin n)) q₀).open_source.mem_nhds hq] with x hx lC
    exact (gMs q₀ v lC (hx.mdifferentiableAt two_ne_zero)).symm
  rw [aMc heq]
  have hchain := mfderiv_comp_apply q hK.mdifferentiableAt
    (mdifferentiableAt_extChartAt (I := 𝓡 n) hq)
    (FiberBundle.extend (Qa ℝ (Fin n)) v q)
  have aae : mfderiv (𝓡 n) (𝓡 n) e q
      (FiberBundle.extend (Qa ℝ (Fin n)) v q) =
        (v : Qa ℝ (Fin n)) := by
    change (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q₀) q)
      (FiberBundle.extend (Qa ℝ (Fin n)) v q) = _
    simpa only [TangentBundle.continuousLinearMapAt_trivializationAt hq] using!
      iE6 q₀ v hq
  rw [aae, mfderiv_eq_fderiv] at hchain
  change mvfderiv (𝓡 n) (K ∘ e) q
    (FiberBundle.extend (Qa ℝ (Fin n)) v q) = fderiv ℝ K (e q) v at hchain
  rw [hchain]
  have aZA := hDl.hasFDerivAt.clm_apply (hasFDerivAt_const v' (e q))
  have hEq := congrArg (fun D : Qa ℝ (Fin n) →L[ℝ] ℝ ↦ D v')
    aZA.fderiv
  simpa only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    K, l] using hEq
theorem qdo (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} (q₀ : M) {q : M}
    (hq : q ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (hf : Qm (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q) (v : Qb (𝓡 n) q₀) :
    let X := FiberBundle.extend (Qa ℝ (Fin n)) v
    fderiv ℝ (fderiv ℝ (f ∘ (extChartAt (𝓡 n) q₀).symm))
      (extChartAt (𝓡 n) q₀ q) v v =
        D.k8 f q (X q) (X q) + mvfderiv (𝓡 n) f q (D.connection X q (X q)) := by
  dsimp only
  rw [y1x g D hf _
    ((eXx q₀ v hq).mdifferentiableAt (by simp)),
    y1w q₀ hq hf v]
  ring
end PoincareMT.abG
end
section
open Set Bundle
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
theorem y1r (D : aO g) {f h : M → ℝ}
    (hf : Ql (𝓡 n) (𝓘(ℝ, ℝ)) 2 f) (hh : Ql (𝓡 n) (𝓘(ℝ, ℝ)) 2 h)
    (q : M) (v w : Qb (𝓡 n) q) :
    D.k8 (fun x ↦ f x + h x) q v w = D.k8 f q v w + D.k8 h q v w := by
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) (E := Qb (𝓡 n)) w
  have heq : (fun x ↦ mvfderiv (𝓡 n) (fun y ↦ f y + h y) x (Y x)) =
      fun x ↦ mvfderiv (𝓡 n) f x (Y x) + mvfderiv (𝓡 n) h x (Y x) := by
    funext x
    rw [mvfderiv_fun_add (hf.mdifferentiable two_ne_zero x) (hh.mdifferentiable two_ne_zero x)]
    rfl
  have hY := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) w
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self]
  change mvfderiv (𝓡 n) (fun x ↦ mvfderiv (𝓡 n) (fun y ↦ f y + h y) x (Y x)) q v -
      mvfderiv (𝓡 n) (fun y ↦ f y + h y) q (D.connection Y q v) = _
  rw [heq, mvfderiv_fun_add
    (iE7 hf.contMDiffAt hY)
    (iE7 hh.contMDiffAt hY),
    mvfderiv_fun_add (hf.mdifferentiable two_ne_zero q) (hh.mdifferentiable two_ne_zero q)]
  simp only [_root_.add_apply]
  ring
theorem y1s (D : aO g) {f h : M → ℝ}
    (hf : Ql (𝓡 n) (𝓘(ℝ, ℝ)) 2 f) (hh : Ql (𝓡 n) (𝓘(ℝ, ℝ)) 2 h)
    (q : M) :
    D.laplacian (fun x ↦ f x + h x) q = D.laplacian f q + D.laplacian h q := by
  simp only [aO.laplacian, y1r D hf hh, Finset.sum_add_distrib]
theorem flT (D : aO g) (c : ℝ) (q : M) :
    D.laplacian (fun _ ↦ c) q = 0 := by
  simp only [aO.laplacian, aO.k8,
    aO.axg, mvfderiv_const, zero_apply,
    sub_zero, Finset.sum_const_zero]
theorem y1t {ι : Type*} (D : aO g) (s : Finset ι)
    (f : ι → M → ℝ) (hf : ∀ i ∈ s, Ql (𝓡 n) (𝓘(ℝ, ℝ)) 2 (f i)) (q : M) :
    D.laplacian (fun x ↦ ∑ i ∈ s, f i x) q = ∑ i ∈ s, D.laplacian (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, flT]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [y1s D (hf i (Finset.mem_insert_self _ _))
      (contMDiff_finsetSum (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y3E
    (G : alj F T iE p) (Z : Qb (𝓡 n) p)
    {τ C Q : ℝ} (hτ : 0 < τ) (hmax : τ < iE) (hQ : 0 < Q)
    (hR : ∀ r ∈ Icc 0 τ, ∀ q : M, -C ≤ (F.connection (T - r)).aF q)
    (d7 : ∀ r ∈ Icc 0 τ, ∀ q : M, ∀ v : Qb (𝓡 n) q,
      (F.metric T).inner q v v ≤ Q * (F.metric (T - r)).inner q v v) :
    (∫ s in 0..Real.sqrt τ, eek G Z s) ≤
      2 * Q * (G.toapa.action Z τ + (2 * C / 3) * τ * Real.sqrt τ) := by
  let H := fun s : ℝ ↦ G.toapa.action Z (s ^ 2) + (2 * C / 3) * s ^ 3
  let D := fun s : ℝ ↦ 2 * s ^ 2 *
    ((F.connection (T - s ^ 2)).aF (G.gamma Z (s ^ 2)) +
      (F.metric (T - s ^ 2)).inner (G.gamma Z (s ^ 2))
        (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2)) + C)
  have hc : Qn H (Icc 0 (Real.sqrt τ)) := by
    apply ContinuousOn.add _ (by fun_prop)
    apply (mjS G Z hτ hmax).comp (by fun_prop)
    intro s hs
    exact ⟨sq_nonneg s, by nlinarith [Real.sq_sqrt hτ.le, hs.1, hs.2]⟩
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) : Qk H (D s) s := by
    apply qef G Z C hs.1
    have hsτ : s ^ 2 ≤ τ := by nlinarith [Real.sq_sqrt hτ.le, hs.1, hs.2]
    exact hsτ.trans_lt hmax
  have zQ (s : ℝ) (hs : s ∈ Ioo 0 (Real.sqrt τ)) :
      eek G Z s ≤ 2 * Q * D s := by
    have hsτ : s ^ 2 ∈ Icc 0 τ :=
      ⟨sq_nonneg s, by nlinarith [Real.sq_sqrt hτ.le, hs.1, hs.2]⟩
    have aJh : s ∈ Ioo 0 (Real.sqrt iE) :=
      ⟨hs.1, hs.2.trans (Real.sqrt_lt_sqrt hτ.le hmax)⟩
    rw [y3J G Z aJh]
    have hscalar := hR (s ^ 2) hsτ (G.gamma Z (s ^ 2))
    have hk := mul_le_mul_of_nonneg_left
      (d7 (s ^ 2) hsτ (G.gamma Z (s ^ 2)) (jV (G.gamma Z) (s ^ 2)))
      (sq_nonneg (2 * s))
    apply hk.trans
    dsimp only [D]
    calc
      _ = 2 * Q * (2 * s ^ 2 *
          (F.metric (T - s ^ 2)).inner (G.gamma Z (s ^ 2))
            (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hscalar])
          (mul_nonneg (by norm_num) (sq_nonneg s))) (mul_nonneg (by norm_num) hQ.le)
  have hint := (qee G Z hτ hmax).integrableOn_Icc
    (μ := MeasureTheory.volume)
  have hbound := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (Real.sqrt_nonneg τ) (hc.const_mul (2 * Q))
    (fun s hs ↦ ((hd s hs).const_mul (2 * Q)).hasDerivWithinAt) hint zQ
  have hzero : H 0 = 0 := by
    simp only [H, zero_pow (by omega : (2 : ℕ) ≠ 0), zero_pow (by omega : (3 : ℕ) ≠ 0),
      apa.action, ag4, intervalIntegral.integral_same,
      mul_zero, add_zero]
  have j6 : H (Real.sqrt τ) =
      G.toapa.action Z τ + (2 * C / 3) * τ * Real.sqrt τ := by
    dsimp only [H]
    rw [Real.sq_sqrt hτ.le]
    rw [show (Real.sqrt τ) ^ 3 = τ * Real.sqrt τ by
      rw [pow_succ, Real.sq_sqrt hτ.le]]
    ring
  simpa only [hzero, j6, mul_zero, sub_zero] using hbound
end PoincareMT.abG
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] [T3Space M] [Qp M] [Qv M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y0y
    (hL : an6 F T iE) (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    m7 (F.metric (T - τ))
      ((fun Z ↦ G.gamma Z τ) ''
        {Z | ¬ Function.Bijective (G.toapa.aGm Z τ)}) = 0 := by
  let : SecondCountableTopology M := qc7 hL G hτ hmax
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
  have hdim : Module.finrank ℝ (Qb (𝓡 n) p) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  let b : OrthonormalBasis (Fin n) ℝ (Qb (𝓡 n) p) :=
    ((F.metric T).orthonormalBasis p).reindex (finCongr hdim)
  let e0 : Qa ℝ (Fin n) ≃L[ℝ] Qb (𝓡 n) p :=
    b.repr.symm.toContinuousLinearEquiv
  let E : Qb (𝓡 n) p → M := fun Z ↦ G.gamma Z τ
  have hE : MDifferentiable (𝓘(ℝ, Qb (𝓡 n) p)) (𝓡 n) E := by
    intro Z
    exact ((G.bwt.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ Z, hτ, hmax⟩)).comp Z
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have he0 : MDifferentiable (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p)) e0 :=
    e0.differentiable.mdifferentiable
  let f : Qa ℝ (Fin n) → M := E ∘ e0
  have hf : MDifferentiable (𝓡 n) (𝓡 n) f := hE.comp he0
  have hchain (x : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) f x =
        (G.toapa.aGm (e0 x) τ).comp e0.toContinuousLinearMap := by
    have h := mfderiv_comp x (hE (e0 x)) (he0 x)
    rw [mfderiv_eq_fderiv, e0.hasFDerivAt.fderiv] at h
    exact h
  have aag := y0x (F.metric (T - τ)) hf
  apply measure_mono_null _ aag
  rintro q ⟨Z, hZ, rfl⟩
  refine ⟨e0.symm Z, ?_, ?_⟩
  · intro hbij
    rw [hchain] at hbij
    have hbase := (Function.Bijective.of_comp_iff
      (G.toapa.aGm (e0 (e0.symm Z)) τ) e0.bijective).mp hbij
    exact hZ (Eq.mp (congrArg (fun V : Qb (𝓡 n) p ↦
      Function.Bijective (G.toapa.aGm V τ))
      (e0.apply_symm_apply Z)) hbase)
  · simp only [f, E, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y0K
    (ko : Icc (T - iE) T ⊆ J) (G : alj F T iE p)
    (Z W : Qb (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hZ : Function.Bijective (G.toapa.aGm Z τ))
    (hW : Function.Bijective (G.toapa.aGm W τ))
    (j6 : G.gamma Z τ = G.gamma W τ)
    (abx : j6 ▸ jV (n := n) (G.gamma Z) τ =
      jV (n := n) (G.gamma W) τ) :
    G.gamma Z =ᶠ[𝓝 τ] G.gamma W := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let q := G.gamma Z τ
  let E := aY9 G q
  let B := bGw F T q
  let R := iE4 F T q
  have hz : (Z, τ) ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hw : (W, τ) ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hqZ : G.gamma Z τ ∈ (chartAt (Qa ℝ (Fin n)) q).source :=
    mem_chart_source _ _
  have hqW : G.gamma W τ ∈ (chartAt (Qa ℝ (Fin n)) q).source := j6 ▸ hqZ
  have cO9 : E (Z, τ) = E (W, τ) := congrArg (extChartAt (𝓡 n) q) j6
  have hframe : ∀ (x y : M) (hxy : x = y)
      (u : Qb (𝓡 n) x) (v : Qb (𝓡 n) y), hxy ▸ u = v →
      (trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) q).continuousLinearMapAt ℝ x u =
      (trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) q).continuousLinearMapAt ℝ y v := by
    intro x y hxy u v huv
    subst y
    exact congrArg _ huv
  have hVeq : fderiv ℝ E (Z, τ) (0, 1) = fderiv ℝ E (W, τ) (0, 1) := by
    rw [fpW G q (Z, τ) hz hqZ,
      fpW G q (W, τ) hw hqW]
    exact hframe _ _ j6 _ _ abx
  have bB3 : drF E B Z τ = drF E B W τ := by
    change (τ, E (Z, τ), dGj E B (Z, τ)) =
      (τ, E (W, τ), dGj E B (W, τ))
    refine Prod.ext (show τ = τ from rfl) (Prod.ext cO9 ?_)
    dsimp only [dGj]
    rw [cO9, hVeq]
  have hB : Qt ℝ ∞ B (E (Z, τ), τ) :=
    f1M ko q hτ hmax
  have hR : Qt ℝ ∞ R (E (Z, τ), τ) :=
    qc9 ko G (Z, τ) hz hZ
  have hi : (B (E (Z, τ), τ)).IsInvertible :=
    qda q _
      ((extChartAt (𝓡 n) q).map_source (mem_extChartAt_source q))
  have aaL : Qt ℝ 1 (fpX B R) (drF E B Z τ) :=
    y0L hB hR hτ hi
  have y0M := qdb ko G q (Z, τ) hz rfl hZ
  have y0N := qdb ko G q (W, τ) hw j6.symm hW
  have zW := y0O aaL y0M y0N bB3
  have y0P : Jb (G.gamma Z) τ :=
    ((G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).comp τ
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  have y0Q : Jb (G.gamma W) τ :=
    ((G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hw)).comp τ
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  filter_upwards [zW,
    y0P ((chartAt (Qa ℝ (Fin n)) q).open_source.mem_nhds hqZ),
    y0Q ((chartAt (Qa ℝ (Fin n)) q).open_source.mem_nhds hqW)]
    with t ht htZ htW
  have y0R : G.gamma Z t ∈ (extChartAt (𝓡 n) q).source := by
    simpa only [Set.mem_preimage, extChartAt_source] using htZ
  have y0S : G.gamma W t ∈ (extChartAt (𝓡 n) q).source := by
    simpa only [Set.mem_preimage, extChartAt_source] using htW
  apply (extChartAt (𝓡 n) q).injOn y0R y0S
  exact congrArg (fun a : ℝ × Qa ℝ (Fin n) ×
    (Qa ℝ (Fin n) →L[ℝ] ℝ) ↦ a.2.1) ht
variable [Qo M]
theorem y0I
    (hL : an6 F T iE) (ko : Icc (T - iE) T ⊆ J)
    (G : alj F T iE p)
    (Z W : Qb (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hZ : aEx F T 0 τ (G.path Z τ hτ hmax))
    (hW : aEx F T 0 τ (G.path W τ hτ hmax))
    (j6 : G.gamma Z τ = G.gamma W τ)
    (hl : Qh (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ aat F T p q τ)
      (G.gamma Z τ))
    (hcZ : Function.Bijective (G.toapa.aGm Z τ))
    (hcW : Function.Bijective (G.toapa.aGm W τ)) :
    EqOn (G.gamma Z) (G.gamma W) (Icc 0 τ) := by
  have abx := y0o hL G Z W hτ hmax hZ hW j6 hl hcZ.2 hcW.2
  have hlocal := y0K
    ko G Z W hτ hmax hcZ hcW j6 abx
  have heq := y0T hL hmax.le
    (hL.d7X 0 τ le_rfl hτ hmax.le (G.path Z τ hτ hmax) hZ)
    (hL.d7X 0 τ le_rfl hτ hmax.le (G.path W τ hτ hmax) hW)
    (by simpa only [G.aFA] using hlocal)
  simpa only [G.aFA] using heq
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qo M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem qdh
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (ko : Icc (T - iE) T ⊆ J) (p : M) :
    qc1 F T iE p := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨(F.metric T).inner, (F.metric T).toContinuousRiemannianMetric.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change LocallyLipschitzOn (univ ×ˢ Ioo 0 iE)
    (fun z : M × ℝ ↦ aat F T p z.1 z.2)
  intro z hz
  obtain ⟨N, b7c, hzN, fPW, C, D, jnj⟩ :=
    y04 akk ko z hz (p := p)
  obtain ⟨U, hU, S, hS, hUS⟩ := mem_nhds_prod_iff.mp (b7c.mem_nhds hzN)
  obtain ⟨a, b, hzI, hIS⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  have hUI : U ×ˢ Ioo a b ⊆ N := fun w hw ↦ hUS ⟨hw.1, hIS hw.2⟩
  have dO9 : Ioo a b ⊆ Ioo 0 iE := by
    intro s hs
    have hmem : (z.1, s) ∈ N := hUI ⟨mem_of_mem_nhds hU, hs⟩
    exact (fPW hmem).2
  obtain ⟨ε, hε, hεU⟩ := EMetric.mem_nhds_iff.mp hU
  obtain ⟨r, hr, hrε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (by norm_num : (3 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) hε.ne'
  have hsum : (r : ℝ≥0∞) + r + r < ε := by
    convert hrε using 1
    ring
  have bxh : (r : ℝ≥0∞) ≤ r + r + r := by
    exact (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ r from bot_le)).trans
      (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ r from bot_le))
  have fhG : Metric.eball z.1 (r : ℝ≥0∞) ⊆ U :=
    fun q hq ↦ hεU (hq.trans_le (bxh.trans hsum.le))
  refine ⟨C + D, Metric.eball z.1 (r : ℝ≥0∞) ×ˢ Ioo a b,
    mem_nhdsWithin_of_mem_nhds ?_, ?_⟩
  · exact prod_mem_nhds (Metric.eball_mem_nhds _ (ENNReal.coe_pos.mpr hr))
      (isOpen_Ioo.mem_nhds hzI)
  intro x hx y hy
  have ag1 : edist (aat F T p x.1 x.2) (aat F T p y.1 x.2) ≤
      (C : ℝ≥0∞) * edist x.1 y.1 := by
    change edist (aat F T p x.1 x.2) (aat F T p y.1 x.2) ≤
      (C : ℝ≥0∞) * (F.metric T).edist x.1 y.1
    refine j0A (F.metric T)
      (f := fun q ↦ aat F T p q x.2) (C := C)
      (U := U) (x₀ := z.1) (x := x.1) (y := y.1) (r := r) ?_ ?_ ?_ ?_ ?_
    · exact (eXw hL akk p).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun q _ ↦ ⟨mem_univ q, dO9 hx.2⟩)
    · intro q hq
      obtain ⟨B, _, hB⟩ := jnj (q, x.2) (hUI ⟨hq, hx.2⟩)
      have hdom : ∀ᶠ w : M × ℝ in 𝓝 (q, x.2),
          aat F T p w.1 w.2 ≤ B.representative w :=
        Filter.eventually_of_mem (B.a5x.mem_nhds B.aCc) B.dominates
      exact ⟨fun q' ↦ B.representative (q', x.2),
        B.dSj.mdifferentiableAt (by simp), B.touches,
        (continuous_id.prodMk continuous_const).continuousAt hdom, hB⟩
    · intro q hq
      apply hεU
      simpa only [Metric.mem_eball, edist_comm] using
        (show edist z.1 q < (r : ℝ≥0∞) + r + r from hq).trans hsum
    · change edist z.1 x.1 < (r : ℝ≥0∞)
      exact Metric.mem_eball'.mp hx.1
    · change edist z.1 y.1 < (r : ℝ≥0∞)
      exact Metric.mem_eball'.mp hy.1
  have htime : LipschitzOnWith D (fun s ↦ aat F T p y.1 s) (Ioo a b) := by
    apply y05 hL akk (convex_Ioo a b) dO9
    intro s hs
    obtain ⟨B, hB, _⟩ := jnj (y.1, s) (hUI ⟨fhG hy.1, hs⟩)
    exact ⟨B, hB⟩
  calc
    edist (aat F T p x.1 x.2) (aat F T p y.1 y.2) ≤
        edist (aat F T p x.1 x.2) (aat F T p y.1 x.2) +
          edist (aat F T p y.1 x.2) (aat F T p y.1 y.2) :=
      edist_triangle _ _ _
    _ ≤ (C : ℝ≥0∞) * edist x.1 y.1 + (D : ℝ≥0∞) * edist x.2 y.2 :=
      add_le_add ag1 (htime hx.2 hy.2)
    _ ≤ (C : ℝ≥0∞) * edist x y + (D : ℝ≥0∞) * edist x y := by
      rw [Prod.edist_eq]
      exact add_le_add (mul_le_mul_right (le_max_left _ _) _)
        (mul_le_mul_right (le_max_right _ _) _)
    _ = ((C + D : ℝ≥0) : ℝ≥0∞) * edist x y := by
      rw [ENNReal.coe_add, add_mul]
end PoincareMT.abG
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a3l
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
  {S : akq 3 M} {G : apL S}
theorem zdG (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    ∀ (f : q.product.surface → q.product.surface) (g : ℝ → ℝ),
      (∀ s z, q.involution (s, z) = (f s, g z)) →
      ∀ s : q.product.surface, ∀ v w : Qb (𝓡 2) s,
        (q.product.cC3 (-1)).inner s v w =
          (q.product.cC3 (-1)).inner (f s)
            (mfderiv (𝓡 2) (𝓡 2) f s v) (mfderiv (𝓡 2) (𝓡 2) f s w) := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  intro f g xg s v w
  let j : q.product.surface → q.product.surface × ℝ := fun a => (a, 0)
  have hj : Ql (𝓡 2) (𝓡 3) ∞ j :=
    q.product.eXP.comp (contMDiff_id.prodMk contMDiff_const)
  have hfst : Ql (𝓡 3) (𝓡 2) ∞
      (Prod.fst : q.product.surface × ℝ → q.product.surface) :=
    q.product.dVy.fst
  have hsrc (v : Qb (𝓡 2) s) :
      q.product.cKu (j s) (mfderiv (𝓡 2) (𝓡 3) j s v) = v := by
    rw [q.product.f0A]
    have h := mfderiv_comp s (hfst.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) s)
    change mfderiv (𝓡 2) (𝓡 2) id s = _ at h
    rw [mfderiv_id] at h
    exact congrArg (fun L => L v) h.symm
  have aKg (v : Qb (𝓡 2) s) :
      q.product.cKu (q.involution (j s))
        (mfderiv (𝓡 3) (𝓡 3) q.involution (j s) (mfderiv (𝓡 2) (𝓡 3) j s v)) =
          mfderiv (𝓡 2) (𝓡 2) f s v := by
    rw [q.product.f0A]
    have h := mfderiv_comp s (hfst.mdifferentiable (by simp) _)
      ((q.cmR.comp hj).mdifferentiable (by simp) s)
    rw [mfderiv_comp s (q.cmR.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) s)] at h
    have heq : Prod.fst ∘ (q.involution ∘ j) = f := by
      funext a
      exact congrArg Prod.fst (xg a 0)
    rw [heq] at h
    exact congrArg (fun L => L v) h.symm
  have h := (q.mmu (j s)
    (mfderiv (𝓡 2) (𝓡 3) j s v) (mfderiv (𝓡 2) (𝓡 3) j s w)).1
  rw [hsrc, hsrc, aKg, aKg] at h
  have hp : (q.involution (j s)).1 = f s := congrArg Prod.fst (xg s 0)
  change (q.product.cC3 (-1)).inner s v w =
    (q.product.cC3 (-1)).inner (q.involution (j s)).1
      (mfderiv (𝓡 2) (𝓡 2) f s v) (mfderiv (𝓡 2) (𝓡 2) f s w) at h
  rw [hp] at h
  exact h
theorem zdH (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    ∀ (f : q.product.surface → q.product.surface) (g : ℝ → ℝ),
      (∀ s z, q.involution (s, z) = (f s, g z)) →
      ∀ _s : q.product.surface, ∀ z : ℝ, deriv g z ^ 2 = 1 := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  intro f g xg s z
  let j : ℝ → q.product.surface × ℝ := fun a => (s, a)
  have hj : Ql 𝓘(ℝ, ℝ) (𝓡 3) ∞ j :=
    q.product.eXP.comp (contMDiff_const.prodMk contMDiff_id)
  have hsnd : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : q.product.surface × ℝ → ℝ) :=
    q.product.dVy.snd
  have hsrc : q.product.cTT (j z)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) j z 1) = 1 := by
    rw [q.product.gMW]
    have h := mfderiv_comp z (hsnd.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) z)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id z = _ at h
    rw [mfderiv_id] at h
    exact congrArg (fun L => L 1) h.symm
  have aKg : q.product.cTT (q.involution (j z))
      (mfderiv (𝓡 3) (𝓡 3) q.involution (j z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) j z 1)) =
        deriv g z := by
    rw [q.product.gMW]
    have h := mfderiv_comp z (hsnd.mdifferentiable (by simp) _)
      ((q.cmR.comp hj).mdifferentiable (by simp) z)
    rw [mfderiv_comp z (q.cmR.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) z)] at h
    have heq : Prod.snd ∘ (q.involution ∘ j) = g := by
      funext a
      exact congrArg Prod.snd (xg s a)
    rw [heq, mfderiv_eq_fderiv] at h
    exact congrArg (fun L => L 1) h.symm
  have h := (q.mmu (j z)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) j z 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) j z 1)).2
  rw [hsrc, aKg] at h
  nlinarith
theorem zdI {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hi : Function.Involutive g)
    (hd : ∀ z, deriv g z ^ 2 = 1) : Isometry g := by
  have hl : LipschitzWith 1 g := lipschitzWith_of_nnnorm_deriv_le hg fun z => by
    change |deriv g z| ≤ (1 : ℝ)
    rcases sq_eq_one_iff.mp (hd z) with h | h <;> simp [h]
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm
  · simpa using hl.dist_le_mul x y
  · simpa only [hi x, hi y, NNReal.coe_one, one_mul] using hl.dist_le_mul (g x) (g y)
end PoincareMT.a3l
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a3l
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
  {S : akq 3 M} {G : apL S}
theorem qhO (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    ∀ p : q.product.surface × ℝ, ∀ v : Qb (𝓡 3) p,
      (q.product.cKu p v = 0 →
        q.product.cKu (q.involution p)
          (mfderiv (𝓡 3) (𝓡 3) q.involution p v) = 0) ∧
      (q.product.cTT p v = 0 →
        q.product.cTT (q.involution p)
          (mfderiv (𝓡 3) (𝓡 3) q.involution p v) = 0) := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  intro p v
  obtain ⟨hs, hl⟩ := q.mmu p v v
  constructor
  · intro hv
    rw [hv] at hs
    simp only [map_zero] at hs
    by_contra hn
    exact (q.product.cC3 (-1)).pos _ _ hn |>.ne' hs.symm
  · intro hv
    rw [hv, zero_mul] at hl
    exact mul_self_eq_zero.mp hl.symm
theorem qhP (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    (∀ s : q.product.surface, ∀ z : ℝ,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun a => (q.involution (s, a)).1) z = 0) ∧
    (∀ z : ℝ, ∀ s : q.product.surface,
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun a => (q.involution (a, z)).2) s = 0) := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  have hfst : Ql (𝓡 3) (𝓡 2) ∞
      (Prod.fst : q.product.surface × ℝ → q.product.surface) :=
    q.product.dVy.fst
  have hsnd : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : q.product.surface × ℝ → ℝ) :=
    q.product.dVy.snd
  constructor
  · intro s z
    have hi : Ql 𝓘(ℝ, ℝ) (𝓡 3) ∞
        (fun a : ℝ => (s, a)) :=
      q.product.eXP.comp (contMDiff_const.prodMk contMDiff_id)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
      (Prod.fst ∘ (q.involution ∘ fun a : ℝ => (s, a))) z = 0
    rw [mfderiv_comp z (hfst.mdifferentiable (by simp) _)
      ((q.cmR.comp hi).mdifferentiable (by simp) z),
      mfderiv_comp z (q.cmR.mdifferentiable (by simp) _)
        (hi.mdifferentiable (by simp) z)]
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv (𝓡 3) (𝓡 2) Prod.fst (q.involution (s, z)) _ = 0
    rw [← q.product.f0A]
    apply (q.qhO (s, z) _).1
    rw [q.product.f0A]
    have hc := congrArg (fun L => L v)
      (mfderiv_comp z (hfst.mdifferentiable (by simp) _)
        (hi.mdifferentiable (by simp) z))
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ => s) z) v = _ at hc
    rw [mfderiv_const] at hc
    exact hc.symm
  · intro z s
    have hi : Ql (𝓡 2) (𝓡 3) ∞
        (fun a : q.product.surface => (a, z)) :=
      q.product.eXP.comp (contMDiff_id.prodMk contMDiff_const)
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (Prod.snd ∘ (q.involution ∘ fun a : q.product.surface => (a, z))) s = 0
    rw [mfderiv_comp s (hsnd.mdifferentiable (by simp) _)
      ((q.cmR.comp hi).mdifferentiable (by simp) s),
      mfderiv_comp s (q.cmR.mdifferentiable (by simp) _)
        (hi.mdifferentiable (by simp) s)]
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Prod.snd (q.involution (s, z)) _ = 0
    rw [← q.product.gMW]
    apply (q.qhO (s, z) _).2
    rw [q.product.gMW]
    have hc := congrArg (fun L => L v)
      (mfderiv_comp s (hsnd.mdifferentiable (by simp) _)
        (hi.mdifferentiable (by simp) s))
    change (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun _ : q.product.surface => z) s) v = _ at hc
    rw [mfderiv_const] at hc
    exact hc.symm
theorem zdF (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    ∃ f : q.product.surface → q.product.surface, ∃ g : ℝ → ℝ,
      Ql (𝓡 2) (𝓡 2) ∞ f ∧
      Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g ∧
      Function.Involutive f ∧ Function.Involutive g ∧
      ∀ s z, q.involution (s, z) = (f s, g z) := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  letI : Qo aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  letI : Qo q.product.surface :=
    q.product.aEC.toHomeomorph.connectedSpace_iff.mpr inferInstance
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s₀ : q.product.surface := Classical.arbitrary _
  have hfst : Ql (𝓡 3) (𝓡 2) ∞
      (Prod.fst : q.product.surface × ℝ → q.product.surface) :=
    q.product.dVy.fst
  have hsnd : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : q.product.surface × ℝ → ℝ) :=
    q.product.dVy.snd
  have hs : ∀ z : ℝ, Ql (𝓡 2) (𝓡 3) ∞
      (fun a : q.product.surface => (a, z)) := fun z =>
    q.product.eXP.comp (contMDiff_id.prodMk contMDiff_const)
  have hl : ∀ s : q.product.surface, Ql 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun a : ℝ => (s, a)) := fun s =>
    q.product.eXP.comp (contMDiff_const.prodMk contMDiff_id)
  have he : Ql (𝓡 2) (𝓡 3) ∞
      (fun s : q.product.surface => (q.product.aEC s).1) :=
    contMDiff_coe_sphere.comp q.product.aEC.contMDiff
  have fO : ∀ s z, (q.involution (s, z)).1 = (q.involution (s, 0)).1 := by
    intro s z
    apply q.product.aEC.injective
    apply Subtype.ext
    have hh : Ql 𝓘(ℝ, ℝ) (𝓡 2) ∞
        (fun a : ℝ => (q.involution (s, a)).1) :=
      hfst.comp (q.cmR.comp (hl s))
    apply jei ((he.comp hh).mdifferentiable (by simp)) _ z 0
    intro a
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      ((fun b : q.product.surface => (q.product.aEC b).1) ∘
        (fun b : ℝ => (q.involution (s, b)).1)) a = 0
    rw [mfderiv_comp a (he.mdifferentiable (by simp) _) (hh.mdifferentiable (by simp) a),
      q.qhP.1]
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv (𝓡 2) (𝓡 3)
      (fun b : q.product.surface => (q.product.aEC b).1)
      (q.involution (s, a)).1 0 = 0
    exact map_zero _
  have kJ : ∀ s z, (q.involution (s, z)).2 = (q.involution (s₀, z)).2 := by
    intro s z
    apply jei
      ((hsnd.comp (q.cmR.comp (hs z))).mdifferentiable (by simp))
      (q.qhP.2 z) s s₀
  let f : q.product.surface → q.product.surface := fun s => (q.involution (s, 0)).1
  let g : ℝ → ℝ := fun z => (q.involution (s₀, z)).2
  have xg : ∀ s z, q.involution (s, z) = (f s, g z) := by
    intro s z
    exact Prod.ext (fO s z) (kJ s z)
  refine ⟨f, g, hfst.comp (q.cmR.comp (hs 0)),
    hsnd.comp (q.cmR.comp (hl s₀)), ?_, ?_, xg⟩
  · intro s
    have h := congrArg Prod.fst (q.fqg (s, 0))
    simpa only [xg] using h
  · intro z
    have h := congrArg Prod.snd (q.fqg (s₀, z))
    simpa only [xg] using h
end PoincareMT.a3l
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open scoped Manifold ContDiff Bundle ENNReal Topology
open Poincare.Topology
noncomputable section
universe u
namespace PoincareMT
def cBu : akp :=
  Quotient.mk' (cKI 2)
theorem gC5 (x : vG) :
    x ∈ cg3 2 ↔ Quotient.mk' x ≠ cBu := by
  change bUt x ≠ 0 ↔ _
  apply not_congr
  rw [mmr (n := 2)]
  exact (@Quotient.eq vG cby x
    (cKI 2)).symm
def dTj (x : e8) :
    byA cBu :=
  ⟨Quotient.mk' (aOF x),
    (gC5 _).mp (gMY x)⟩
theorem jKL :
    IsOpenQuotientMap dTj := by
  let s : Set akp := {y | y ≠ cBu}
  have heq : (cg3 2 : Set vG) =
      (@Quotient.mk' vG cby) ⁻¹' s := by
    ext x
    exact gC5 x
  have hq : IsOpenQuotientMap (@Quotient.mk' vG cby) :=
    Poincare.Topology.fj6 cby
      Neg.neg continuous_neg (fun _ _ => Iff.rfl)
  have ho : IsOpen ((@Quotient.mk' vG cby) ⁻¹' s) := by
    rw [← heq]
    exact (cg3 2).isOpen
  exact (hq.qhI s ho).comp
    ((Homeomorph.setCongr heq).isOpenQuotientMap.comp
      (qhJ 2).isOpenQuotientMap)
theorem pcA (x y : e8) :
    dTj x = dTj y ↔
      x = y ∨ x = (-y.1, -y.2) := by
  rw [Subtype.ext_iff]
  change Quotient.mk cby (aOF x) =
    Quotient.mk cby (aOF y) ↔ _
  rw [Quotient.eq]
  change aOF x = aOF y ∨
    aOF x = -aOF y ↔ _
  have hi : Function.Injective (aOF : e8 → vG) := by
    intro a b h
    apply (qhJ 2).injective
    exact Subtype.ext h
  rw [← jRg, hi.eq_iff, hi.eq_iff]
def fSP (c : ℝ) :
    Qs ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun x := (x.1, x.2 - c)
  invFun x := (x.1, x.2 + c)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
namespace bMS
variable {P : Type u} [Qc P]
  [Qe (Qa ℝ (Fin 3)) P] [Qf (𝓡 3) ∞ P]
def mms (d : bMS (P := P)) (c : ℝ) :
    letI := d.aFT
    letI := d.a0Z
    letI := d.a4F
    letI := d.aUV
    letI := d.aZ7
    Qs (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (d.surface × ℝ) e8 ∞ := by
  letI := d.aFT
  letI := d.a0Z
  letI := d.a4F
  letI := d.aUV
  letI := d.aZ7
  exact
    { toFun := fun x => (d.aEC x.1, x.2 - c)
      invFun := fun x => (d.aEC.symm x.1, x.2 + c)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp
      contMDiff_toFun := ((fSP c).contMDiff.comp
        (d.aEC.contMDiff.prodMap contMDiff_id)).comp
          d.dVy
      contMDiff_invFun := d.eXP.comp
        ((d.aEC.symm.contMDiff.prodMap contMDiff_id).comp
          (fSP c).symm.contMDiff) }
end bMS
namespace a3l
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
  {S : akq 3 M} {G : apL S}
theorem lDV (q : a3l G)
    (c : ℝ) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    letI := q.bAN
    letI := q.bF1
    letI := q.bTy
    (∀ x : q.product.surface × ℝ,
      q.involution x = (q.product.aEC.symm (-(q.product.aEC x.1)),
        2 * c - x.2)) →
    ∃ e : q.aQD ≃ₜ byA cBu,
      ∀ x : q.product.surface × ℝ,
        e (q.quotient_map x) = dTj (q.product.mms c x) := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  letI := q.bAN
  letI := q.bF1
  letI := q.bTy
  intro oA
  let E := q.product.mms c
  have hequiv (x : q.product.surface × ℝ) :
      E (q.involution x) = (-(E x).1, -(E x).2) := by
    rw [oA x]
    apply Prod.ext
    · exact q.product.aEC.apply_symm_apply _
    · change 2 * c - x.2 - c = -(x.2 - c)
      ring
  let f : C(q.product.surface × ℝ, q.aQD) :=
    ⟨q.quotient_map, q.do7.continuous⟩
  let k : C(q.product.surface × ℝ,
      byA cBu) :=
    ⟨dTj ∘ E,
      jKL.continuous.comp E.continuous⟩
  have hk : IsOpenQuotientMap k :=
    jKL.comp E.toHomeomorph.isOpenQuotientMap
  have hf : Topology.IsQuotientMap f := q.qhK.isQuotientMap
  have abD : ∀ x y, f x = f y ↔ k x = k y := by
    intro x y
    change q.quotient_map x = q.quotient_map y ↔
      dTj (E x) = dTj (E y)
    rw [q.iB5, pcA]
    rw [← hequiv y]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (congrArg E (q.fqg x).symm)
    · rintro (h | h)
      · exact Or.inl (E.injective h).symm
      · right
        have h := E.injective h
        rw [h, q.fqg]
  refine ⟨hf.fj7 hk.isQuotientMap abD, ?_⟩
  intro x
  exact hf.fSQ hk.isQuotientMap abD x
theorem lDU (q : a3l G)
    (c : ℝ) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    letI := q.bAN
    letI := q.bF1
    letI := q.bTy
    (∀ x : q.product.surface × ℝ,
      q.involution x = (q.product.aEC.symm (-(q.product.aEC x.1)),
        2 * c - x.2)) →
    ∃ e : q.aQD ≃ₜ byA cBu,
      ∃ C : ata q.aQD cBu Set.univ,
        ∀ (x : vG) (hx : Quotient.mk' x ≠ cBu),
          e (C.cover x) = ⟨Quotient.mk' x, hx⟩ := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  letI := q.bAN
  letI := q.bF1
  letI := q.bTy
  intro oA
  obtain ⟨e, he⟩ := q.lDV c oA
  let E := q.product.mms c
  let cover : vG → q.aQD :=
    fun x => q.quotient_map (E.symm (dpb 2 x))
  have jU (x : vG) (hx : Quotient.mk' x ≠ cBu) :
      e (cover x) = ⟨Quotient.mk' x, hx⟩ := by
    have hx' := (gC5 x).mpr hx
    change e (q.quotient_map (E.symm (dpb 2 x))) = _
    rw [he]
    change dTj (E (E.symm (dpb 2 x))) = _
    rw [E.apply_symm_apply]
    apply Subtype.ext
    change Quotient.mk cby
      (aOF (dpb 2 x)) = Quotient.mk' x
    have h := inA (⟨x, hx'⟩ : cg3 2)
    rw [show dpb 2 x = dV0 ⟨x, hx'⟩ by
      exact lDW ⟨x, hx'⟩, h]
    rfl
  refine ⟨e, ⟨cover, ?_, ?_, ?_⟩, jU⟩
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, hx⟩ := Quotient.mk'_surjective (e y).val
    have hp : Quotient.mk' x ≠ cBu := by
      rw [hx]
      exact (e y).property
    refine ⟨x, hp, e.injective ?_⟩
    rw [jU x hp]
    exact Subtype.ext hx
  · intro x y hx hy
    constructor
    · intro h
      have heq := congrArg e h
      rw [jU x hx, jU y hy] at heq
      exact Quotient.exact (congrArg Subtype.val heq)
    · intro h
      apply e.injective
      rw [jU x hx, jU y hy]
      apply Subtype.ext
      exact Quotient.sound h
  · intro x
    have hx := (gC5 x.val).mpr x.property
    have h₁ := (jKM 2).symm.isLocalDiffeomorphAt
      (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ hx
    have h₂ := h₁.comp (𝓡 3) (q.product.surface × ℝ)
      (E.symm.isLocalDiffeomorph _)
    exact h₂.comp (𝓡 3) q.aQD (q.mmq _)
end a3l
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
structure mmm {S : akq 3 M}
    {G : apL S} (q : a3l G) where
  mmn :
    letI : Qc q.cover := q.a4E
    letI : Qe (Qa ℝ (Fin 3)) q.cover := q.a61
    letI : Qf (𝓡 3) ∞ q.cover := q.a62
    letI : Qc q.product.surface := q.product.aFT
    letI : Qe (Qa ℝ (Fin 3)) (q.product.surface × ℝ) :=
      q.product.aUV
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q.quotient_map
  f2e :
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    Qs (𝓡 3) (𝓡 3) M q.aQD ∞
  imw :
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    letI : Qf (𝓡 3) ∞ q.aQD := q.bTy
    ∀ t : ℝ, t < 0 → ∀ x : M, ∀ v w : Qb (𝓡 3) x,
      (G.flow.metric t).inner x v w =
        (q.cgZ t).inner (f2e x)
          (mfderiv (𝓡 3) (𝓡 3) f2e x v)
          (mfderiv (𝓡 3) (𝓡 3) f2e x w)
  lTe_transport :
    letI : Qc q.cover := q.a4E
    letI : Qe (Qa ℝ (Fin 3)) q.cover := q.a61
    letI : Qf (𝓡 3) ∞ q.cover := q.a62
    letI : Qc q.product.surface := q.product.aFT
    letI : Qe (Qa ℝ (Fin 3)) (q.product.surface × ℝ) :=
      q.product.aUV
    letI : Qf (𝓡 3) ∞ (q.product.surface × ℝ) :=
      q.product.aZ7
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    letI : Qf (𝓡 3) ∞ q.aQD := q.bTy
    ∀ t : ℝ, t < 0 → ∀ x : q.product.surface × ℝ,
      ∀ v w : Qb (𝓡 3) x,
        (q.product.f0B t).oH x v w =
          (q.dDe t).oH (q.quotient_map x)
            (mfderiv (𝓡 3) (𝓡 3) q.quotient_map x v)
            (mfderiv (𝓡 3) (𝓡 3) q.quotient_map x w)
  zdd :
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    letI : Qf (𝓡 3) ∞ q.aQD := q.bTy
    ∀ t : ℝ, t < 0 → ∀ x : M, ∀ v w : Qb (𝓡 3) x,
      (G.flow.connection t).oH x v w =
        (q.dDe t).oH (f2e x)
          (mfderiv (𝓡 3) (𝓡 3) f2e x v)
          (mfderiv (𝓡 3) (𝓡 3) f2e x w)
structure zde {S : akq 3 M}
    {G : apL S} (q : a3l G) where
  zdf :
    letI : Qc q.cover := q.a4E
    letI : Qe (Qa ℝ (Fin 3)) q.cover := q.a61
    letI : Qf (𝓡 3) ∞ q.cover := q.a62
    letI : Qc q.product.surface := q.product.aFT
    letI : Qe (Qa ℝ (Fin 2)) q.product.surface :=
      q.product.a0Z
    ∀ x : q.product.surface × ℝ,
      q.involution x =
        (q.product.aEC.symm (-(q.product.aEC x.1)), x.2)
  do8 :
    letI : Qc q.aQD := q.bAN
    q.aQD ≃ₜ (aSh × ℝ)
  jJN :
    letI : Qc q.cover := q.a4E
    letI : Qe (Qa ℝ (Fin 3)) q.cover := q.a61
    letI : Qf (𝓡 3) ∞ q.cover := q.a62
    ∀ x : q.product.surface × ℝ,
      do8 (q.quotient_map x) =
        (Quotient.mk' (q.product.aEC x.1), x.2)
structure zdg {S : akq 3 M}
    {G : apL S} (q : a3l G) where
  center : ℝ
  zdf :
    letI : Qc q.cover := q.a4E
    letI : Qe (Qa ℝ (Fin 3)) q.cover := q.a61
    letI : Qf (𝓡 3) ∞ q.cover := q.a62
    letI : Qc q.product.surface := q.product.aFT
    letI : Qe (Qa ℝ (Fin 2)) q.product.surface :=
      q.product.a0Z
    ∀ x : q.product.surface × ℝ,
      q.involution x =
        (q.product.aEC.symm (-(q.product.aEC x.1)),
          2 * center - x.2)
  puncture : akp
  zdh :
    letI : Qc q.aQD := q.bAN
    q.aQD ≃ₜ byA puncture
  eR4 :
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    ata q.aQD puncture Set.univ
  aftp :
    letI : Qc q.aQD := q.bAN
    letI : Qe (Qa ℝ (Fin 3)) q.aQD :=
      q.bF1
    ∀ (x : vG) (hx : Quotient.mk' x ≠ puncture),
      zdh (eR4.cover x) =
        ⟨Quotient.mk' x, hx⟩
inductive j3C {S : akq 3 M}
    {G : apL S} (q : a3l G) : Type u where
  | fjG : zde q →
      j3C q
  | zdi : zdg q → j3C q
structure qhB {S : akq 3 M}
    (G : apL S) where
  group : Type u
  imt : Fintype group
  imu : Group group
  representation : group → Matrix (Fin 4) (Fin 4) ℝ
  zdj : representation 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ)
  zdk : ∀ a b,
    representation (a * b) = representation a * representation b
  lCp : ∀ a,
    Matrix.transpose (representation a) * representation a =
      (1 : Matrix (Fin 4) (Fin 4) ℝ)
  lCq : ∀ a, Matrix.det (representation a) = 1
  action : group → vG → vG
  lCf : ∀ x, action 1 x = x
  lCg : ∀ a b x, action (a * b) x = action a (action b x)
  lCr : ∀ a x,
    (action a x).1 = Matrix.mulVec (representation a) x.1
  imv : ∀ a x, action a x = x → a = 1
  cSo : ∀ a, Ql (𝓡 3) (𝓡 3) ∞ (action a)
  lCh : ∀ a x y,
    dist (action a x) (action a y) = dist x y
  compact : CompactSpace M
  quotient_map : vG → M
  eR3 : Function.Surjective quotient_map
  do7 : Ql (𝓡 3) (𝓡 3) ∞ quotient_map
  mmn : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ quotient_map
  lCj : ∀ x y : vG,
    quotient_map x = quotient_map y ↔ ∃ a : group, action a x = y
  iFU : ∀ (_t : ℝ), RiemannianMetric 3 vG
  qhC : ∀ t : ℝ, aO (iFU t)
  round : ∀ t : ℝ, t < 0 →
    aC7 (iFU t) (qhC t)
  zdl : ∀ t : ℝ, t < 0 → ∀ x : vG,
    ∀ v w : Qb (𝓡 3) x,
      (iFU t).inner x v w = (-4 * t) * inner ℝ
        (mfderiv (𝓡 3) (𝓡 4) (fun y : vG => y.1) x v)
        (mfderiv (𝓡 3) (𝓡 4) (fun y : vG => y.1) x w)
  cgZ : ∀ (_t : ℝ), RiemannianMetric 3 M
  dDe : ∀ t : ℝ, aO (cgZ t)
  lCi : ∀ t : ℝ, t < 0 → ∀ x u v,
    (cgZ t).inner (quotient_map x)
      (mfderiv (𝓡 3) (𝓡 3) quotient_map x u)
      (mfderiv (𝓡 3) (𝓡 3) quotient_map x v) =
      (iFU t).inner x u v
  imw : ∀ t : ℝ, t < 0 → ∀ x : M, ∀ u v,
    (G.flow.metric t).inner x u v = (cgZ t).inner x u v
  zdm : ∀ t : ℝ, t < 0 → ∀ x u v,
    (G.flow.connection t).oH x u v =
      (dDe t).oH x u v
inductive eR1
    {S : akq 3 M}
    (G : apL S) : Type (u + 2) where
  | edK : cig G → eR1 G
  | cSl : dFU G → eR1 G
  | edL : a3l G → eR1 G
inductive gMV
    {S : akq 3 M}
    (G : apL S) : Type (u + 2) where
  | qhD : qhB G →
      gMV G
  | cSl : dFU G → gMV G
  | edL (q : a3l G) :
      mmm q → j3C q →
      gMV G
def qhE
    {S : akq 3 M}
    {G : apL S}
    (input : eR1 G)
    (certificate : gMV G) : Prop :=
  match input, certificate with
  | .edK _, .qhD _ => True
  | .cSl model, .cSl certificate => certificate = model
  | .edL model, .edL certificate _ _ => certificate = model
  | _, _ => False
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
structure fSi
    {K : oz 3 M} (S : afq K)
    (L : awI S) where
  a72 :
    let C := L.convergence.limit.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 3) ∞ C.carrier := C.isManifold
    ∀ t : ℝ, t < 0 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B
  yzF :
    let C := L.convergence.limit.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qp C.carrier := C.measurableSpace
    letI : Qv C.carrier := C.borelSpace
    letI : Qe (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qz C.carrier := ⟨C.connected.isPreconnected⟩
    letI : Nonempty C.carrier := ⟨Classical.choose C.connected.nonempty⟩
    letI : Qo C.carrier := ⟨inferInstance⟩
    ∃ (S₀ : akq 3 C.carrier)
      (G : apL S₀),
      S₀.metric = L.convergence.limit.flow.metric (-1) ∧
      G.flow = L.convergence.limit.flow ∧
      Nonempty (ezd S₀ G)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bMQ
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qp M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {K : oz n M} {tau : ℝ} {R : aUH K tau}
  {L : ccf n} {J : Set ℝ} {U : Set L.carrier.carrier}
theorem aVQ
    (e : bMQ (K := K) (R := R) L (J ×ˢ U))
    (hU : @IsOpen L.carrier.carrier L.carrier.topologicalSpace U)
    {t : ℝ} (ht : t ∈ J) {x : L.carrier.carrier} (hx : x ∈ U) :
    letI : Qc L.carrier.carrier := L.carrier.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) L.carrier.carrier := L.carrier.chartedSpace
    letI : Qf (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
    Qm (𝓡 n) (𝓡 n) ∞ (fun y => (e.toFun (t, y)).2) x := by
  let : Qc L.carrier.carrier := L.carrier.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) L.carrier.carrier := L.carrier.chartedSpace
  let : Qf (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
  have sO : ContMDiffWithinAt (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun y : L.carrier.carrier => (t, y)) U x :=
    contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
  have hs := ((e.cuy (t, x) ⟨ht, hx⟩).comp x sO
    (fun y hy => ⟨ht, hy⟩)).snd
  exact hs.contMDiffAt (hU.mem_nhds hx)
theorem f0Z
    (e : bMQ (K := K) (R := R) L (J ×ˢ U))
    (hU : @IsOpen L.carrier.carrier L.carrier.topologicalSpace U)
    {t : ℝ} (ht : t ∈ J) {x : L.carrier.carrier} (hx : x ∈ U) :
    letI : Qc L.carrier.carrier := L.carrier.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) L.carrier.carrier := L.carrier.chartedSpace
    letI : Qf (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => (e.toFun (t, y)).2) x) := by
  let : Qc L.carrier.carrier := L.carrier.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) L.carrier.carrier := L.carrier.chartedSpace
  let : Qf (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
  let f : L.carrier.carrier → M := fun y => (e.toFun (t, y)).2
  let g : M → L.carrier.carrier := fun y => (e.inverse (t, y)).2
  have hpair (y : L.carrier.carrier) : e.toFun (t, y) = (t, f y) :=
    Prod.ext (e.bv0 t y) rfl
  have hmaps : MapsTo (fun y : M => (t, y)) (f '' U) (e.toFun '' (J ×ˢ U)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(t, y), ⟨ht, hy⟩, hpair y⟩
  have hinv : ContMDiffWithinAt (𝓡 n) (𝓡 n) ∞ g (f '' U) (f x) := by
    have hs := e.cBr (t, f x) (hmaps ⟨x, hx, rfl⟩)
    have sO : ContMDiffWithinAt (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => (t, y)) (f '' U) (f x) :=
      contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
    exact (hs.comp (f x) sO hmaps).snd
  have hleft : ∀ y ∈ U, (g ∘ f) y = id y := by
    intro y hy
    have h := congrArg Prod.snd (e.tA (t, y) ⟨ht, hy⟩)
    simpa only [hpair, Function.comp_apply, id_eq, g] using h
  have hf : Qh (𝓡 n) (𝓡 n) f x :=
    (e.aVQ hU ht hx).mdifferentiableAt (by simp)
  have hu : UniqueMDiffWithinAt (𝓡 n) U x := hU.uniqueMDiffWithinAt hx
  have hcomp := mfderivWithin_comp x (hinv.mdifferentiableWithinAt (by simp))
    hf.mdifferentiableWithinAt (fun y hy => ⟨y, hy, rfl⟩) hu
  rw [mfderivWithin_congr_of_mem hleft hx, mfderivWithin_id hu,
    mfderivWithin_eq_mfderiv hu hf] at hcomp
  change Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)
  intro v w hvw
  have h := congrArg (mfderivWithin (𝓡 n) (𝓡 n) g (f '' U) (f x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
theorem dcy
    (e : bMQ (K := K) (R := R) L (J ×ˢ U))
    (hU : @IsOpen L.carrier.carrier L.carrier.topologicalSpace U)
    {t : ℝ} (ht : t ∈ J) {x : L.carrier.carrier} (hx : x ∈ U) :
    letI : Qc L.carrier.carrier := L.carrier.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) L.carrier.carrier := L.carrier.chartedSpace
    letI : Qf (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (fun y => (e.toFun (t, y)).2) x) := by
  let : Qc L.carrier.carrier := L.carrier.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) L.carrier.carrier := L.carrier.chartedSpace
  let : Qf (𝓡 n) ∞ L.carrier.carrier := L.carrier.isManifold
  have hi := e.f0Z hU ht hx
  have hfin : Module.finrank ℝ (Qb (𝓡 n) x) =
      Module.finrank ℝ (Qb (𝓡 n) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    rfl
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (Qb (𝓡 n) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩
end PoincareMT.bMQ
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 2)) M]
  [Qf (𝓡 2) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qo M]
structure bC7
    (K : oz 2 M) where
  compact : CompactSpace M
  cSs : ∀ t : ℝ, t ≤ 0 →
    aC7 (K.flow.metric t) (K.flow.connection t)
structure mna
    {K : oz 2 M} (S : afq K)
    (L : awI S) where
  a72 :
    let C := L.convergence.limit.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin 2)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 2) ∞ C.carrier := C.isManifold
    ∀ t : ℝ, t < 0 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B
  ccu :
    let C := L.convergence.limit.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin 2)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 2) ∞ C.carrier := C.isManifold
    ∀ t : ℝ, t < 0 →
      Nonempty (bDC
        (L.convergence.limit.flow.metric (-1))
        (L.convergence.limit.flow.metric t) |t|)
  compact :
    let C := L.convergence.limit.carrier
    letI : Qc C.carrier := C.topologicalSpace
    CompactSpace C.carrier
  cSs :
    ∀ t : ℝ, t < 0 →
      let C := L.convergence.limit.carrier
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin 2)) C.carrier := C.chartedSpace
      letI : Qf (𝓡 2) ∞ C.carrier := C.isManifold
      aC7
        (L.convergence.limit.flow.metric t)
        (L.convergence.limit.flow.connection t)
inductive qjP
    (S : akq 2 M)
    (G : apL S) : Type (u + 2) where
  | edK : cig G → qjP S G
structure mml
    (S : akq 2 M) where
  flow : apL S
  model : qjP S flow
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY.aJa
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem zo0 (C : aJa n M a b)
    (f : M × ℝ → ℝ) (q : C.Point)
    (hf : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      f (q.1, (q.2 : ℝ)))
    (V : Qb (𝓡 (n + 1)) q) :
    mvfderiv (𝓡 (n + 1)) (fun r : C.Point => f (r.1, (r.2 : ℝ))) q V =
      mvfderiv (𝓡 n) (fun p => f (p, (q.2 : ℝ))) q.1 (C.split q V).1 +
        (C.split q V).2 * deriv (fun t => f (q.1, t)) q.2 := by
  let := C.chartedSpace
  have hs := C.bT9.mdifferentiableAt (x := q) (by simp)
  have ht := C.iGf.mdifferentiableAt (x := q) (by simp)
  have hchain := mfderiv_comp_apply
    (f := fun r : C.Point => (r.1, (r.2 : ℝ))) (g := f)
    q hf (hs.prodMk ht) V
  rw [mfderiv_prodMk hs ht] at hchain
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
    (v := ((C.split q V).1, (C.split q V).2)) hf
  have htime : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun t => f (q.1, t)) (q.2 : ℝ) (C.split q V).2 =
        (C.split q V).2 * deriv (fun t => f (q.1, t)) q.2 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun t => f (q.1, t)) (q.2 : ℝ) (C.split q V).2 = _
    simpa only [smul_eq_mul] using
      (fderiv_eq_smul_deriv (𝕜 := ℝ) (f := fun t => f (q.1, t))
        (x := (q.2 : ℝ)) (C.split q V).2)
  rw [htime] at hsplit
  change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ)
      (fun r : C.Point => f (r.1, (r.2 : ℝ))) q V =
    mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f (q.1, (q.2 : ℝ))
      (mfderiv (𝓡 (n + 1)) (𝓡 n) (Prod.fst : C.Point → M) q V,
        mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun r : C.Point => (r.2 : ℝ)) q V) at hchain
  rw [← C.bmo, ← C.gsB] at hchain
  exact hchain.trans hsplit
theorem zoU (C : aJa n M a b)
    (f : M × ℝ → ℝ) (q : C.Point)
    (hf : Qh ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      f (q.1, (q.2 : ℝ))) :
    mvfderiv (𝓡 (n + 1)) (fun r : C.Point => f (r.1, (r.2 : ℝ))) q
        (C.ajt q) = deriv (fun t => f (q.1, t)) q.2 := by
  rw [C.zo0 f q hf]
  simp [ajt]
end PoincareMT.oY.aJa
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY.aJa
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem iDT (C : aJa n M a b)
    (t : aQq a b) :
    ContMDiff (M' := C.Point) (𝓡 n) (𝓡 (n + 1)) ∞ (fun p : M => (p, t)) := by
  let := C.chartedSpace
  exact C.bvg.comp (contMDiff_id.prodMk contMDiff_const)
theorem mhl (C : aJa n M a b)
    (t : aQq a b) (p : M) (V : Qb (𝓡 n) p) :
    mfderiv (M' := C.Point) (𝓡 n) (𝓡 (n + 1)) (fun x : M => (x, t)) p V =
      C.horizontal (p, t) V := by
  let := C.chartedSpace
  have h := mfderiv_comp_apply
    (I := 𝓡 n) (I' := (𝓡 n).prod 𝓘(ℝ, ℝ)) (I'' := 𝓡 (n + 1))
    (f := fun x : M => ((x, t) : a97 M a b))
    (g := (id : a97 M a b → C.Point)) p
    (C.bvg.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) V
  erw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const] at h
  apply (C.split (p, t)).injective
  change C.split (p, t)
    (mfderiv (𝓡 n) (𝓡 (n + 1)) (id ∘ fun x : M => ((x, t) :
      a97 M a b)) p V) = _
  rw [h]
  erw [C.gLZ]
  simp [horizontal, mfderiv_id, mfderiv_const]
  rfl
theorem j4t (C : aJa n M a b)
    (f : C.Point → ℝ) (q : C.Point)
    (hf : Qh (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f q)
    (V : Qb (𝓡 n) q.1) :
    mvfderiv (𝓡 (n + 1)) f q (C.horizontal q V) =
      mvfderiv (𝓡 n) (fun p => f (p, q.2)) q.1 V := by
  let := C.chartedSpace
  have h := mfderiv_comp_apply (f := fun p : M => ((p, q.2) : C.Point))
    (g := f) q.1 hf ((C.iDT q.2).mdifferentiableAt (by simp)) V
  rw [C.mhl] at h
  exact h.symm
theorem zoN (C : aJa n M a b)
    (B : ℝ → (p : M) → Qb (𝓡 n) p) (q : C.Point)
    (hB : Qm (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (C.a1y B)) q) :
    Qm (𝓡 n) (𝓡 n).tangent ∞ (T% (B q.2)) q.1 := by
  let := C.chartedSpace
  have h := ((C.bT9.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp
    q hB).comp q.1 (C.iDT q.2 q.1)
  apply h.congr_of_eventuallyEq
  filter_upwards [] with p
  dsimp only [Function.comp_apply, tangentMap]
  rw [Bundle.TotalSpace.mk_inj]
  symm
  change mfderiv (𝓡 (n + 1)) (𝓡 n) (Prod.fst : C.Point → M) (p, q.2)
    (C.horizontal (p, q.2) (B q.2 p)) = B q.2 p
  rw [← C.bmo]
  exact congrArg Prod.fst ((C.split (p, q.2)).apply_symm_apply (B q.2 p, 0))
end PoincareMT.oY.aJa
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem qkP {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point)
    (V : Qb (𝓡 (n + 1)) q) :
    (G.charts.split q
      (G.connection.connection G.charts.ajt q V)).2 = 0 := by
  let := G.charts.chartedSpace
  have hT := G.charts.b1a
  have h := aaH.bFF G.connection
    (FiberBundle.extend (Qa ℝ (Fin (n + 1))) V)
    ((hT q).mdifferentiableAt (by simp)) ((hT q).mdifferentiableAt (by simp))
  simp only [G.gsC, mvfderiv_const, zero_apply,
    FiberBundle.extend_apply_self] at h
  rw [G.metric.symm q (G.charts.ajt q)
    (G.connection.connection G.charts.ajt q V)] at h
  simp only [G.dGd] at h
  linarith
theorem jrz {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point) :
    G.connection.connection G.charts.ajt q (G.charts.ajt q) = 0 := by
  let := G.charts.chartedSpace
  let E := Qa ℝ (Fin (n + 1))
  let I := 𝓡 (n + 1)
  let T := G.charts.ajt
  let tau : G.charts.Point → ℝ := fun r => (r.2 : ℝ)
  let Z := G.connection.connection T q (T q)
  let Y := FiberBundle.extend E Z
  let e := trivializationAt E (Qb I : G.charts.Point → Type _) q
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt E _ q
  have hT : Ql I I.tangent ∞ (T% T) := G.charts.b1a
  have kB : Ql I 𝓘(ℝ, ℝ) ∞ tau := G.charts.iGf
  have hY : Qd I I.tangent ∞ (T% Y) e.baseSet :=
    aaH.avC Z
  have hYq := (hY q hq).contMDiffAt (e.open_baseSet.mem_nhds hq)
  have ays (r : G.charts.Point) (W : Qb I r) :
      G.metric.inner r W (T r) = mvfderiv I tau r W := by
    rw [G.dGd, G.charts.gsB]
    rfl
  have htime (r : G.charts.Point) : mvfderiv I tau r (T r) = 1 := by
    rw [← ays]
    exact G.gsC r
  have hbr := aaH.ibD e.open_baseSet kB.contMDiffOn
    hT.contMDiffOn hY hq
  change mvfderiv I tau q (VectorField.mlieBracket I T Y q) =
    mvfderiv I (fun r => mvfderiv I tau r (Y r)) q (T q) -
      mvfderiv I (fun r => mvfderiv I tau r (T r)) q (Y q) at hbr
  simp only [htime, mvfderiv_const, zero_apply, sub_zero] at hbr
  have hk := aaH.ffI G.connection
    ((hT q).mdifferentiableAt (by simp)) ((hT q).mdifferentiableAt (by simp))
    (hYq.mdifferentiableAt (by simp))
  have hpair : (fun r => G.metric.inner r (T r) (Y r)) =
      (fun r => mvfderiv I tau r (Y r)) := by
    funext r
    rw [G.metric.symm]
    exact ays r (Y r)
  have aT8 : (fun r => G.metric.inner r (Y r) (T r)) =
      (fun r => mvfderiv I tau r (Y r)) := funext fun r => ays r (Y r)
  have hunit : (fun r => G.metric.inner r (T r) (T r)) =
      (fun _ : G.charts.Point => (1 : ℝ)) := funext G.gsC
  rw [hpair, aT8, hunit, mvfderiv_const] at hk
  simp only [zero_apply, VectorField.mlieBracket_self,
    Pi.zero_apply, map_zero, sub_zero, add_zero] at hk
  have hneg (W : Qb I q) :
      G.metric.inner q (-W) (T q) = -G.metric.inner q W (T q) := by
    rw [G.metric.symm q (-W) (T q), G.metric.symm q W (T q)]
    exact (G.metric.inner q (T q)).map_neg W
  rw [VectorField.mlieBracket_swap_apply (V := Y) (W := T), hneg] at hk
  simp only [ays] at hk
  have hYY : Y q = Z := FiberBundle.extend_apply_self _ _
  rw [hYY] at hk
  have hzero : G.metric.inner q Z Z = 0 := by
    change 2 * G.metric.inner q Z Z = _ at hk
    linarith
  by_contra hne
  exact (ne_of_gt (G.metric.pos q Z hne)) hzero
theorem jrB {F : bY n M (Set.Icc a b)}
    (G : aRX F)
    (B : ℝ → (p : M) → Qb (𝓡 n) p)
    (hB : G.charts.d5T (G.charts.a1y B))
    (q : G.charts.Point) :
    (G.charts.split q
      (G.connection.connection (G.charts.a1y B)
        q (G.charts.ajt q))).2 = 0 := by
  let := G.charts.chartedSpace
  have hT := G.charts.b1a
  have hzero (r : G.charts.Point) :
      G.metric.inner r (G.charts.a1y B r) (G.charts.ajt r) = 0 := by
    rw [G.dGd]
    simp [aJa.a1y, aJa.horizontal]
  have h := aaH.bFF G.connection G.charts.ajt
    ((hB q).mdifferentiableAt (by simp)) ((hT q).mdifferentiableAt (by simp))
  simp only [hzero, mvfderiv_const, zero_apply,
    G.jrz, map_zero, add_zero, G.dGd] at h
  exact h.symm
end PoincareMT.oY.aRX
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem jVt (g : RiemannianMetric 3 M) (x y : M) :
    adk g univ x y = g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine le_antisymm ?_ (bqQ univ x y)
  apply le_of_forall_gt
  intro r hr
  obtain ⟨gamma, hg0, hg1, kN, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hr
  have abf : adk g univ x y ≤ g.pathELength gamma 0 1 :=
    sInf_le ⟨gamma, kN, hg0, hg1, subset_univ _, rfl⟩
  exact abf.trans_lt uj
theorem xQb
    [T3Space M] [Qo M] [CompactSpace M]
    (g : RiemannianMetric 3 M) :
    aog g univ ≠ ⊤ ∧
      aog g univ = ENNReal.ofReal (au4 g univ) ∧
      0 ≤ au4 g univ := by
  let := g.toMetricSpace
  have hdist : aog g univ = Metric.ediam (univ : Set M) := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨⟨x, y⟩, rfl⟩
      change adk g univ x y ≤ Metric.ediam (univ : Set M)
      rw [jVt]
      exact Metric.edist_le_ediam_of_mem x.property y.property
    · apply Metric.ediam_le
      intro x hx y hy
      change g.edist x y ≤ aog g univ
      rw [← jVt]
      exact le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have hfinite : aog g univ ≠ ⊤ := by
    rw [hdist]
    exact isCompact_univ.isBounded.ediam_ne_top
  have hreal : (aog g univ).toReal = au4 g univ := by
    unfold aog au4
    rw [ENNReal.toReal_sSup]
    · simp_rw [jVt]
      congr 1
      ext r
      constructor
      · rintro ⟨s, ⟨p, rfl⟩, rfl⟩
        exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨g.edist p.1 p.2, ⟨p, rfl⟩, rfl⟩
    · rintro r ⟨⟨x, y⟩, rfl⟩
      change adk g univ x y ≠ ⊤
      rw [jVt]
      exact g.edist_ne_top x y
  exact ⟨hfinite, hreal ▸ (ENNReal.ofReal_toReal hfinite).symm,
    hreal ▸ ENNReal.toReal_nonneg⟩
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {S : aew.{u}} {J : Set ℝ}
variable (C : ab9 S J)
private local instance : Qc C.limit.carrier.carrier :=
  C.limit.carrier.topologicalSpace
private local instance : Qe (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
private local instance : Qf (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem pNU
    {K : Set C.limit.rS.carrier} (hK : Qr K) :
    let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
      fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧
      ∀ x ∈ K, ∀ v : Qb (𝓡 3) x,
        (1 / 2 : ℝ) * (C.limit.flow.metric 0).inner x v v ≤
          (C.embedding k).abL 0 (h0 k) x v v ∧
        (C.embedding k).abL 0 (h0 k) x v v ≤
          2 * (C.limit.flow.metric 0).inner x v v := by
  exact C.jPe hK
theorem xNk
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    {x : M} {y : N} (v : Qb (𝓡 n) x)
    (w : Qb (𝓡 m) y) {Q : ℝ} (hQ : 0 < Q)
    (hbound : Q * h.inner y w w ≤ 2 * g.inner x v v) :
    h.cV y w ≤ (2 / Real.sqrt Q) * g.cV x v := by
  exact RiemannianMetric.pt3
    g h v w hQ hbound
end PoincareMT.je
end
section
open MeasureTheory
open scoped ENNReal
namespace PoincareMT.Proofs.je
theorem pMN : 0 < a3R.toReal / 2 := by
  apply div_pos ?_ (by norm_num)
  apply ENNReal.toReal_pos
  · exact ne_of_gt (Metric.measure_ball_pos volume
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 1))
  · exact Metric.isBounded_ball.measure_lt_top.ne
theorem l1b (F : kW) (q : (F.slice 0).carrier)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal ((a3R.toReal / 2) * r ^ 3) ≤
      m7 (F.metric 0) ((F.metric 0).ball q r) := by
  convert (F.cJt q).2 r hr hr1 using 1
  congr 1
  ring
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v
namespace PoincareMT.Proofs.je
theorem xLR
    {C : l5.{u}} {D : l5.{v}}
    (g : RiemannianMetric 3 C.carrier) (h : RiemannianMetric 3 D.carrier)
    (f : Ja (𝓡 3) (𝓡 3) C.carrier D.carrier ∞)
    (p : C.carrier) {Q R rho lambda : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (aaY : 0 < lambda)
    (adr : rho / lambda < R)
    (hcompact : Qr (closure (g.ball p R)))
    (hsource : closure (g.ball p R) ⊆ f.source)
    (nW : ∀ x ∈ closure (g.ball p R), ∀ v : Qb (𝓡 3) x,
      g.cV x v ≤ (Real.sqrt Q / lambda) *
        h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v))
    (apz : ∀ x ∈ closure (g.ball p R), ∀ v : Qb (𝓡 3) x,
      h.cV (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) ≤
        (1 / (lambda * Real.sqrt Q)) * g.cV x v) :
    h.ball (f p) (rho / Real.sqrt Q) ⊆ f '' g.ball p (rho / lambda) ∧
      m7 h (h.ball (f p) (rho / Real.sqrt Q)) ≤
        ENNReal.ofReal (1 / (lambda * Real.sqrt Q)) ^ 3 *
          m7 g (g.ball p R) := by
  let e := f.toOpenPartialHomeomorph
  have hf : Qd (𝓡 3) (𝓡 3) 1 e e.source :=
    f.contMDiffOn.of_le (by simp)
  have hi : Qd (𝓡 3) (𝓡 3) 1 e.symm e.target :=
    f.symm.contMDiffOn.of_le (by simp)
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hcancel : (Real.sqrt Q / lambda) * (rho / Real.sqrt Q) =
      rho / lambda := by field_simp
  have w7 : h.ball (e p) (rho / Real.sqrt Q) ⊆
      e '' g.ball p (rho / lambda) := by
    rw [← hcancel]
    apply PoincareMT.je.pGO g h e p hR
      (div_pos hroot aaY) (by rwa [hcancel]) hcompact hsource
    · intro y hy
      exact (hi y hy).contMDiffAt (e.open_target.mem_nhds hy)
    · rintro y ⟨x, hx, rfl⟩ v
      apply g.flU h e hf hi
        (e.map_source (hsource hx))
      intro w
      exact nW (e.symm (e x)) (by rwa [e.left_inv (hsource hx)]) w
  have cQ : g.ball p (rho / lambda) ⊆ g.ball p R := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal adr.le)
  refine ⟨w7, ?_⟩
  let : PseudoEMetricSpace C.carrier := g.btQ
  have hV : IsOpen (g.ball p R) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let eV := e.restrOpen (g.ball p R) hV
  have heV : Qd (𝓡 3) (𝓡 3) 1 eV eV.source :=
    hf.mono inter_subset_left
  have hVs : g.ball p R ⊆ eV.source :=
    fun x hx => ⟨hsource (subset_closure hx), hx⟩
  have hv := nD.dEt
    g h eV heV (one_div_pos.mpr (mul_pos aaY hroot))
    (fun x hx v => apz x (subset_closure hx.2) v) hV.measurableSet hVs
  exact (measure_mono (w7.trans (image_mono cQ))).trans hv
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem pL2
    (U : TopologicalSpace.Opens M) (g : RiemannianMetric 3 U) (h : RiemannianMetric 3 M)
    (d7 : ∀ x : U, ∀ v w : Qb (𝓡 3) x,
      g.inner x v w = h.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w))
    (x : U) (r : ℝ) :
    Subtype.val '' g.ball x r ⊆ h.ball x.val r := by
  apply g.ir7 h Subtype.val isOpen_univ
    ((contMDiff_subtype_val (n := ∞)).of_le (by simp)).contMDiffOn zero_lt_one
    (fun y _hy v => ?_) (subset_univ _) (by simp)
  have hnorm := congrArg Real.sqrt (d7 y v v)
  change h.cV y.val _ ≤ 1 * g.cV y v
  rw [one_mul]
  exact hnorm.symm.le
variable [T3Space M] [SecondCountableTopology M] [Qp M] [Qv M]
theorem pL3
    (U : TopologicalSpace.Opens M) (g : RiemannianMetric 3 U) (h : RiemannianMetric 3 M)
    (d7 : ∀ x : U, ∀ v w : Qb (𝓡 3) x,
      g.inner x v w = h.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w))
    (x : U) (r : ℝ) :
    m7 g (g.ball x r) ≤ m7 h (h.ball x.val r) := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have he : Qd (𝓡 3) (𝓡 3) 1 e e.source :=
    ((contMDiff_subtype_val (n := ∞)).of_le (by simp)).contMDiffOn
  have hi : Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target := by
    intro p hp
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target p).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hp
    intro q hq
    exact e.right_inv hq
  have hnorm (y : U) (v : Qb (𝓡 3) y) :
      g.cV y v = h.cV (e y) (mfderiv (𝓡 3) (𝓡 3) e y v) :=
    congrArg Real.sqrt (d7 y v v)
  have hvol := nD.jPO g h e he
    (hi.of_le (by simp))
    (K := 1) (L := 1) zero_lt_one zero_lt_one
    (fun y _hy v => by rw [← hnorm, one_mul])
    (fun y _hy v => by rw [hnorm, one_mul])
    (show g.ball x r ⊆ e.source from subset_univ _) (by simp : 1 * r ≤ r)
  simpa only [ENNReal.ofReal_one, one_pow, one_mul, e,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe] using hvol
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
theorem xr0
    {M : Type u} [Qc M]
    {N : Type v} [Qc N] [T2Space N]
    [Qe (Qa ℝ (Fin 3)) N] [Qf (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) {U V : Set M} {f : M → N}
    (hf : Topology.IsOpenEmbedding (fun x : U => f x))
    (hV : IsOpen V) (hcompact : Qr (closure V))
    (hVU : closure V ⊆ U) {p : M} (hp : p ∈ V) {A : ℝ} (hA : 0 < A)
    (fq : ∀ x ∈ frontier V,
      ENNReal.ofReal A ≤ g.edist (f p) (f x)) :
    g.ball (f p) A ⊆ f '' V := by
  have hcont : Qn f U :=
    continuousOn_iff_continuous_domRestrict.mpr hf.continuous
  have himage : f '' V = (fun x : U => f x) '' (Subtype.val ⁻¹' V) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hVU (subset_closure hx)⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hopen : IsOpen (f '' V) := by
    rw [himage]
    exact hf.isOpenMap _ (hV.preimage continuous_subtype_val)
  have hclosed : IsClosed (f '' closure V) :=
    (hcompact.image_of_continuousOn (hcont.mono hVU)).isClosed
  have hclosure : closure (f '' V) ⊆ f '' closure V :=
    closure_minimal (image_mono subset_closure) hclosed
  apply (g.isPreconnected_ball (f p) A).subset_of_closure_inter_subset hopen
  · refine ⟨f p, ?_, mem_image_of_mem f hp⟩
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : N → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change g.edist (f p) (f p) < ENNReal.ofReal A
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hA
  · rintro y ⟨a3k, azk⟩
    obtain ⟨x, hx, rfl⟩ := hclosure a3k
    have hxV : x ∈ V := by
      by_contra hxV
      have cW : x ∈ frontier V := by
        rw [frontier, hV.interior_eq]
        exact ⟨hx, hxV⟩
      exact (not_lt_of_ge (fq x cW)) azk
    exact mem_image_of_mem f hxV
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [T3Space M]
  [Qe E M] [Qf (𝓡 3) ∞ M]
@[instance_reducible] noncomputable def bT2
    (g : RiemannianMetric 3 M) (p : M) :
    Qw (Poincare.atD E p) :=
  let C := Poincare.atD E p
  let h := g.aFF p
  letI : Bundle.RiemannianBundle (Qb (𝓡 3) : C → Type _) :=
    ⟨h.toRiemannianMetric⟩
  letI : Qu E (Qb (𝓡 3) : C → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  letI : EMetricSpace C := EMetricSpace.ofRiemannianMetric (𝓡 3) C
  EMetricSpace.toMetricSpace (fun x y => h.edist_ne_top x y)
theorem pGx (g : RiemannianMetric 3 M) (p : M) :
    let C := Poincare.atD E p
    letI := bT2 g p
    ∀ x y : C, edist x y = g.edist x.val y.val ∧
      dist x y = (g.edist x.val y.val).toReal := by
  let C := Poincare.atD E p
  let h := g.aFF p
  let : Qw C := bT2 g p
  change ∀ x y : C, edist x y = g.edist x.val y.val ∧
    dist x y = (g.edist x.val y.val).toReal
  intro x y
  have heq : h.edist x y = g.edist x.val y.val :=
    RiemannianMetric.dw7 isClosed_connectedComponent g h
      (fun _ _ _ => rfl) x y
  exact ⟨heq, congrArg ENNReal.toReal heq⟩
theorem fXc (g : RiemannianMetric 3 M) (p : M) :
    let C := Poincare.atD E p
    let h := g.aFF p
    letI := bT2 g p
    ∀ (x : C) (r : ℝ), Metric.ball x r = h.ball x r ∧
      Subtype.val '' Metric.ball x r = g.ball x.val r ∧
      IsPreconnected (Metric.ball x r) := by
  let C := Poincare.atD E p
  let h := g.aFF p
  let : Qw C := bT2 g p
  change ∀ (x : C) (r : ℝ), Metric.ball x r = h.ball x r ∧
    Subtype.val '' Metric.ball x r = g.ball x.val r ∧
    IsPreconnected (Metric.ball x r)
  intro x r
  have hball : Metric.ball x r = h.ball x r := by
    ext y
    change dist y x < r ↔ h.edist x y < ENNReal.ofReal r
    rw [dist_comm]
    change (h.edist x y).toReal < r ↔ h.edist x y < ENNReal.ofReal r
    exact (ENNReal.lt_ofReal_iff_toReal_lt (h.edist_ne_top x y)).symm
  refine ⟨hball, ?_, ?_⟩
  · rw [hball]
    exact RiemannianMetric.jje isClosed_connectedComponent g h
      (fun _ _ _ => rfl) x r
  · rw [hball]
    exact h.isPreconnected_ball x r
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.au6
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
section Coefficients
variable {A B : l5.{u}}
  {g : ℝ → RiemannianMetric 3 A.carrier}
  {gT : RiemannianMetric 3 B.carrier}
  {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
theorem yw2
    (hlim : a6T A B g gT f U T)
    {q : A.carrier} (hq : q ∈ U) {K : Set E₃} (hK : Qr K)
    (lC : K ⊆ (extChartAt (𝓡 3) q).target)
    (hU : (extChartAt (𝓡 3) q).symm '' K ⊆ U)
    (a b : Fin 3) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝[<] T, ∀ p ∈ K,
      ‖(gT.c7 (f ∘ (extChartAt (𝓡 3) q).symm) p -
        (g t).c7 (extChartAt (𝓡 3) q).symm p)
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)‖ ≤ e := by
  obtain ⟨d, hd, hbound⟩ := hlim q hq K hK lC hU 0 a b e he
  apply mem_nhdsLT_iff_exists_Ioo_subset.mpr
  refine ⟨T - d, sub_lt_self T hd, fun t ht p hp => ?_⟩
  have h := hbound t ht.1 ht.2 p hp
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at h
  have hcoeff :
      ‖(gT.c7 (f ∘ (extChartAt (𝓡 3) q).symm) p -
        (g t).c7 (extChartAt (𝓡 3) q).symm p)
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)‖ =
        ‖bd6 gT (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b p -
          bmZ (g t) q a b p‖ := rfl
  rw [hcoeff, norm_sub_rev]
  exact h.le
end Coefficients
section yw3
variable {A B : l5.{u}} {U : Set A.carrier}
  (e : ak4 A B U univ) (hU : IsOpen U)
include hU
theorem yw4 {x : A.carrier} (hx : x ∈ U) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) e.map x) := by
  have hmap := (e.agA x hx).contMDiffAt (hU.mem_nhds hx)
  have hinv := (contMDiffOn_univ.mp e.yF).contMDiffAt
    (x := e.map x)
  have heq : e.inverse ∘ e.map =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact e.tA hy
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x (hinv.mdifferentiableAt (by simp))
    (hmap.mdifferentiableAt (by simp)), mfderiv_id] at hd
  have hleft : Function.LeftInverse (mfderiv (𝓡 3) (𝓡 3) e.inverse (e.map x))
      (mfderiv (𝓡 3) (𝓡 3) e.map x) := by
    intro v
    exact congrArg (fun L => L v) hd
  exact hleft.injective
theorem yw5
    (gT : RiemannianMetric 3 B.carrier) (q : A.carrier) {p : E₃}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hreg : (extChartAt (𝓡 3) q).symm p ∈ U)
    {v : E₃} (hv : v ≠ 0) :
    0 < gT.c7 (e.map ∘ (extChartAt (𝓡 3) q).symm) p v v := by
  have lC := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hp)
  have hmap := (e.agA _ hreg).contMDiffAt (hU.mem_nhds hreg)
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hp
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
  have edI : Function.Injective (mfderiv (𝓡 3) (𝓡 3)
      (extChartAt (𝓡 3) q).symm p) := by
    have hleft : Function.LeftInverse (mfderiv (𝓡 3) (𝓡 3)
        (extChartAt (𝓡 3) q) ((extChartAt (𝓡 3) q).symm p))
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p) := by
      intro w
      exact congrArg (fun L => L w) hcomp
    exact hleft.injective
  change 0 < gT.inner _
    (mfderiv (𝓡 3) (𝓡 3) (e.map ∘ (extChartAt (𝓡 3) q).symm) p v)
    (mfderiv (𝓡 3) (𝓡 3) (e.map ∘ (extChartAt (𝓡 3) q).symm) p v)
  apply gT.pos
  rw [mfderiv_comp p (hmap.mdifferentiableAt (by simp))
    (lC.mdifferentiableAt (by simp))]
  change mfderiv (𝓡 3) (𝓡 3) e.map ((extChartAt (𝓡 3) q).symm p)
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p v) ≠ 0
  intro hz
  apply hv
  have hzero : mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm p v = 0 :=
    (injective_iff_map_eq_zero _).mp
      (yw4 e hU hreg) _ hz
  exact (injective_iff_map_eq_zero _).mp edI _ hzero
theorem yw6
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier} {T : ℝ}
    (hlim : a6T A B g gT e.map U T)
    {q : A.carrier} (hq : q ∈ U) {K : Set E₃} (hK : Qr K)
    (lC : K ⊆ (extChartAt (𝓡 3) q).target)
    (hreg : (extChartAt (𝓡 3) q).symm '' K ⊆ U)
    {k : ℝ} (hk : 1 < k) :
    ∀ᶠ t in 𝓝[<] T, ∀ p ∈ K, ∀ v : E₃,
      gT.c7 (e.map ∘ (extChartAt (𝓡 3) q).symm) p v v ≤
        k * (g t).c7 (extChartAt (𝓡 3) q).symm p v v := by
  apply ContinuousLinearMap.yw1
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hK
  · intro p hp
    apply (gT.aii ?_).continuousAt.continuousWithinAt
    exact ((e.agA _ (hreg ⟨p, hp, rfl⟩)).contMDiffAt
      (hU.mem_nhds (hreg ⟨p, hp, rfl⟩))).comp p
        ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (lC hp)))
  · intro p hp v hv
    exact yw5 e hU gT q (lC hp) (hreg ⟨p, hp, rfl⟩) hv
  · intro a b r hr
    exact yw2 hlim hq hK lC hreg a b hr
  · exact hk
theorem yw7
    (g : RiemannianMetric 3 A.carrier) (gT : RiemannianMetric 3 B.carrier)
    (q : A.carrier) {x : A.carrier} (hx : x ∈ (extChartAt (𝓡 3) q).source)
    (hreg : x ∈ U) {k : ℝ}
    (hbound : ∀ w : E₃,
      gT.c7 (e.map ∘ (extChartAt (𝓡 3) q).symm)
          ((extChartAt (𝓡 3) q) x) w w ≤
        k * g.c7 (extChartAt (𝓡 3) q).symm
          ((extChartAt (𝓡 3) q) x) w w)
    (v : Qb (𝓡 3) x) :
    gT.inner (e.map x) (mfderiv (𝓡 3) (𝓡 3) e.map x v)
      (mfderiv (𝓡 3) (𝓡 3) e.map x v) ≤ k * g.inner x v v := by
  let c := extChartAt (𝓡 3) q
  have hcx : c.symm (c x) = x := c.left_inv hx
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (c.map_source hx))
  have he := (e.agA _ (hcx.symm ▸ hreg)).contMDiffAt
    (hU.mem_nhds (hcx.symm ▸ hreg))
  have hderiv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓡 3) hx
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hderiv
  have hv : mfderiv (𝓡 3) (𝓡 3) c.symm (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v) = v := congrArg (fun L => L v) hderiv
  have hb := hbound (mfderiv (𝓡 3) (𝓡 3) c x v)
  change gT.inner (e.map (c.symm (c x)))
    (mfderiv (𝓡 3) (𝓡 3) (e.map ∘ c.symm) (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v))
    (mfderiv (𝓡 3) (𝓡 3) (e.map ∘ c.symm) (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v)) ≤
    k * g.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v)) at hb
  rw [mfderiv_comp (c x) (he.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))] at hb
  change gT.inner (e.map (c.symm (c x)))
    (mfderiv (𝓡 3) (𝓡 3) e.map (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v)))
    (mfderiv (𝓡 3) (𝓡 3) e.map (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v))) ≤
    k * g.inner (c.symm (c x))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x v)) at hb
  erw [hv, hcx] at hb
  exact hb
theorem yw8
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier} {T : ℝ}
    (hlim : a6T A B g gT e.map U T)
    {x : A.carrier} (hx : x ∈ U) {k : ℝ} (hk : 1 < k) :
    ∀ᶠ p in (𝓝[<] T) ×ˢ 𝓝 x, ∀ v : Qb (𝓡 3) p.2,
      gT.inner (e.map p.2) (mfderiv (𝓡 3) (𝓡 3) e.map p.2 v)
        (mfderiv (𝓡 3) (𝓡 3) e.map p.2 v) ≤ k * (g p.1).inner p.2 v v := by
  let c := extChartAt (𝓡 3) x
  have d9t : x ∈ c.source := mem_extChartAt_source x
  have htarget : c x ∈ c.target := c.map_source d9t
  have hV : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) := by
    apply ((contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 3) x) hU).mem_nhds
    refine ⟨htarget, ?_⟩
    change c.symm (c x) ∈ U
    rwa [c.left_inv d9t]
  obtain ⟨K, c79, hKsub, hK⟩ := local_compact_nhds hV
  have lC : K ⊆ c.target := fun p hp => (hKsub hp).1
  have hreg : c.symm '' K ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKsub hp).2
  have htime := yw6 e hU hlim hx hK lC hreg hk
  have iJ : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ c y ∈ K := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds d9t,
      (continuousAt_extChartAt (I := 𝓡 3) x).preimage_mem_nhds c79] with y hy hcy
    exact ⟨hy, hcy⟩
  filter_upwards [htime.prod_mk iJ] with p hp
  intro v
  have hy : p.2 ∈ U := by
    have hh := (hKsub hp.2.2).2
    simpa only [mem_preimage, c.left_inv hp.2.1] using hh
  exact yw7 e hU (g p.1) gT x hp.2.1 hy
    (hp.1 (c p.2) hp.2.2) v
theorem ytW
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier} {T : ℝ}
    (hlim : a6T A B g gT e.map U T)
    {K : Set A.carrier} (hK : Qr K) (hreg : K ⊆ U)
    {k : ℝ} (hk : 1 < k) :
    ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ v : Qb (𝓡 3) x,
      gT.inner (e.map x) (mfderiv (𝓡 3) (𝓡 3) e.map x v)
        (mfderiv (𝓡 3) (𝓡 3) e.map x v) ≤ k * (g t).inner x v v := by
  have h : ∀ᶠ p in (𝓝[<] T) ×ˢ 𝓝ˢ K, ∀ v : Qb (𝓡 3) p.2,
      gT.inner (e.map p.2) (mfderiv (𝓡 3) (𝓡 3) e.map p.2 v)
        (mfderiv (𝓡 3) (𝓡 3) e.map p.2 v) ≤ k * (g p.1).inner p.2 v v :=
    hK.mem_prod_nhdsSet_of_forall (l := 𝓝[<] T)
      (fun x hx => yw8 e hU hlim (hreg hx) hk)
  exact h.curry.mono (fun _ ht => ht.self_of_nhdsSet)
end yw3
end PoincareMT.au6
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K P slice metric T)
def fo9 (i : Fin E.w6) (c : ℝ) :
    Set (slice E.kQ).carrier :=
  E.aaA.inverse '' ((E.vP i).b9.cO ''
    (univ ×ˢ Icc 0 c))
def gKJ (c : Fin E.w6 → ℝ) :
    Set (slice E.kQ).carrier :=
  E.acu ∪ ⋃ i, fo9 E i (c i)
theorem p2i (i : Fin E.w6) (c : ℝ) :
    fo9 E i c ⊆ E.aBF := by
  rintro x ⟨y, _, rfl⟩
  exact E.aaA.axZ.subset ⟨y, mem_univ y, rfl⟩
theorem mbp (i : Fin E.w6) {c : ℝ}
    (hc : c < (E.vP i).b9.epsilon⁻¹) :
    Qr (fo9 E i c) := by
  have hdom : (univ ×ˢ Icc 0 c : Set (aZ × ℝ)) ⊆
      univ ×ˢ Ioo (-(E.vP i).b9.epsilon⁻¹) (E.vP i).b9.epsilon⁻¹ := by
    intro z hz
    refine ⟨hz.1, ?_, lt_of_le_of_lt hz.2.2 hc⟩
    have oQ : 0 < (E.vP i).b9.epsilon⁻¹ :=
      inv_pos.mpr (E.vP i).b9.epsilon_pos
    linarith [hz.2.1]
  have aa9 : Qr ((E.vP i).b9.cO ''
      (univ ×ˢ Icc 0 c)) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
      ((E.vP i).b9.acz.continuousOn.mono hdom)
  exact aa9.image (continuousOn_univ.mp E.aaA.yF.continuousOn)
theorem p18 (i : Fin E.w6) {c : ℝ}
    (hc : c < (E.vP i).b9.epsilon⁻¹) {x : (slice E.kQ).carrier} :
    x ∈ fo9 E i c ↔
      x ∈ E.aBF ∧
      E.aaA.map x ∈ (E.vP i).b9.carrier ∧
      0 ≤ ((E.vP i).b9.dD (E.aaA.map x)).2 ∧
      ((E.vP i).b9.dD (E.aaA.map x)).2 ≤ c := by
  constructor
  · intro hx
    have hreg := p2i E i c hx
    rcases hx with ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hdom : z ∈ univ ×ˢ
        Ioo (-(E.vP i).b9.epsilon⁻¹) (E.vP i).b9.epsilon⁻¹ := by
      refine ⟨hz.1, ?_, lt_of_le_of_lt hz.2.2 hc⟩
      have oQ : 0 < (E.vP i).b9.epsilon⁻¹ :=
        inv_pos.mpr (E.vP i).b9.epsilon_pos
      linarith [hz.2.1]
    rw [E.aaA.z7 (mem_univ _)]
    exact ⟨hreg, adY.b6y _ z hdom, by
      simpa only [adY.bPV _ z hdom, mem_Icc] using hz.2⟩
  · rintro ⟨hreg, ach, hzero, hc⟩
    refine ⟨E.aaA.map x, ?_, E.aaA.tA hreg⟩
    exact ⟨(E.vP i).b9.dD (E.aaA.map x),
      ⟨mem_univ _, hzero, hc⟩, adY.bk7 _ ach⟩
theorem p2c (c : Fin E.w6 → ℝ) :
    E.acu ⊆ gKJ E c := subset_union_left
theorem yuD (c : Fin E.w6 → ℝ)
    (i : Fin E.w6) :
    fo9 E i (c i) ⊆ gKJ E c := by
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
theorem yum (c : Fin E.w6 → ℝ)
    (hc : ∀ i, c i < (E.vP i).b9.epsilon⁻¹) :
    Qr (gKJ E c) :=
  E.bq8.union
    (isCompact_iUnion fun i => mbp E i (hc i))
theorem yun (c : Fin E.w6 → ℝ) :
    gKJ E c ⊆ E.aBF :=
  union_subset E.bjp
    (iUnion_subset fun i => p2i E i (c i))
theorem yuo (c : Fin E.w6 → ℝ)
    (i : Fin E.w6) :
    E.aaA.inverse ''
        (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) (c i) ⊆
      gKJ E c := by
  rintro x ⟨y, hy, rfl⟩
  by_cases hneg : ((E.vP i).b9.dD y).2 < 0
  · obtain ⟨z, hz, hzy⟩ := E.cSM i ⟨hy.1, hy.2.1, hneg⟩
    apply p2c E c
    rw [← hzy, E.aaA.tA (E.bjp hz)]
    exact hz
  · apply yuD E c i
    refine ⟨y, ?_, rfl⟩
    exact ⟨(E.vP i).b9.dD y,
      ⟨mem_univ _, le_of_not_gt hneg, hy.2.2.le⟩,
      adY.bk7 _ hy.1⟩
end PoincareMT.au6
end
section
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.a11
abbrev bln := (S : l5.{u}) × RiemannianMetric 3 S.carrier
def relabel {C : bln.{u} → Sort v} {s t : bln.{u}}
    (h : s = t) (x : C s) : C t := h ▸ x
noncomputable def identify (s t : bln.{u}) (h : s = t) :
    Qs (𝓡 3) (𝓡 3) s.1.carrier t.1.carrier ∞ := by
  subst t
  exact Diffeomorph.refl (𝓡 3) s.1.carrier ∞
theorem gEi {s t : bln.{u}} (h : s = t)
    (U : Set s.1.carrier) :
    identify s t h '' U = relabel (C := fun r => Set r.1.carrier) h U := by
  subst t
  exact Set.image_id _
def dD3 {s t : bln.{u}} (h : s = t)
    (B : l5.{u}) (U : Set s.1.carrier) (V : Set B.carrier)
    (e : ak4 s.1 B U V) :
    ak4 t.1 B
      (relabel (C := fun r => Set r.1.carrier) h U) V := by
  subst t
  exact e
theorem jNb {s t : bln.{u}} (h : s = t)
    (B : l5.{u}) (U : Set s.1.carrier) (V : Set B.carrier)
    (e : ak4 s.1 B U V) (x : s.1.carrier) :
    (dD3 h B U V e).map (identify s t h x) = e.map x := by
  subst t
  rfl
def region {s s' t t' : bln.{u}} (hs : s = s') (ht : t = t')
    (U : Set s.1.carrier) (V : Set t.1.carrier)
    (e : ak4 s.1 t.1 U V) :
    ak4 s'.1 t'.1
      (relabel (C := fun r => Set r.1.carrier) hs U)
      (relabel (C := fun r => Set r.1.carrier) ht V) := by
  subst s'
  subst t'
  exact e
theorem jNc {s s' t t' : bln.{u}} (hs : s = s') (ht : t = t')
    (U : Set s.1.carrier) (V : Set t.1.carrier)
    (e : ak4 s.1 t.1 U V) (x : s.1.carrier) :
    (region hs ht U V e).map (identify s s' hs x) =
      identify t t' ht (e.map x) := by
  subst s'
  subst t'
  rfl
noncomputable def diffeomorph {s s' t t' : bln.{u}}
    (hs : s = s') (ht : t = t')
    (f : Qs (𝓡 3) (𝓡 3) s.1.carrier t.1.carrier ∞) :
    Qs (𝓡 3) (𝓡 3) s'.1.carrier t'.1.carrier ∞ := by
  subst s'
  subst t'
  exact f
theorem cJw {s s' t t' : bln.{u}}
    (hs : s = s') (ht : t = t')
    (f : Qs (𝓡 3) (𝓡 3) s.1.carrier t.1.carrier ∞) (x : s.1.carrier) :
    diffeomorph hs ht f (identify s s' hs x) = identify t t' ht (f x) := by
  subst s'
  subst t'
  rfl
noncomputable def flow {s t : bln.{u}} (h : s = t) {J : Set ℝ}
    (B : bY 3 s.1.carrier J) : bY 3 t.1.carrier J := h ▸ B
theorem lJS {s t : bln.{u}} (h : s = t) {J : Set ℝ}
    (B : bY 3 s.1.carrier J) : HEq (flow h B) B := by
  subst t
  rfl
theorem eTl {s s' t t' : bln.{u}}
    (hs : s = s') (ht : t = t') {J : Set ℝ}
    (B : bY 3 s.1.carrier J) (r : ℝ)
    (f : Qs (𝓡 3) (𝓡 3) s.1.carrier t.1.carrier ∞)
    (h : ∀ x v w, t.2.inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
        (B.metric r).inner x v w) :
    ∀ x v w, t'.2.inner (diffeomorph hs ht f x)
      (mfderiv (𝓡 3) (𝓡 3) (diffeomorph hs ht f) x v)
      (mfderiv (𝓡 3) (𝓡 3) (diffeomorph hs ht f) x w) =
        ((flow hs B).metric r).inner x v w := by
  subst s'
  subst t'
  exact h
end PoincareMT.a11
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem a6T.tendstoUniformlyOn
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (h : a6T A B g gT f U T)
    (q : A.carrier) (hq : q ∈ U) (K : Set (Qa ℝ (Fin 3)))
    (hK : Qr K) (hKt : K ⊆ (extChartAt (𝓡 3) q).target)
    (hKU : (extChartAt (𝓡 3) q).symm '' K ⊆ U)
    (k : ℕ) (a b : Fin 3) :
    Qy
      (fun t => iteratedFDeriv ℝ k (bmZ (g t) q a b))
      (iteratedFDeriv ℝ k (bd6 gT
        (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b)) (𝓝[<] T) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨d, hd, hbound⟩ := h q hq K hK hKt hKU k a b ε hε
  filter_upwards [Ioo_mem_nhdsLT (show T - d < T by linarith)] with t ht
  intro p hp
  simpa only [dist_eq_norm, norm_sub_rev] using hbound t ht.1 ht.2 p hp
theorem a6T.yaV
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier} {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (h : a6T A B g gT f U T) (s : ℝ) :
    a6T A B (fun t => g (t + s)) gT f U (T - s) := by
  intro q hq C hC hCt hCU k a b ε hε
  obtain ⟨d, hd, hbound⟩ := h q hq C hC hCt hCU k a b ε hε
  refine ⟨d, hd, ?_⟩
  intro t htd htT z hz
  exact hbound (t + s) (by linarith) (by linarith) z hz
namespace amG
variable {g₀ : k5} {K : agd} {P : aEX}
  {S : ℝ → l5.{u}}
  {g : ∀ t, RiemannianMetric 3 (S t).carrier} {T : ℝ}
  (E : amG g₀ K P S g T)
theorem yaX
    (q : (S E.kQ).carrier) (a b : Fin 3)
    {z : Qa ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm z ∈ interior E.acu) :
    bd6 (g T)
      (fun w => E.abT.map ((extChartAt (𝓡 3) q).symm w)) a b z =
    bd6 E.ani
      (fun w => E.aaA.map ((extChartAt (𝓡 3) q).symm w)) a b z := by
  have lC := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp)
  have ana := (E.abT.agA _ (interior_subset hret)).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hret)
  have l7 := E.bjp (interior_subset hret)
  have abE := (E.aaA.agA _ l7).contMDiffAt
    (E.aBF_open.mem_nhds l7)
  change (g T).inner _
      (mfderiv (𝓡 3) (𝓡 3) (E.abT.map ∘ (extChartAt (𝓡 3) q).symm) z _)
      (mfderiv (𝓡 3) (𝓡 3) (E.abT.map ∘ (extChartAt (𝓡 3) q).symm) z _) =
    E.ani.inner _
      (mfderiv (𝓡 3) (𝓡 3) (E.aaA.map ∘ (extChartAt (𝓡 3) q).symm) z _)
      (mfderiv (𝓡 3) (𝓡 3) (E.aaA.map ∘ (extChartAt (𝓡 3) q).symm) z _)
  rw [mfderiv_comp z (ana.mdifferentiableAt (by simp)) lC,
    mfderiv_comp z (abE.mdifferentiableAt (by simp)) lC]
  exact E.bTJ _ (interior_subset hret) _ _
theorem yaY
    (q : (S E.kQ).carrier) (k : ℕ) (a b : Fin 3)
    {z : Qa ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) q).target)
    (hret : (extChartAt (𝓡 3) q).symm z ∈ interior E.acu) :
    iteratedFDeriv ℝ k (bd6 (g T)
      (fun w => E.abT.map ((extChartAt (𝓡 3) q).symm w)) a b) z =
    iteratedFDeriv ℝ k (bd6 E.ani
      (fun w => E.aaA.map ((extChartAt (𝓡 3) q).symm w)) a b) z := by
  have lC := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)
  have iJ :
      bd6 (g T)
          (fun w => E.abT.map ((extChartAt (𝓡 3) q).symm w)) a b =ᶠ[𝓝 z]
        bd6 E.ani
          (fun w => E.aaA.map ((extChartAt (𝓡 3) q).symm w)) a b := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hz,
      lC.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hret)] with w hw hwr
    exact E.yaX q a b hw hwr
  exact (iJ.iteratedFDeriv ℝ k).self_of_nhds
theorem yaT :
    a6T (S E.kQ) (S T) E.aiO.metric (g T)
      E.abT.map (interior E.acu) T := by
  intro q hq C hC hCt hCr k a b ε hε
  obtain ⟨d, hd, hbound⟩ := E.cm7 q
    (E.bjp (interior_subset hq)) C hC hCt
    (hCr.trans (interior_subset.trans E.bjp)) k a b ε hε
  refine ⟨d, hd, ?_⟩
  intro t htd htT z hz
  rw [E.yaY q k a b (hCt hz) (hCr (mem_image_of_mem _ hz))]
  exact hbound t htd htT z hz
end amG
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ak4
variable {A B : l5.{u}} {U : Set A.carrier} {V : Set B.carrier}
def symm (e : ak4 A B U V) : ak4 B A V U where
  map := e.inverse
  inverse := e.map
  aoi := e.axZ
  axZ := e.aoi
  tA := e.z7
  z7 := e.tA
  agA := e.yF
  yF := e.agA
variable (e : ak4 A B U V)
theorem mapsTo : MapsTo e.map U V := by
  intro x hx
  exact e.aoi.subset (mem_image_of_mem _ hx)
theorem mfderiv_bijective {x : A.carrier} (hx : x ∈ interior U) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e.map x) := by
  have hf := ((e.agA x (interior_subset hx)).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt (by simp)
  have hg := (e.yF _ (e.mapsTo (interior_subset hx))).mdifferentiableWithinAt
    (by simp)
  have hc := (hg.hasMFDerivWithinAt.comp x
    (hf.hasMFDerivAt.hasMFDerivWithinAt (s := interior U))
    (e.mapsTo.mono_left interior_subset)).hasMFDerivAt (isOpen_interior.mem_nhds hx)
  have heq : e.inverse ∘ e.map =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact e.tA (interior_subset hy)
  have hd := hc.mfderiv
  rw [heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3), mfderiv_id] at hd
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) e.map x) := by
    intro v w hvw
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    exact hv.trans ((congrArg _ hvw).trans hw.symm)
  let : FiniteDimensional ℝ (Qb (𝓡 3) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : A.carrier → Type _) x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓡 3) (𝓡 3) e.map x).toLinearMap) rfl).mp hinj⟩
theorem l7a {S : Set A.carrier} (hS : IsOpen S) (hSU : S ⊆ interior U) :
    IsOpen (e.map '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hs := (e.agA x (interior_subset (hSU hx))).contMDiffAt
    (mem_interior_iff_mem_nhds.mp (hSU hx))
  rw [← Poincare.bVy hs
    (e.mfderiv_bijective (hSU hx))]
  exact Filter.image_mem_map (hS.mem_nhds hx)
theorem mapsTo_interior : MapsTo e.map (interior U) (interior V) := by
  have hsub : e.map '' interior U ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.mapsTo (interior_subset hx)
  have h := interior_maximal hsub (e.l7a isOpen_interior subset_rfl)
  intro x hx
  exact h (mem_image_of_mem _ hx)
theorem image_interior : e.map '' interior U = interior V := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact e.mapsTo_interior hx
  · intro y hy
    exact ⟨e.inverse y, e.symm.mapsTo_interior hy,
      e.z7 (interior_subset hy)⟩
def c3f : TopologicalSpace.Opens A.carrier := ⟨interior U, isOpen_interior⟩
def jXg : TopologicalSpace.Opens B.carrier := ⟨interior V, isOpen_interior⟩
noncomputable def fZE :
    Qs (𝓡 3) (𝓡 3) (c3f (U := U)) (jXg (V := V)) ∞ where
  toFun x := ⟨e.map x, e.mapsTo_interior x.property⟩
  invFun y := ⟨e.inverse y, e.symm.mapsTo_interior y.property⟩
  left_inv x := Subtype.ext (e.tA (interior_subset x.property))
  right_inv y := Subtype.ext (e.z7 (interior_subset y.property))
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (jXg (V := V)) _).mp
    intro x
    apply contMDiffAt_subtype_iff.mpr
    exact (e.agA x (interior_subset x.property)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp x.property)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (c3f (U := U)) _).mp
    intro y
    apply contMDiffAt_subtype_iff.mpr
    exact (e.yF y (interior_subset y.property)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp y.property)
@[simp] theorem afk9 (x : c3f (U := U)) :
    (e.fZE x).val = e.map x := rfl
@[simp] theorem afla (y : jXg (V := V)) :
    (e.fZE.symm y).val = e.inverse y := rfl
end PoincareMT.ak4
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
def abI.pYi
    {F : uO.{u}} {C : l5.{u}}
    {a q : ℝ} {J K : Set ℝ} {U : Set C.carrier}
    (d : abI F C a q J U) (hK : K ⊆ J) :
    abI F C a q K U where
  iO := d.iO
  forward s hs := d.forward s (hK hs)
  inverse s hs := d.inverse s (hK hs)
  aa6 s hs := d.aa6 s (hK hs)
  yF s hs := d.yF s (hK hs)
  tA s hs := d.tA s (hK hs)
  z7 s hs := d.z7 s (hK hs)
  embedding := d.embedding.comp ((IsEmbedding.inclusion hK).prodMap IsEmbedding.id)
  aAZ s hs x hx := by
    obtain ⟨b, y, δ, hδ, bMD⟩ := d.aAZ s (hK hs) x hx
    exact ⟨b, y, δ, hδ, fun t ht hdist => bMD t (hK ht) hdist⟩
namespace awo
variable {F : uO.{u}} {T : ℝ} (E : awo F T)
  {C : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (d : abI E.extended C a q J U)
  (htime : ∀ s ∈ J, a + s / q ∈ F.interval)
theorem yhu (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U) :
    ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ δ : ℝ, 0 < δ ∧
      ∀ s' hs', |s' - s| < δ → ∃ hb : a + s' / q ∈ (F.box b).interval,
        E.inverse (a + s' / q) (htime s' hs') (d.forward s' hs' x) =
          (F.box b).forward (a + s' / q) hb y := by
  obtain ⟨b, hb, y, hby⟩ := F.bIK (a + s / q)
    (E.inverse (a + s / q) (htime s hs) (d.forward s hs x))
  obtain ⟨c, z, δ, hδ, bMD⟩ := E.aAZ b (a + s / q) hb y
  obtain ⟨k, w, r, hr, aak⟩ := d.aAZ s hs x hx
  obtain ⟨hc, hcz⟩ := bMD (a + s / q) hb (by simpa using hδ)
  obtain ⟨hk, hkw⟩ := aak s hs (by simpa using hr)
  have hbase : (E.extended.box c).forward (a + s / q) hc z =
      (E.extended.box k).forward (a + s / q) hk w := by
    rw [E.cKa _ (htime s hs) _] at hcz
    have he := eq_of_heq (Sigma.mk.inj hcz).2
    rw [hby, E.z7] at he
    exact he.symm.trans hkw
  obtain ⟨O, hO, agg⟩ := (F.box b).bi9
  have hsO : a + s / q ∈ O := (agg ▸ hb).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (a + s / q) hsO
  refine ⟨b, y, min r (min δ ε * q), lt_min hr (mul_pos (lt_min hδ hε) d.iO), ?_⟩
  intro s' hs' hdist
  have aar : |(a + s' / q) - (a + s / q)| < min δ ε := by
    rw [show (a + s' / q) - (a + s / q) = (s' - s) / q by ring,
      abs_div, abs_of_pos d.iO]
    exact (div_lt_iff₀ d.iO).mpr (hdist.trans_le (min_le_right _ _))
  have hb' : a + s' / q ∈ (F.box b).interval := by
    rw [agg]
    exact ⟨htime s' hs', hball (by
      simpa only [Metric.mem_ball, Real.dist_eq] using aar.trans_le (min_le_right _ _))⟩
  obtain ⟨hc', foM⟩ := bMD (a + s' / q) hb'
    (aar.trans_le (min_le_left _ _))
  obtain ⟨hk', yhv⟩ := aak s' hs' (hdist.trans_le (min_le_left _ _))
  have hcw := E.extended.aAZ c k (a + s / q) hc hk z w hbase
    (a + s' / q) hc' hk'
  rw [E.cKa _ (htime s' hs') _] at foM
  have he : E.forward (a + s' / q) (htime s' hs')
      ((F.box b).forward (a + s' / q) hb' y) = d.forward s' hs' x :=
    (eq_of_heq (Sigma.mk.inj foM).2).trans (hcw.trans yhv.symm)
  refine ⟨hb', ?_⟩
  rw [← he, E.tA]
def fZ7 : abI F C a q J U where
  iO := d.iO
  forward s hs := E.inverse (a + s / q) (htime s hs) ∘ d.forward s hs
  inverse s hs := d.inverse s hs ∘ E.forward (a + s / q) (htime s hs)
  aa6 s hs := (E.yF _ _).comp_contMDiffOn (d.aa6 s hs)
  yF s hs := by
    apply (d.yF s hs).comp (E.aa6 _ _).contMDiffOn
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx, (E.z7 _ _ _).symm⟩
  tA s hs x hx := by
    dsimp only [Function.comp_apply]
    rw [E.z7, d.tA s hs hx]
  z7 s hs y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [E.z7, d.tA s hs hx]
  embedding := by
    apply E.iyo.isEmbedding.of_comp_iff.mp
    convert d.embedding using 1
    funext p
    simp only [Function.comp_apply, E.cKa _ (htime p.1.val p.1.property) _]
    exact congrArg (Sigma.mk (a + p.1.val / q))
      (E.z7 _ (htime p.1.val p.1.property) _)
  aAZ := E.yhu d htime
@[simp] theorem aflS (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (E.fZ7 d htime).forward s hs x =
      E.inverse (a + s / q) (htime s hs) (d.forward s hs x) := rfl
theorem yho (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C.carrier) (hx : x ∈ U) (v w : Qb (𝓡 3) x) :
    (E.fZ7 d htime).abL s hs x v w = d.abL s hs x v w := by
  let c := E.fZ7 d htime
  have hC : Nonempty C.carrier := ⟨x⟩
  have heq : (E.c2r c hC).forward s hs = d.forward s hs := by
    funext y
    exact E.z7 _ _ _
  calc
    c.abL s hs x v w = (E.c2r c hC).abL s hs x v w :=
      (E.eaX c hC hU s hs x hx v w).symm
    _ = d.abL s hs x v w := by
      exact congrArg (fun f : C.carrier → (E.extended.slice (a + s / q)).carrier =>
        q * (E.extended.metric (a + s / q)).inner (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)) heq
end awo
end PoincareMT
end
end
section
noncomputable section
open Set Topology
namespace PoincareMT.alE.Terminal.Gluing
theorem yfP
    {X Y : Type*} [Qc X] [Qc Y]
    {f : X × Ioo (-1 : ℝ) 1 → Y} (hf : IsOpenEmbedding f)
    {D : Set Y} (hD : D.Finite) :
    ∃ g : X × Ioo (-1 : ℝ) 1 → Y, IsOpenEmbedding g ∧
      range g ⊆ range f ∧ Disjoint (range g) D := by
  let A : Set ℝ := (fun p : X × Ioo (-1 : ℝ) 1 => p.2.val) '' (f ⁻¹' D)
  have hA : A.Finite := (hD.preimage hf.injective.injOn).image _
  obtain ⟨t, ht, htA⟩ := (Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).exists_notMem_finite hA
  have hopen : IsOpen (Ioo (-1 : ℝ) 1 ∩ Aᶜ) := isOpen_Ioo.inter hA.isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t ⟨ht, htA⟩
  have cQ (s : Ioo (-1 : ℝ) 1) : r * s.val + t ∈ Metric.ball t r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_mul,
      abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left (abs_lt.mpr s.property) hr).trans_eq (mul_one r)
  let c : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 :=
    fun s => ⟨r * s.val + t, (hball (cQ s)).1⟩
  have hc : IsOpenEmbedding c := by
    apply IsOpenEmbedding.of_comp c isOpen_Ioo.isOpenEmbedding_subtypeVal
    exact (affineHomeomorph r t hr.ne').isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal
  refine ⟨f ∘ Prod.map id c, hf.comp (IsOpenEmbedding.id.prodMap hc), ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨Prod.map id c p, rfl⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨p, rfl⟩ hp
    exact (hball (cQ p.2)).2 ⟨Prod.map id c p, hp, rfl⟩
theorem yfQ
    {X Y : Type*} [Qc X] [Qc Y] [T1Space Y]
    {f : X × Ioo (-1 : ℝ) 1 → Y} (hf : IsOpenEmbedding f)
    {D : Set Y} (hD : D.Finite) :
    ∃ g : X × Ioo (-1 : ℝ) 1 → (Dᶜ : Set Y), IsOpenEmbedding g := by
  obtain ⟨g, hg, -, hdisj⟩ := yfP hf hD
  let g' : X × Ioo (-1 : ℝ) 1 → (Dᶜ : Set Y) :=
    fun p => ⟨g p, Set.disjoint_left.mp hdisj ⟨p, rfl⟩⟩
  exact ⟨g', IsOpenEmbedding.of_comp g' hD.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal hg⟩
theorem yfR
    {S : l5} {D : Set S.carrier} (hD : D.Finite)
    (h : ¬ ∃ f : aSh × Ioo (-1 : ℝ) 1 → (Dᶜ : Set S.carrier),
      IsOpenEmbedding f) : chd S := by
  rintro ⟨f, hf⟩
  exact h (yfQ hf hD)
theorem yfK
    {S T : l5} {D : Set S.carrier} (hD : D.Finite)
    {e : (Dᶜ : Set S.carrier) → T.carrier} (he : IsOpenEmbedding e)
    (hT : chd T) : chd S := by
  apply yfR hD
  rintro ⟨f, hf⟩
  exact hT ⟨e ∘ f, he.comp hf⟩
end PoincareMT.alE.Terminal.Gluing
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aC8 (F : kW.{u}) where
  extended : kW.{u}
  bhC : F.vO ⊆ extended.vO
  alW : extended.n5 = F.n5
  aZ0 : extended.aj5 = F.aj5
  a1T : extended.parameters = F.parameters
  identify : ∀ t ∈ F.vO,
    Qs (𝓡 3) (𝓡 3) (F.slice t).carrier (extended.slice t).carrier ∞
  amg : ∀ t ht x v w,
    (extended.metric t).inner (identify t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (identify t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify t ht) x w) = (F.metric t).inner x v w
  bXF : ∀ t ∈ F.vO,
    t ∈ extended.lG ↔ t ∈ F.lG
  eaU : ∀ a b hab hJ habs,
    ∀ hJ' : Set.Icc a b ⊆ extended.vO,
    ∀ fPH : Disjoint extended.lG (Set.Ioc a b),
    ∀ s t : Set.Icc a b, ∀ x : (F.slice s.1).carrier,
      (extended.am3 a b hab hJ' fPH).transport s t
        (identify s.1 (hJ s.2) x) =
          identify t.1 (hJ t.2)
            ((F.am3 a b hab hJ habs).transport s t x)
  dcH : ∀ T hT [Nonempty (F.slice T).carrier]
    [Nonempty (extended.slice T).carrier], ∀ hT' : T ∈ extended.lG,
      (extended.event T hT').kQ = (F.event T hT).kQ
  evS : ∀ T hT hT' [Nonempty (F.slice T).carrier]
    [Nonempty (extended.slice T).carrier],
    identify T (F.aiI hT) '' (F.event T hT).at5 =
      (extended.event T hT').at5
  eaV : ∀ T hT hT' [Nonempty (F.slice T).carrier]
    [Nonempty (extended.slice T).carrier],
    ∀ t : Set.Ico (F.event T hT).kQ T,
    ∀ ht : t.1 ∈ F.vO,
    ∀ ht' : t.1 ∈ Set.Ico (extended.event T hT').kQ T,
      (fun x => ((extended.event T hT').abr ⟨t.1, ht'⟩).symm
        (identify t.1 ht ((F.event T hT).abr t x))) ''
          (F.event T hT).acu = (extended.event T hT').acu
  eaW : ∀ T hT hT' [Nonempty (F.slice T).carrier]
    [Nonempty (extended.slice T).carrier],
    ∀ t : Set.Ico (F.event T hT).kQ T,
    ∀ ht : t.1 ∈ F.vO,
    ∀ ht' : t.1 ∈ Set.Ico (extended.event T hT').kQ T,
    ∀ x ∈ (F.event T hT).acu,
      identify T (F.aiI hT) ((F.event T hT).abT.map x) =
        (extended.event T hT').abT.map
          (((extended.event T hT').abr ⟨t.1, ht'⟩).symm
            (identify t.1 ht ((F.event T hT).abr t x)))
  eTh : ∀ T hT [IsEmpty (F.slice T).carrier]
    [IsEmpty (extended.slice T).carrier], ∀ hT' : T ∈ extended.lG,
      (extended.aPe T hT').kQ = (F.aPe T hT).kQ
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def pUQ (epsilon dcI : ℝ) : Prop :=
  ∀ F : kW.{u},
    Disjoint F.lG (Set.Icc 0 (1 / 16 : ℝ)) ∧
      ∀ t ∈ F.vO, t ≤ 1 / 16 → ∀ x : (F.slice t).carrier,
        (F.connection t).iQ x ≤ 2 ∧
        |(F.connection t).aF x| ≤ 18 ∧
        ∀ r : ℝ, 0 < r → r ≤ epsilon →
          ENNReal.ofReal (dcI * r ^ 3) ≤
            m7 (F.metric t) ((F.metric t).ball x r)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure cTq (S : l5.{u})
    (length : ℝ) (center : S.carrier) where
  length_pos : 0 < length
  carrier : Set S.carrier
  rO : IsOpen carrier
  coordinate : e8 → S.carrier
  inverse : S.carrier → e8
  baW : coordinate '' (Set.univ ×ˢ Set.Ioo (-length) length) = carrier
  aZ1 : Set.LeftInvOn inverse coordinate
    (Set.univ ×ˢ Set.Ioo (-length) length)
  aZ2 : Set.LeftInvOn coordinate inverse carrier
  inverse_domain : ∀ x ∈ carrier, (inverse x).2 ∈ Set.Ioo (-length) length
  av5 : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    coordinate (Set.univ ×ˢ Set.Ioo (-length) length)
  yF : Qd (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse carrier
  brd : ∃ z : aZ, coordinate (z, 0) = center
structure a1Y (epsilon beta : ℝ) where
  aBI : ℝ
  cJZ : ℝ
  dqI : 0 < aBI
  lYE : aBI < cJZ
  eU8 : l5.{u}
  gHU : l5.{u}
  aWE : bY 3 eU8.carrier (Set.Icc (-aBI) 0)
  cu9 : bY 3 gHU.carrier
    (Set.Ioc (-cJZ) (-aBI))
  center : eU8.carrier
  jT6 : (aWE.connection 0).aF center = 1
  aG7 : cTq eU8 (beta * epsilon)⁻¹ center
  fXS : aiP (beta * epsilon)
    (Set.Icc (-aBI) 0)
    (fun t => oP (aWE.metric t) aG7.coordinate)
  aNh : jMX gHU cu9
    (-aBI) (beta * epsilon / 2)
  identify : eU8.carrier → gHU.carrier
  dE6 : Qd (𝓡 3) (𝓡 3) ∞ identify aG7.carrier
  xAv : Set.InjOn identify aG7.carrier
  lYF : identify '' aG7.carrier ⊆ aNh.b9.carrier
  pJj : identify center = aNh.b9.center
  exb : ∀ x ∈ aG7.carrier,
    ∀ v w : Qb (𝓡 3) x,
      (cu9.metric (-aBI)).inner (identify x)
        (mfderiv (𝓡 3) (𝓡 3) identify x v)
        (mfderiv (𝓡 3) (𝓡 3) identify x w) =
          (aWE.metric (-aBI)).inner x v w
noncomputable def a1Y.chO
    {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
    (coordinate : e8 → I.eU8.carrier) :
    ℝ → abl :=
  fun t => if -I.aBI ≤ t then
    oP (I.aWE.metric t) coordinate
  else
    oP (I.cu9.metric t) (I.identify ∘ coordinate)
structure gJC {epsilon beta : ℝ}
    (I : a1Y.{u} epsilon beta) where
  patch : cTq I.eU8 epsilon⁻¹ I.center
  aLn : patch.coordinate = I.aG7.coordinate
  inverse_eq : patch.inverse = I.aG7.inverse
  x9p : patch.carrier ⊆ I.aG7.carrier
  fnh : ∀ t ∈ Set.Ioc (-1 : ℝ) 0, t < -I.aBI →
    t ∈ Set.Ioc (-I.cJZ) (-I.aBI)
  comparison : aiP epsilon (Set.Ioc (-1 : ℝ) 0)
    (I.chO patch.coordinate)
  aoa : ∀ (q : aZ) (a b : Fin 3),
    Qi ℝ ∞
      (fun p : ℝ × n6 =>
        vh (I.chO patch.coordinate p.1)
          (chartAt (Qa ℝ (Fin 2)) q) p.2 a b)
      (Set.Ioc (-1 : ℝ) 0 ×ˢ
        ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
          Set.Ioo (-epsilon⁻¹) epsilon⁻¹))
def fXQ (epsilon beta : ℝ) : Prop :=
  ∀ I : a1Y.{u} epsilon beta, Nonempty (gJC I)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
  [T2Space M] [T3Space M]
def boZ {g : RiemannianMetric 3 M}
    (D : aO g) (rho : ℝ) : Set M :=
  {x | ∃ y, D.aF y ≤ rho⁻¹ ^ 2 ∧ x ∈ connectedComponent y}
structure bk1 {g : RiemannianMetric 3 M} (N : d9 g) where
  point : M
  dDY : point ∈ N.region 0 N.epsilon⁻¹
  tail : Set M
  arX : tail = connectedComponentIn N.lKᶜ point
  frontier_eq : frontier tail = N.lK
  chb : ∀ K : Set M, Qr K → ¬ tail ⊆ K
  dDZ : N.region 0 N.epsilon⁻¹ ⊆ tail
  lJz : Disjoint (N.region (-N.epsilon⁻¹) 0) tail
structure chc
    {g₀ : k5} {K : agd}
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T) where
  cuts : ∀ i : Fin E.w6, bk1 (E.vP i).b9
  c2l : E.aaA.map '' E.acu =
    boZ E.aZZ (P.delta T * P.r T) \
      ⋃ i, (cuts i).tail
def cSL
    {P : aEX} {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (V : aTG P slice metric T) : Prop :=
  ∀ x : (slice V.kQ).carrier,
    ∃ L : ℝ, (P.delta T * P.r T)⁻¹ ^ 2 < L ∧
      ∃ s ∈ Set.Ico V.kQ T,
        ∀ t ∈ Set.Ico s T, L < (V.aiO.connection t).aF x
structure aIo
    (F : kW.{u}) (J : Set ℝ) : Prop where
  nonempty : ∀ T ∈ J, ∀ hT : T ∈ F.lG,
    ∀ [_hT_nonempty : Nonempty (F.slice T).carrier],
      Nonempty (chc (F.event T hT))
  vanishing : ∀ T ∈ J, ∀ hT : T ∈ F.lG,
    ∀ [_hT_empty : IsEmpty (F.slice T).carrier],
      cSL (F.aPe T hT)
theorem aIo.restrict
    {F : kW.{u}} {J K : Set ℝ}
    (hJK : J ⊆ K) (policy : aIo F K) :
    aIo F J :=
  { nonempty := fun T hT lJA => policy.nonempty T (hJK hT) lJA
    vanishing := fun T hT lJA => policy.vanishing T (hJK hT) lJA }
end PoincareMT
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT.amG
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
def lJC (E : amG g₀ K P slice metric T)
    (kL : E.aBF = Set.univ) :
    Qs (𝓡 3) (𝓡 3) (slice E.kQ).carrier E.terminal.carrier ∞ where
  toFun := E.aaA.map
  invFun := E.aaA.inverse
  left_inv x := E.aaA.tA (by rw [kL]; trivial)
  right_inv x := E.aaA.z7 (Set.mem_univ x)
  contMDiff_toFun := by
    apply contMDiffOn_univ.mp
    change Qd (𝓡 3) (𝓡 3) ∞ E.aaA.map Set.univ
    rw [← kL]
    exact E.aaA.agA
  contMDiff_invFun := contMDiffOn_univ.mp E.aaA.yF
@[simp] theorem ae77
    (E : amG g₀ K P slice metric T)
    (kL : E.aBF = Set.univ) (x : (slice E.kQ).carrier) :
    E.lJC kL x = E.aaA.map x := rfl
@[simp] theorem ae78
    (E : amG g₀ K P slice metric T)
    (kL : E.aBF = Set.univ) (x : E.terminal.carrier) :
    (E.lJC kL).symm x = E.aaA.inverse x := rfl
end PoincareMT.amG
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace cm6
variable {g₀ : k5}
    {S S' : l5.{u}}
    {g : RiemannianMetric 3 S.carrier}
    {g' : RiemannianMetric 3 S'.carrier} {h : ℝ}
noncomputable def transport
    (C : cm6 g₀ S g h)
    (q : Qs (𝓡 3) (𝓡 3) S.carrier S'.carrier ∞)
    (hq : ∀ x v w, g'.inner (q x)
      (mfderiv (𝓡 3) (𝓡 3) q x v)
      (mfderiv (𝓡 3) (𝓡 3) q x w) = g.inner x v w) :
    cm6 g₀ S' g' h := by
  let pnU : Set S'.carrier := q '' C.carrier
  have aKF : C.carrier = q.toHomeomorph ⁻¹' pnU := by
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · intro hx
      rcases hx with ⟨y, hy, hxy⟩
      have hxy' : q x = q y := by
        simpa only [Diffeomorph.coe_toHomeomorph] using hxy.symm
      have hxy'' : x = y := q.injective hxy'
      simpa only [hxy''] using hy
  refine {
    radius := C.radius
    chf := C.chf
    tip := q C.tip
    map := q ∘ C.map
    inverse := C.inverse ∘ q.symm
    domain := C.domain
    domain_eq := C.domain_eq
    carrier := pnU
    image := by
      rw [image_comp, C.image]
    cBG := q.toHomeomorph.isCompact_image.mpr C.cBG
    homeomorph := C.homeomorph.trans (q.toHomeomorph.sets aKF)
    eaP := by
      intro x
      change q (C.homeomorph x) = q (C.map x)
      rw [C.eaP]
    cuI := by
      exact congrArg q C.cuI
    tA := by
      intro x hx
      change C.inverse (q.symm (q (C.map x))) = x
      rw [q.symm_apply_apply]
      exact C.tA hx
    z7 := by
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      change q (C.map (C.inverse (q.symm (q x)))) = q x
      rw [q.symm_apply_apply, C.z7 hx]
    agA := q.contMDiff.comp_contMDiffOn C.agA
    yF := C.yF.comp q.symm.contMDiff.contMDiffOn
      (fun y hy => by
        change q.symm y ∈ C.carrier
        rcases hy with ⟨x, hx, rfl⟩
        simpa using hx)
    eaQ := by
      have hq' : ∀ x v w, g.inner x v w = g'.inner (q x)
          (mfderiv (𝓡 3) (𝓡 3) q x v)
          (mfderiv (𝓡 3) (𝓡 3) q x w) := fun x v w => (hq x v w).symm
      rw [← RiemannianMetric.g6l g g' q hq']
      exact image_mono C.eaQ
    bTI := by
      rintro y ⟨x, hx, rfl⟩
      have hd := C.bTI hx
      have hq' : ∀ x v w, g.inner x v w = g'.inner (q x)
          (mfderiv (𝓡 3) (𝓡 3) q x v)
          (mfderiv (𝓡 3) (𝓡 3) q x w) := fun x v w => (hq x v w).symm
      change g'.edist (q C.tip) (q x) ≤ ENNReal.ofReal
        (h * (g₀.s9.radius + 5))
      rw [← RiemannianMetric.cN0 g g' q hq' C.tip x]
      exact hd
  }
@[simp] theorem wEh
    (C : cm6 g₀ S g h)
    (q : Qs (𝓡 3) (𝓡 3) S.carrier S'.carrier ∞)
    (hq : ∀ x v w, g'.inner (q x)
      (mfderiv (𝓡 3) (𝓡 3) q x v)
      (mfderiv (𝓡 3) (𝓡 3) q x w) = g.inner x v w) :
    (C.transport q hq).carrier = q '' C.carrier := rfl
@[simp] theorem ae7V
    (C : cm6 g₀ S g h)
    (q : Qs (𝓡 3) (𝓡 3) S.carrier S'.carrier ∞)
    (hq : ∀ x v w, g'.inner (q x)
      (mfderiv (𝓡 3) (𝓡 3) q x v)
      (mfderiv (𝓡 3) (𝓡 3) q x w) = g.inner x v w)
    (x : cZ) :
    (C.transport q hq).map x = q (C.map x) := rfl
@[simp] theorem ae7W
    (C : cm6 g₀ S g h)
    (q : Qs (𝓡 3) (𝓡 3) S.carrier S'.carrier ∞)
    (hq : ∀ x v w, g'.inner (q x)
      (mfderiv (𝓡 3) (𝓡 3) q x v)
      (mfderiv (𝓡 3) (𝓡 3) q x w) = g.inner x v w) :
    (C.transport q hq).tip = q C.tip := rfl
end cm6
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure eVw : Prop where
  limit : ∀ A : aKf.{u},
    ∃ l8 : ℝ, 0 < l8 ∧ anJ * l8 ≤ A.l8 ∧
      ∀ {M : Type u} [Qc M]
        [Qe (Qa ℝ (Fin 3)) M]
        [Qf (𝓡 3) ∞ M] [Qp M] [Qv M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ},
        ∀ H : zX F T M,
          H.epsilon ≤ l8 →
            Nonempty (bjx H)
end PoincareMT
end
