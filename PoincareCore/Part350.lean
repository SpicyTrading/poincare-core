/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import PoincareCore.Part342
import PoincareCore.Part343
import PoincareCore.Part347
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => ContDiffOn
local notation:max "Qe" => IsManifold
local notation:max "Qf" => PartialDiffeomorph
local notation:max "Qg" => TangentSpace
local notation:max "Qh" => ContMDiff
local notation:max "Qi" => ContMDiffAt
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qc (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} (L : akC.{u} J) :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} (L : akC.{u} J) :
    SecondCountableTopology L.carrier.carrier := L.carrier.abd
private local instance {J : Set ℝ} (L : akC.{u} J) :
    ConnectedSpace L.carrier.carrier := L.connectedSpace
theorem xMV (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H))
    {a b : ℝ} (ha : -H.toReal < a) (hab : a < b) (hb : b < 0)
    (x : L.carrier.carrier) :
    (L.flow.connection a).aF x * (a + H.toReal) ≤
      (L.flow.connection b).aF x * (b + H.toReal) := by
  let F := pNO hH hfinite L
  have hsub : Ioo (-H.toReal) 0 ⊆ acV H := by
    rw [chS hfinite]
    exact Ioo_subset_Ioc_self
  have hc : ∀ t ∈ Ioo (-H.toReal) 0, mC (F.metric t) :=
    fun t ht => L.complete t (hsub ht)
  have hn : ∀ t ∈ Ioo (-H.toReal) 0, ∀ y,
      (F.connection t).aaO y :=
    fun t ht => L.au2 t (hsub ht)
  have hbound : ∀ c d : ℝ, c < d → Icc c d ⊆ Ioo (-H.toReal) 0 →
      ∃ K : ℝ, ∀ s ∈ Icc c d, ∀ y, (F.connection s).iQ y ≤ K := by
    intro c d _ hcd
    obtain ⟨K, _, hK⟩ := L.c2X (Icc c d)
      isCompact_Icc (hcd.trans hsub)
    exact ⟨K, fun s hs y => (le_abs_self _).trans (hK s hs y)⟩
  have hdiff := Poincare.bY.ad8.lGX
    h04 F hc hn hbound
  have hi := Poincare.Geometry.bY.ad8.phy
    h04 ha hab hb F hn hdiff (fun _ => x) contMDiffOn_const rfl rfl
  simpa [b1W, F, pNO,
    Poincare.Geometry.bY.ad8.asr] using hi
theorem xMW (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H))
    (t : ℝ) (ht : t ∈ acV H) (x : L.carrier.carrier) :
    0 ≤ (L.flow.connection t).aF x ∧
      (L.flow.connection t).aF x * (t + H.toReal) ≤
        (L.flow.connection 0).aF x * H.toReal := by
  refine ⟨xMS h04 L t ht x, ?_⟩
  have ht' : t ∈ Ioc (-H.toReal) 0 := by rwa [← chS hfinite]
  rcases lt_or_eq_of_le ht'.2 with hneg | rfl
  · have hsub : Ioo t 0 ⊆ acV H := by
      rw [chS hfinite]
      exact fun _ hs => ⟨ht'.1.trans hs.1, hs.2.le⟩
    have hc := (Poincare.Geometry.bY.ad8.lGP
      h04 _ L.flow x).continuousOn 0 L.zero_mem
    have hzero : (0 : ℝ) ∈ closure (Ioo t 0) := by
      rw [closure_Ioo hneg.ne]
      exact ⟨hneg.le, le_rfl⟩
    have h := ContinuousWithinAt.closure_le hzero continuousWithinAt_const
      ((hc.mono hsub).mul (continuousWithinAt_id.add continuousWithinAt_const))
      (fun b hb => xMV h04 hH hfinite L ht'.1 hb.1 hb.2 x)
    simpa only [Pi.mul_apply, Pi.add_apply, id_eq, zero_add] using h
  · simp
theorem xMX (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ}
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    (t : ℝ) (ht : t ∈ acV H) (x : L.carrier.carrier) :
    (L.flow.connection t).aF x ≤ Q * H.toReal / (t + H.toReal) := by
  have ht' : t ∈ Ioc (-H.toReal) 0 := by rwa [← chS hfinite]
  apply (le_div_iff₀ (by linarith [ht'.1] : 0 < t + H.toReal)).mpr
  exact (xMW h04 hH hfinite L t ht x).2.trans
    (mul_le_mul_of_nonneg_right (hQ0 x) (ecM hH hfinite).le)
theorem pNI (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    {a b : ℝ} (ha : -H.toReal < a) (hb : b ≤ 0)
    (t : ℝ) (ht : t ∈ Icc a b) (x : L.carrier.carrier)
    (v : Qg (𝓡 3) x) :
    0 ≤ (L.flow.connection t).e4 x v v ∧
      (L.flow.connection t).e4 x v v ≤
        (Q * H.toReal / (a + H.toReal)) * (L.flow.metric t).inner x v v := by
  have htJ : t ∈ acV H := by
    rw [chS hfinite]
    exact ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  have m5 := jVb h04 L t htJ x v
  have hscalar := xMX h04 hH hfinite L hQ0 t htJ x
  have hle : Q * H.toReal / (t + H.toReal) ≤ Q * H.toReal / (a + H.toReal) :=
    div_le_div_of_nonneg_left (mul_nonneg hQ.le (ecM hH hfinite).le)
      (by linarith) (by linarith [ht.1])
  have hg : 0 ≤ (L.flow.metric t).inner x v v := by
    by_cases hv : v = 0
    · subst v; simp
    · exact ((L.flow.metric t).pos x v hv).le
  exact ⟨m5.1, m5.2.trans (mul_le_mul_of_nonneg_right (hscalar.trans hle) hg)⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Function
universe u
namespace PoincareMT.je
open Proofs.M12 Proofs.wI
private theorem l0A {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem xKD
    {F : kW.{u}} {W : al9 F}
    (R : cnN W) {T b c : ℝ}
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (hcompact : IsCompact (U : Set (F.slice T).carrier))
    (e : rJ F (F.slice T) T 1 (Icc b 0) U)
    (ahM : Icc (T + b) T ⊆ R.history.generalized.interval)
    (agZ : ∀ h z, z ∈ U → HEq (e.forward 0 h z) z)
    (hT : T ∈ R.history.generalized.interval)
    (center : (R.history.generalized.slice T).carrier) (x0 : U)
    (hcenter : R.history.history.forward T hT center = x0.val)
    (hbc : b < c) (hc : c < 0) :
    ∃ K : Set R.geometry.realization.e9.Point, IsCompact K ∧
      ∀ {S : ℝ} {endpoint : R.geometry.toacL.Point},
        ∀ path : zH R.geometry.toacL T 0 S
          ((R.geometry.ag2 T).identification center).val endpoint,
        ∀ {tau : ℝ}, tau ∈ Icc 0 S → tau ≤ -c → path.curve tau ∈ K := by
  have hb : b < 0 := hbc.trans hc
  let J : mO := {
    domain := Icc c 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨c, ⟨le_rfl, hc.le⟩, 0, ⟨hc.le, le_rfl⟩, hc.ne⟩ }
  have hsub : J.domain ⊆ Icc b 0 := Icc_subset_Icc hbc.le le_rfl
  let short := e.restrict hsub J.ordConnected (Subset.refl (U : Set (F.slice T).carrier))
  have lB : ∀ s ∈ J.domain, T + s / 1 ∈ R.history.generalized.interval := by
    intro s hs
    apply ahM
    simp only [div_one]
    exact ⟨by linarith [(hsub hs).1], by linarith [hs.2]⟩
  have l7 : ∀ s hs, short.forward s hs '' (U : Set (F.slice T).carrier) ⊆
      aUP F (T + s / 1) := by
    intro s hs
    exact e.dds (hsub hs)
      ⟨b, ⟨le_rfl, hb.le⟩, hbc.trans_le hs.1⟩
  obtain ⟨d, hd, _⟩ := R.history.cJP (F.slice T) T 1
    J.domain U U.isOpen lB short l7
  have aar : (ap5 T 1 d.iO J).domain ⊆
      R.history.generalized.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact lB s hs
  have hzero : 0 ∈ J.domain := ⟨hc.le, le_rfl⟩
  have hbase : d.aaF 0 hzero x0.val =
      (⟨T, center⟩ : R.history.generalized.point) := by
    apply Sigma.ext (by simp [abI.aaF])
    exact l0A R.history.history (lB 0 hzero) hT (by simp)
      ((heq_of_eq (hd 0 hzero x0.val x0.property)).trans
        ((agZ (hsub hzero) x0.val x0.property).trans (heq_of_eq hcenter.symm)))
  let : CompactSpace J.domain := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let clock := bCH T 1 d.iO J
  let : CompactSpace (ap5 T 1 d.iO J).domain :=
    clock.symm.surjective.compactSpace clock.symm.continuous
  refine ⟨range (ato R.geometry.realization d),
    isCompact_range (eVm R.geometry.realization d).continuous, ?_⟩
  intro S endpoint path tau kB eOd
  let gamma : Icc 0 tau → R.geometry.realization.e9.Point := fun s => path.curve s.val
  let : PreconnectedSpace (Icc 0 tau) := Subtype.preconnectedSpace isPreconnected_Icc
  have hcont : Continuous gamma := continuousOn_iff_continuous_domRestrict.mp
    (path.bqM.mono (Icc_subset_Icc le_rfl kB.2))
  have l0B : ∀ s, R.geometry.realization.e9.rW (gamma s) ∈
      (ap5 T 1 d.iO J).domain := by
    intro s
    refine ⟨-s.val, ⟨by linarith [s.property.2], neg_nonpos.mpr s.property.1⟩, ?_⟩
    change T + (-s.val) / 1 = (path.curve s.val).1
    have ixj : (path.curve s.val).1 = T - s.val :=
      path.ay6 s.val ⟨s.property.1, s.property.2.trans kB.2⟩
    rw [ixj]
    ring
  have hin : ∃ s, gamma s ∈ range (ato R.geometry.realization d) := by
    refine ⟨⟨0, ⟨le_rfl, kB.1⟩⟩,
      ⟨((bCH T 1 d.iO J).symm ⟨0, hzero⟩, x0), ?_⟩⟩
    rw [dUR, hbase]
    change (⟨T, center⟩ : R.history.generalized.point) = path.curve 0
    rw [path.aTy]
    exact ((R.geometry.ag2 T).b5T center).symm
  exact pL8 R.geometry.realization d isCompact_Icc
    hcompact aar gamma hcont l0B hin ⟨tau, ⟨kB.1, le_rfl⟩⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.lN
theorem w5Z (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : n6 [×r]→L[ℝ] ℝ,
      ∀ C : ℝ, 0 ≤ C →
      (∀ a : Fin r → Fin 3, |T (fun j => oK (a j))| ≤ C) →
      ‖T‖ ≤ K * C := by
  let ev : (n6 [×r]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin r → Fin 3) → ℝ) :=
    { toFun := fun T a => T (fun j => oK (a j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map wP.toLinearEquiv
  have hb (i : Fin 3) : b i = oK i :=
    cTh i
  have hinj : Function.Injective ev := by
    intro T S hTS
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro a
    change T (fun j => b (a j)) = S (fun j => b (a j))
    simp only [hb]
    exact congrFun hTS a
  let : FiniteDimensional ℝ (n6 [×r]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective ev hinj
  obtain ⟨K, hK, hanti⟩ := ev.injective_iff_antilipschitz.mp hinj
  refine ⟨K, hK, ?_⟩
  intro T C hC aqt
  have hnorm : ‖ev T‖ ≤ C := (pi_norm_le_iff_of_nonneg hC).mpr aqt
  exact (hanti.le_mul_norm (map_zero ev) T).trans
    (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
theorem w50
    {V : Type*} [Qj V] [NormedSpace ℝ V]
    {f g : V → ℝ} {p : V} (r : ℕ)
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ‖iteratedFDeriv ℝ r (fun y => f y * g y) p‖ ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j f p‖ * ‖iteratedFDeriv ℝ (r - j) g p‖ := by
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  obtain ⟨Sf, hSf, hfs⟩ := hf.contDiffOn (m := r) hr (by simp)
  obtain ⟨Sg, hSg, hgs⟩ := hg.contDiffOn (m := r) hr (by simp)
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp (inter_mem hSf hSg)
  have h := norm_iteratedFDerivWithin_mul_le
    (hfs.mono (hUsub.trans inter_subset_left))
    (hgs.mono (hUsub.trans inter_subset_right)) hU.uniqueDiffOn hpU (le_refl (r : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hpU] using h
theorem pyX
    {V : Type*} [Qj V] [NormedSpace ℝ V]
    {f : V → ℝ} {p : V} (r : ℕ) (hf : ContDiffAt ℝ ∞ f p)
    (v : Fin (r + 1) → V) :
    iteratedFDeriv ℝ (r + 1) f p v =
      iteratedFDeriv ℝ r (fun y => fderiv ℝ f y (v (Fin.last r))) p (Fin.init v) := by
  rw [iteratedFDeriv_succ_apply_right]
  let L := ContinuousLinearMap.apply ℝ ℝ (v (Fin.last r))
  have heq := L.iteratedFDeriv_comp_left (hf.fderiv_right (by simp))
    (show (r : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top (a := (r : ℕ∞)))
  exact (congrArg (fun T : V [×r]→L[ℝ] ℝ => T (Fin.init v)) heq).symm
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
noncomputable def bGk {J : Set ℝ}
    (F : bY 3 cZ J) (C : l5)
    (a Q : ℝ) (f : C.carrier → cZ) (q : C.carrier)
    (i j : Fin 3) (p : ℝ × Qa ℝ (Fin 3)) : ℝ :=
  let c := extChartAt (𝓡 3) q
  let D := mfderiv (𝓡 3) (𝓡 3) c.symm p.2
  let L := mfderiv (𝓡 3) (𝓡 3) f (c.symm p.2)
  Q * (F.metric (a + p.1 / Q)).inner (f (c.symm p.2))
    (L (D (EuclideanSpace.basisFun (Fin 3) ℝ i)))
    (L (D (EuclideanSpace.basisFun (Fin 3) ℝ j)))
theorem pzo {J K : Set ℝ}
    (F : bY 3 cZ J) {L : akC K}
    {a Q : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI (aNe F) L.rS a Q I U)
    (hI : IsPreconnected I) (hU : IsOpen U) {s : ℝ} (hs : s ∈ I)
    (q : L.rS.carrier) (i j : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3)) (hp : p.1 ∈ I)
    (hx : (extChartAt (𝓡 3) q).symm p.2 ∈ U) :
    azQ e q i j p =
      bGk F L.rS a Q
        (fun y => (e.forward s hs y).val) q i j p := by
  unfold azQ bGk
  rw [dif_pos hp]
  exact w5O F e hI hU hp hs hx _ _
theorem w6Z {J K : Set ℝ}
    (F : bY 3 cZ J) {L : akC K}
    {a Q : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI (aNe F) L.rS a Q I U)
    (hI : IsPreconnected I) (hU : IsOpen U) {s : ℝ} (hs : s ∈ I)
    (q : L.rS.carrier) (i j : Fin 3) (r : ℕ)
    (p : ℝ × Qa ℝ (Fin 3))
    (hp : p ∈ I ×ˢ (extChartAt (𝓡 3) q).target)
    (hx : (extChartAt (𝓡 3) q).symm p.2 ∈ U) :
    iteratedFDerivWithin ℝ r (azQ e q i j)
        (I ×ˢ (extChartAt (𝓡 3) q).target) p =
      iteratedFDerivWithin ℝ r
        (bGk F L.rS a Q
          (fun y => (e.forward s hs y).val) q i j)
        (I ×ˢ (extChartAt (𝓡 3) q).target) p := by
  have hcont : ContinuousAt (fun p : ℝ × Qa ℝ (Fin 3) =>
      (extChartAt (𝓡 3) q).symm p.2) p :=
    (continuousAt_extChartAt_symm'' hp.2).comp continuousAt_snd
  have iJ := hcont.preimage_mem_nhds (hU.mem_nhds hx)
  have heq : azQ e q i j =ᶠ[
      𝓝[I ×ˢ (extChartAt (𝓡 3) q).target] p]
      bGk F L.rS a Q
        (fun y => (e.forward s hs y).val) q i j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds iJ] with z hz hzU
    exact pzo F e hI hU hs q i j z hz.1 hzU
  exact heq.iteratedFDerivWithin_eq
    (pzo F e hI hU hs q i j p hp.1 hx) r
theorem pzc (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    {J : Set ℝ} (L : ab9 (afJ P E t x ht hR) J)
    (q : L.limit.rS.carrier) (j r : ℕ)
    (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ aXr L.limit q ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ L.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-L.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ a b : Fin 3, ∀ p ∈ K,
        ‖iteratedFDerivWithin ℝ r
            (bGk E.flow.base.flow L.limit.rS
              (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
              (fun y => ((L.embedding k).forward 0
                ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) q a b)
            (Icc (-L.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target) p -
          iteratedFDerivWithin ℝ r
            (d5.ahT L.limit.carrier q
              (fun t x v w => (L.limit.flow.metric t).inner x v w) a b)
            (aXr L.limit q) p‖ < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  obtain ⟨N, hjN, hN⟩ := L.aWC q j r K hK hKU eta jh
  refine ⟨N, hjN, ?_⟩
  intro k hk
  refine ⟨(hN k hk).1, ?_⟩
  intro a b p hp
  have hsource := L.exhaustion.avu (hjN.trans hk) (hKU hp).2
  have nQ := w6Z E.flow.base.flow (L.embedding k)
    isPreconnected_Icc (L.exhaustion.ak0 k)
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ q a b r p
    ((hN k hk).1 hp) hsource
  exact (congrArg (fun A => ‖A - iteratedFDerivWithin ℝ r
    (d5.ahT L.limit.carrier q
      (fun t x v w => (L.limit.flow.metric t).inner x v w) a b)
    (aXr L.limit q) p‖) nQ).symm.trans_lt ((hN k hk).2 a b p hp)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.acF
theorem jRq
    {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (he : 0 < epsilon)
    (hlo : -1 ≤ u) (hu : u < 1) (q : aZ)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hk : 2 ≤ ⌊epsilon⁻¹⌋₊)
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (i j : Fin 3)
    (hg : (fun p : Qa ℝ (Fin 3) => g.inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun p => vh B (chartAt (Qa ℝ (Fin 2)) q)
        (lN.wP p + (0, s)) i j))
    {r : ℕ} (hr : r ≤ 2) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) =>
      g.inner p (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
        (lN.ayN u hu).inner p
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
          0 (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))| < 52 * epsilon := by
  let f : n6 → ℝ := fun p =>
    vh B (chartAt (Qa ℝ (Fin 2)) q) p i j -
      ab6 u (chartAt (Qa ℝ (Fin 2)) q) p i j
  have yJ : (fun p : Qa ℝ (Fin 3) => g.inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
        (lN.ayN u hu).inner p
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun y => f (y + (0, s))) ∘ lN.wP := by
    filter_upwards [hg] with p hp
    have oq : (lN.ayN u hu).inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
        ab6 u (chartAt (Qa ℝ (Fin 2)) q)
          (lN.wP p + (0, s)) i j := by
      rw [lN.eUr u hu q p i j,
        lN.dUl, lN.dUl]
      simp only [Prod.fst_add, add_zero]
    exact congrArg₂ (fun x y : ℝ => x - y) hp oq
  have nQ := (yJ.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) yJ.self_of_nhds r
  simp only [iteratedFDerivWithin_univ] at nQ
  have aeF := lN.w5U (fun y => f (y + (0, s))) 0 r
    (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))
  simp only [map_zero, lN.cTh,
    iteratedFDeriv_comp_add_right, zero_add] at aeF
  have heq := (congrArg (fun A => A (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k)))
    nQ).trans aeF
  exact (congrArg abs heq).trans_lt (h.w5W he hlo hu q s hs hk hr i j a)
theorem w3c
    {epsilon u : ℝ} {B : abl}
    (h : acF epsilon u B) (he : 0 < epsilon)
    (hlo : -1 ≤ u) (hu : u < 1) (q : aZ)
    (hk : 2 ≤ ⌊epsilon⁻¹⌋₊)
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (i j : Fin 3)
    (hg : (fun p : Qa ℝ (Fin 3) => g.inner p
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun p => vh B (chartAt (Qa ℝ (Fin 2)) q)
        (lN.wP p) i j))
    {r : ℕ} (hr : r ≤ 2) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r (fun p : Qa ℝ (Fin 3) =>
      g.inner p (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
        (lN.ayN u hu).inner p
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j))
          0 (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))| < 52 * epsilon := by
  have hs : (0 : ℝ) ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr he), inv_pos.mpr he⟩
  apply h.jRq he hlo hu q 0 hs hk g i j ?_ hr a
  simpa only [← Prod.zero_eq_mk, add_zero] using hg
end PoincareMT.acF
namespace PoincareMT.ah5
theorem jQT {length : ℝ} {center : cZ}
    (N : ah5 length center) (g : RiemannianMetric 3 cZ)
    (q : aZ) {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length)
    (g' : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (hg : ∀ᶠ y in 𝓝 p, g'.jd y =
      g.c7 (N.coordinate ∘ lN.ak1 q) y)
    (i j : Fin 3) :
    (fun y : Qa ℝ (Fin 3) => g'.inner y
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 p]
      (fun y => vh (oP g N.coordinate)
        (chartAt (Qa ℝ (Fin 2)) q) (lN.wP y) i j) := by
  have hU := (isOpen_Ioo.preimage
    (continuous_snd.comp lN.wP.continuous)).mem_nhds hp
  filter_upwards [hg, hU] with y hy hdom
  have hval := congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ]
    Qa ℝ (Fin 3) →L[ℝ] ℝ =>
      A (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) hy
  exact hval.trans (N.gGv g q hdom i j)
end PoincareMT.ah5
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [Qb M] [Qc E M]
  [Qe (𝓡 3) ∞ M] [T2Space M]
  {g : RiemannianMetric 3 E} {h : RiemannianMetric 3 M}
  (D : aO g) (D' : aO h)
  {f : E → M} {p : E}
omit [T2Space M] in
theorem py8
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f p)
    (hi : (mfderiv (𝓡 3) (𝓡 3) f p).IsInvertible)
    (hm : ∀ u v : E, g.inner p u v =
      h.inner (f p) (mfderiv (𝓡 3) (𝓡 3) f p u) (mfderiv (𝓡 3) (𝓡 3) f p v))
    (hR : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ D'.aF (f p))
    (hscalar : D.aF =ᶠ[𝓝 p] D'.aF ∘ f) :
    aje g D p = aje h D' (f p) := by
  have oR : D.gradient D.aF p = D.gradient (D'.aF ∘ f) p :=
    congrArg (g.inner p).inverse (Poincare.aMc hscalar)
  have himage : mfderiv (𝓡 3) (𝓡 3) f p (D.gradient D.aF p) =
      D'.gradient D'.aF (f p) := by
    rw [oR, D.cX1 D' (hf.mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp)) hi hm]
    simp only [VectorField.mpullback, hi.self_apply_inverse]
  rw [fWj, fWj]
  change Real.sqrt (g.inner p _ _) = Real.sqrt (h.inner (f p) _ _)
  exact congrArg Real.sqrt ((hm (D.gradient D.aF p)
    (D.gradient D.aF p)).trans
      (congrArg₂ (fun u v => h.inner (f p) u v) himage himage))
theorem w6F
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f p)
    (hi : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (hm : ∀ᶠ y in 𝓝 p, ∀ u v : E, g.inner y u v =
      h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v)) :
    D.z6 p = D'.z6 (f p) := by
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : E → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qg (𝓡 3) : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qg (𝓡 3) (f p)) :=
    VectorBundle.finiteDimensional ℝ E (Qg (𝓡 3) : M → Type _) (f p)
  obtain ⟨e, he⟩ := hi.self_of_nhds
  let e' : Qg (𝓡 3) p ≃ₗᵢ[ℝ] Qg (𝓡 3) (f p) :=
    e.toLinearEquiv.isometryOfInner (fun u v => by
      change h.inner (f p) (e u) (e v) = g.inner p u v
      exact (congrArg₂ (fun a b => h.inner (f p) a b)
        (congrArg (fun A => A u) he) (congrArg (fun A => A v) he)).trans
          (hm.self_of_nhds u v).symm)
  have he' (v : E) : e' v = mfderiv (𝓡 3) (𝓡 3) f p v :=
    congrArg (fun A => A v) he
  let b := g.orthonormalBasis p
  symm
  calc
    D'.z6 (f p) = ∑ i, ∑ j, (D'.e4 (f p) (e' (b i)) (e' (b j))) ^ 2 :=
      M13.dkP (M13.a9V D' (f p))
        (h.orthonormalBasis (f p)) (b.map e')
    _ = D.z6 p := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun a : ℝ => a ^ 2)
        ((congrArg₂ (D'.e4 (f p)) (he' (b i)) (he' (b j))).trans
          (D.ewE D' hf hi hm (b i) (b j)).symm)
theorem w6C
    (hf : Qi (𝓡 3) (𝓡 3) ∞ f p)
    (hi : ∀ᶠ y in 𝓝 p, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (hm : ∀ᶠ y in 𝓝 p, ∀ u v : E, g.inner y u v =
      h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u) (mfderiv (𝓡 3) (𝓡 3) f y v))
    (hR : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ D'.aF (f p))
    (hscalar : D.aF =ᶠ[𝓝 p] D'.aF ∘ f) :
    D.laplacian D.aF p + 2 * D.z6 p =
      D'.laplacian D'.aF (f p) + 2 * D'.z6 (f p) :=
  congrArg₂ (fun a b : ℝ => a + 2 * b)
    ((D.aUf hscalar).trans
      (D.b89 D' hf hi hm hR))
    (w6F D D' hf hi hm)
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def cCb (N : d9 g) :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 M ∞ where
  toFun := N.cO
  invFun := N.dD
  source := univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  target := N.carrier
  map_source' z hz := (N.cO_eq (z.1, ⟨z.2, hz.2⟩)) ▸
    (N.coordinate (z.1, ⟨z.2, hz.2⟩)).property
  map_target' := N.aa3
  left_inv' z hz := (congrArg N.dD
    (N.cO_eq (z.1, ⟨z.2, hz.2⟩)).symm).trans
      (N.dD_left (z.1, ⟨z.2, hz.2⟩))
  right_inv' x hx := (N.cO_eq ((N.dD x).1,
    ⟨(N.dD x).2, (N.aa3 x hx).2⟩)).symm.trans
      (congrArg Subtype.val (N.dD_right x hx))
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.rO
  contMDiffOn_toFun := N.acz
  contMDiffOn_invFun := N.afX
noncomputable def fWn (N : d9 g)
    (f : Qf (𝓡 3) (𝓡 3) M cZ ∞)
    (hsub : N.carrier ⊆ f.source) :
    ah5 N.epsilon⁻¹ (f N.center) := by
  let e := N.cCb.trans f
  have hsource : e.source = univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    apply inter_eq_left.mpr
    intro z hz
    exact hsub (N.cCb.map_source hz)
  refine {
    length_pos := inv_pos.mpr N.epsilon_pos
    carrier := e.target
    rO := e.open_target
    coordinate := e
    inverse := e.symm
    baW := ?_
    aZ1 := ?_
    aZ2 := fun _ hy => e.right_inv hy
    inverse_domain := ?_
    av5 := hsource ▸ e.contMDiffOn_toFun
    yF := e.contMDiffOn_invFun
    brd := ?_
  }
  · exact hsource ▸ e.toOpenPartialHomeomorph.image_source_eq_target
  · intro z hz
    exact e.left_inv (hsource.symm ▸ hz)
  · intro y hy
    exact (hsource ▸ e.map_target hy).2
  · obtain ⟨z, hz, hcenter⟩ := N.amF ▸ N.aay
    refine ⟨z.1, ?_⟩
    change f (N.cO (z.1, 0)) = f N.center
    apply congrArg f
    exact (congrArg (fun s : ℝ => N.cO (z.1, s)) hz.2.symm).trans hcenter
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {M : Type*} [Qb M] [Qc V M]
  [Qe (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M}
theorem xcf (N : bfV K)
    (t : ℝ) (ht : t ≤ 0) (q : aZ) (x u v : E2) :
    HasDerivWithinAt (fun s => (eUy N.sphere s q).inner x u v)
      (-2 * (fmz N.sphere t q).e4 x u v) (Iic 0) t := by
  let X := wP.symm (x, 0)
  let U := wP.symm (u, 0)
  let W := wP.symm (v, 0)
  have hd := xcg N t ht q X U W
  rw [pAp (iui N t q)
    (fmz N.sphere t q) (iuj N t ht q)] at hd
  let R (a b c : E2) := (fmz N.sphere t q).e4 a b c
  change HasDerivWithinAt (fun s => (dUo N s q).inner X U W)
    (-2 * R (wP X).1 (wP U).1
      (wP W).1) (Iic 0) t at hd
  simp only [X, U, W, ContinuousLinearEquiv.apply_symm_apply] at hd
  apply hd.congr_of_mem ?_ ht
  intro s hs
  rw [iuj N s hs q]
  simp only [ContinuousLinearEquiv.apply_symm_apply, zero_mul, add_zero]
  let G (a b c : E2) := (eUy N.sphere s q).inner a b c
  change G x u v = G (wP (wP.symm (x, 0))).1 u v
  rw [ContinuousLinearEquiv.apply_symm_apply]
theorem pAJ (N : bfV K)
    (t : ℝ) (ht : t ≤ 0) (q : aZ) (x u v : V) :
    (dUo N t q).inner x u v =
      (dUo N 0 q).inner x u v -
        2 * t * (iui N 0 q).e4 x u v := by
  rw [iuj N t ht q,
    iuj N 0 le_rfl q,
    pAp (iui N 0 q)
      (fmz N.sphere 0 q) (iuj N 0 le_rfl q),
    xbH (fun s => eUy N.sphere s q)
      (fun s => fmz N.sphere s q)
      (fun s hs => pAG N.sphere s hs q)
      (fun s hs => xcf N s hs q) t ht]
  ring
theorem xch (N : bfV K)
    (t : ℝ) (ht : t ≤ 0) (tau : ℝ) (kB : 0 < tau)
    (q : aZ) (x u v : V) :
    (dUo N t q).inner x u v =
      (1 + t / tau) * (dUo N 0 q).inner x u v -
        (t / tau) * (dUo N (-tau) q).inner x u v := by
  rw [pAJ N t ht,
    pAJ N (-tau) (neg_nonpos.mpr kB.le)]
  field_simp [kB.ne']
  ring
theorem xat (N : bfV K)
    (t : ℝ) (ht : t ≤ 0) (tau : ℝ) (kB : 0 < tau)
    (p : M) (u v : Qg (𝓡 3) p) :
    (K.flow.metric t).inner p u v =
      (1 + t / tau) * (K.flow.metric 0).inner p u v -
        (t / tau) * (K.flow.metric (-tau)).inner p u v := by
  let c := N.identification.symm p
  let q := c.1
  let X := wP.symm ((chartAt E2 q) q, c.2)
  have lC : ak1 q X = c := by
    apply Prod.ext
    · change (chartAt E2 q).symm (wP X).1 = c.1
      dsimp only [X]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (chartAt E2 q).left_inv (mem_chart_source E2 q)
    · change (wP X).2 = c.2
      simp only [X, ContinuousLinearEquiv.apply_symm_apply]
  have hp : N.identification (ak1 q X) = p := by
    rw [lC]
    exact N.identification.apply_symm_apply p
  obtain ⟨U, hU⟩ := (iuk N q X).surjective u
  obtain ⟨W, hW⟩ := (iuk N q X).surjective v
  have h := xch N t ht tau kB q X U W
  change (K.flow.metric t).inner (N.identification (ak1 q X))
    (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) X U)
    (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) X W) =
      (1 + t / tau) * (K.flow.metric 0).inner (N.identification (ak1 q X))
        (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) X U)
        (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) X W) -
      (t / tau) * (K.flow.metric (-tau)).inner (N.identification (ak1 q X))
        (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) X U)
        (mfderiv (𝓡 3) (𝓡 3) (N.identification ∘ ak1 q) X W) at h
  rw [hU, hW] at h
  let tensor (s : ℝ) (y : M) (a b : V) := (K.flow.metric s).inner y a b
  change tensor t (N.identification (ak1 q X)) u v =
    (1 + t / tau) * tensor 0 (N.identification (ak1 q X)) u v -
      (t / tau) * tensor (-tau) (N.identification (ak1 q X)) u v at h
  rw [hp] at h
  exact h
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.Uniqueness
theorem w4i {g₀ : k5}
    (G : ao0 g₀) {s K C ε : ℝ}
    (hs : s ∈ Ico 0 G.lifetime) (hε : 0 < ε)
    (hnorm : ∀ x, (G.flow.connection s).iQ x ≤ K)
    {S : Set cZ} (y : cZ × dda)
    (hyS : y.1 ∈ interior S)
    (hsupp : ∀ η > 0, ∃ ψ : ℝ → cZ → ℝ, ∃ v : ℝ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ s) y.1 ∧
      ψ s y.1 = bAZ G 0 s y.1 ∧
      (∀ᶠ a in 𝓝 y.1, bAZ G 0 s a ≤ ψ s a) ∧
      (∀ r ∈ Icc 0 s, bAZ G 0 r y.1 ≤ ψ r y.1) ∧
      HasDerivAt (fun r => ψ r y.1) v s ∧
      -C * bAZ G 0 s y.1 - η ≤
        v - (G.flow.connection s).laplacian (ψ s) y.1) :
    let w := fun r (z : cZ × dda) =>
      dEH G r z +
        ε * Real.exp ((C + 11 * K) * r) * bAZ G 0 r z.1
    (∀ z : cZ × dda, z.1 ∈ S → w s y ≤ w s z) →
    w s y < 0 → ∀ δ > 0, ∃ χ : ℝ → ℝ, ∃ v : ℝ,
      χ s = w s y ∧ (∀ᶠ r in 𝓝[Icc 0 s] s, w r y ≤ χ r) ∧
      HasDerivWithinAt χ v (Icc 0 s) s ∧ -(-(11 * K)) * w s y - δ ≤ v := by
  intro w hmin hneg δ hδ
  let q := dEH G
  let μ := bAZ G (0 : cZ)
  let L := 11 * K
  let A := C + L
  let c := ε * Real.exp (A * s)
  have hc : 0 < c := mul_pos hε (Real.exp_pos _)
  have hμ : 0 < μ s y.1 := by dsimp [μ, bAZ]; positivity
  obtain ⟨ψ, vμ, eqp, fmh, fc2, eaN, itL, lRu⟩ :=
    hsupp (δ / c) (by positivity)
  obtain ⟨vq, hdq, itF⟩ := w3x G
    hs hc y hyS eqp fmh fc2 hmin
  have dxX : q s y < 0 := by
    change q s y + c * μ s y.1 < 0 at hneg
    have hprod := mul_pos hc hμ
    linarith
  have apU := w3D G hnorm y
  have lgK : L * q s y ≤ vq + c * (G.flow.connection s).laplacian (ψ s) y.1 := by
    have hh := mul_le_mul_of_nonpos_left apU dxX.le
    change -(c * (G.flow.connection s).laplacian (ψ s) y.1) +
      q s y * ((G.flow.connection s).aF y.1 - 2 * q s y) ≤ vq at itF
    dsimp only [L]
    nlinarith only [hh, itF]
  let χ : ℝ → ℝ := fun r => q r y + ε * Real.exp (A * r) * ψ r y.1
  have ayF : χ s = w s y := by dsimp [χ, w]; rw [fmh]
  have htime : ∀ᶠ r in 𝓝[Icc 0 s] s, w r y ≤ χ r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (eaN r hr) (by positivity))
  have cyD : HasDerivAt (fun r => ε * Real.exp (A * r)) (c * A) s := by
    convert! (((hasDerivAt_id s).const_mul A).exp.const_mul ε) using 1
    dsimp only [c, id_eq]
    ring
  have hderiv : HasDerivWithinAt χ (vq + c * (A * ψ s y.1 + vμ)) (Icc 0 s) s := by
    convert! (hdq.mono (show Icc 0 s ⊆ Ico 0 G.lifetime from
      fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩)).add
      (cyD.mul itL).hasDerivWithinAt using 1
    ring
  refine ⟨χ, vq + c * (A * ψ s y.1 + vμ), ayF, htime, hderiv, ?_⟩
  have c0C : c * (δ / c) = δ := mul_div_cancel₀ δ hc.ne'
  have abK := mul_le_mul_of_nonneg_left lRu hc.le
  rw [mul_sub, c0C] at abK
  rw [fmh]
  change -(-L) * (q s y + c * μ s y.1) - δ ≤ vq + c * (A * μ s y.1 + vμ)
  change c * (-C * μ s y.1) - δ ≤
    c * (vμ - (G.flow.connection s).laplacian (ψ s) y.1) at abK
  dsimp only [A]
  nlinarith only [lgK, abK]
end PoincareMT.lN.Uniqueness
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.lN.Uniqueness
private noncomputable abbrev e (i : Fin 3) : cZ := EuclideanSpace.single i 1
theorem itB
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    {r : ℝ} (hr : 0 < r) :
    D.aF (r • e 2) =
      2 * cB5 g r / aEZ g r +
        4 * a0W g r / ai8 g r := by
  let p := r • e 2
  let w : Fin 3 → ℝ :=
    ![aEZ g r, aEZ g r, ai8 g r]
  let b : Module.Basis (Fin 3) ℝ (Qg (𝓡 3) p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb (i : Fin 3) : b i = e i := EuclideanSpace.basisFun_apply (Fin 3) ℝ i
  have acN : Matrix.of (fun i j : Fin 3 => g.inner p (b i) (b j)) =
      Matrix.diagonal w := by
    ext i j
    simp only [Matrix.of_apply, p, hb, eUk g nY]
    fin_cases i <;> fin_cases j <;> simp [e, w, Matrix.diagonal]
  have hw (i : Fin 3) : w i ≠ 0 := by
    fin_cases i
    · exact (a1W g r).ne'
    · exact (a1W g r).ne'
    · exact (az8 g r).ne'
  have hunit : IsUnit w := Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hw i))
  have hinv (i : Fin 3) : Ring.inverse w i = (w i)⁻¹ := by
    have h := congrFun (Ring.inverse_mul_cancel w hunit) i
    rw [← one_div]
    exact (eq_div_iff (hw i)).mpr h
  obtain ⟨A, hA⟩ := D.bRY p
  have asQ (i : Fin 3) : D.e4 p (b i) (b i) =
      ∑ j : Fin 3, (w j)⁻¹ * D.jW p (b i) (b j) (b i) (b j) := by
    rw [D.fmf p b A hA (b i) (b i), acN, Matrix.inv_diagonal]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, hinv]
  have hscalar := cSF D p b
  rw [acN, Matrix.inv_diagonal] at hscalar
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hinv] at hscalar
  simp_rw [asQ] at hscalar
  obtain ⟨h01, h02, h12⟩ := eUj D nY hr
  have h10 := (D.d2K p (e 1) (e 0)).trans h01
  have h20 := (D.d2K p (e 2) (e 0)).trans h02
  have h21 := (D.d2K p (e 2) (e 1)).trans h12
  simp only [hb, Fin.sum_univ_succ, Fin.sum_univ_zero] at hscalar
  erw [h01, h02, h12, h10, h20, h21] at hscalar
  simp only [D.cec, mul_zero, add_zero, zero_add] at hscalar
  rw [hscalar]
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_succ]
  field_simp [(a1W g r).ne', (az8 g r).ne']
  ring
theorem gGk
    {g : RiemannianMetric 3 cZ} (D : aO g)
    (nY : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ x u v : cZ,
        g.inner (aav A x)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
          (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = g.inner x u v)
    (hsec : D.ahW) {r : ℝ} (hr : 0 < r) :
    0 ≤ a0W g r := by
  have h := hsec (r • e 2) (e 0) (e 2)
  rw [(eUj D nY hr).2.1] at h
  exact nonneg_of_mul_nonneg_right h (a1W g r)
end PoincareMT.lN.Uniqueness
end
section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem nWN {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {V : Fin 2 → Plane → Qa ℝ (Fin m)} {a : Plane} {R r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hu : MemLp u 4 (volume.restrict (ball a R)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a R)))
    (hw : ∀ i b, aaK i (fun x => V i x b) (fun x => u x b) (ball a R))
    (T : Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m)) (i : Fin 2) (b : Fin m) :
    aaK i (fun x => T (V i x) b) (fun x => T (u x) b) (ball a r) := by
  let L := (EuclideanSpace.proj b).comp T
  have hbound (y : Qa ℝ (Fin m)) :
      ‖fderiv ℝ L y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖ ^ 2) := by
    rw [L.fderiv]
    nlinarith [norm_nonneg L, sq_nonneg ‖y‖, mul_nonneg (norm_nonneg L) (sq_nonneg ‖y‖)]
  have h := gmB hr hrR hu hV hw L.contDiff (by positivity) hbound i
  simp only [L.fderiv] at h
  exact h
private theorem sUp {O : Set Plane} {u p : Plane → ℝ} {i : Fin 2}
    (hw : aaK i p u O) (c : ℝ) :
    aaK i (fun x => c * p x) (fun x => c * u x) O := by
  intro phi hp hc hs
  simp only [mul_assoc]
  rw [integral_const_mul, integral_const_mul, hw phi hp hc hs, mul_neg]
private theorem nWO (a : Plane) {s : ℝ} (hs : 0 < s)
    (r : ℝ) (P : Plane → Prop) :
    (∀ᵐ x ∂volume.restrict (ball a (s * r)), P x) ↔
      ∀ᵐ z ∂volume.restrict (ball 0 r), P (a + s • z) := by
  have h := (gmR a hs).toMeasurableEquiv.measurableEmbedding.ae_map_iff
    (μ := volume.restrict ((fun z : Plane => a + s • z) ⁻¹' ball a (s * r))) (p := P)
  change (∀ᵐ x ∂(volume.restrict ((fun z : Plane => a + s • z) ⁻¹' ball a (s * r))).map
    (fun z : Plane => a + s • z), P x) ↔ _ at h
  rw [jhH a hs, Measure.ae_ennreal_smul_measure_iff (by positivity :
    ENNReal.ofReal ((s ^ 2)⁻¹) ≠ 0), enD a hs] at h
  exact h
theorem nWu :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {V : Fin 2 → Plane → Qa ℝ (Fin m)} {center : Plane} {R : ℝ}
      (G : bB4 u V center R)
      (T : Qa ℝ (Fin m) ≃L[ℝ] Qa ℝ (Fin m))
      {f : Plane → Qa ℝ (Fin m)},
      MemLp f 4 (volume.restrict (ball center (G.radius / 2))) →
      (∀ᵐ x ∂volume.restrict (ball center (G.radius / 2)),
        ‖(∑ i : Fin 2, T (G.k8 i i x)) - f x‖ ≤
          delta * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖T (G.k8 i j x)‖ ^ 2)) →
      Nonempty (dM6 u V center G.radius) := by
  obtain ⟨delta, C, hd, hC, l7⟩ := sMJ
  refine ⟨delta, hd, ?_⟩
  intro m u V center R G T f hf hres
  let s := G.radius / 4
  have hs : 0 < s := div_pos G.radius_pos (by norm_num)
  have jg : s * 2 = G.radius / 2 := by dsimp [s]; ring
  let A := gmR center hs
  have hA (z : Plane) : A z = center + s • z := rfl
  let U : Plane → Qa ℝ (Fin m) := fun z => T (u (A z))
  let P : Fin 2 → Plane → Qa ℝ (Fin m) := fun i z => s • T (V i (A z))
  let H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m) :=
    fun i j z => s ^ 2 • T (G.k8 i j (A z))
  let F : Plane → Qa ℝ (Fin m) := fun z => s ^ 2 • f (A z)
  have hpre : (fun z : Plane => center + s • z) ⁻¹' ball center (G.radius / 2) = ball 0 2 := by
    rw [← jg, enD center hs]
  have hsub : ball center (G.radius / 2) ⊆ ball center G.radius :=
    ball_subset_ball (half_le_self G.radius_pos.le)
  have hV (i : Fin 2) : MemLp (V i) 2 (volume.restrict (ball center G.radius)) := by
    simpa only [ENNReal.ofReal_ofNat] using G.bgN 2 (by norm_num) i
  have hLp {p : ENNReal} {v : Plane → Qa ℝ (Fin m)}
      (hv : MemLp v p (volume.restrict (ball center (G.radius / 2)))) :
      MemLp (fun z => T (v (A z))) p (volume.restrict (ball 0 2)) := by
    simpa only [hA, Function.comp_apply, ContinuousLinearEquiv.coe_coe, hpre] using
      dxB (T.toContinuousLinearMap.comp_memLp' hv) center hs
  have hU : MemLp U 2 (volume.restrict (ball 0 2)) :=
    hLp (G.bHT.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hP (i : Fin 2) : MemLp (P i) 2 (volume.restrict (ball 0 2)) :=
    (hLp ((hV i).mono_measure (Measure.restrict_mono hsub le_rfl))).const_smul s
  have hH (i j : Fin 2) : MemLp (H i j) 2 (volume.restrict (ball 0 2)) :=
    (hLp ((G.k8_memLp i j).mono_measure
      (Measure.restrict_mono hsub le_rfl))).const_smul (s ^ 2)
  have hF : MemLp F 4 (volume.restrict (ball 0 2)) := by
    have h : MemLp (fun z => f (center + s • z)) 4 (volume.restrict (ball 0 2)) := by
      simpa only [hpre] using dxB hf center hs
    change MemLp (fun z => s ^ 2 • f (center + s • z)) 4 (volume.restrict (ball 0 2))
    exact h.const_smul (s ^ 2)
  have hw (i : Fin 2) (b : Fin m) :
      aaK i (fun z => P i z b) (fun z => U z b) (ball 0 2) := by
    have h := nWN (half_pos G.radius_pos) (half_lt_self G.radius_pos)
      (bxA G.a8N) hV G.aUg
      T.toContinuousLinearMap i b
    simpa only [hpre, P, U, hA, ContinuousLinearEquiv.coe_coe, PiLp.smul_apply,
      smul_eq_mul] using e92 h center hs
  have hwH (i j : Fin 2) (b : Fin m) :
      aaK j (fun z => H i j z b) (fun z => P i z b) (ball 0 2) := by
    have hv4 : MemLp (V i) 4 (volume.restrict (ball center G.radius)) := by
      simpa only [ENNReal.ofReal_ofNat] using G.bgN 4 (by norm_num) i
    have h := nWN (half_pos G.radius_pos) (half_lt_self G.radius_pos)
      hv4 (G.k8_memLp i) (G.dxU i) T.toContinuousLinearMap j b
    have h' := sUp (e92 h center hs) s
    simpa only [hpre, H, P, hA, ContinuousLinearEquiv.coe_coe, PiLp.smul_apply,
      smul_eq_mul, pow_two, mul_assoc] using h'
  have hUc : Qk U (ball 0 2) := by
    apply T.continuous.comp_continuousOn
    apply (G.a8N.mono (hsub.trans ball_subset_closedBall)).comp
      A.continuous.continuousOn
    intro z hz
    change center + s • z ∈ ball center (G.radius / 2)
    change z ∈ (fun z : Plane => center + s • z) ⁻¹' ball center (G.radius / 2)
    rwa [hpre]
  have fDW : ∀ᵐ z ∂volume.restrict (ball 0 2),
      ‖(∑ i : Fin 2, H i i z) - F z‖ ≤
        delta * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j z‖ ^ 2) := by
    have ha := (nWO center hs 2 _).mp (by simpa only [jg] using hres)
    filter_upwards [ha] with z hz
    dsimp only [H, F]
    rw [← Finset.smul_sum, ← smul_sub, norm_smul, Real.norm_of_nonneg (sq_nonneg s)]
    have he : (∑ i : Fin 2, ∑ j : Fin 2, ‖s ^ 2 • T (G.k8 i j (A z))‖ ^ 2) =
        (s ^ 2) ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖T (G.k8 i j (A z))‖ ^ 2 := by
      simp only [norm_smul, Real.norm_of_nonneg (sq_nonneg s), mul_pow, ← Finset.mul_sum]
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg s)]
    simp only [hA]
    nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg s)]
  obtain ⟨hUd, aQg, kNq⟩ := l7 m hU hP hw hH hwH hF hUc fDW
  let K := C * Real.sqrt (aJ5 H (ball 0 2) + Real.sqrt (∫ z in ball 0 2, ‖F z‖ ^ 4))
  have hK : 0 ≤ K := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hinv (x : Plane) : A.symm x = s⁻¹ • (x - center) := by
    change s⁻¹ • (-center + x) = _
    congr 1
    abel
  have fEL : (fun x => T.symm (U (A.symm x))) = u := by
    funext x
    simp only [U, A.apply_symm_apply, T.symm_apply_apply]
  have hsource : ContDiff ℝ 1 (fun x => A.symm x) := by
    simp only [hinv]
    exact (contDiff_id.sub contDiff_const).const_smul _
  have hmaps (r : ℝ) : MapsTo A.symm (ball center (s * r)) (ball 0 r) := by
    intro x hx
    have := (enD center hs r)
    have hx' : A (A.symm x) ∈ ball center (s * r) := by simpa using hx
    change A.symm x ∈ (fun z : Plane => center + s • z) ⁻¹' ball center (s * r) at hx'
    rwa [this] at hx'
  have hud : Qd ℝ 1 u (ball center (s / 4)) := by
    have h := T.symm.contDiff.comp_contDiffOn
      (hUd.comp hsource.contDiffOn (by simpa only [div_eq_mul_inv] using hmaps (1 / 4)))
    change ContDiffOn ℝ 1 (fun x => T.symm (U (A.symm x))) _ at h
    simpa only [fEL, div_eq_mul_inv, one_mul] using h
  have hdU (z : Plane) : fderiv ℝ U z =
      s • (T.toContinuousLinearMap.comp (fderiv ℝ u (A z))) := by
    change fderiv ℝ (T ∘ fun y => u (center + s • y)) z = _
    rw [T.comp_fderiv, dxz]
    rw [ContinuousLinearMap.comp_smul]
    rfl
  have hcol (i : Fin 2) : ∀ᵐ x ∂volume.restrict (ball center (s / 4)),
      fderiv ℝ u x (EuclideanSpace.single i 1) = V i x := by
    rw [show s / 4 = s * (1 / 4) by ring]
    apply (nWO center hs (1 / 4) _).mpr
    filter_upwards [aQg i] with z hz
    rw [hdU] at hz
    change s • T (fderiv ℝ u (A z) (EuclideanSpace.single i 1)) = s • T (V i (A z)) at hz
    exact T.injective ((smul_right_injective _ hs.ne') hz)
  have jiX (x : Plane) : fderiv ℝ u x =
      s⁻¹ • (T.symm.toContinuousLinearMap.comp (fderiv ℝ U (A.symm x))) := by
    rw [hdU, A.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      map_smul, T.symm_apply_apply, inv_smul_smul₀ hs.ne']
  refine ⟨{
    radius := s / 4
    radius_pos := div_pos hs (by norm_num)
    bgR := by dsimp [s]; linarith [G.radius_pos]
    jiN := hud
    jiL := hcol
    constant := s⁻¹ * ‖T.symm.toContinuousLinearMap‖ * K * Real.sqrt (Real.sqrt s⁻¹)
    sUg := by positivity
    sUh := ?_ }⟩
  intro x hx y hy
  have hin (z : Plane) (hz : z ∈ closedBall center (s / 4 / 2)) :
      A.symm z ∈ closedBall (0 : Plane) (1 / 8) := by
    have him := jhm center hs (1 / 8)
    have hz' : z ∈ (fun w : Plane => center + s • w) '' closedBall 0 (1 / 8) := by
      rw [him]
      simpa only [show s * (1 / 8) = s / 4 / 2 by ring] using hz
    obtain ⟨w, hw, rfl⟩ := hz'
    change A.symm (A w) ∈ closedBall 0 (1 / 8)
    simpa only [A.symm_apply_apply] using hw
  have hb := kNq (A.symm x) (hin x hx) (A.symm y) (hin y hy)
  have hdist : dist (A.symm x) (A.symm y) = s⁻¹ * dist x y := by
    rw [hinv, hinv, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    congr 1
    rw [dist_eq_norm]
    congr 1
    abel
  rw [hdist, Real.sqrt_mul (inv_nonneg.mpr hs.le),
    Real.sqrt_mul (Real.sqrt_nonneg _)] at hb
  have hop : dist (fderiv ℝ u x) (fderiv ℝ u y) ≤
      s⁻¹ * ‖T.symm.toContinuousLinearMap‖ *
        dist (fderiv ℝ U (A.symm x)) (fderiv ℝ U (A.symm y)) := by
    have he : fderiv ℝ u x - fderiv ℝ u y = s⁻¹ • (T.symm.toContinuousLinearMap.comp
        (fderiv ℝ U (A.symm x) - fderiv ℝ U (A.symm y))) := by
      rw [jiX x, jiX y]
      apply ContinuousLinearMap.ext
      intro v
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        smul_apply, map_sub, smul_sub]
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (inv_nonneg.mpr hs.le)).trans_eq (by
        rw [dist_eq_norm]; ring)
  exact hop.trans ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg (inv_nonneg.mpr hs.le) (norm_nonneg _))).trans_eq (by dsimp only [K]; ring))
attribute [local instance] kNh kNi
  kNj kNk
local instance aeYL {m : ℕ} :
    Qj ((Plane × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYM {m : ℕ} :
    NormedSpace ℝ ((Plane × Qa ℝ (Fin m)) →L[ℝ]
      (Qa ℝ (Fin m) × Qa ℝ (Fin m)) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 800000 in
theorem sUq {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {V : Fin 2 → Plane → Qa ℝ (Fin m)} {center : Plane} {R : ℝ}
    (G : bB4 u V center R) (C : a8P m)
    {O : Set (Plane × Qa ℝ (Fin m))} (hO : IsOpen O)
    (hmap : MapsTo (fun x => (x, u x)) (closedBall center G.radius) O)
    (hA : Qd ℝ 1 C.principal O) (hc : Qd ℝ 1 C.be5 O)
    (hB : Qk C.boe O) (hd : Qk C.bB6 O) :
    MemLp (fun x => C.g9W (x, u x) (fun i => V i x)) 4
      (volume.restrict (ball center G.radius)) := by
  classical
  let E := Qa ℝ (Fin m)
  let Q := E × E
  let B := Plane × E
  let mu := volume.restrict (ball center G.radius)
  let : ENNReal.HolderTriple 8 8 4 := ENNReal.HolderTriple.of_toReal (by
    norm_num only [ENNReal.toReal_ofNat]
    exact ⟨by norm_num, by norm_num, by norm_num⟩)
  have hz : Qk (fun x => (x, u x)) (closedBall center G.radius) :=
    continuousOn_id.prodMk G.a8N
  have hq (p : ℝ) (hp : 1 ≤ p) :
      MemLp (fun x => (V 0 x, V 1 x)) (ENNReal.ofReal p) mu :=
    memLp_prod_iff.mpr ⟨G.bgN p hp 0, G.bgN p hp 1⟩
  have hq4 : MemLp (fun x => (V 0 x, V 1 x)) 4 mu := by
    simpa only [ENNReal.ofReal_ofNat] using hq 4 (by norm_num)
  have hq8 : MemLp (fun x => (V 0 x, V 1 x)) 8 mu := by
    simpa only [ENNReal.ofReal_ofNat] using hq 8 (by norm_num)
  have hb (p : ℝ) (hp : 1 ≤ p) (i : Fin 2) :
      MemLp (fun x => (EuclideanSpace.single i (1 : ℝ), V i x)) (ENNReal.ofReal p) mu :=
    memLp_prod_iff.mpr ⟨bxA continuousOn_const, G.bgN p hp i⟩
  have hb4 (i : Fin 2) : MemLp (fun x => (EuclideanSpace.single i (1 : ℝ), V i x)) 4 mu := by
    simpa only [ENNReal.ofReal_ofNat] using hb 4 (by norm_num) i
  have hb8 (i : Fin 2) : MemLp (fun x => (EuclideanSpace.single i (1 : ℝ), V i x)) 8 mu := by
    simpa only [ENNReal.ofReal_ofNat] using hb 8 (by norm_num) i
  have hDA : MemLp (fun x => fderiv ℝ C.principal (x, u x)) ⊤ mu :=
    bxA
      ((hA.continuousOn_fderiv_of_isOpen hO (by norm_num)).comp hz hmap)
  have hDc : MemLp (fun x => fderiv ℝ C.be5 (x, u x)) ⊤ mu :=
    bxA
      ((hc.continuousOn_fderiv_of_isOpen hO (by norm_num)).comp hz hmap)
  have hBL : MemLp (fun x => C.boe (x, u x)) ⊤ mu :=
    bxA (hB.comp hz hmap)
  have hdL : MemLp (fun x => C.bB6 (x, u x)) 4 mu :=
    bxA (hd.comp hz hmap)
  have hsource : MemLp (fun x => C.source (x, u x) (V 0 x, V 1 x)) 4 mu :=
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := Q)).memLp_of_bilin
      (p := 4) (q := ⊤) 4 hq4 hBL).add hdL
  have hterm (i : Fin 2) : MemLp (fun x =>
      fderiv ℝ C.principal (x, u x) (EuclideanSpace.single i 1, V i x) (V 0 x, V 1 x) +
        fderiv ℝ C.be5 (x, u x) (EuclideanSpace.single i 1, V i x)) 4 mu := by
    have fO : MemLp (fun x =>
        fderiv ℝ C.principal (x, u x) (EuclideanSpace.single i 1, V i x)) 8 mu := by
      let ev : B →L[ℝ] (B →L[ℝ] Q →L[ℝ] Q →L[ℝ] ℝ) →L[ℝ] Q →L[ℝ] Q →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ (Q →L[ℝ] Q →L[ℝ] ℝ)
      exact ev.memLp_of_bilin (p := 8) (q := ⊤) 8 (hb8 i) hDA
    have kJ : MemLp (fun x =>
        fderiv ℝ C.be5 (x, u x) (EuclideanSpace.single i 1, V i x)) 4 mu := by
      let ev : B →L[ℝ] (B →L[ℝ] Q →L[ℝ] ℝ) →L[ℝ] Q →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ (Q →L[ℝ] ℝ)
      exact ev.memLp_of_bilin (p := 4) (q := ⊤) 4 (hb4 i) hDc
    exact ((ContinuousLinearMap.apply ℝ (Q →L[ℝ] ℝ) (E := Q)).memLp_of_bilin
      (p := 8) (q := 8) 4 hq8 fO).add kJ
  apply MemLp.of_eval_piLp
  intro a
  have hs := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)).comp_memLp' hsource
  have ht (i : Fin 2) :=
    (ContinuousLinearMap.apply ℝ ℝ (aVq a i)).comp_memLp' (hterm i)
  exact hs.add (memLp_finsetSum _ (fun i _ => ht i))
theorem sUr :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {V : Fin 2 → Plane → Qa ℝ (Fin m)} {center : Plane} {R : ℝ}
      (G : bB4 u V center R) (C : a8P m)
      {O : Set (Plane × Qa ℝ (Fin m))}, IsOpen O →
      MapsTo (fun x => (x, u x)) (closedBall center G.radius) O →
      Qd ℝ 1 C.principal O → Qd ℝ 1 C.be5 O →
      Qk C.boe O → Qk C.bB6 O →
      eIT C O delta →
      (∀ᵐ x ∂volume.restrict (ball center (G.radius / 2)),
        C.dks (x, u x) (fun i j => G.k8 i j x) +
          C.g9W (x, u x) (fun i => V i x) = 0) →
      Nonempty (dM6 u V center G.radius) := by
  obtain ⟨delta, hd, bsp⟩ := nWu
  refine ⟨delta, hd, ?_⟩
  intro m u V center R G C O hO hmap hA hc hB hd N heq
  let f (x : Plane) := -N.c7V (N.normalizer (x, u x)
    (C.g9W (x, u x) (fun i => V i x)))
  have hz := continuousOn_id.prodMk G.a8N
  have hN : MemLp (fun x => N.normalizer (x, u x)) ⊤
      (volume.restrict (ball center G.radius)) :=
    bxA (N.jiY.continuousOn.comp hz hmap)
  have hf0 := ((N.c7V.toContinuousLinearMap).comp_memLp'
    ((ContinuousLinearMap.apply ℝ (Qa ℝ (Fin m))
      (E := Qa ℝ (Fin m))).memLp_of_bilin (p := 4) (q := ⊤) 4
        (sUq G C hO hmap hA hc hB hd) hN)).neg
  have hf : MemLp f 4 (volume.restrict (ball center (G.radius / 2))) :=
    hf0.mono_measure (Measure.restrict_mono
      (ball_subset_ball (half_le_self G.radius_pos.le)) le_rfl)
  apply bsp m G N.c7V hf
  filter_upwards [heq, ae_restrict_mem measurableSet_ball] with x hx aJB
  have hb := N.jiZ (x, u x)
    (hmap ((ball_subset_closedBall.trans (closedBall_subset_closedBall
      (half_le_self G.radius_pos.le))) aJB)) (fun i j => G.k8 i j x)
  have he : C.dks (x, u x) (fun i j => G.k8 i j x) =
      -C.g9W (x, u x) (fun i => V i x) := eq_neg_of_add_eq_zero_left hx
  simpa only [he, map_sub, map_sum, map_neg, f, sub_neg_eq_add, map_add] using hb
theorem sTZ :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {V : Fin 2 → Plane → Qa ℝ (Fin m)} {center : Plane} {R : ℝ}
      (S : bsC u V center R) (C : a8P m),
      S.asX = C.asX → S.source = C.source →
      ∀ (G : bB4 u V center R)
      {O : Set (Plane × Qa ℝ (Fin m))}, IsOpen O →
      MapsTo (fun x => (x, u x)) (closedBall center G.radius) O →
      Qd ℝ 1 C.principal O → Qd ℝ 1 C.be5 O →
      Qk C.boe O → Qk C.bB6 O →
      eIT C O delta → Nonempty (dM6 u V center G.radius) := by
  obtain ⟨delta, hd, aru⟩ := sUr
  refine ⟨delta, hd, ?_⟩
  intro m u V center R S C aqc hsource G O hO hmap hA hc hB hd N
  exact aru m G C hO hmap hA hc hB hd N
    (sUs S C aqc hsource G hO hmap hA hc)
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal Manifold
noncomputable section
namespace PoincareMT.q6
private abbrev E (m : ℕ) := Qa ℝ (Fin m)
private abbrev aXT (m : ℕ) := E m × E m
private abbrev Point (m : ℕ) := (aW × E m) × aXT m
local instance aeYY {F : Type*}
    [Qj F] [NormedSpace ℝ F] :
    Qj (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance aeYZ {F : Type*}
    [Qj F] [NormedSpace ℝ F] :
    NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
def faM {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (y : E n) : E n →L[ℝ] E n :=
  InnerProductSpace.continuousLinearMapOfBilin
    (g.c7 (chartAt (E n) b).symm y)
theorem nWZ {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (y : E n)
    (hy : y ∈ (extChartAt (𝓡 n) b).target) : IsUnit (faM g b y) := by
  obtain ⟨kappa, _, aaS, _, _, _, d7⟩ := cOI g b
    (K := {y}) isCompact_singleton (by simpa only [singleton_subset_iff] using hy)
  apply aaE.aun.dkt
  intro v hv
  exact (mul_pos aaS (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le
    (d7 y (mem_singleton _) v)
theorem sUH {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) :
    Qd ℝ ∞ (faM g b) (extChartAt (𝓡 n) b).target := by
  unfold faM InnerProductSpace.continuousLinearMapOfBilin
  exact contDiffOn_const.clm_comp (g.apf b)
def g9Z {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n) : ℝ :=
  let G := g.c7 (chartAt (E n) b).symm p.1.2
  2 * alpha * (1 + (G p.2.1 p.2.1 + G p.2.2 p.2.2) / alG p.1.1) ^ (alpha - 1)
def fEP {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n) : E n →L[ℝ] E n :=
  (g9Z g b alpha p)⁻¹ • Ring.inverse (faM g b p.1.2)
theorem nW0 {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) :
    0 < g9Z g b alpha p ∧
      ContDiffAt ℝ ∞ (g9Z g b alpha) p := by
  let G := g.c7 (chartAt (E n) b).symm
  obtain ⟨kappa, _, aaS, _, _, _, d7⟩ := cOI g b
    (K := {p.1.2}) isCompact_singleton (by simpa only [singleton_subset_iff] using hy)
  have hnonneg (v : E n) : 0 ≤ G p.1.2 v v :=
    (mul_nonneg aaS.le (sq_nonneg _)).trans (d7 p.1.2 (mem_singleton _) v)
  have aaY (x : aW) : 0 < alG x := by
    unfold alG
    positivity
  have hls : ContDiff ℝ ∞ alG := by
    unfold alG
    exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (fun x => by positivity)
  have hG := ((g.apf b).contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hy)).comp p contDiffAt_fst.snd
  have hQ : ContDiffAt ℝ ∞ (fun z : Point n =>
      G z.1.2 z.2.1 z.2.1 + G z.1.2 z.2.2 z.2.2) p :=
    ((hG.clm_apply contDiffAt_snd.fst).clm_apply contDiffAt_snd.fst).add
      ((hG.clm_apply contDiffAt_snd.snd).clm_apply contDiffAt_snd.snd)
  have hpos : 0 < 1 + (G p.1.2 p.2.1 p.2.1 + G p.1.2 p.2.2 p.2.2) /
      alG p.1.1 := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (add_nonneg (hnonneg _) (hnonneg _)) (aaY _).le)
  refine ⟨?_, ?_⟩
  · unfold g9Z
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hpos _)
  · exact contDiffAt_const.mul
      ((contDiffAt_const.add (hQ.div (hls.contDiffAt.comp p contDiffAt_fst.fst)
        (aaY _).ne')).rpow_const_of_ne hpos.ne')
theorem sUI {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) :
    ContDiffAt ℝ ∞ (fEP g b alpha) p := by
  have hw := nW0 g b ha p hy
  have hi := aaE.aun.d3Z
    (faM g b) (sUH g b)
      (nWZ g b)
  exact (hw.2.inv hw.1.ne').smul ((hi.contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hy)).comp p contDiffAt_fst.snd)
theorem sUJ {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (y v : E n) (a : Fin n) :
    faM g b y v a =
      g.c7 (chartAt (E n) b).symm y v (EuclideanSpace.single a 1) := by
  simpa only [faM, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial,
    one_mul] using InnerProductSpace.continuousLinearMapOfBilin_apply
      (g.c7 (chartAt (E n) b).symm y) v (EuclideanSpace.single a 1)
def gnI {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n)
    (H : Fin 2 → Fin 2 → E n) : E n :=
  WithLp.toLp 2 fun a => ∑ i : Fin 2,
    fderiv ℝ (aZp g b alpha p.1) p.2
      (H 0 i, H 1 i) (aVq a i)
set_option maxHeartbeats 800000 in
theorem sUK {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) (H : Fin 2 → Fin 2 → E n) :
    let G := g.c7 (chartAt (E n) b).symm p.1.2
    let v : Fin 2 → E n := fun i => if i = 0 then p.2.1 else p.2.2
    gnI g b alpha p H = g9Z g b alpha p •
      faM g b p.1.2
        ((∑ i : Fin 2, H i i) + (alpha - 1) •
          crf G v H (alG p.1.1 + ∑ i : Fin 2, G (v i) (v i))) := by
  let G := g.c7 (chartAt (E n) b).symm p.1.2
  let lambda := alG p.1.1
  let Q := G p.2.1 p.2.1 + G p.2.2 p.2.2
  let a := 1 + Q / lambda
  obtain ⟨kappa, _, aaS, _, _, _, d7⟩ := cOI g b
    (K := {p.1.2}) isCompact_singleton (by simpa only [singleton_subset_iff] using hy)
  have hl : 0 < lambda := by dsimp [lambda, alG]; positivity
  have hQ : 0 ≤ Q := add_nonneg
    ((mul_nonneg aaS.le (sq_nonneg _)).trans (d7 _ (mem_singleton _) p.2.1))
    ((mul_nonneg aaS.le (sq_nonneg _)).trans (d7 _ (mem_singleton _) p.2.2))
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < lambda + Q := add_pos_of_pos_of_nonneg hl hQ
  have hp : a ^ (alpha - 2) = a ^ (alpha - 1) / a := by
    rw [show alpha - 2 = (alpha - 1) - 1 by ring, Real.rpow_sub ha, Real.rpow_one]
  have hD := (nW1 g b alpha p.1.1 p.1.2
    aaS (d7 _ (mem_singleton _)) p.2).fderiv
  ext c
  simp only [gnI, PiLp.smul_apply, smul_eq_mul, sUJ]
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false]
  rw [hD]
  simp only [fEE, bu3, aVq,
    smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', map_zero, zero_add, add_zero,
    crf, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
    map_add, map_smul]
  rw [show 1 + lambda⁻¹ * Q = a by dsimp only [a]; ring]
  change _ = (2 * alpha * a ^ (alpha - 1)) * _
  change lambda * (2 * alpha * a ^ (alpha - 1) * (lambda⁻¹ * G (H 0 0) _) +
      (4 * alpha * (alpha - 1) * a ^ (alpha - 2) *
        (lambda⁻¹ * (G p.2.1 (H 0 0) + G p.2.2 (H 1 0)))) *
          (lambda⁻¹ * G p.2.1 _)) +
    lambda * (2 * alpha * a ^ (alpha - 1) * (lambda⁻¹ * G (H 1 1) _) +
      (4 * alpha * (alpha - 1) * a ^ (alpha - 2) *
        (lambda⁻¹ * (G p.2.1 (H 0 1) + G p.2.2 (H 1 1)))) *
          (lambda⁻¹ * G p.2.2 _)) = _
  rw [hp]
  dsimp only [a, Q, lambda, G] at hl hd ⊢
  field_simp [hl.ne', hd.ne']
  ring
theorem sUL {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) (H : Fin 2 → Fin 2 → E n) :
    let G := g.c7 (chartAt (E n) b).symm p.1.2
    let v : Fin 2 → E n := fun i => if i = 0 then p.2.1 else p.2.2
    fEP g b alpha p (gnI g b alpha p H) =
      (∑ i : Fin 2, H i i) + (alpha - 1) •
        crf G v H (alG p.1.1 + ∑ i : Fin 2, G (v i) (v i)) := by
  rw [sUK g b alpha p hy]
  simp only [fEP, smul_apply, map_smul, smul_smul]
  rw [mul_inv_cancel₀ (nW0 g b ha p hy).1.ne', one_smul]
  exact aaE.aun.cyC _
    (nWZ g b p.1.2 hy) _
theorem sUM {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha) (p : Point n)
    (hy : p.1.2 ∈ (extChartAt (𝓡 n) b).target) (L : E n ≃L[ℝ] E n)
    (hB : ‖(g.c7 (chartAt (E n) b).symm p.1.2).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap‖ ≤ 2)
    (hc : ∀ w, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
      (g.c7 (chartAt (E n) b).symm p.1.2).bilinearComp
        L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap w w)
    (H : Fin 2 → Fin 2 → E n) :
    ‖L ((∑ i : Fin 2, H i i) -
      fEP g b alpha p (gnI g b alpha p H))‖ ≤
        (16 * (alpha - 1)) * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖L (H i j)‖ ^ 2) := by
  let G := g.c7 (chartAt (E n) b).symm p.1.2
  let v : Fin 2 → E n := fun i => if i = 0 then p.2.1 else p.2.2
  let Q := ∑ i : Fin 2, G (v i) (v i)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => by
    have h := hc (L (v i))
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_apply,
      L.symm_apply_apply] at h
    exact (mul_nonneg (by norm_num) (sq_nonneg _)).trans h
  have hl : 0 < alG p.1.1 := by unfold alG; positivity
  have ht := nWw G L v H
    (add_pos_of_pos_of_nonneg hl hQ) hB hc (le_add_of_nonneg_left hl.le)
  rw [sUL g b ha p hy]
  simp only [sub_add_eq_sub_sub, sub_self, zero_sub, map_neg, norm_neg, map_smul,
    norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha)]
  exact (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha)).trans_eq (by ring)
theorem sUN {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW × E (3 * n)) (H : Fin 2 → Fin 2 → E (3 * n)) (j : Fin 3) :
    ajH j ((cYy g b alpha).dks z H) =
      gnI g b alpha (aVr z)
        (fun i k => ajH j (H i k)) := by
  classical
  ext a
  change (cYy g b alpha).dks z H
    (finProdFinEquiv (j, a)) = _
  simp only [a8P.dks, cYy,
    gnE, dkr, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, gny]
  simp only [apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl
def sUO {n : ℕ} {M : Type*} [Qb M]
    [Qc (E n) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha delta : ℝ} (ha : 1 ≤ alpha)
    (hdelta : 16 * (alpha - 1) ≤ delta) (O : Set (aW × E (3 * n)))
    (L : E n ≃L[ℝ] E n)
    (hy : ∀ z ∈ O, ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target)
    (d7 : ∀ z ∈ O,
      ‖(g.c7 (chartAt (E n) b).symm (ajH (0 : Fin 3) z.2)).bilinearComp
        L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap‖ ≤ 2 ∧
      ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
        (g.c7 (chartAt (E n) b).symm (ajH (0 : Fin 3) z.2)).bilinearComp
          L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap v v) :
    eIT (cYy g b alpha) O delta where
  c7V := g90 L
  normalizer z := dku
    (fEP g b alpha (aVr z))
  jiY := by
    intro z hz
    exact (nW2.contDiff.contDiffAt.comp z
      ((sUI g b ha _ (hy z hz)).comp z
        en5.contDiffAt)).contDiffWithinAt
  jiZ := by
    intro z hz H
    let p := aVr z
    let T := g90 (k := 3) L
    let D := dku (k := 3) (fEP g b alpha p)
    let R := (∑ i : Fin 2, H i i) - D ((cYy g b alpha).dks z H)
    have hb (j : Fin 3) : ajH j (T R) =
        L ((∑ i : Fin 2, ajH j (H i i)) -
          fEP g b alpha p
            (gnI g b alpha p (fun i k => ajH j (H i k)))) := by
      rw [ji0]
      dsimp only [R, D]
      rw [map_sub, map_sum, fEQ, sUN]
    have hs (j : Fin 3) : ‖ajH j (T R)‖ ^ 2 ≤
        delta ^ 2 * ∑ i : Fin 2, ∑ k : Fin 2, ‖L (ajH j (H i k))‖ ^ 2 := by
      rw [hb]
      have h := (sUM g b ha p (hy z hz) L
        (d7 z hz).1 (d7 z hz).2 (fun i k => ajH j (H i k))).trans
          (mul_le_mul_of_nonneg_right hdelta (Real.sqrt_nonneg _))
      have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg _)] at hh
      exact hh
    have en9 (i k : Fin 2) :
        (∑ j : Fin 3, ‖L (ajH j (H i k))‖ ^ 2) = ‖T (H i k)‖ ^ 2 := by
      simpa only [T, ji0] using g91 (T (H i k))
    have hsum : ‖T R‖ ^ 2 ≤
        delta ^ 2 * ∑ i : Fin 2, ∑ k : Fin 2, ‖T (H i k)‖ ^ 2 := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)
      rw [g91, ← Finset.mul_sum] at hh
      have he : (∑ j : Fin 3, ∑ i : Fin 2, ∑ k : Fin 2,
          ‖L (ajH j (H i k))‖ ^ 2) =
          ∑ i : Fin 2, ∑ k : Fin 2, ‖T (H i k)‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [en9]
      rwa [he] at hh
    have hd : 0 ≤ delta := (mul_nonneg (by norm_num) (sub_nonneg.mpr ha)).trans hdelta
    have yT := Real.sq_sqrt (show 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2,
        ‖T (H i k)‖ ^ 2 from Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hright : 0 ≤ delta * Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2, ‖T (H i k)‖ ^ 2) :=
      mul_nonneg hd (Real.sqrt_nonneg _)
    change ‖T R‖ ≤ delta * Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2, ‖T (H i k)‖ ^ 2)
    nlinarith [norm_nonneg (T R)]
theorem sT5 {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha delta : ℝ} (ha : 1 ≤ alpha)
    (hdelta : 16 * (alpha - 1) ≤ delta) (z : aW × E (3 * n))
    (hz : ajH (0 : Fin 3) z.2 ∈ (extChartAt (𝓡 n) b).target) :
    let C := cYy g b alpha
    ∃ O : Set (aW × E (3 * n)), IsOpen O ∧ z ∈ O ∧
      O ⊆ {w | ajH (0 : Fin 3) w.2 ∈ (extChartAt (𝓡 n) b).target} ∧
      ContDiffOn ℝ ∞ C.principal O ∧ ContDiffOn ℝ ∞ C.be5 O ∧
      ContDiffOn ℝ ∞ C.boe O ∧ ContDiffOn ℝ ∞ C.bB6 O ∧
      ∃ nu : ℝ, 0 < nu ∧ (∀ w ∈ O, ∀ q : aXT (3 * n), nu * ‖q‖ ^ 2 ≤ C.principal w q q) ∧
        Nonempty (eIT C O delta) := by
  let y := ajH (0 : Fin 3) z.2
  let G := g.c7 (chartAt (E n) b).symm
  have hG : ContinuousAt G y := ((g.apf b).contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hz)).continuousAt
  obtain ⟨k0, _, hk0, _, _, _, hG0⟩ := cOI g b
    (K := {y}) isCompact_singleton (by simpa only [singleton_subset_iff] using hz)
  have hp (v : E n) (hv : v ≠ 0) : 0 < G y v v :=
    (mul_pos hk0 (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (hG0 y (mem_singleton _) v)
  obtain ⟨L, _, hL⟩ := nWv G y hG
    (fun v w => g.symm _ _ _) hp
  have hnhds : {w | w ∈ (extChartAt (𝓡 n) b).target ∧
      ‖(G w).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap‖ ≤ 2 ∧
      ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
        (G w).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap v v} ∈ 𝓝 y :=
    inter_mem ((isOpen_extChartAt_target b).mem_nhds hz) hL
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have cQ : closedBall y (r / 2) ⊆ ball y r := closedBall_subset_ball (half_lt_self hr)
  have lC : closedBall y (r / 2) ⊆ (extChartAt (𝓡 n) b).target :=
    fun w hw => (hball (cQ hw)).1
  obtain ⟨kappa, _, aaS, _, _, _, d7⟩ := cOI g b
    (isCompact_closedBall y (r / 2)) lC
  let O : Set (aW × E (3 * n)) := {w | ajH (0 : Fin 3) w.2 ∈ ball y (r / 2)}
  have hO : IsOpen O := isOpen_ball.preimage
    ((ajH (0 : Fin 3)).continuous.comp continuous_snd)
  have htarget (w : aW × E (3 * n)) (hw : w ∈ O) :
      ajH (0 : Fin 3) w.2 ∈ (extChartAt (𝓡 n) b).target :=
    lC (ball_subset_closedBall hw)
  have hsmooth (w : aW × E (3 * n)) (hw : w ∈ O) :=
    nWW g b alpha w (htarget w hw)
  refine ⟨O, hO, mem_ball_self (half_pos hr), htarget, ?_, ?_, ?_, ?_,
    2 * kappa, by positivity, ?_, ?_⟩
  · exact fun w hw => (hsmooth w hw).1.contDiffWithinAt
  · exact fun w hw => (hsmooth w hw).2.1.contDiffWithinAt
  · exact fun w hw => (hsmooth w hw).2.2.1.contDiffWithinAt
  · exact fun w hw => (hsmooth w hw).2.2.2.contDiffWithinAt
  · intro w hw q
    apply kNr (by positivity : 0 ≤ 2 * kappa)
    exact fun v => nWX g b ha w.1
      (ajH (0 : Fin 3) w.2) aaS
        (d7 _ (ball_subset_closedBall hw)) _ v
  · exact ⟨sUO g b ha hdelta O L htarget
      (fun w hw => (hball (cQ (ball_subset_closedBall hw))).2)⟩
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
noncomputable section
namespace PoincareMT.q6
private abbrev Plane := Qa ℝ (Fin 2)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sNC
    (q : RiemannianMetric 2 aZ) (p : aZ) :
    ∃ (g : RiemannianMetric 2 aZ) (F : aZ → ℝ),
      Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x v w, g.inner x v w = Real.exp (-2 * F x) * q.inner x v w) ∧
      ∃ (D : _root_.PoincareMT.aO g) (W : aZ → ℝ),
        (∀ x ≠ p, Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ W x) ∧
        (∀ x ≠ p, D.laplacian W x = -D.aF x / 2) ∧
        ∃ (e : Qm Plane aZ) (a : Plane)
          (J : Plane → ℝ),
          a ∈ e.source ∧ e a = p ∧
          ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
          ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          (∀ x ∈ e.source, ∀ v w, g.c7 e x v w = inner ℝ v w) ∧
          Qd ℝ ∞ J e.source ∧
          (∀ x ∈ e.source, x ≠ a → W (e x) = 2 * Real.log ‖x - a‖ + J x) := by
  let : PreconnectedSpace aZ := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num [lQ]) (0 : lQ) 1)
  obtain ⟨Dq⟩ := enN q
  obtain ⟨F, hF, e, a, U, hU, ha, hUs, hap, he, hei, d7⟩ :=
    sND q Dq p
  let g := M36.aHK q (fun y => Real.exp (-2 * F y))
    (M36.be1 hF) (fun _ => Real.exp_pos _)
  obtain ⟨D⟩ := enN g
  let E := e.restr U
  have hEs : E.source = e.source ∩ U := by simp [E, hU.interior_eq]
  have haE : a ∈ E.source := by rw [hEs]; exact ⟨hUs ha, ha⟩
  have hE : ContMDiffOn (𝓡 2) (𝓡 2) ∞ E E.source := by
    exact he.mono (by rw [hEs]; exact inter_subset_left)
  have hEi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ E.symm E.target := by
    exact hei.mono (fun _ hx => hx.1)
  have hEg (x : Plane) (hx : x ∈ E.source) (v w : Plane) :
      g.c7 E x v w = inner ℝ v w :=
    d7 x ((hEs ▸ hx).2) v w
  obtain ⟨V, C, hC, enT, hV, sNE, J, hJ, sNF⟩ :=
    sNG g D E hE hEi hEg a haE
  let f : aZ → ℝ := fun x => -D.aF x / 2 - 2 * C x
  have hf : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    (D.atH.neg.div_const 2).sub (contMDiff_const.mul hC)
  have hRi : Integrable D.aF g.e6 :=
    D.atH.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hCi : Integrable C g.e6 :=
    hC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have aJx : (∫ x, f x ∂g.e6) = 0 := by
    dsimp only [f]
    rw [integral_sub (f := fun x => -D.aF x / 2)
      (g := fun x => 2 * C x) (hRi.neg.div_const 2) (hCi.const_mul 2),
      integral_div, integral_neg, integral_const_mul,
      sNH g D, enT]
    ring
  obtain ⟨A, hA, sNI⟩ := sNJ D f hf aJx
  let W : aZ → ℝ := fun x => A x + 2 * V x
  have hWp (x : aZ) (hx : x ≠ p) :
      Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ W x :=
    hA.contMDiffAt.add (contMDiffAt_const.mul (hV x (by simpa [E, hap] using hx)))
  have sNK (x : aZ) (hx : x ≠ p) :
      D.laplacian W x = -D.aF x / 2 := by
    obtain ⟨oF, -, alb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) x).mem_iff.mp
      (isOpen_compl_singleton.mem_nhds hx)
    let V0 : aZ → ℝ := fun y => oF y * V y
    have hV0 : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ V0 := by
      apply contMDiff_of_tsupport
      intro y hy
      exact oF.contMDiffAt.mul (hV y
        (by simpa [E, hap] using alb (tsupport_mul_subset_left hy)))
    have hVeq : V0 =ᶠ[𝓝 x] V := by
      filter_upwards [oF.eventuallyEq_one] with y hy
      simp [V0, hy]
    have heq : (fun y => A y + 2 * V0 y) =ᶠ[𝓝 x] W := by
      filter_upwards [hVeq] with y hy
      change A y + 2 * V0 y = A y + 2 * V y
      rw [hy]
    rw [← D.aUf heq,
      D.laplacian_add (h := fun y => 2 * V0 y) hA (contMDiff_const.mul hV0),
      D.beZ,
      D.aUf hVeq, sNI x,
      sNE x (by simpa [E, hap] using hx)]
    dsimp [f]
    ring
  refine ⟨g, F, hF, fun _ _ _ => rfl, D, W, hWp, sNK, E, a,
    fun x => A (E x) + 2 * J (x - a), haE, hap, hE, hEi, hEg, ?_, ?_⟩
  · apply contMDiffOn_iff_contDiffOn.mp
    exact (hA.comp_contMDiffOn hE).add
      (contMDiffOn_const.mul ((contMDiff_iff_contDiff.mpr hJ).comp_contMDiffOn
        (contMDiff_id.sub contMDiff_const).contMDiffOn))
  · intro x hx hxa
    change A (E x) + 2 * V (E x) = _
    rw [sNF x hx hxa]
    ring
attribute [-instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sNL
    (g : RiemannianMetric 2 aZ) (D : _root_.PoincareMT.aO g)
    (W : aZ → ℝ)
    (hW : ∀ x ≠ aF6, Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ W x)
    (ab7 : ∀ x ≠ aF6, D.laplacian W x = -D.aF x / 2) :
    ∃ (G : RiemannianMetric 2 Plane) (DG : _root_.PoincareMT.aO G),
      (∀ x, DG.aF x = 0) ∧
      ∀ x v w, G.inner x v w = Real.exp (-2 * W (aeJ x)) *
        g.inner (aeJ x)
          (mfderiv (𝓡 2) (𝓡 2) aeJ x v)
          (mfderiv (𝓡 2) (𝓡 2) aeJ x w) := by
  let Q : RiemannianMetric 2 Plane := RiemannianMetric.Induced.aOU g
    aeJ bds
      (fun x => (fEg x).injective)
  obtain ⟨DQ⟩ := enN Q
  have hp (x : Plane) : aeJ x ≠ aF6 := by
    have h := arU.symm.map_source (show x ∈ arU.target by
      simp [arU])
    simpa [arU, aeJ] using h
  have hW0 : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ (W ∘ aeJ) := fun x =>
    (hW _ (hp x)).comp x bds.contMDiffAt
  let G := M36.aHK Q (fun x => Real.exp (-2 * W (aeJ x)))
    (M36.be1 hW0) (fun _ => Real.exp_pos _)
  obtain ⟨DG⟩ := enN G
  have d7 (x : Plane) (v w : Plane) : Q.inner x v w =
      g.inner (aeJ x)
        (mfderiv (𝓡 2) (𝓡 2) aeJ x v)
        (mfderiv (𝓡 2) (𝓡 2) aeJ x w) := rfl
  have hR (x : Plane) : DQ.aF x = D.aF (aeJ x) := by
    let : Bundle.RiemannianBundle (Qg (𝓡 2) : Plane → Type _) :=
      ⟨Q.toRiemannianMetric⟩
    have hdim : Module.finrank ℝ (Qg (𝓡 2) x) = 2 := by
      change Module.finrank ℝ Plane = 2
      simp [Plane]
    let b := (Q.orthonormalBasis x).reindex (finCongr hdim)
    have hb (i j : Fin 2) : Q.inner x (b i) (b j) = if i = j then 1 else 0 :=
      b.inner_eq_ite i j
    rw [DQ.jhN x b,
      DQ.cqU D bds.contMDiffAt
        (Eventually.of_forall fEg)
        (Eventually.of_forall d7), D.cYp]
    simp only [← d7, hb]
    norm_num
    ring
  have hL (x : Plane) : DQ.laplacian (W ∘ aeJ) x =
      -DQ.aF x / 2 := by
    rw [DQ.b89 D
      bds.contMDiffAt
      (Eventually.of_forall fEg)
      (Eventually.of_forall d7) (hW _ (hp x)), ab7 _ (hp x), hR]
  refine ⟨G, DG, fun x => ?_, fun _ _ _ => rfl⟩
  rw [sNM Q DQ _ hW0 DG, hL]
  ring
theorem sNN
    (p : aZ) (W : aZ → ℝ)
    (hW : ∀ x ≠ p, Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ W x)
    (e : Qm Plane aZ) (a : Plane)
    (ha : a ∈ e.source) (hap : e a = p)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (J : Plane → ℝ) (hJ : Qd ℝ ∞ J e.source)
    (hlog : ∀ x ∈ e.source, x ≠ a → W (e x) = 2 * Real.log ‖x - a‖ + J x) :
    ∃ A : aZ → ℝ, Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ A ∧
      A p = 0 ∧ ∀ x ≠ p, A x = Real.exp (W x) := by
  classical
  let A : aZ → ℝ := fun x => if x = p then 0 else Real.exp (W x)
  let H : Plane → ℝ := fun x => ‖x - a‖ ^ 2 * Real.exp (J x)
  have hAE (x : Plane) (hx : x ∈ e.source) : A (e x) = H x := by
    by_cases hxa : x = a
    · subst x
      simp [A, H, hap]
    · have hxp : e x ≠ p := by
        intro h
        exact hxa (e.injOn hx ha (h.trans hap.symm))
      rw [show A (e x) = Real.exp (W (e x)) by simp [A, hxp], hlog x hx hxa]
      have hn : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      rw [Real.exp_add, show 2 * Real.log ‖x - a‖ =
        Real.log ‖x - a‖ + Real.log ‖x - a‖ by ring,
        Real.exp_add, Real.exp_log hn]
      dsimp [H]
      ring
  refine ⟨A, ?_, by simp [A], fun x hx => by simp [A, hx]⟩
  intro x
  by_cases hxp : x = p
  · subst x
    have hp : p ∈ e.target := hap ▸ e.map_source ha
    have hpa : e.symm p = a := by rw [← hap, e.left_inv ha]
    have hH : ContDiffAt ℝ ∞ H a :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.mul
        ((hJ.contDiffAt (e.open_source.mem_nhds ha)).exp)
    have hH' : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H (e.symm p) := by
      rw [hpa]
      exact contMDiffAt_iff_contDiffAt.mpr hH
    have hs := hH'.comp p
      (hei.contMDiffAt (e.open_target.mem_nhds hp))
    apply hs.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hp] with y hy
    have h := hAE (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at h
    exact h
  · apply (Real.contDiff_exp.contMDiff.contMDiffAt.comp x (hW x hxp)).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hxp] with y hy
    simp [A, show y ≠ p from hy]
theorem sNO
    (g : RiemannianMetric 2 aZ) (G : RiemannianMetric 2 Plane)
    (W A : aZ → ℝ)
    (hW : ∀ x ≠ aF6, Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ W x)
    (hA : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ A) (hA0 : A aF6 = 0)
    (hAe : ∀ x ≠ aF6, A x = Real.exp (W x))
    (hG : ∀ x v w, G.inner x v w = Real.exp (-2 * W (aeJ x)) *
      g.inner (aeJ x)
        (mfderiv (𝓡 2) (𝓡 2) aeJ x v)
        (mfderiv (𝓡 2) (𝓡 2) aeJ x w)) : mC G := by
  have hp (x : Plane) : aeJ x ≠ aF6 := by
    have h := arU.symm.map_source (show x ∈ arU.target by
      simp [arU])
    simpa [arU, aeJ] using h
  let w := W ∘ aeJ
  have hw : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ w := fun x =>
    (hW _ (hp x)).comp x bds.contMDiffAt
  let rho : Plane → ℝ := fun x => -w x
  have jD : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ rho := hw.neg
  have kZ (r : ℝ) : IsCompact (rho ⁻¹' Icc (-r) r) := by
    let K : Set aZ := {y | Real.exp (-r) ≤ A y}
    have hK : IsCompact K := (isClosed_le continuous_const hA.continuous).isCompact
    have hKs : K ⊆ arU.source := by
      intro y hy
      have hn : y ≠ aF6 := by
        intro heq
        subst y
        exact (not_le_of_gt (Real.exp_pos (-r))) (hA0 ▸ hy)
      simpa [arU] using hn
    apply (hK.image_of_continuousOn (arU.continuousOn.mono hKs)).of_isClosed_subset
      (isClosed_Icc.preimage jD.continuous)
    intro x hx
    refine ⟨aeJ x, ?_, ?_⟩
    · change Real.exp (-r) ≤ A (aeJ x)
      rw [hAe _ (hp x)]
      apply Real.exp_le_exp.mpr
      have hb : -W (aeJ x) ≤ r := hx.2
      linarith
    · exact arU.right_inv (by simp [arU])
  obtain ⟨B, hB, hbound⟩ := g.g87 hA
    (HasCompactSupport.of_compactSpace _)
  apply sNP G rho jD kZ
    ⟨B + 1, by positivity⟩ (by change 0 < B + 1; positivity)
  intro x v
  let L := mfderiv (𝓡 2) (𝓡 2) aeJ x
  have hchain : mvfderiv (𝓡 2) A (aeJ x) (L v) =
      fderiv ℝ (A ∘ aeJ) x v := by
    rw [← mvfderiv_comp_apply x (hA.mdifferentiable (by simp) _)
      (bds.mdifferentiable (by simp) _) v,
      mvfderiv, mfderiv_eq_fderiv]
    rfl
  have heq : A ∘ aeJ = fun y => Real.exp (w y) :=
    funext (fun y => hAe _ (hp y))
  have hdw := (contMDiff_iff_contDiff.mp hw).differentiable (by simp) x
  have hd : fderiv ℝ (A ∘ aeJ) x v =
      Real.exp (w x) * fderiv ℝ w x v := by
    rw [heq, hdw.hasFDerivAt.exp.fderiv]
    rfl
  have hn : G.cV x v = Real.exp (-w x) *
      g.cV (aeJ x) (L v) := by
    unfold RiemannianMetric.cV
    rw [hG]
    change Real.sqrt (Real.exp (-2 * w x) * _) = _
    rw [show Real.exp (-2 * w x) = Real.exp (-w x) ^ 2 by
      rw [show -2 * w x = -w x + -w x by ring, Real.exp_add, pow_two],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hb := hbound (aeJ x) (L v)
  rw [hchain, hd, abs_mul, abs_of_pos (Real.exp_pos _)] at hb
  have hc := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-w x)).le
  have he : Real.exp (-w x) * Real.exp (w x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc, he, one_mul] at hc
  have hdR : mvfderiv (𝓡 2) rho x v = -fderiv ℝ w x v := by
    rw [mvfderiv, mfderiv_eq_fderiv]
    change fderiv ℝ (fun y => -w y) x v = _
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) hdw.hasFDerivAt.neg.fderiv
  rw [hdR, abs_neg]
  change _ ≤ (B + 1) * G.cV x v
  calc
    _ ≤ B * G.cV x v := by simpa only [hn, mul_left_comm] using hc
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
theorem sNQ
    (q : RiemannianMetric 2 aZ) :
    ∃ (F : Plane ≃ₘ[ℝ] Plane) (c : Plane → ℝ),
      ContDiff ℝ ∞ c ∧ (∀ x, 0 < c x) ∧
      ∀ x v w, q.c7 aeJ x v w =
        c x * inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  obtain ⟨g, S, hS, hg, D, W, hW, hL, e, a, J, ha, hap, -, hei, -, hJ, hlog⟩ :=
    sNC q aF6
  obtain ⟨G, DG, hflat, hG⟩ := sNL g D W hW hL
  obtain ⟨A, hA, hA0, hAe⟩ :=
    sNN aF6 W hW e a ha hap hei J hJ hlog
  have hc := sNO g G W A hW hA hA0 hAe hG
  obtain ⟨F, hF⟩ := sNR G DG hc hflat
  have hp (x : Plane) : aeJ x ≠ aF6 := by
    have h := arU.symm.map_source (show x ∈ arU.target by
      simp [arU])
    simpa [arU, aeJ] using h
  let c : Plane → ℝ := fun x =>
    Real.exp (2 * (W (aeJ x) + S (aeJ x)))
  have hw : Qh (𝓡 2) 𝓘(ℝ, ℝ) ∞ (W ∘ aeJ) := fun x =>
    (hW _ (hp x)).comp x bds.contMDiffAt
  have hcs : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.mp
    (Real.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul (hw.add (hS.comp bds))))
  refine ⟨F, c, hcs, fun _ => Real.exp_pos _, fun x v w => ?_⟩
  rw [hF, hG, hg]
  have he : c x * (Real.exp (-2 * W (aeJ x)) *
      Real.exp (-2 * S (aeJ x))) = 1 := by
    dsimp only [c]
    rw [← Real.exp_add, ← Real.exp_add,
      show 2 * (W (aeJ x) + S (aeJ x)) +
        (-2 * W (aeJ x) + -2 * S (aeJ x)) = 0 by ring,
      Real.exp_zero]
  change _ = c x * (Real.exp (-2 * W (aeJ x)) *
    (Real.exp (-2 * S (aeJ x)) *
      q.c7 aeJ x v w))
  linear_combination -(q.c7 aeJ x v w) * he
end PoincareMT.q6
end
end
section
noncomputable section
open Set Metric Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zQs
    {J : E2 → E2 × Real} {V : Set E2} (hV : IsOpen V)
    (hVc : sphere (0 : E2) 1 ⊆ V) (hJ : Qd Real ∞ J V)
    (R : Ql (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hRc : R '' sphere (0 : E2) 1 = sphere (0 : E2) 1)
    (hJc : ∀ q ∈ sphere (0 : E2) 1, J q = (R q, 0))
    (hJi : ∀ q ∈ sphere (0 : E2) 1, Injective (fderiv Real J q))
    (hJn : ∀ q ∈ sphere (0 : E2) 1, fderiv Real (fun x => (J x).2) q = 0) :
    ∃ T : Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
      sphere (0 : E2) 1 ⊆ T.source ∧
      T '' sphere (0 : E2) 1 = sphere (0 : E2) 1 ∧
      T.source ⊆ V ∧ ∀ x ∈ T.source, T x = (J x).1 := by
  let k : E2 → E2 := fun x => (J x).1
  have hk : Qd Real ∞ k V := hJ.fst
  have hki (q : E2) (hq : q ∈ sphere (0 : E2) 1) :
      Injective (fderiv Real k q) := by
    have hd := (hJ.contDiffAt (hV.mem_nhds (hVc hq))).differentiableAt (by simp)
    intro u v huv
    apply hJi q hq
    apply Prod.ext
    · change fderiv Real (fun x => (J x).1) q u =
        fderiv Real (fun x => (J x).1) q v at huv
      rw [hd.hasFDerivAt.fst.fderiv] at huv
      exact huv
    · have hn := hJn q hq
      rw [hd.hasFDerivAt.snd.fderiv] at hn
      have hu := congrArg (fun L : E2 →L[Real] Real => L u) hn
      have hv := congrArg (fun L : E2 →L[Real] Real => L v) hn
      exact hu.trans hv.symm
  obtain ⟨k₀, hk₀, _, gOR⟩ := Poincare.acI.Interior.cYK
    (isCompact_sphere (0 : E2) 1) hV hVc hk
  have hlocal (q : E2) (hq : q ∈ sphere (0 : E2) 1) :
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k q := by
    have hi : Injective (fderiv Real k₀ q) := by
      rw [(gOR q hq).fderiv_eq]
      exact hki q hq
    exact (gOp hk₀
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).congr_of_eventuallyEq
        (gOR q hq).symm
  have hkc : EqOn k R (sphere (0 : E2) 1) := fun q hq => congrArg Prod.fst (hJc q hq)
  obtain ⟨n, hn, _, hnk, hns, iI4⟩ := Poincare.c0q
    (isCompact_sphere (0 : E2) 1)
    (show InjOn k (sphere (0 : E2) 1) from fun x hx y hy heq =>
      R.injective ((hkc hx).symm.trans (heq.trans (hkc hy)))) hlocal
  let T : Qf (𝓡 2) (𝓡 2) E2 E2 ∞ :=
    { n.restrOpen V hV with
      contMDiffOn_toFun := hns.mono inter_subset_left
      contMDiffOn_invFun := iI4.mono inter_subset_left }
  refine ⟨T, (fun x hx => ⟨hn hx, hVc hx⟩), ?_, inter_subset_right,
    fun x hx => hnk hx.1⟩
  calc
    T '' sphere (0 : E2) 1 = R '' sphere (0 : E2) 1 :=
      image_congr (fun x hx => (hnk (hn hx)).trans (hkc hx))
    _ = _ := hRc
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qm E2 S2}
def eAA (data : ayn M P p e)
    (H : Ql (𝓡 3) (𝓡 3) E3 E3 ∞) (i : Fin 3) (x : E2) : E3 :=
  data.toalJ.aa7 (efe data H i x)
theorem j8f (data : ayn M P p e)
    (H : Ql (𝓡 3) (𝓡 3) E3 E3 ∞) (i : Fin 3) (x : E2) :
    eAA data H i x =
      data.toalJ.flatten.symm
        (H (data.toalJ.flatten (g (data.aUY i x)))) := by
  simp only [eAA, efe,
    Diffeomorph.apply_symm_apply]
theorem zQt
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Ql (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Ql (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3)
    (D : Qf 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞)
    (hDs : sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ D.source)
    (hDq : ∀ q ∈ sphere (0 : E2) 1,
      D (q, 0) = data.toalJ.aa7 (data.am9 i q))
    (hDn : ∀ z ∈ D.source,
      ‖data.toalJ.aa7.symm (D z)‖ = 1 + z.2) :
    ∃ T : Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
      sphere (0 : E2) 1 ⊆ T.source ∧
      T '' sphere (0 : E2) 1 = sphere (0 : E2) 1 ∧
      T.source ⊆ (data.aUY i).source ∧
      ∀ x ∈ T.source, eAA data H i x ∈ D.target ∧
        T x = (D.symm (eAA data H i x)).1 := by
  let F := efe data H i
  let A := eAA data H i
  let J : E2 → E2 × Real := D.symm ∘ A
  have hF := mvV data hg H i
  have hA : Qd Real ∞ A (data.aUY i).source :=
    (data.toalJ.aa7.contMDiff.comp_contMDiffOn hF.contMDiffOn).contDiffOn
  let V := (data.aUY i).source ∩ A ⁻¹' D.target
  have hV : IsOpen V := hA.continuousOn.isOpen_inter_preimage
    (data.aUY i).open_source D.open_target
  have hJ : Qd Real ∞ J V :=
    (D.contMDiffOn_invFun.comp (hA.contMDiffOn.mono inter_subset_left)
      (fun x hx => hx.2)).contDiffOn
  obtain ⟨R, hRc, hRb, hR⟩ :=
    zNG data hg Φ χ H hH hχ apm ae0 i
  have j8h : R '' sphere (0 : E2) 1 = sphere (0 : E2) 1 := by
    rw [← closedBall_sdiff_ball, image_sdiff (f := (R : E2 → E2)) R.injective, hRc, hRb]
  have hAc (q : E2) (hq : q ∈ sphere (0 : E2) 1) : A q = D (R q, 0) := by
    rw [hDq (R q) (j8h ▸ mem_image_of_mem R hq)]
    have hh := congrArg data.toalJ.flatten.symm (hR q hq)
    simp only [Diffeomorph.symm_apply_apply] at hh
    exact (j8f data H i q).trans hh.symm
  have hVc : sphere (0 : E2) 1 ⊆ V := by
    intro q hq
    refine ⟨data.dGS i (sphere_subset_closedBall hq), ?_⟩
    change A q ∈ D.target
    rw [hAc q hq]
    exact D.map_source (hDs ⟨j8h ▸ mem_image_of_mem R hq, rfl⟩)
  have hJc (q : E2) (hq : q ∈ sphere (0 : E2) 1) : J q = (R q, 0) := by
    change D.symm (A q) = _
    rw [hAc q hq]
    exact D.left_inv (hDs ⟨j8h ▸ mem_image_of_mem R hq, rfl⟩)
  have hJi (q : E2) (hq : q ∈ sphere (0 : E2) 1) :
      Injective (fderiv Real J q) := by
    have hqV := hVc hq
    have cDt := hF.contDiffAt ((data.aUY i).open_source.mem_nhds hqV.1)
    have mvW := hA.contDiffAt ((data.aUY i).open_source.mem_nhds hqV.1)
    have j8i := D.symm.isLocalDiffeomorphAt (𝓡 3) 𝓘(Real, E2 × Real) ∞ hqV.2
    have hAi : Injective (mfderiv (𝓡 2) (𝓡 3) A q) := by
      change Injective (mfderiv (𝓡 2) (𝓡 3)
        (data.toalJ.aa7 ∘ F) q)
      rw [mfderiv_comp q
        (data.toalJ.aa7.contMDiff.mdifferentiable (by simp) _)
        (cDt.contMDiffAt.mdifferentiableAt (by simp))]
      apply (data.toalJ.aa7.mfderivToContinuousLinearEquiv
        (by simp) _).injective.comp
      rw [mfderiv_eq_fderiv]
      exact qye data hg H i hqV.1
    have hi : Injective (mfderiv (𝓡 2) 𝓘(Real, E2 × Real) J q) := by
      rw [show J = D.symm ∘ A from rfl, mfderiv_comp q
        (j8i.mdifferentiableAt (by simp))
        (mvW.contMDiffAt.mdifferentiableAt (by simp))]
      exact (j8i.mfderivToContinuousLinearEquiv (by simp)).injective.comp hAi
    simpa only [mfderiv_eq_fderiv, TangentSpace] using hi
  have zQu (x : E2) (hx : x ∈ V) : (J x).2 = ‖F x‖ - 1 := by
    have hh := hDn (D.symm (A x)) (D.map_target hx.2)
    have hi : D (D.symm (A x)) = A x := D.right_inv hx.2
    rw [hi] at hh
    change ‖data.toalJ.aa7.symm
      (data.toalJ.aa7 (F x))‖ = 1 + (J x).2 at hh
    rw [Diffeomorph.symm_apply_apply] at hh
    linarith
  obtain ⟨r, hr, _, o9, _⟩ :=
    qyf data hg Φ χ H hH hχ apm i
  have hJn (q : E2) (hq : q ∈ sphere (0 : E2) 1) :
      fderiv Real (fun x => (J x).2) q = 0 := by
    have heq : (fun x => (J x).2) =ᶠ[𝓝 q] (fun x => ‖F x‖ - 1) := by
      filter_upwards [hV.mem_nhds (hVc hq)] with x hx
      exact zQu x hx
    rw [heq.fderiv_eq]
    have iJh : q ∈ closedBall (0 : E2) r \ ball 0 1 :=
      ⟨closedBall_subset_closedBall hr.le (sphere_subset_closedBall hq),
        fun hb => (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hq)⟩
    have zQv : F q ≠ 0 := ne_zero_of_mem_unit_sphere ⟨F q, o9 iJh⟩
    apply qyg hr
      (fun x hx => sub_eq_zero.mpr (mem_sphere_zero_iff_norm.mp (o9 hx))) hq
    exact (((contDiffAt_norm Real zQv).comp q
      (hF.contDiffAt ((data.aUY i).open_source.mem_nhds (hVc hq).1))).sub
        contDiffAt_const).differentiableAt (by simp)
  obtain ⟨T, hTc, hTi, hTs, hTk⟩ :=
    zQs hV hVc hJ R j8h hJc hJi hJn
  exact ⟨T, hTc, hTi, fun x hx => (hTs hx).1,
    fun x hx => ⟨(hTs hx).2, hTk x hx⟩⟩
theorem zQo
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Ql (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Ql (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (i : Fin 3) :
    ∃ c : Real, (c = data.ends.adT ∨ c = data.ends.adM) ∧
      ∃ D : Qf 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞,
        sphere (0 : E2) 1 ×ˢ ({0} : Set Real) ⊆ D.source ∧
        (∀ q ∈ sphere (0 : E2) 1,
          D (q, 0) = data.toalJ.aa7 (data.am9 i q)) ∧
        (∀ z ∈ D.source, inner Real (M.v : E3) (D z) = c + ‖z.1‖ - 1 ∧
          ‖data.toalJ.aa7.symm (D z)‖ = 1 + z.2) ∧
        ∃ (T : Qf (𝓡 2) (𝓡 2) E2 E2 ∞) (a : E2 → Real),
          sphere (0 : E2) 1 ⊆ T.source ∧
          T '' sphere (0 : E2) 1 = sphere (0 : E2) 1 ∧
          T.source ⊆ (data.aUY i).source ∧
          Qd Real ∞ a T.target ∧
          EqOn a (fun _ => 0) (sphere (0 : E2) 1) ∧
          (∀ y ∈ T.target, (y, a y) ∈ D.source ∧
            eAA data H i (T.symm y) = D (y, a y)) ∧
          (∀ y ∈ T.target, efe data H i (T.symm y) ∈
            sphere (0 : E3) 1 → a y = 0) ∧
          ∃ V : Set E2, IsOpen V ∧ sphere (0 : E2) 1 ⊆ V ∧ V ⊆ T.target ∧
            (∀ y ∈ V, (y, 0) ∈ D.source) ∧
            ∀ y ∈ V, data.toalJ.flatten (D (y, 0)) ∈
              data.toalJ.aqh → a y = 0 := by
  obtain ⟨c, hc, D, hDs, hDq, _, hDh⟩ := zQw data i
  obtain ⟨T, hTc, hTi, hTs, hT⟩ := zQt
    data hg Φ χ H hH hχ apm ae0 i D hDs hDq (fun z hz => (hDh z hz).2)
  let A := eAA data H i
  let a : E2 → Real := fun y => (D.symm (A (T.symm y))).2
  have hA : Qd Real ∞ A (data.aUY i).source :=
    (data.toalJ.aa7.contMDiff.comp_contMDiffOn
      (mvV data hg H i).contMDiffOn).contDiffOn
  have ha : Qd Real ∞ a T.target := by
    intro y hy
    have mvW := hA.contDiffAt ((data.aUY i).open_source.mem_nhds
      (hTs (T.map_target hy)))
    have zQx := T.contMDiffOn_invFun.contDiffOn.contDiffAt (T.open_target.mem_nhds hy)
    have j8i := D.contMDiffOn_invFun.contDiffOn.contDiffAt
      (D.open_target.mem_nhds (hT _ (T.map_target hy)).1)
    exact ((j8i.comp y (mvW.comp y zQx)).snd).contDiffWithinAt
  have jU (y : E2) (hy : y ∈ T.target) : D.symm (A (T.symm y)) = (y, a y) := by
    apply Prod.ext
    · exact (hT _ (T.map_target hy)).2.symm.trans (T.right_inv hy)
    · rfl
  have r7 (y : E2) (hy : y ∈ T.target) : (y, a y) ∈ D.source ∧
      A (T.symm y) = D (y, a y) := by
    have hs : D.symm (A (T.symm y)) ∈ D.source :=
      D.map_target (hT _ (T.map_target hy)).1
    have hi : D (D.symm (A (T.symm y))) = A (T.symm y) :=
      D.right_inv (hT _ (T.map_target hy)).1
    rw [jU y hy] at hs hi
    exact ⟨hs, hi.symm⟩
  have hzero (y : E2) (hy : y ∈ T.target)
      (aaW : efe data H i (T.symm y) ∈ sphere (0 : E3) 1) :
      a y = 0 := by
    have hh := (hDh (y, a y) (r7 y hy).1).2
    rw [← (r7 y hy).2] at hh
    change ‖data.toalJ.aa7.symm
      (data.toalJ.aa7
        (efe data H i (T.symm y)))‖ = 1 + a y at hh
    rw [Diffeomorph.symm_apply_apply, mem_sphere_zero_iff_norm.mp aaW] at hh
    linarith
  have hac : EqOn a (fun _ => 0) (sphere (0 : E2) 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hTi.symm ▸ hy
    apply hzero _ (T.map_source (hTc hx))
    have hi : T.symm (T x) = x := T.left_inv (hTc hx)
    rw [hi]
    obtain ⟨r, hr, _, o9, _⟩ :=
      qyf data hg Φ χ H hH hχ apm i
    exact o9 ⟨closedBall_subset_closedBall hr.le (sphere_subset_closedBall hx),
      fun hb => (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hx)⟩
  refine ⟨c, hc, D, hDs, hDq, hDh, T, a, hTc, hTi, hTs, ha, hac, r7, hzero, ?_⟩
  let s : S2 → E3 := H ∘ data.toalJ.flatten ∘ g
  let n : E2 → E3 := fun y => data.toalJ.flatten (D (y, 0))
  have hs : Topology.IsEmbedding s := H.toHomeomorph.isEmbedding.comp
    (data.toalJ.flatten.toHomeomorph.isEmbedding.comp
      (M.tree.bhS hg).isEmbedding)
  obtain ⟨U, hU, zQy, hcover⟩ := mu8
    hs (data.aUY i) T.open_source hTs
  have sW := eY1 data Φ χ H hH hχ apm
  have zQz : data.toalJ.aqh ⊆ range s := by
    rw [show range s = H '' (data.toalJ.flatten '' range g) by
      simp only [s, range_comp], ← sW]
    apply image_mono
    rw [data.dGT]
    exact subset_union_left
  let W : Set E2 := T.target ∩ (fun y => (y, (0 : Real))) ⁻¹' D.source
  have hW : IsOpen W := T.open_target.inter
    (D.open_source.preimage (continuous_id.prodMk continuous_const))
  have hn : Qk n W := by
    apply data.toalJ.flatten.toHomeomorph.continuous.comp_continuousOn
    exact D.toOpenPartialHomeomorph.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun y hy => hy.2)
  let V := W ∩ n ⁻¹' U
  have hV : IsOpen V := hn.isOpen_inter_preimage hW hU
  have hVc : sphere (0 : E2) 1 ⊆ V := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hTi.symm ▸ hy
    have hyt : y ∈ T.target := hxy ▸ T.map_source (hTc hx)
    refine ⟨⟨hyt, hDs ⟨hy, rfl⟩⟩, ?_⟩
    have hi : T.symm y = x := hxy ▸ T.left_inv (hTc hx)
    have hg := (r7 y hyt).2
    rw [hac hy, hi] at hg
    have heq : n y = s (data.aUY i x) := by
      change data.toalJ.flatten (D (y, 0)) = _
      rw [← hg]
      change data.toalJ.flatten (eAA data H i x) = _
      rw [j8f]
      exact data.toalJ.flatten.apply_symm_apply _
    change n y ∈ U
    rw [heq]
    exact zQy (mem_image_of_mem (s ∘ data.aUY i) (hTc hx))
  refine ⟨V, hV, hVc, fun y hy => hy.1.1, fun y hy => hy.1.2, ?_⟩
  intro y hy cDs
  obtain ⟨x, hx, hxy⟩ := hcover ⟨zQz cDs, hy.2⟩
  have hAx : A x = D (y, 0) := by
    have hh := congrArg data.toalJ.flatten.symm hxy
    change data.toalJ.flatten.symm
      (H (data.toalJ.flatten (g (data.aUY i x)))) =
        data.toalJ.flatten.symm
          (data.toalJ.flatten (D (y, 0))) at hh
    rw [Diffeomorph.symm_apply_apply] at hh
    exact (j8f data H i x).trans hh
  have hJx : D.symm (A x) = (y, 0) := by
    rw [hAx]
    exact D.left_inv hy.1.2
  have hTx : T x = y := (hT x hx).2.trans (congrArg Prod.fst hJx)
  have hinv : T.symm y = x := hTx ▸ T.left_inv hx
  change (D.symm (A (T.symm y))).2 = 0
  rw [hinv, hJx]
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
open Poincare.Geometry.Euclidean akl.Terminal.Reflection
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def zM6 {f : S2 → E3} {p : S2}
    (s : cvT f p)
    (s' : cvT s.reduction.bjG p)
    (hv : s'.reduction.v = s.reduction.v)
    (hg : s'.leaf =
      arS (mem_sphere_zero_iff_norm.mp s.reduction.v.property) ∘ s.leaf)
    (he : s'.chart = bGL s.chart)
    (data : ahp.ayn s'.reduction s'.path p s'.chart)
    (A : adw.axt (s.reduction.v : E3) s.leaf
      ((fun q => inner Real (s.reduction.v : E3) (s.reduction.D (f q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (s.reduction.v : E3) (s.reduction.D (f y))) q = 0}) s.path.core)
    (hl : A.adT = -data.ends.adM) (hu : A.adM = -data.ends.adT)
    (L : data.ends.a67 ≃ A.a67)
    (adJ : ∀ i, aQL A (L i) = ahp.aQL data.ends i) :
    ayn s.reduction s.path p s.chart := by
  let d := data.toalJ
  let G := iIY s s' hv hg he d A hl hu L
  have hC := qwn s s' hv hg he d A hl hu L adJ
  have dHb := qwp s s' hv hg he d A hl hu L
  have frr := qwo s s' hv hg he d A hl hu L
  have eY0 := qwq s s' hv hg he d A hl hu L
  have hRz : Injective (Rz : E3 → E3) := Rz.injective
  refine {
    toalJ := G
    aUY := data.aUY
    dGS := data.dGS
    dWk := data.dWk
    ezU := data.ezU
    ezV := ?_
    am9 := data.am9
    cvS := data.cvS
    dWl := data.dWl
    eeU := data.eeU
    cir := ?_
    dGT := ?_
    dGU := ?_
    ezW := ?_
    cUq := ?_
    dWm := ?_
    de4 := ?_ }
  · intro i
    exact (data.ezV i).trans (adJ (d.labels i)).symm
  · intro i
    rw [qwx]
    exact data.cir i
  · change G.flatten '' range s.leaf = G.aKX ∪ ⋃ i, G.C i
    rw [qwv, data.dGT,
      image_union, image_iUnion, frr]
    congr 1
    exact iUnion_congr (fun i => (hC i).symm)
  · change G.flatten '' (G.aa7 '' sphere (0 : E3) 1) =
      G.aqh ∪ ⋃ i, G.awq i
    rw [qww, data.dGU,
      image_union, image_iUnion, eY0]
    congr 1
    exact iUnion_congr (fun i => (dHb i).symm)
  · intro i
    change G.C i ∩ G.aKX =
      (G.flatten ∘ s.leaf ∘ data.aUY i) '' sphere (0 : E2) 1
    rw [hC, frr, ← image_inter hRz, data.ezW, image_image]
    apply image_congr
    intro x _
    exact (j7N s s' hv hg he d A hl hu L
      (data.aUY i x)).symm
  · intro i
    change G.awq i ∩ G.aqh =
      (fun x => G.flatten (G.aa7 (data.am9 i x))) '' sphere (0 : E2) 1
    rw [dHb, eY0, ← image_inter hRz, data.cUq, image_image]
    apply image_congr
    intro x _
    exact (j7P s s' hv hg he d A hl hu L
      (data.am9 i x)).symm
  · intro i j hij
    rw [hC, hC]
    exact disjoint_image_of_injective Rz.injective (data.dWm hij)
  · intro i j hij
    rw [dHb, dHb]
    exact disjoint_image_of_injective Rz.injective (data.de4 hij)
end Poincare.Manifold.kG.ahp.a8d
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Poincare.Geometry.Manifold
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private theorem zCs : ContDiff Real ∞ Saddle.toE2 := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).contDiff
private theorem zCt (z : Real) :
    ContDiff Real ∞ (fun x => Saddle.toE3 x z) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  · exact contDiff_const
theorem zCu
    (G : Ql (𝓡 3) (𝓡 3) E3 E3 ∞) (z : Real)
    (β : S1 → E2) (hβ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ β)
    (hmem : ∀ q, Saddle.toE3 (β q) z ∈ G '' sphere (0 : E3) 1) :
    ∃ C : S1 → S2,
      Qh (𝓡 1) (𝓡 2) ∞ C ∧ Injective C ∧
      (∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q)) ∧
      ∀ q, G (C q) = Saddle.toE3 (β q) z := by
  have hsource (q : S1) : G.symm (Saddle.toE3 (β q) z) ∈ sphere (0 : E3) 1 := by
    obtain ⟨x, hx, heq⟩ := hmem q
    rw [← heq, G.symm_apply_apply]
    exact hx
  let C : S1 → S2 := fun q => ⟨G.symm (Saddle.toE3 (β q) z), hsource q⟩
  have hC : Qh (𝓡 1) (𝓡 2) ∞ C :=
    (G.symm.contMDiff.comp ((zCt z).contMDiff.comp hβ.contMDiff)).codRestrict_sphere
      hsource
  let L : S2 → E2 := fun q => Saddle.toE2 (G q)
  have hL : Qh (𝓡 2) (𝓡 2) ∞ L := zCs.contMDiff.comp
    (G.contMDiff.comp (contMDiff_coe_sphere (n := 2)))
  have hLC : L ∘ C = β := by
    funext q
    change Saddle.toE2 (G (G.symm (Saddle.toE3 (β q) z))) = β q
    rw [G.apply_symm_apply]
    ext i
    fin_cases i <;> rfl
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro q r hqr
    apply hβ.isEmbedding.injective
    rw [← hLC]
    exact congrArg L hqr
  · intro q
    have hd := (hβ.isImmersion.isImmersionAt q).drR
      (by simp)
    rw [← hLC, mfderiv_comp q (hL.mdifferentiable (by simp) (C q))
      (hC.mdifferentiable (by simp) q)] at hd
    intro a b hab
    exact hd (congrArg (mfderiv (𝓡 2) (𝓡 2) L (C q)) hab)
  · intro q
    exact G.apply_symm_apply _
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qm E2 S2}
private theorem j6v (q : S2) :
    (q : E3) 0 ^ 2 + (q : E3) 1 ^ 2 + (q : E3) 2 ^ 2 = 1 := by
  have hn := EuclideanSpace.norm_sq_eq (q : E3)
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn.symm
private theorem zCv {q : S2} (hq : Saddle.height q < -1) :
    (q : E3) 0 ≠ 0 := by
  intro hx
  rw [Saddle.bga, hx] at hq
  nlinarith [j6v q, sq_nonneg ((q : E3) 1)]
private theorem zCw {s : Real} (hs : 0 < s) (hsu : s < 1 / 4) :
    (∃ q : S2, Saddle.height q = -1 - s ∧ (q : E3) 0 < 0) ∧
    (∃ q : S2, Saddle.height q = -1 - s ∧ 0 < (q : E3) 0) := by
  let X := Real.sqrt (1 / 2 + s)
  let Y := Real.sqrt (1 / 4 - s)
  have hX : 0 < X := Real.sqrt_pos.mpr (by linarith)
  have mqG : X ^ 2 = 1 / 2 + s := Real.sq_sqrt (by linarith)
  have mqH : Y ^ 2 = 1 / 4 - s := Real.sq_sqrt (by linarith)
  have hmem (σ : Real) (hσ : σ ^ 2 = 1) :
      (WithLp.toLp 2 ![σ * X, Y, -1 / 2] : E3) ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (σ * X) ^ 2 + Y ^ 2 + (-1 / 2 : Real) ^ 2 = 1 ^ 2
    rw [mul_pow, hσ, one_mul, mqG, mqH]
    ring
  constructor
  · refine ⟨⟨WithLp.toLp 2 ![-1 * X, Y, -1 / 2], hmem (-1) (by norm_num)⟩, ?_, ?_⟩
    · rw [Saddle.bga]
      change -1 / 2 - (-1 * X) ^ 2 = -1 - s
      nlinarith
    · change -1 * X < 0
      linarith
  · refine ⟨⟨WithLp.toLp 2 ![1 * X, Y, -1 / 2], hmem 1 (by norm_num)⟩, ?_, ?_⟩
    · rw [Saddle.bga]
      change -1 / 2 - (1 * X) ^ 2 = -1 - s
      nlinarith
    · change 0 < 1 * X
      linarith
private theorem zCx {p q : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    (hq : Saddle.Nested.height q < Saddle.Nested.height p) :
    (q : E3) 2 - (p : E3) 2 ≠ 0 := by
  intro hz
  have hz' : (q : E3) 2 = (p : E3) 2 := sub_eq_zero.mp hz
  obtain ⟨hpy, hpc⟩ := Saddle.Nested.c3K hp
  have hpx : (p : E3) 0 < 0 := by
    by_contra hn
    have hm := mul_nonneg (le_of_not_gt hn) (show 0 ≤ 2 * (p : E3) 2 - 1 by linarith [hpz.1])
    nlinarith [hpz.1]
  have mrt := j6v p
  have mru := j6v q
  rw [hpy] at mrt
  rw [hz'] at mru
  have hqx : (p : E3) 0 ≤ (q : E3) 0 := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hprod := mul_pos (show 0 < (p : E3) 0 - (q : E3) 0 by linarith)
      (show 0 < -((p : E3) 0 + (q : E3) 0) by linarith)
    nlinarith [sq_nonneg ((q : E3) 1)]
  rw [Saddle.Nested.bga, Saddle.Nested.bga, hz', hpy] at hq
  nlinarith
private theorem zCy {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) Saddle.Nested.height p = 0)
    (hpz : (p : E3) 2 ∈ Ioo (3 / 5 : Real) (5 / 8))
    {b : Real} (hb : 1 < b) (hbp : b < Saddle.Nested.height p) :
    (∃ q : S2, Saddle.Nested.height q = b ∧ (q : E3) 2 - (p : E3) 2 < 0) ∧
    (∃ q : S2, Saddle.Nested.height q = b ∧ 0 < (q : E3) 2 - (p : E3) 2) := by
  let H : Real → Real := fun z => 1 + z - z ^ 2 - (3 / 10) * Real.sqrt (1 - z ^ 2)
  have hH : Continuous H := by dsimp [H]; fun_prop
  obtain ⟨hpy, hpc⟩ := Saddle.Nested.c3K hp
  have hpx : (p : E3) 0 < 0 := by
    by_contra hn
    have hm := mul_nonneg (le_of_not_gt hn) (show 0 ≤ 2 * (p : E3) 2 - 1 by linarith [hpz.1])
    nlinarith [hpz.1]
  have mrt := j6v p
  rw [hpy] at mrt
  have hroot : Real.sqrt (1 - (p : E3) 2 ^ 2) = -(p : E3) 0 := by
    rw [show 1 - (p : E3) 2 ^ 2 = (p : E3) 0 ^ 2 by nlinarith,
      Real.sqrt_sq_eq_abs, abs_of_neg hpx]
  have hcenter : H ((p : E3) 2) = Saddle.Nested.height p := by
    rw [Saddle.Nested.bga, hpy]
    dsimp [H]
    rw [hroot]
    nlinarith
  have hleft : H (-1) = -1 := by norm_num [H]
  have hright : H 1 = 1 := by norm_num [H]
  have hpoint (z : Real) (hz : z ∈ Icc (-1 : Real) 1) :
      ∃ q : S2, (q : E3) 2 = z ∧ Saddle.Nested.height q = H z := by
    have hzs : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hr := Real.sq_sqrt hzs
    have hmem : (WithLp.toLp 2 ![-Real.sqrt (1 - z ^ 2), 0, z] : E3) ∈ sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (-Real.sqrt (1 - z ^ 2)) ^ 2 + 0 ^ 2 + z ^ 2 = 1 ^ 2
      nlinarith
    refine ⟨⟨WithLp.toLp 2 ![-Real.sqrt (1 - z ^ 2), 0, z], hmem⟩, rfl, ?_⟩
    rw [Saddle.Nested.bga]
    change z + (-Real.sqrt (1 - z ^ 2)) ^ 2 + 0 ^ 2 + (3 / 10) * -Real.sqrt (1 - z ^ 2) = H z
    dsimp [H]
    nlinarith
  obtain ⟨z₀, hz₀, he₀⟩ := intermediate_value_Icc
    (show (-1 : Real) ≤ (p : E3) 2 by linarith [hpz.1]) hH.continuousOn
    (show b ∈ Icc (H (-1)) (H ((p : E3) 2)) by rw [hleft, hcenter]; exact ⟨by linarith, hbp.le⟩)
  obtain ⟨z₁, hz₁, he₁⟩ := intermediate_value_Icc'
    (show (p : E3) 2 ≤ 1 by linarith [hpz.2]) hH.continuousOn
    (show b ∈ Icc (H 1) (H ((p : E3) 2)) by rw [hright, hcenter]; exact ⟨hb.le, hbp.le⟩)
  obtain ⟨q₀, zCz, hq₀⟩ := hpoint z₀ ⟨hz₀.1, hz₀.2.trans (by linarith [hpz.2])⟩
  obtain ⟨q₁, zCA, hq₁⟩ := hpoint z₁ ⟨(show (-1 : Real) ≤ (p : E3) 2 by linarith [hpz.1]).trans hz₁.1, hz₁.2⟩
  refine ⟨⟨q₀, hq₀.trans he₀, ?_⟩, ⟨q₁, hq₁.trans he₁, ?_⟩⟩
  · rw [zCz]
    have hne : z₀ ≠ (p : E3) 2 := by intro he; rw [he, hcenter] at he₀; linarith
    exact sub_neg.mpr (lt_of_le_of_ne hz₀.2 hne)
  · rw [zCA]
    have hne : z₁ ≠ (p : E3) 2 := by intro he; rw [he, hcenter] at he₁; linarith
    exact sub_pos.mpr (lt_of_le_of_ne hz₁.1 hne.symm)
theorem zCB
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∃ l : S2 → Real, Continuous l ∧
      (∀ q : S2, inner Real (M.v : E3) (d.aa7 q) <
        inner Real (M.v : E3) (g p) → l q ≠ 0) ∧
      ∀ t ∈ Ioc (0 : Real) ε,
        (∃ q : S2, inner Real (M.v : E3) (d.aa7 q) =
          inner Real (M.v : E3) (g p) - t ∧ l q < 0) ∧
        (∃ q : S2, inner Real (M.v : E3) (d.aa7 q) =
          inner Real (M.v : E3) (g p) - t ∧ 0 < l q) := by
  have ju (q : S2) : inner Real (M.v : E3) (d.aa7 q) =
      inner Real (M.v : E3) (g p) + d.scale * (d.model q 2 - d.model (d.ap8 0) 2) :=
    d.bUz _
  rcases d.aqJ with oq | oq
  · refine ⟨d.scale / 8, div_pos d.iO (by norm_num), fun q => (q : E3) 0, by fun_prop, ?_, ?_⟩
    have hc := fq0 d oq zF
    · intro q hq
      have ht := ju q
      rw [oq, hc] at ht
      change inner Real (M.v : E3) (d.aa7 q) =
        inner Real (M.v : E3) (g p) + d.scale * (Saddle.height q - Saddle.height Saddle.bGI) at ht
      rw [Saddle.dWh] at ht
      apply zCv
      nlinarith [d.iO]
    · intro t ht
      have hc := fq0 d oq zF
      have hs : 0 < t / d.scale := div_pos ht.1 d.iO
      have hsu : t / d.scale < 1 / 4 := (div_lt_iff₀ d.iO).mpr (by linarith [ht.2, d.iO])
      have heq (q : S2) (hq : Saddle.height q = -1 - t / d.scale) :
          inner Real (M.v : E3) (d.aa7 q) = inner Real (M.v : E3) (g p) - t := by
        rw [ju, oq, hc]
        change _ + d.scale * (Saddle.height q - Saddle.height Saddle.bGI) = _
        rw [hq, Saddle.dWh]
        field_simp [d.iO.ne']
        ring
      obtain ⟨⟨q₀, hq₀, hs₀⟩, ⟨q₁, hq₁, hs₁⟩⟩ := zCw hs hsu
      exact ⟨⟨q₀, heq q₀ hq₀, hs₀⟩, ⟨q₁, heq q₁ hq₁, hs₁⟩⟩
  · have hc := eeP d zF
    rw [oq] at hc
    have hz := f3b d oq zF
    have hcenter : 1 < Saddle.Nested.height (d.ap8 0) := by
      have sW := qqL d oq zF
      apply lt_of_le_of_ne sW.1
      intro he
      exact Saddle.Nested.mrv _ he.symm hc
    refine ⟨d.scale * (Saddle.Nested.height (d.ap8 0) - 1) / 2,
      div_pos (mul_pos d.iO (sub_pos.mpr hcenter)) (by norm_num),
      fun q => (q : E3) 2 - (d.ap8 0 : E3) 2, by fun_prop, ?_, ?_⟩
    · intro q hq
      have ht := ju q
      apply zCx hc hz
      rw [oq] at ht
      change inner Real (M.v : E3) (d.aa7 q) =
        inner Real (M.v : E3) (g p) + d.scale * (Saddle.Nested.height q - Saddle.Nested.height (d.ap8 0)) at ht
      nlinarith [d.iO]
    · intro t ht
      have hs : 0 < t / d.scale := div_pos ht.1 d.iO
      have hsu : t / d.scale < Saddle.Nested.height (d.ap8 0) - 1 :=
        (div_lt_iff₀ d.iO).mpr (by nlinarith [ht.2, mul_pos d.iO (sub_pos.mpr hcenter)])
      obtain ⟨⟨q₀, hq₀, hs₀⟩, ⟨q₁, hq₁, hs₁⟩⟩ := zCy hc hz
        (b := Saddle.Nested.height (d.ap8 0) - t / d.scale) (by linarith) (by linarith)
      have heq (q : S2) (hq : Saddle.Nested.height q = Saddle.Nested.height (d.ap8 0) - t / d.scale) :
          inner Real (M.v : E3) (d.aa7 q) = inner Real (M.v : E3) (g p) - t := by
        rw [ju, oq]
        change _ + d.scale * (Saddle.Nested.height q - Saddle.Nested.height (d.ap8 0)) = _
        rw [hq]
        field_simp [d.iO.ne']
        ring
      exact ⟨⟨q₀, heq q₀ hq₀, hs₀⟩, ⟨q₁, heq q₁ hq₁, hs₁⟩⟩
theorem zCC
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ C : Fin 2 → S1 → S2,
        (∀ i, Qh (𝓡 1) (𝓡 2) ∞ (C i)) ∧
        (∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (C i) q)) ∧
        Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
        {q : S2 | inner Real (M.v : E3) (d.aa7 q) =
          inner Real (M.v : E3) (g p) - t} = range (C 0) ∪ range (C 1) := by
  obtain ⟨ε, hε, a8Y⟩ := qqR d zF
  refine ⟨ε, hε, ?_⟩
  intro t ht
  obtain ⟨β, hβ, iaL, hcover⟩ := a8Y (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let z := inner Real (M.v : E3) (g p) - t
  let G := d.aa7.trans d.flatten
  have ju (q : S2) : G q 2 = inner Real (M.v : E3) (d.aa7 q) := by
    change d.frame (d.D (d.aa7 q)) 2 = _
    rw [d.bjF, d.brz]
  have hmem (i : Fin 2) (q : S1) : Saddle.toE3 (β i q) z ∈ G '' sphere (0 : E3) 1 := by
    have hq := hcover.subset (mem_iUnion_of_mem i (mem_range_self q))
    obtain ⟨_, ⟨y, hy, rfl⟩, heq⟩ := hq
    refine ⟨y, hy, ?_⟩
    change d.flatten (d.aa7 y) = Saddle.toE3 (β i q) (_ - t)
    simpa only [sub_eq_add_neg] using heq
  choose C hC hCi hCd hlift using fun i => zCu G z (β i) (hβ i) (hmem i)
  have aAt (i : Fin 2) (q : S1) : Saddle.toE2 (G (C i q)) = β i q := by
    rw [hlift]
    ext j
    fin_cases j <;> rfl
  refine ⟨C, hC, hCd, ?_, ?_⟩
  · intro x y hxy
    apply iaL
    change β x.1 x.2 = β y.1 y.2
    rw [← aAt, ← aAt]
    exact congrArg (fun q : S2 => Saddle.toE2 (G q)) hxy
  · ext q
    constructor
    · intro hq
      have a9a : G q 2 = z := (ju q).trans hq
      have aae : G q = Saddle.toE3 (Saddle.toE2 (G q)) z := by
        ext j
        fin_cases j <;> simp_all [Saddle.toE2, Saddle.toE3]
      have hqB : Saddle.toE2 (G q) ∈ d.B (inner Real (M.v : E3) (g p) + -t) := by
        refine ⟨d.aa7 q, ⟨q, q.property, rfl⟩, ?_⟩
        change G q = Saddle.toE3 (Saddle.toE2 (G q)) (_ + -t)
        simpa only [z, sub_eq_add_neg] using aae
      obtain ⟨i, u, hu⟩ := mem_iUnion.mp (hcover.symm.subset hqB)
      have hqu : C i u = q := by
        apply Subtype.ext
        apply G.injective
        change G (C i u) = G q
        rw [hlift, hu, ← aae]
      fin_cases i
      · exact Or.inl ⟨u, hqu⟩
      · exact Or.inr ⟨u, hqu⟩
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact (ju _).symm.trans (congrArg (fun y : E3 => y 2) (hlift 0 u))
      · exact (ju _).symm.trans (congrArg (fun y : E3 => y 2) (hlift 1 u))
private theorem zCD (C : S1 → S2) (hC : Continuous C)
    (l : S2 → Real) (hl : Continuous l) (hne : ∀ q, l (C q) ≠ 0) :
    (∀ q, l (C q) < 0) ∨ (∀ q, 0 < l (C q)) := by
  let : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
  have hconn := isPreconnected_range (hl.comp hC)
  have aqU := isPreconnected_iff_subset_of_disjoint_closed.mp hconn
    (Iic (0 : Real)) (Ici (0 : Real)) isClosed_Iic isClosed_Ici
    (fun x _ => le_total x 0) (by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨q, rfl⟩, hle, hge⟩
      exact hne q (le_antisymm hle hge))
  rcases aqU with hneg | hpos
  · exact Or.inl (fun q => lt_of_le_of_ne (hneg (mem_range_self q)) (hne q))
  · exact Or.inr (fun q => lt_of_le_of_ne (hpos (mem_range_self q)) (hne q).symm)
theorem zCh
    (d : alJ M P p e)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ (C : Fin 2 → S1 → S2) (l : S2 → Real),
        (∀ i, Qh (𝓡 1) (𝓡 2) ∞ (C i)) ∧
        (∀ i, Injective (C i)) ∧
        (∀ i q, Injective (mfderiv (𝓡 1) (𝓡 2) (C i) q)) ∧
        {q : S2 | inner Real (M.v : E3) (d.aa7 q) =
          inner Real (M.v : E3) (g p) - t} = range (C 0) ∪ range (C 1) ∧
        Continuous l ∧
        (∀ q : S2, inner Real (M.v : E3) (d.aa7 q) ≤
          inner Real (M.v : E3) (g p) - t → l q ≠ 0) ∧
        (∀ q, l (C 0 q) < 0) ∧ (∀ q, 0 < l (C 1 q)) := by
  obtain ⟨ε₀, hε₀, a8Y⟩ := zCC d zF
  obtain ⟨ε₁, hε₁, l, hl, hnonzero, aAW⟩ := zCB d zF
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_⟩
  intro t ht
  obtain ⟨C, hC, hCd, hCi, oW⟩ := a8Y t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  obtain ⟨⟨q₀, hq₀, hl₀⟩, ⟨q₁, hq₁, hl₁⟩⟩ := aAW t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hi (i : Fin 2) : Injective (C i) := by
    intro q r hqr
    exact congrArg Prod.snd (hCi (show C (i, q).1 (i, q).2 = C (i, r).1 (i, r).2 from hqr))
  have hzero (q : S2) (hq : inner Real (M.v : E3) (d.aa7 q) ≤
      inner Real (M.v : E3) (g p) - t) : l q ≠ 0 := hnonzero q (by linarith [ht.1])
  have eeK (i : Fin 2) (q : S1) : inner Real (M.v : E3) (d.aa7 (C i q)) =
      inner Real (M.v : E3) (g p) - t := by
    apply oW.superset
    fin_cases i
    · exact Or.inl (mem_range_self q)
    · exact Or.inr (mem_range_self q)
  have hsign (i : Fin 2) := zCD (C i) (hC i).continuous l hl
    (fun q => hzero _ (eeK i q).le)
  have dPn : ¬ ((∀ q, l (C 0 q) < 0) ∧ (∀ q, l (C 1 q) < 0)) := by
    rintro ⟨h₀, h₁⟩
    rcases oW.subset hq₁ with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · linarith [h₀ q]
    · linarith [h₁ q]
  have hnpos : ¬ ((∀ q, 0 < l (C 0 q)) ∧ (∀ q, 0 < l (C 1 q))) := by
    rintro ⟨h₀, h₁⟩
    rcases oW.subset hq₀ with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · linarith [h₀ q]
    · linarith [h₁ q]
  rcases hsign 0 with h₀ | h₀
  · have h₁ := (hsign 1).resolve_left (fun h₁ => dPn ⟨h₀, h₁⟩)
    exact ⟨C, l, hC, hi, hCd, oW, hl, hzero, h₀, h₁⟩
  · have h₁ := (hsign 1).resolve_right (fun h₁ => hnpos ⟨h₀, h₁⟩)
    refine ⟨![C 1, C 0], l, ?_, ?_, ?_, ?_, hl, hzero, h₁, h₀⟩
    · intro i
      fin_cases i <;> exact hC _
    · intro i
      fin_cases i <;> exact hi _
    · intro i q
      fin_cases i <;> exact hCd _ q
    · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, union_comm] using oW
end Poincare.Manifold.kG.akl.Terminal
end
end
