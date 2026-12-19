/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Order.Filter.AtTopBot.Archimedean
import PoincareCore.Part386
import PoincareCore.Part385
import PoincareCore.Part300
import PoincareCore.Part381
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => IsCompact
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ContDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xIB
    (j5 : aaM.{u} 3)
    (bPo : cAx.{u} 3)
    {X : Type u} [Qc X] {time : X → ℝ} {I : mO}
    (G : wN 3 X time I)
    {T start tau L auO l0 V r : ℝ} (x : (G.slices T).Point)
    {K : mO} {C : Type u} [Qc C]
    [Qe (Qa ℝ (Fin 3)) C] [Qf (𝓡 3) ∞ C]
    [T2Space C] [SecondCountableTopology C]
    (B : byh G T x r K C)
    (hcompact : Qh (closure ((G.slices T).abN.ball x r)))
    (bnb : blj G T start x.val)
    (region : dUS G T start x.val bnb)
    (kB : 0 < tau) (exq : tau ≤ T - start) (ecE : tau ≤ auO)
    (aao : r ^ 2 ≤ tau) (htime : T - tau ∈ interior I.domain)
    (hL : 0 ≤ L) (avZ : L < bnb.barrier)
    (aiA : L ≤ 2 * l0 * Real.sqrt tau)
    (A : Set (G.slices (T - tau)).Point) (hA : IsOpen A) (hne : A.Nonempty)
    (z9 : ENNReal.ofReal V ≤
      m7 (G.slices (T - tau)).abN A)
    (arf : ∀ q ∈ closure A, ∃ path : zH G T 0 tau x.val q.val,
      ag5 G path ≤ L) :
    ∃ E : acB G T x.val,
      Nonempty (dBu G T x E auO l0 V r K C B) := by
  generalize hb : Real.sqrt tau = b at *
  have hbpos : 0 < b := hb ▸ Real.sqrt_pos.mpr kB
  have exr : b ^ 2 = tau := by rw [← hb, Real.sq_sqrt kB.le]
  subst tau
  have hmin (q : (G.slices (T - b ^ 2)).Point) (hq : q ∈ closure A) :
      ∃ path : zH G T 0 (b ^ 2) x.val q.val, ajV path := by
    obtain ⟨cQF, dcA⟩ := arf q hq
    have lB : G.e9.rW q.val = T - b ^ 2 := q.property
    have wL : T - G.e9.rW q.val = b ^ 2 := by rw [lB]; ring
    have wD : q.val ∈ region.region := by
      apply (region.l0k q.val).mpr
      refine ⟨?_, ?_⟩
      · rw [lB]
        exact ⟨by linarith, by linarith⟩
      · rw [wL]
        exact ⟨cQF, dcA.trans_lt avZ⟩
    have h := region.minimizing q.val wD
    rwa [wL] at h
  have afT (q : (G.slices (T - b ^ 2)).Point) (hq : q ∈ closure A)
      (path : zH G T 0 (b ^ 2) x.val q.val) (abf : ajV path) :
      ag5 G path ≤ L := by
    obtain ⟨cQF, dcA⟩ := arf q hq
    exact (abf cQF).trans dcA
  obtain ⟨LG⟩ := bPo.conclusion X time I G
  obtain ⟨E⟩ := LG.exponential.family T x.val x.property
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨m0, hm0⟩ := hmin q0 (subset_closure hq0)
  obtain ⟨stable⟩ := Proofs.M15.idk LG E m0 hm0
  have abP (Z : G.Horizontal x.val) (hZ : (Z, b) ∈ E.domain)
      (gIi : E.action Z b ≤ L) : MapsTo (E.gamma Z) (Icc 0 b) bnb.cage := by
    let path := E.path Z b hZ hbpos
    have l0l : ag5 G path < bnb.barrier := by
      rw [← E.bPp Z b hZ hbpos]
      exact gIi.trans_lt avZ
    have htrace := bnb.fYd (b ^ 2) kB exq
      (E.gamma Z b) path l0l
    intro s hs
    have hsq : s ^ 2 ∈ Icc 0 (b ^ 2) :=
      ⟨sq_nonneg s, (sq_le_sq₀ hs.1 hbpos.le).mpr hs.2⟩
    have heq := E.cH8 Z b hZ hbpos (s ^ 2) hsq
    rw [Real.sqrt_sq hs.1] at heq
    rw [← heq]
    exact htrace hsq
  have aag := pLK aXQ.{0}
    j5 LG E hbpos stable q0 htime hA hmin hL afT bnb.fny abP
  have uj (q : (G.slices (T - b ^ 2)).Point) (hq : q ∈ A) :
      aQx G T 0 (b ^ 2) x.val q.val ≤ l0 := by
    obtain ⟨path, abf⟩ := hmin q (subset_closure hq)
    change aMx G T 0 (b ^ 2) x.val q.val / (2 * Real.sqrt (b ^ 2)) ≤ l0
    rw [Real.sqrt_sq hbpos.le, ← k6.dol path abf]
    apply (div_le_iff₀ (by positivity : 0 < 2 * b)).mpr
    exact (afT q (subset_closure hq) path abf).trans (by nlinarith [aiA])
  obtain ⟨W, amu, hWS, fNG, idt⟩ :=
    pLL stable A hA uj z9 aag
  exact ⟨E, ⟨{
    caU := b ^ 2
    fgg := kB
    fgi := ecE
    fNv := aao
    bhj := interior_subset htime
    dBv := hcompact
    stable := stable
    W := W
    W_open := amu
    fgj := hWS
    fNw := fNG
    fgk := idt }⟩⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
open PoincareMT.Proofs.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoD
    {g0 g1 : RiemannianMetric 3 E} (D0 : aO g0) (D1 : aO g1)
    (x : E) (e : E ≃L[ℝ] E)
    (he : ∀ v w : E, g0.inner x (e v) (e w) = inner ℝ v w)
    (hzero : ∀ u v : E, D0.aeZ u v x = 0)
    (oq : D0.curvature x (e (EuclideanSpace.basisFun (Fin 3) ℝ 0))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 1)) (e (EuclideanSpace.basisFun (Fin 3) ℝ 1)) =
        (1 / 2 : ℝ) • e (EuclideanSpace.basisFun (Fin 3) ℝ 0))
    {gamma : ℝ} (kN : 0 ≤ gamma) (cQ : gamma ≤ 1 / 200)
    (aYE : g0.acp (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
      g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) x ≤ gamma)
    (bIo : g0.acp (D0.j7
      (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1))) x ≤ gamma)
    (dUG : g0.acp (D0.j7 (D0.j7
      (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)))) x ≤ gamma) :
    (1 / 4 : ℝ) < D1.jW x
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 0)) (e (EuclideanSpace.basisFun (Fin 3) ℝ 1))
      (e (EuclideanSpace.basisFun (Fin 3) ℝ 0)) (e (EuclideanSpace.basisFun (Fin 3) ℝ 1)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let K := 18 * gamma + 810 * gamma ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let delta : E := D1.curvature x (e (b 0)) (e (b 1)) (e (b 1)) -
    D0.curvature x (e (b 0)) (e (b 1)) (e (b 1))
  have hdelta (i : Fin 3) : |inner ℝ (b i) (e.symm delta)| ≤ K :=
    xpr D0 D1 x e he hzero kN
      (cQ.trans (by norm_num)) aYE bIo dUG 0 1 1 i
  let H : r6 3 E 2 := fun y v =>
    g1.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)
  have hH : vX H := cCk _ _
  have d7 (i : Fin 3) :
      |g1.inner x (e (b i)) (e (b 0)) - inner ℝ (b i) (b 0)| ≤ gamma := by
    have hh := gHo g0 x e he H hH aYE ![i, 0]
    simpa only [H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, he]
      using hh
  have acN (i : Fin 3) :
      |g1.inner x (e (b i)) (e (b 0))| ≤ |inner ℝ (b i) (b 0)| + gamma := by
    have hh := abs_add_le (g1.inner x (e (b i)) (e (b 0)) - inner ℝ (b i) (b 0))
      (inner ℝ (b i) (b 0))
    rw [sub_add_cancel] at hh
    linarith only [hh, d7 i]
  have hrec : (∑ i : Fin 3, inner ℝ (b i) (e.symm delta) • e (b i)) = delta := by
    calc
      _ = e (∑ i : Fin 3, inner ℝ (b i) (e.symm delta) • b i) := by
        simp only [map_sum, map_smul]
      _ = e (e.symm delta) := congrArg e (b.sum_repr' (e.symm delta))
      _ = delta := e.apply_symm_apply delta
  have jvq : g1.inner x delta (e (b 0)) =
      ∑ i : Fin 3, inner ℝ (b i) (e.symm delta) * g1.inner x (e (b i)) (e (b 0)) := by
    conv_lhs => rw [← hrec]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hpair : |g1.inner x delta (e (b 0))| ≤ (1 + 3 * gamma) * K := by
    rw [jvq]
    calc
      _ ≤ ∑ i : Fin 3,
          |inner ℝ (b i) (e.symm delta) * g1.inner x (e (b i)) (e (b 0))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, K * (|inner ℝ (b i) (b 0)| + gamma) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hdelta i) (acN i) (abs_nonneg _) hK
      _ = _ := by
        simp [b.inner_eq_ite, Fin.sum_univ_succ]
        ring
  have hdiag : |g1.inner x (e (b 0)) (e (b 0)) - 1| ≤ gamma := by
    simpa only [b.inner_eq_ite, ite_true] using d7 0
  have hR : D1.curvature x (e (b 0)) (e (b 1)) (e (b 1)) =
      delta + (1 / 2 : ℝ) • e (b 0) := by
    dsimp only [delta]
    rw [← oq]
    exact (sub_add_cancel _ _).symm
  have yJ : D1.jW x (e (b 0)) (e (b 1)) (e (b 0)) (e (b 1)) - 1 / 2 =
      g1.inner x delta (e (b 0)) + (1 / 2 : ℝ) * (g1.inner x (e (b 0)) (e (b 0)) - 1) := by
    rw [aO.jW, hR]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have habs : |D1.jW x (e (b 0)) (e (b 1)) (e (b 0)) (e (b 1)) - 1 / 2| ≤
      (1 + 3 * gamma) * K + gamma / 2 := by
    rw [yJ]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hd := mul_le_mul_of_nonneg_left hdiag (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [hpair, hd]
  have hn : (1 + 3 * gamma) * K + gamma / 2 < 1 / 4 := by
    dsimp only [K]
    calc
      _ ≤ (1 + 3 * (1 / 200 : ℝ)) *
          (18 * (1 / 200) + 810 * (1 / 200) ^ 2) + (1 / 200) / 2 := by gcongr
      _ < _ := by norm_num
  have hlo := (abs_le.mp habs).1
  change (1 / 4 : ℝ) < D1.jW x (e (b 0)) (e (b 1)) (e (b 0)) (e (b 1))
  linarith only [hlo, hn]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
private theorem pGI
    (P : avd.{u} 3)
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {I : mO} (G : bY 3 M I.domain)
    {b Q τ : ℝ} (hτ : 0 < τ) (hQ : 0 < Q)
    (hI : I.domain = Icc (b - τ / Q) b) :
    ∃ F : bY 3 M (Icc (-τ) 0),
      ∀ (s : ℝ), s ∈ Icc (-τ) 0 → ∀ x : M,
        (∀ v w : Qd (𝓡 3) x,
          (F.metric s).inner x v w = Q * (G.metric (b + s / Q)).inner x v w) ∧
        (F.connection s).aF x =
          (G.connection (b + s / Q)).aF x / Q ∧
        (F.connection s).iQ x =
          (G.connection (b + s / Q)).iQ x / Q := by
  obtain ⟨R⟩ := P.a4h M I G Q hQ b
  have hdomain : (alD Q hQ b I).domain = Icc (-τ) 0 := by
    change (bLZ Q hQ b) '' I.domain = _
    rw [hI, OrderIso.image_Icc]
    have hleft : afw Q b (b - τ / Q) = -τ := by
      dsimp only [afw]
      field_simp
      ring
    simp only [oOk]
    rw [hleft]
    simp only [afw, sub_self, mul_zero]
  have hsub : Icc (-τ) 0 ⊆ (alD Q hQ b I).domain := by
    rw [hdomain]
  let F : bY 3 M (Icc (-τ) 0) := {
    metric := R.flow.metric
    connection := R.flow.connection
    interval := ordConnected_Icc
    nontrivial := ⟨-τ, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩
    smooth := R.flow.smooth.mono (prod_mono hsub Subset.rfl)
    equation := fun t ht x v w => (R.flow.equation t (hsub ht) x v w).mono hsub }
  refine ⟨F, ?_⟩
  intro s _hs x
  refine ⟨R.ahN s x, ?_, ?_⟩
  · simpa only [am6, Diffeomorph.coe_refl, id_eq] using
      M13.bgV _ _ (Diffeomorph.refl (𝓡 3) M ∞)
        Q hQ (R.bkE s) (G.connection _) (R.flow.connection s) x
  · simpa only [am6, Diffeomorph.coe_refl, id_eq] using
      M13.b4W _ _ (Diffeomorph.refl (𝓡 3) M ∞)
        Q hQ (R.bkE s) (G.connection _) (R.flow.connection s) x
theorem lWT
    (P : alX.{u}) {S : kW.{u}}
    {C : l5.{u}} {b Q τ : ℝ} (hτ : 0 < τ)
    (U : TopologicalSpace.Opens C.carrier) (hne : (U : Set C.carrier).Nonempty)
    (e : rJ S C b Q (Icc (-τ) 0) U) :
    ∃ F : bY 3 U (Icc (-τ) 0),
      ∀ (s : ℝ) (hs : s ∈ Icc (-τ) 0) (x : U),
        (∀ v w : Qd (𝓡 3) x,
          (F.metric s).inner x v w = e.abL s hs x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
        (F.connection s).aF x =
          (S.connection (b + s / Q)).aF (e.forward s hs x.val) / Q ∧
        (F.connection s).iQ x =
          (S.connection (b + s / Q)).iQ (e.forward s hs x.val) / Q := by
  have ha : -τ / Q < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hτ) e.iO
  have hmem : MapsTo (fun r : ℝ => Q * r) (Icc (-τ / Q) 0) (Icc (-τ) 0) := by
    intro r hr
    exact ⟨by simpa only [mul_comm] using (div_le_iff₀ e.iO).mp hr.1,
      mul_nonpos_of_nonneg_of_nonpos e.iO.le hr.2⟩
  have hmono : StrictMonoOn (fun r : ℝ => Q * r) (Icc (-τ / Q) 0) :=
    fun _ _ _ _ hrs => mul_lt_mul_of_pos_left hrs e.iO
  have lB : ∀ r ∈ Icc (-τ / Q) 0, b + r / 1 = b + (Q * r) / Q := by
    intro r _hr
    simp only [div_one, mul_div_cancel_left₀ r e.iO.ne']
  let E := Proofs.je.bm9 e (by norm_num : (0 : ℝ) < 1)
    ordConnected_Icc (fun r : ℝ => Q * r) hmem hmono lB
  obtain ⟨G, hG⟩ := aKp.jSM P ha U hne E
  let I : mO := {
    domain := Icc (b + (-τ / Q)) b
    ordConnected := G.interval
    nontrivial := G.nontrivial }
  have hI : I.domain = Icc (b - τ / Q) b := by
    simp only [I, neg_div, sub_eq_add_neg]
  obtain ⟨F, hF⟩ := pGI P.m13 (I := I) G hτ e.iO hI
  refine ⟨F, ?_⟩
  intro s hs x
  have hu : s / Q ∈ Icc (-τ / Q) 0 :=
    ⟨div_le_div_of_nonneg_right hs.1 e.iO.le,
      div_nonpos_of_nonpos_of_nonneg hs.2 e.iO.le⟩
  have u7 : Q * (s / Q) = s := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ s e.iO.ne']
  have htime : b + (s / Q) / 1 = b + s / Q := by simp only [div_one]
  have bDo :
      (⟨b + (s / Q) / 1, fun y : U => E.forward (s / Q) hu y.val⟩ :
        (t : ℝ) × (U → (S.slice t).carrier)) =
        ⟨b + s / Q, fun y : U => e.forward s hs y.val⟩ := by
    apply Sigma.ext htime
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    have hf := Proofs.je.bo7 e
      (by norm_num : (0 : ℝ) < 1) ordConnected_Icc
      (fun r : ℝ => Q * r) hmem hmono lB (s / Q) hu y.val
    have heq : ∀ r (hr : r ∈ Icc (-τ) 0), r = s →
        HEq (e.forward r hr y.val) (e.forward s hs y.val) := by
      intro r hr hrs
      subst r
      rfl
    exact hf.trans (heq _ _ u7)
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    have hm := congrArg (fun p : (t : ℝ) × (U → (S.slice t).carrier) =>
      (S.metric p.1).inner (p.2 x)
        (mfderiv (𝓡 3) (𝓡 3) p.2 x v) (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
    have aar := ((hG (s / Q) hu x).1 v w).symm.trans hm
    simp only [div_one] at aar
    rw [(hF s hs x).1 v w, aar]
    have hf := (e.aa6 s hs x.val x.property).contMDiffAt
      (U.isOpen.mem_nhds x.property)
    have hd := mfderiv_comp x (hf.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) x |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (fun y : U => e.forward s hs y.val) x = _ at hd
    rw [hd]
    rfl
  · have hr := congrArg (fun p : (t : ℝ) × (U → (S.slice t).carrier) =>
      (S.connection p.1).aF (p.2 x)) bDo
    have aar := (hG (s / Q) hu x).2.1.trans hr
    have yA := (congrArg (fun t => (G.connection t).aF x) htime).symm.trans
      aar
    exact ((hF s hs x).2.1).trans (congrArg (fun z : ℝ => z / Q) yA)
  · have hr := congrArg (fun p : (t : ℝ) × (U → (S.slice t).carrier) =>
      (S.connection p.1).iQ (p.2 x)) bDo
    have aar := (hG (s / Q) hu x).2.2.trans hr
    have yA := (congrArg (fun t => (G.connection t).iQ x) htime).symm.trans
      aar
    exact ((hF s hs x).2.2).trans (congrArg (fun z : ℝ => z / Q) yA)
theorem lWB
    (P : alX.{u}) {G : uO.{u}}
    {C : l5.{u}} {b Q τ : ℝ} (hτ : 0 < τ)
    (U : TopologicalSpace.Opens C.carrier) (hne : (U : Set C.carrier).Nonempty)
    (e : abI G C b Q (Icc (-τ) 0) U) :
    ∃ F : bY 3 U (Icc (-τ) 0),
      ∀ (s : ℝ) (hs : s ∈ Icc (-τ) 0) (x : U),
        (∀ v w : Qd (𝓡 3) x,
          (F.metric s).inner x v w = e.abL s hs x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) ∧
        (F.connection s).aF x =
          (G.connection (b + s / Q)).aF (e.forward s hs x.val) / Q ∧
        (F.connection s).iQ x =
          (G.connection (b + s / Q)).iQ (e.forward s hs x.val) / Q := by
  have htime (s : ℝ) (hs : s ∈ Icc (-τ) 0) : b + s / Q ∈ G.interval :=
    (G.aXf _).mp ⟨e.forward s hs hne.choose⟩
  let J : mO := {
    domain := Icc (-τ) 0
    ordConnected := ordConnected_Icc
    nontrivial := ⟨-τ, ⟨le_rfl, by linarith⟩, 0, ⟨by linarith, le_rfl⟩, by linarith⟩ }
  let I := Proofs.M12.ap5 b Q e.iO J
  have hI : I.domain ⊆ G.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact htime s hs
  obtain ⟨geometry⟩ := Proofs.M12.eO2 G P.m11 P.m12
  let R := geometry.realization
  let metric := Proofs.M12.eO3 R e hI
  let gauges := P.m12.gauges G.point Sigma.fst (Proofs.M12.dBz G)
    R.e9 R.slices R.oZ R.jN geometry.wC
  obtain ⟨ordinary⟩ := gauges.gxi U I
    (Proofs.M12.clZ R e hI) metric (fun p _hp => geometry.equation p)
  have hdomain : I.domain = Icc (b - τ / Q) b := by
    change (bLZ Q e.iO b).symm '' Icc (-τ) 0 = _
    rw [OrderIso.image_Icc]
    simp only [xtk, am6, zero_div,
      add_zero, neg_div, sub_eq_add_neg]
  obtain ⟨F, hF⟩ := pGI P.m13 ordinary.flow hτ e.iO hdomain
  have hm (s : ℝ) (hs : s ∈ Icc (-τ) 0) (x : U) (v w : Qd (𝓡 3) x) :
      (F.metric s).inner x v w = e.abL s hs x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
    have z8 := Proofs.M12.eO4 R e hI metric ⟨s, hs⟩
      (geometry.ag2 (b + s / Q)) x v w
    rw [(hF s hs x).1 v w, ordinary.ahN, z8]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ e.iO.ne']
  refine ⟨F, ?_⟩
  intro s hs x
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => e.forward s hs y.val) := by
    intro y
    exact ((e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)).comp y (contMDiff_subtype_val (n := ∞) y)
  have ace (y : U) (v w : Qd (𝓡 3) y) :
      (F.metric s).inner y v w = Q * (G.metric (b + s / Q)).inner
        (e.forward s hs y.val)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
        (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) := by
    rw [hm s hs y v w]
    have yI := (e.aa6 s hs y.val y.property).contMDiffAt
      (U.isOpen.mem_nhds y.property)
    have hd := mfderiv_comp y (yI.mdifferentiableAt (by simp))
      (contMDiff_subtype_val (n := ∞) y |>.mdifferentiableAt (by simp))
    change mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y = _ at hd
    rw [hd]
    rfl
  refine ⟨hm s hs x, ?_, ?_⟩
  · exact (F.connection s).dEn
      (G.connection (b + s / Q)) e.iO isOpen_univ hf.contMDiffOn
      (fun y _hy v w => ace y v w) (mem_univ x)
  · exact (F.connection s).gFa
      (G.connection (b + s / Q)) e.iO isOpen_univ hf.contMDiffOn
      (fun y _hy v w => ace y v w) (mem_univ x)
end PoincareMT.je
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ydU
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r (fun p =>
      vh N.azh
        (chartAt (Qa ℝ (Fin 2)) q) p i j -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j)
        (0, s) (fun k => oK (a k))| ≤
      (if r = 0 then 2 else if r = 1 then 3 else 6) * N.epsilon := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let E := fun p => vh N.azh c p i j -
    ab6 0 c p i j
  have hN : Qk ℝ ∞ (fun p =>
      vh N.azh c p i j) (0, s) := by
    apply (N.esV.1 q i j).contDiffAt
    rw [bfL]
    exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
  have hE : Qk ℝ ∞ E (0, s) :=
    hN.sub (a22 0 q i j).contDiffAt
  change |iteratedFDeriv ℝ r E (0, s) _| ≤ _
  interval_cases r
  · simp only [iteratedFDeriv_zero_apply, ite_true]
    exact N.pW1 q hs ![i, j]
  · simp only [iteratedFDeriv_one_apply, show ¬(1 : ℕ) = 0 by decide, ite_false, ite_true]
    dsimp only [E]
    rw [fderiv_fun_sub (hN.differentiableAt (by simp))
      ((a22 0 q i j).differentiable (by simp) (0, s)),
      esW, sub_zero]
    exact N.ydO q hs (a 0) i j
  · simp only [iteratedFDeriv_two_apply, show ¬(2 : ℕ) = 0 by decide,
      show ¬(2 : ℕ) = 1 by decide, ite_false]
    have h := N.ydQ q hs
      ![a 0, a 1, i, j]
    change |fderiv ℝ (fun p => fderiv ℝ E p (oK (a 1)))
      (0, s) (oK (a 0))| ≤ 6 * N.epsilon at h
    have hEd := (hE.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [fderiv_clm_apply hEd (differentiableAt_const _)] at h
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using h
theorem ydV
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r (fun x =>
      N.bv2 q s x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) 0
        (fun k => afE (a k))| ≤
      (if r = 0 then 2 else if r = 1 then 3 else 6) * N.epsilon := by
  let T := (RiemannianMetric.alu 2).symm
  let E := fun p => vh N.azh
    (chartAt (Qa ℝ (Fin 2)) q) p i j -
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j
  have heq : (fun x => E ((0, s) + T x)) =ᶠ[𝓝 0]
      (fun x => N.bv2 q s x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) := by
    filter_upwards [N.jLj q hs i j]
      with x hx
    dsimp only [E, T]
    rw [hx, eSB q s]
  rw [← (heq.iteratedFDeriv ℝ r).self_of_nhds]
  have h := congrArg (fun L => L (fun k => afE (a k)))
    (Poincare.Analysis.Calculus.hhY
      T (fun p => E ((0, s) + p)) r 0)
  simp only [map_zero, iteratedFDeriv_comp_add_left, add_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    T, fkl, Function.comp_def] at h
  rw [h]
  exact N.ydU q hs r hr i j a
theorem ydT
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3)))
    (heq : h.jd =ᶠ[𝓝 0] N.bv2 q s)
    (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) (a : Fin r → Fin 3) :
    |iteratedFDeriv ℝ r (fun x => h.inner x
          (afE i) (afE j) -
        aPd.inner x
          (afE i) (afE j)) 0
        (fun k => afE (a k))| ≤
      (if r = 0 then 2 else if r = 1 then 3 else 6) * N.epsilon := by
  have nQ : (fun x => h.inner x (afE i)
      (afE j) -
        aPd.inner x (afE i)
          (afE j)) =ᶠ[𝓝 0]
      (fun x => N.bv2 q s x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) := by
    filter_upwards [heq] with x hx
    change h.jd x _ _ - _ = _
    rw [hx, iop]
  rw [(nQ.iteratedFDeriv ℝ r).self_of_nhds]
  exact N.ydV q hs r hr i j a
end PoincareMT.d9
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
open abq aho.byV
variable {n : ℕ} {g h : RiemannianMetric n (Qa ℝ (Fin n))}
theorem yeO
    (g h : RiemannianMetric n (Qa ℝ (Fin n)))
    (x a b u v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => chY g h z ![u, v]) y b) x a =
      fderiv ℝ (fderiv ℝ h.jd) x a b u v -
        fderiv ℝ (fderiv ℝ g.jd) x a b u v := by
  have hsm (g' : RiemannianMetric n (Qa ℝ (Fin n))) :
      Qk ℝ ∞ (fun y => g'.inner y u v) x :=
    ((g'.afL x).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  have hE : Qk ℝ ∞ (fun z => chY g h z ![u, v]) x :=
    (hsm h).sub (hsm g)
  have hs : fderiv ℝ (fun y => fderiv ℝ
      (fun z => chY g h z ![u, v]) y b) x a =
      iteratedFDeriv ℝ 2 (fun z => chY g h z ![u, v]) x ![a, b] := by
    rw [fderiv_clm_apply ((hE.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (differentiableAt_const _)]
    simp [iteratedFDeriv_two_apply]
  rw [hs]
  have he := congrArg (fun L => L ![a, b])
    (fun_iteratedFDeriv_sub_apply
      ((hsm h).of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
      ((hsm g).of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞)))
  change iteratedFDeriv ℝ 2 (fun z => chY g h z ![u, v]) x ![a, b] =
    iteratedFDeriv ℝ 2 (fun z => h.inner z u v) x ![a, b] -
      iteratedFDeriv ℝ 2 (fun z => g.inner z u v) x ![a, b] at he
  rw [he, l75, l75]
theorem yeP
    (Dg : aO g) (Dh : aO h)
    (x u b v c : EuclideanSpace ℝ (Fin n))
    (hzero : aaZ g.jd x = 0) :
    let H := chY g h
    let C := fun a b u v =>
      Dg.j7 (Dg.j7 H) x ![a, b, u, v]
    Dh.jW x u b v c - Dg.jW x u b v c =
      (2⁻¹ : ℝ) * (C u c b v - C u v b c - C b c u v + C b v u c) +
      (2⁻¹ : ℝ) * (H x ![Dg.curvature x u b c, v] - H x ![Dg.curvature x u b v, c]) +
      (h.inner x (Dh.aeZ u c x) (Dh.aeZ b v x) -
        h.inner x (Dh.aeZ b c x) (Dh.aeZ u v x)) := by
  have hconn (a b : EuclideanSpace ℝ (Fin n)) : Dg.aeZ a b x = 0 := by
    rw [aeZ, Dg.bbL]
    change aaZ g.jd x a b = 0
    simp only [hzero, zero_apply]
  have c9v := Dg.yeQ
    (izA g h) x u b v c hzero
  dsimp only at c9v ⊢
  simp only [yeO] at c9v
  rw [Dh.l8m,
    Dg.l8m]
  simp only [hconn, map_zero, sub_zero, add_zero]
  linarith
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.M51.a0S
open auj
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F₀ : kW.{u}} {k : ℕ}
  (Q : a0S S N C F₀ k)
theorem pny (t : ℝ) (ht : 0 ≤ t) :
    ∃ n, ∃ j : Fin ((aFf S N C (k + n)).i + 1),
      t ∈ abg (Q.observation n) ∩ auk j.val := by
  obtain ⟨n, hn, hH⟩ := Q.pnh (bJl t) t
  have hj : bJl t < (aFf S N C (k + n)).i + 1 := by
    rw [bv6]
    omega
  exact ⟨n, ⟨bJl t, hj⟩, ⟨ht, hH⟩, pm9 ht⟩
theorem wDo
    (H13 : avd.{u} 3)
    (G : kW.{u})
    (E : ∀ n, aC8 (Q.flow n))
    (hE : ∀ n, (E n).extended = G) : evO G := by
  intro t ht x hx
  obtain ⟨n, j, hentry⟩ := Q.pny t (G.ao7 ht)
  have hj : j.val ≤ (aFf S N C (k + n)).i := Nat.le_of_lt_succ j.isLt
  have hJ : abg (Q.observation n) ∩ auk j.val ⊆
      (Q.flow n).vO := fun _ hs => (Q.observation n).adn hs.1
  have ae8 := (E n).lJZ H13 hJ ((Q.b15 n).canonical j hj)
  rw [hE n] at ae8
  have hr : G.parameters.r t = (aFf S N C (k + n)).r j := by
    rw [← hE n, (E n).a1T]
    exact (Q.b15 n).dD5 j hj t hentry
  rw [hr] at hx
  exact ae8 t hentry ht x hx
theorem wDp
    (H13 : avd.{u} 3)
    (G : kW.{u})
    (E : ∀ n, aC8 (Q.flow n))
    (hE : ∀ n, (E n).extended = G) : evP G := by
  intro t ht x mo r hr byH cylinder yP acn
  obtain ⟨n, j, hentry⟩ := Q.pny t (G.ao7 ht)
  have hj : j.val ≤ (aFf S N C (k + n)).i := Nat.le_of_lt_succ j.isLt
  have hJ : abg (Q.observation n) ∩ auk j.val ⊆
      (Q.flow n).vO := fun _ hs => (Q.observation n).adn hs.1
  have aUG :=
    (E n).lJ0 H13 hJ ((Q.b15 n).asd j hj)
  rw [hE n] at aUG
  have aaS : G.parameters.kappa t = (aFf S N C (k + n)).kappa j := by
    rw [← hE n, (E n).a1T]
    exact (Q.b15 n).dD6 j hj t hentry
  rw [aaS]
  exact aUG t hentry ht x mo r hr byH cylinder yP acn
theorem wDq
    (H13 : avd.{u} 3)
    (G : kW.{u})
    (E : ∀ n, aC8 (Q.flow n))
    (hE : ∀ n, (E n).extended = G) :
    evO G ∧ evP G :=
  ⟨Q.wDo H13 G E hE, Q.wDp H13 G E hE⟩
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M51.a0S
variable {S : afB.{u}}
  {N : aKm S}
  {C : a0R S N}
  {F0 : kW.{u}} {k : Nat}
  (Q : a0S S N C F0 k)
noncomputable def b16 (n m : Nat) (hnm : n <= m) :
    aC8 (Q.flow n) :=
  bk2.between Q.flow Q.step Q.step_eq n m hnm
theorem b6H (n m : Nat) (hnm : n <= m) :
    (Q.b16 n m hnm).extended = Q.flow m :=
  bk2.gEs Q.flow Q.step Q.step_eq n m hnm
theorem eTq (n m : Nat) (hnm : n <= m) {t : Real}
    (ht : t ∈ (Q.flow n).vO) : t ∈ (Q.flow m).vO :=
  bk2.lKn Q.flow Q.step Q.step_eq n m hnm ht
noncomputable def bk4 (n m : Nat) (hnm : n <= m) (t : Real)
    (ht : t ∈ (Q.flow n).vO) :
    Diffeomorph (𝓡 3) (𝓡 3) ((Q.flow n).slice t).carrier
      ((Q.flow m).slice t).carrier ∞ :=
  bk2.gEt Q.flow Q.step Q.step_eq n m hnm t ht
theorem wDO (n : Nat) (t : Real)
    (ht : t ∈ (Q.flow n).vO) :
    Q.bk4 n n le_rfl t ht =
      Diffeomorph.refl (𝓡 3) ((Q.flow n).slice t).carrier ∞ := by
  simp only [bk4, bk2.gEt,
    bk2.wDP]
  rfl
theorem pnH (n m q : Nat) (hnm : n <= m) (hmq : m <= q)
    (t : Real) (ht : t ∈ (Q.flow n).vO)
    (x : ((Q.flow n).slice t).carrier) :
    Q.bk4 n q (hnm.trans hmq) t ht x =
      Q.bk4 m q hmq t (Q.eTq n m hnm ht)
        (Q.bk4 n m hnm t ht x) := by
  exact congrArg (fun e => e x)
    (bk2.wDQ Q.flow Q.step Q.step_eq
      n m q hnm hmq t ht)
noncomputable def compare (n m : Nat) (t : Real)
    (hn : t ∈ (Q.flow n).vO) (hm : t ∈ (Q.flow m).vO) :
    Diffeomorph (𝓡 3) (𝓡 3) ((Q.flow n).slice t).carrier
      ((Q.flow m).slice t).carrier ∞ :=
  (Q.bk4 n (max n m) (le_max_left _ _) t hn).trans
    (Q.bk4 m (max n m) (le_max_right _ _) t hm).symm
theorem eTr (n m q : Nat) (hnq : n <= q) (hmq : m <= q)
    (t : Real) (hn : t ∈ (Q.flow n).vO)
    (hm : t ∈ (Q.flow m).vO) (x : ((Q.flow n).slice t).carrier) :
    Q.bk4 m q hmq t hm (Q.compare n m t hn hm x) =
      Q.bk4 n q hnq t hn x := by
  have hpq : max n m <= q := max_le hnq hmq
  rw [Q.pnH m (max n m) q (le_max_right _ _) hpq t hm,
    Q.pnH n (max n m) q (le_max_left _ _) hpq t hn]
  simp only [compare, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.apply_symm_apply]
theorem wDE (n m l : Nat) (t : Real)
    (hn : t ∈ (Q.flow n).vO) (hm : t ∈ (Q.flow m).vO)
    (hl : t ∈ (Q.flow l).vO) (x : ((Q.flow n).slice t).carrier) :
    Q.compare m l t hm hl (Q.compare n m t hn hm x) =
      Q.compare n l t hn hl x := by
  let q := max n (max m l)
  have hnq : n <= q := le_max_left _ _
  have hmq : m <= q := (le_max_left m l).trans (le_max_right _ _)
  have hlq : l <= q := (le_max_right m l).trans (le_max_right _ _)
  apply (Q.bk4 l q hlq t hl).injective
  change Q.bk4 l q hlq t hl (Q.compare m l t hm hl
    (Q.compare n m t hn hm x)) =
      Q.bk4 l q hlq t hl (Q.compare n l t hn hl x)
  rw [Q.eTr m l q hmq hlq t hm hl,
    Q.eTr n m q hnq hmq t hn hm,
    Q.eTr n l q hnq hlq t hn hl]
theorem wDD (n m : Nat) (hnm : n <= m) (t : Real)
    (hn : t ∈ (Q.flow n).vO) (hm : t ∈ (Q.flow m).vO)
    (x : ((Q.flow n).slice t).carrier) :
    Q.compare n m t hn hm x = Q.bk4 n m hnm t hn x := by
  simpa only [Q.wDO, Diffeomorph.coe_refl, id_eq] using
    Q.eTr n m m hnm le_rfl t hn hm x
theorem wDC (n m : Nat) (t : Real)
    (hn : t ∈ (Q.flow n).vO) (hm : t ∈ (Q.flow m).vO)
    (x : ((Q.flow n).slice t).carrier) (v w : Qd (𝓡 3) x) :
    ((Q.flow m).metric t).inner (Q.compare n m t hn hm x)
      (mfderiv (𝓡 3) (𝓡 3) (Q.compare n m t hn hm) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Q.compare n m t hn hm) x w) =
        ((Q.flow n).metric t).inner x v w := by
  let p := max n m
  let f := Q.bk4 n p (le_max_left _ _) t hn
  let g := (Q.bk4 m p (le_max_right _ _) t hm).symm
  have hf : forall x v w,
      ((Q.flow p).metric t).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
          ((Q.flow n).metric t).inner x v w :=
    bk2.wBs
      (Q.b16 n p (le_max_left _ _))
      (Q.b6H n p (le_max_left _ _)) t hn
  have hg : ame ((Q.flow p).metric t) ((Q.flow m).metric t) g 1 :=
    bk2.wBt
      (Q.b16 m p (le_max_right _ _))
      (Q.b6H m p (le_max_right _ _)) t hm
  change ((Q.flow m).metric t).inner ((f.trans g) x)
    (mfderiv (𝓡 3) (𝓡 3) (f.trans g) x v)
    (mfderiv (𝓡 3) (𝓡 3) (f.trans g) x w) = _
  rw [Diffeomorph.coe_trans, mfderiv_comp x
    (g.contMDiff.mdifferentiable (by simp) (f x))
    (f.contMDiff.mdifferentiable (by simp) x)]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [hg, one_mul]
  exact hf x v w
end PoincareMT.M51.a0S
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (f0f)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ynx (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau))
    (u : ∀ i, ℝ → G.jN.wA (R.gauge i).index)
    (hu : ∀ i, ContinuousOn (u i) (Icc (R.node i.castSucc) (R.node i.succ)))
    (hleft : ∀ i, u i (R.node i.castSucc) = ((R.gauge i).lift (gamma (R.node i.castSucc))).2)
    (hright : ∀ i, u i (R.node i.succ) = ((R.gauge i).lift (gamma (R.node i.succ))).2)
    (w : ∀ i, M08.axc (Qa ℝ (Fin 3)) (R.node i.castSucc) (R.node i.succ))
    (anz : ∀ i s, s ∈ Icc (R.node i.castSucc) (R.node i.succ) →
      (u i s).val = (u i (R.node i.castSucc)).val + ∫ r in R.node i.castSucc..s, w i r) :
    ∃ p : ℕ → zH G T 0 tau (gamma 0) (gamma (Real.sqrt tau)),
      Tendsto (fun k => ag5 G (p k)) atTop
        (𝓝 (∑ i, b67 (R.gauge i).index
          (fun s => ((R.gauge i).lift (gamma s)).1) (u i) (w i))) := by
  classical
  have hab (i : Fin R.count) : R.node i.castSucc ≤ R.node i.succ :=
    R.monotone (Fin.castSucc_le_succ i)
  have lC (i : Fin R.count) : MapsTo (u i) (Icc (R.node i.castSucc) (R.node i.succ))
      (chartAt (Qa ℝ (Fin 3)) (R.gauge i).center).source := by
    rw [(G.jN.wA (R.gauge i).index).bAE]
    exact mapsTo_univ _ _
  have jU (i : Fin R.count) (s : ℝ) :
      extChartAt (𝓡 3) (R.gauge i).center (u i s) = (u i s).val := by
    rw [extChartAt_coe]
    rfl
  choose alpha d hd K hK _ huK aal hlim a6o using fun i =>
    M08.f0f (hab i) (R.gauge i).center (u i) (hu i) (lC i) (w i)
      (by simpa only [jU] using anz i)
  let theta (i : Fin R.count) (s : ℝ) := ((R.gauge i).lift (gamma s)).1
  have lX (i : Fin R.count) : Qj (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ (theta i)
      (Icc (R.left i) (R.right i)) :=
    iBe (R.gauge i) gamma T (R.source i)
      (fun s hs => lB s (R.eWj i hs))
  have ahv : R.node 0 < R.node (Fin.last R.count) := by
    rw [R.first, R.last]
    exact Real.sqrt_pos.mpr kB
  have a7D (k : ℕ) := pZ3 R.node R.monotone ahv gamma kN T
    (by simpa only [R.first, R.last] using lB) R.gauge R.left R.right
    (by simpa only [R.first, R.last] using R.eWj)
    R.bem (by simpa only [R.first, R.last] using R.near) R.source
    (fun i => alpha i k) (fun i => (aal i k).1)
    (fun i => (aal i k).2.1.trans (hleft i))
    (fun i => (aal i k).2.2.1.trans (hright i))
    (fun i => (aal i k).2.2.2.1.trans (EventuallyEq.of_eq (by rw [hleft i])))
    (fun i => (aal i k).2.2.2.2.1.trans (EventuallyEq.of_eq (by rw [hright i])))
  choose g hg aiE hx hy foX using a7D
  let v (i : Fin R.count) (k : ℕ) := (hd i k).toLp (d i k)
  have hv (i : Fin R.count) (k : ℕ) :
      (v i k : ℝ → Qa ℝ (Fin 3))
        =ᵐ[volume.restrict (Icc (R.node i.castSucc) (R.node i.succ))]
          deriv (fun s => (alpha i k s).val) := by
    have aSG (s : ℝ) : HasDerivAt (fun r => (alpha i k r).val) (d i k s) s := by
      convert (aal i k).2.2.2.2.2.2.2.2 s using 1
      ext r
      rw [Function.comp_apply, extChartAt_coe]
      rfl
    filter_upwards [(hd i k).coeFn_toLp] with s hs
    exact hs.trans (aSG s).deriv.symm
  have arf (k : ℕ) := l95 j5 kB R.node R.monotone R.first R.last
    (g k) (by simpa only [R.first, R.last] using hg k)
    (by simpa only [R.first, R.last] using foX k)
    (by simpa only [R.first] using hx k) (by simpa only [R.last] using hy k)
    (fun i => (R.gauge i).index) theta (fun i => alpha i k)
    (fun i => ((lX i).mono (R.bem i)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (fun i => (aal i k).1.contMDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
    (aiE k) (fun i => v i k) (fun i => hv i k)
  choose p _ afT using arf
  have abE (i : Fin R.count) : Tendsto (fun k =>
      b67 (R.gauge i).index (theta i) (alpha i k) (v i k)) atTop
      (𝓝 (b67 (R.gauge i).index (theta i) (u i) (w i))) :=
    pZ4 j5 (R.gauge i).index (R.gauge i).center
      (hab i) (theta i) ((lX i).continuousOn.mono (R.bem i)) (hK i)
      (alpha i) (u i) (fun k => (aal i k).1.continuous.continuousOn) (hu i)
      (fun k => (aal i k).2.2.2.2.2.2.2.1) (huK i) (hlim i)
      (v i) (w i) (a6o i)
  refine ⟨p, ?_⟩
  simpa only [afT] using tendsto_finsetSum Finset.univ (fun i _ => abE i)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ynS (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau))) :
    aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau)) ≤ R.action := by
  obtain ⟨p, hp⟩ := pZJ j5 kB gamma kN lB R
  exact ge_of_tendsto hp (Eventually.of_forall (fun k => k6.fP0 hfinite (p k)))
theorem ynT (j5 : aaM.{u} 3)
    {T tau : ℝ} (kB : 0 < tau) (gamma : ℝ → G.Point) (kN : Continuous gamma)
    (lB : ∀ s ∈ Icc 0 (Real.sqrt tau),
      G.e9.rW (gamma s) = T - s ^ 2)
    (R : cTO gamma 0 (Real.sqrt tau))
    (hfinite : btD G T 0 tau (gamma 0) (gamma (Real.sqrt tau)))
    (hmin : R.action ≤ aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau))) :
    R.action = aMx G T 0 tau (gamma 0) (gamma (Real.sqrt tau)) :=
  le_antisymm hmin (ynS j5 kB gamma kN lB R hfinite)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem yos
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (LG : bmH G)
    (E : acB G T x) {b : ℝ} (hb : 0 < b)
    {D : ℝ} (hD : 0 ≤ D) {K : Set G.Point} (hK : Qh K)
    (abP : ∀ Z : G.Horizontal x, (Z, b) ∈ E.domain → E.action Z b ≤ D →
      MapsTo (E.gamma Z) (Icc 0 b) K) :
    Qh {Z : G.Horizontal x | (Z, b) ∈ E.domain ∧ E.action Z b ≤ D} := by
  classical
  let metric := G.e9.q8.toRiemannianMetric
  let : Qg (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) G.Horizontal x
  let : FirstCountableTopology (G.Horizontal x) := UniformSpace.firstCountableTopology _
  let : SequentialSpace (G.Horizontal x) :=
    @FrechetUrysohnSpace.to_sequentialSpace _ _
      FirstCountableTopology.frechetUrysohnSpace
  obtain ⟨CR, bjh, hCR, ckB, m5, oR⟩ := l9U j5 hK
  obtain ⟨C, hC, zQ⟩ := l9Y j5 E
    (H := b) hb hD hCR ckB m5 oR
  let B : Set (G.Horizontal x) := {Z | (Z, b) ∈ E.domain ∧ E.action Z b ≤ D}
  have foW (Z : G.Horizontal x) (hZB : Z ∈ B)
      (s : ℝ) (hs : s ∈ Icc 0 b) :
      G.e9.q8.inner ((E.adZ Z b hZB.1 hb).curve s)
        ((E.adZ Z b hZB.1 hb).zP s)
        ((E.adZ Z b hZB.1 hb).zP s) ≤ C :=
    zQ Z b le_rfl le_rfl hZB.1 hZB.2
      (fun r hr => abP Z hZB.1 hZB.2 hr) s hs
  have hclosed : IsClosed B := by
    apply IsSeqClosed.isClosed
    intro Zs Z hZs hlim
    have hZ : (Z, b) ∈ E.domain := pYt jo j5 E
      hb hlim (fun k => (hZs k).1) hK C
      (fun k s hs => abP (Zs k) (hZs k).1 (hZs k).2 hs)
      (fun k s hs => foW (Zs k) (hZs k) s hs)
    have l92 : Tendsto (fun k => E.action (Zs k) b) atTop (𝓝 (E.action Z b)) :=
      ((LG.exponential.dRW T x E).2 Z b hZ hb).1.continuousAt.tendsto.comp hlim
    exact ⟨hZ, le_of_tendsto l92 (Eventually.of_forall fun k => (hZs k).2)⟩
  have hbounded : B ⊆ Metric.closedBall (0 : G.Horizontal x) (Real.sqrt C) := by
    intro Z hZB
    let Q : aIj G T (b ^ 2) x (E.gamma Z b) Z := {
      path := E.path Z b hZB.1 hb
      adZ := E.adZ Z b hZB.1 hb
      extension := E.c0O Z b hZB.1 hb
      euler := E.da5 Z b hZB.1 hb
      bSZ := E.eO0 Z b hZB.1 hb }
    have hbound := foW Z hZB 0 ⟨le_rfl, hb.le⟩
    change G.e9.q8.inner (Q.adZ.curve 0)
      (Q.adZ.zP 0) (Q.adZ.zP 0) ≤ C at hbound
    rw [l93 Q] at hbound
    change 4 * inner ℝ Z Z ≤ C at hbound
    rw [real_inner_self_eq_norm_sq] at hbound
    have hnorm : ‖Z‖ ≤ Real.sqrt C := by
      nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg Z, sq_nonneg ‖Z‖]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
  exact (isCompact_closedBall (0 : G.Horizontal x) (Real.sqrt C)).of_isClosed_subset
    hclosed hbounded
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.M15
export PoincareMT.Generalized.asS (idk)
end PoincareMT.M15
namespace PoincareMT.Proofs.wI
theorem yme
    (P : aBn.{u}) {K : agd} (p : afC K)
    {F : kW.{u}} {O : adG F}
    (old : apF p F O) {D : bcN F O} (history : ccb D)
    (bnb : blj history.e9.geometry.toacL
      D.time (wO (p.i - 1))
      ((history.e9.geometry.ag2 D.time).identification history.center).val)
    (avZ : bnb.barrier = aPZ p)
    (M : dUS history.e9.geometry.toacL
      D.time (wO (p.i - 1))
      ((history.e9.geometry.ag2 D.time).identification history.center).val
      bnb)
    {tau V : ℝ} (kB : p.setup.epsilon ^ 2 ≤ tau)
    (exq : tau ≤ D.time - wO (p.i - 1))
    (ecE : tau ≤ wO (p.i + 1))
    (htime : D.time - tau ∈ interior history.e9.history.generalized.interval)
    (A : Set (history.e9.geometry.toacL.slices (D.time - tau)).Point)
    (hA : IsOpen A) (hne : A.Nonempty)
    (z9 : ENNReal.ofReal V ≤ m7
      (history.e9.geometry.toacL.slices (D.time - tau)).abN A)
    (arf : ∀ q ∈ closure A,
      ∃ path : zH history.e9.geometry.toacL D.time 0 tau
        ((history.e9.geometry.ag2 D.time).identification history.center).val
        q.val,
        ag5 history.e9.geometry.toacL path ≤ aPZ p / 2) :
    Nonempty (eyo history (wO (p.i + 1))
      (aPZ p / (4 * p.setup.epsilon)) V) := by
  have gIm : 0 < tau := (sq_pos_of_pos p.setup.epsilon_pos).trans_le kB
  generalize hb : Real.sqrt tau = b at *
  have hbpos : 0 < b := hb ▸ Real.sqrt_pos.mpr gIm
  have exr : b ^ 2 = tau := by rw [← hb, Real.sq_sqrt gIm.le]
  subst tau
  let G := history.e9.geometry.toacL
  let x : G.Point :=
    ((history.e9.geometry.ag2 D.time).identification history.center).val
  have hbase : G.e9.rW x = D.time :=
    ((history.e9.geometry.ag2 D.time).identification history.center).property
  have a8C : 0 < wO (p.i + 1) :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans_le (bro _)
  have alq : 0 < aPZ p := by unfold aPZ; positivity
  have hbelow : aPZ p / 2 < bnb.barrier := by rw [avZ]; linarith
  have hmin (q : (G.slices (D.time - b ^ 2)).Point) (hq : q ∈ closure A) :
      ∃ path : zH G D.time 0 (b ^ 2) x q.val, ajV path := by
    obtain ⟨cQF, dcA⟩ := arf q hq
    have lB : G.e9.rW q.val = D.time - b ^ 2 := q.property
    have wL : D.time - G.e9.rW q.val = b ^ 2 := by rw [lB]; ring
    have wD : q.val ∈ M.region := by
      apply (M.l0k q.val).mpr
      refine ⟨?_, ?_⟩
      · rw [lB]
        exact ⟨by linarith, by linarith⟩
      · rw [wL]
        exact ⟨cQF, dcA.trans_lt hbelow⟩
    have h := M.minimizing q.val wD
    rwa [wL] at h
  have afT (q : (G.slices (D.time - b ^ 2)).Point) (hq : q ∈ closure A)
      (path : zH G D.time 0 (b ^ 2) x q.val) (abf : ajV path) :
      ag5 G path ≤ aPZ p / 2 := by
    obtain ⟨cQF, dcA⟩ := arf q hq
    exact (abf cQF).trans dcA
  obtain ⟨LG⟩ := P.m14.conclusion _ _ _ G
  obtain ⟨E⟩ := LG.exponential.family D.time x hbase
  obtain ⟨q0, hq0⟩ := hne
  obtain ⟨m0, hm0⟩ := hmin q0 (subset_closure hq0)
  obtain ⟨stable⟩ := M15.idk LG E m0 hm0
  have abP (Z : G.Horizontal x) (hZ : (Z, b) ∈ E.domain)
      (gIi : E.action Z b ≤ aPZ p / 2) :
      MapsTo (E.gamma Z) (Icc 0 b) bnb.cage := by
    let path := E.path Z b hZ hbpos
    have l0l : ag5 G path < bnb.barrier := by
      rw [← E.bPp Z b hZ hbpos]
      exact gIi.trans_lt hbelow
    have htrace := bnb.fYd (b ^ 2) gIm exq
      (E.gamma Z b) path l0l
    intro s hs
    have hsq : s ^ 2 ∈ Icc 0 (b ^ 2) :=
      ⟨sq_nonneg s, (sq_le_sq₀ hs.1 hbpos.le).mpr hs.2⟩
    have heq := E.cH8 Z b hZ hbpos (s ^ 2) hsq
    rw [Real.sqrt_sq hs.1] at heq
    rw [← heq]
    exact htrace hsq
  have aag := pLK aXQ.{0}
    P.m12 LG E hbpos stable q0 htime hA hmin (by positivity : 0 ≤ aPZ p / 2)
    afT bnb.fny abP
  have uj (q : (G.slices (D.time - b ^ 2)).Point) (hq : q ∈ A) :
      aQx G D.time 0 (b ^ 2) x q.val ≤
        aPZ p / (4 * p.setup.epsilon) := by
    obtain ⟨path, abf⟩ := hmin q (subset_closure hq)
    apply ymf p.setup.epsilon_pos alq.le kB
    rw [← k6.dol path abf]
    exact afT q (subset_closure hq) path abf
  have aao : (D.radius / 2) ^ 2 ≤ b ^ 2 := by
    have bxh : D.radius ≤ p.setup.epsilon := old.aaX ▸ D.euZ
    nlinarith [D.radius_pos, p.setup.epsilon_pos]
  exact ymg history E stable ecE aao
    (interior_subset htime) A hA uj z9 aag
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem pZI {gamma beta : ℝ → G.Point} {A B : Set ℝ} {s : ℝ}
    (hA : A ∈ 𝓝 s) (hB : B ∈ 𝓝 s) (h : gamma =ᶠ[𝓝 s] beta) :
    k6.a4q G gamma A s = k6.a4q G beta B s := by
  unfold k6.a4q k6.bcs
  rw [mfderivWithin_of_mem_nhds hA, mfderivWithin_of_mem_nhds hB,
    h.mfderiv_eq, h.eq_of_nhds]
theorem ylT {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (alpha beta : ℝ → G.Point)
    (aal : Qj 𝓘(ℝ, ℝ) (gI 3) 1 alpha (Icc a c))
    (aam : Qj 𝓘(ℝ, ℝ) (gI 3) 1 beta (Icc c b))
    (hjoin : alpha c = beta c) :
    ∃ gamma : ℝ → G.Point, Continuous gamma ∧
      EqOn gamma alpha (Icc a c) ∧ EqOn gamma beta (Icc c b) ∧
      Qj 𝓘(ℝ, ℝ) (gI 3) 1 gamma (Icc a c) ∧
      Qj 𝓘(ℝ, ℝ) (gI 3) 1 gamma (Icc c b) := by
  classical
  let g := (Iic c).piecewise alpha beta
  have hgl (s : ℝ) (hs : s ≤ c) : g s = alpha s := piecewise_eq_of_mem _ _ _ hs
  have hgr (s : ℝ) (hs : c ≤ s) : g s = beta s := by
    by_cases hsc : s ≤ c
    · have heq := le_antisymm hsc hs
      rw [heq, hgl c le_rfl, hjoin]
    · exact piecewise_eq_of_notMem _ _ _ hsc
  have hg : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.piecewise
    · intro s hs
      have hsc : s = c := by simpa only [frontier_Iic, mem_singleton_iff] using hs.2
      simpa only [hsc] using hjoin
    · apply aal.continuousOn.mono
      intro s hs
      exact ⟨hs.1.1, by simpa only [closure_Iic, mem_Iic] using hs.2⟩
    · apply aam.continuousOn.mono
      intro s hs
      exact ⟨by simpa only [compl_Iic, closure_Ioi, mem_Ici] using hs.2, hs.1.2⟩
  let gamma s := g (projIcc a b (hac.trans hcb) s).val
  have kN : Continuous gamma := hg.domRestrict.comp continuous_projIcc
  have heq (s : ℝ) (hs : s ∈ Icc a b) : gamma s = g s := by
    simp only [gamma, projIcc_of_mem _ hs]
  have hleft : EqOn gamma alpha (Icc a c) := fun s hs =>
    (heq s ⟨hs.1, hs.2.trans hcb⟩).trans (hgl s hs.2)
  have hright : EqOn gamma beta (Icc c b) := fun s hs =>
    (heq s ⟨hac.trans hs.1, hs.2⟩).trans (hgr s hs.1)
  exact ⟨gamma, kN, hleft, hright,
    aal.congr (fun _ hs => hleft hs), aam.congr (fun _ hs => hright hs)⟩
end PoincareMT.Proofs.wI
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace ENNReal
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.M32
private theorem xT1
    {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qe (Qa ℝ (Fin 3)) N]
    [Qf (𝓡 3) ∞ M] [Qf (𝓡 3) ∞ N]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 N}
    (D : aO g) (DH : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ v w : Qd (𝓡 3) y,
      g.inner y v w = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w))
    {k : ℕ} {S : r6 3 M k} {T : r6 3 N k}
    (hS : vX S) (hT : vX T)
    (hST : ∀ y ∈ U, ∀ v,
      S y v = T (f y) (fun i => mfderiv (𝓡 3) (𝓡 3) f y (v i)))
    (r : ℕ) {x : M} (hx : x ∈ U) :
    g.acp (D.aaC S r) x =
      h.acp (DH.aaC T r) (f x) := by
  obtain ⟨e, he⟩ := hinv x hx
  obtain ⟨A, hA⟩ := (DH.bdw hT r).1 (f x)
  apply g.fFh h _ _ x (f x) e.toLinearEquiv
      (fun v w => ?_) (fun v => ?_) A hA
  · change h.inner (f x) (e v) (e w) = g.inner x v w
    have heval (v : Qd (𝓡 3) x) : e v = mfderiv (𝓡 3) (𝓡 3) f x v :=
      congrArg (fun L => L v) he
    simpa only [heval] using (d7 x hx v w).symm
  · have heval (v : Qd (𝓡 3) x) : e v = mfderiv (𝓡 3) (𝓡 3) f x v :=
      congrArg (fun L => L v) he
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, heval] using
      D.fFg DH hU hf hinv d7 hS hT hST r hx v
private def l3s
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D : aO g) (p : Qa ℝ (Fin 3)) : ℝ :=
  (fYU D p (alpha := 1) (by norm_num)).choose
private theorem xT2
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D : aO g) (p : Qa ℝ (Fin 3)) :
    0 < l3s D p :=
  (fYU D p (by norm_num : (0 : ℝ) < 1)).choose_spec.1
private theorem xT3
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g0 : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (D0 : aO g0) (p : Qa ℝ (Fin 3))
    {g h : RiemannianMetric 3 M} (D : aO g) (DH : aO h)
    {f : Qa ℝ (Fin 3) → M} {U : Set (Qa ℝ (Fin 3))}
    (hU : IsOpen U) (hp : p ∈ U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ v w : Qa ℝ (Fin 3),
      g0.inner y v w = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w))
    (lZ : ∀ r : ℕ, r ≤ 2 → g.acp
      (D.aaC
        (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
          h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) (f p) <
        l3s D0 p) :
    |DH.aF (f p) - D0.aF p| < 1 := by
  have hB : ContDiffOn ℝ ∞ (h.c7 f) U := by
    intro y hy
    exact (h.aii
      (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hpos (y : Qa ℝ (Fin 3)) (hy : y ∈ U)
      (v : Qa ℝ (Fin 3)) (hv : v ≠ 0) :
      0 < h.c7 f y v v := by
    obtain ⟨e, he⟩ := hinv y hy
    apply h.pos
    intro hz
    apply hv
    apply e.injective
    calc
      e v = mfderiv (𝓡 3) (𝓡 3) f y v := congrArg (fun L => L v) he
      _ = 0 := hz
      _ = e 0 := (map_zero e).symm
  obtain ⟨hE, V, hV, hpV, hVU, cO9⟩ := RiemannianMetric.kNV
    hU hp (h.c7 f) hB (fun y _ v w => h.symm (f y) _ _) hpos
  let DE := hE.a6k
  have iyF (y : Qa ℝ (Fin 3)) (hy : y ∈ V)
      (v w : Qa ℝ (Fin 3)) :
      hE.inner y v w = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y v)
        (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    change hE.jd y v w = h.c7 f y v w
    rw [cO9 y hy]
  have nQ (r : ℕ) :
      g0.acp (D0.aaC
        (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
          hE.inner y (v 0) (v 1) - g0.inner y (v 0) (v 1)) r) p =
      g.acp (D.aaC
        (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
          h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) (f p) := by
    apply xT1 D0 D hV (hf.mono hVU)
      (fun y hy => hinv y (hVU hy)) (fun y hy => d7 y (hVU hy))
      ((Poincare.bY.ad8.bES hE).sub
        (Poincare.bY.ad8.bES g0))
      ((Poincare.bY.ad8.bES h).sub
        (Poincare.bY.ad8.bES g))
      (fun y hy v => ?_) r hpV
    exact congrArg₂ (· - ·) (iyF y hy (v 0) (v 1))
      (d7 y (hVU hy) (v 0) (v 1))
  have hscalar := (fYU D0 p
    (by norm_num : (0 : ℝ) < 1)).choose_spec.2
      hE DE (fun r hr => (nQ r).trans_lt (lZ r hr))
  have aeF := DE.av9 DH hV
    (hf.mono hVU) iyF hpV
  rwa [aeF] at hscalar
private def eVG : ajl 3 :=
  ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩
private def pQb (x : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  (16 / (‖x‖ ^ 2 + 4) ^ 2) • innerSL ℝ
private theorem xT4 : ContDiff ℝ ∞ pQb := by
  let : IsBoundedSMul ℝ (Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) →L[ℝ] ℝ) := NormedSpace.toIsBoundedSMul
        (𝕜 := ℝ) (E := Qa ℝ (Fin 3) →L[ℝ]
          Qa ℝ (Fin 3) →L[ℝ] ℝ)
  have hs : ContDiff ℝ ∞ (fun x : Qa ℝ (Fin 3) =>
      16 / (‖x‖ ^ 2 + 4) ^ 2) :=
    contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (fun x => by positivity)
  exact hs.smul contDiff_const
private def fYV : RiemannianMetric 3 (Qa ℝ (Fin 3)) :=
  RiemannianMetric.cyF pQb
    xT4
    (fun x v w => by change _ * ⟪v, w⟫_ℝ = _ * ⟪w, v⟫_ℝ; rw [real_inner_comm])
    (fun x v hv => by
      change 0 < (16 / (‖x‖ ^ 2 + 4) ^ 2) * ⟪v, v⟫_ℝ
      exact mul_pos (by positivity) (real_inner_self_pos.mpr hv))
private theorem pQc (q : ajl 3)
    (x v w : Qa ℝ (Fin 3)) :
    fYV.inner x v w = (ady 3).inner
      ((chartAt (Qa ℝ (Fin 3)) q).symm x)
      (mfderiv (𝓡 3) (𝓡 3) (chartAt (Qa ℝ (Fin 3)) q).symm x v)
      (mfderiv (𝓡 3) (𝓡 3) (chartAt (Qa ℝ (Fin 3)) q).symm x w) :=
  (cOo q x v w).symm
private theorem xT5 :
    fYV.abj.aF 0 = 6 := by
  have he := fYV.abj.av9
    (ady 3).abj isOpen_univ
    (cer eVG).contMDiffOn
    (fun x _ v w => pQc eVG x v w)
    (mem_univ (0 : Qa ℝ (Fin 3)))
  rw [he]
  have hs := (ady 3).abj.e9d
    ((chartAt (Qa ℝ (Fin 3)) eVG).symm 0) 1
    (emZ _)
  norm_num at hs
  exact hs
private def jVS : ℝ :=
  l3s fYV.abj 0
private theorem xT6
    {M : Type*} [Qc M] [T2Space M] [CompactSpace M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (D : aO g) (DH : aO h)
    (hsec : ∀ x v w, aO.afl g x v w →
      D.oH x v w = 1)
    (x : M)
    (lZ : ∀ r : ℕ, r ≤ 2 → g.acp
      (D.aaC
        (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
          h.inner y (v 0) (v 1) - g.inner y (v 0) (v 1)) r) x < jVS) :
    |DH.aF x - 6| < 1 := by
  have hsec' (y : M) (v w : Qd (𝓡 3) y)
      (hn : g.inner y v v * g.inner y w w - (g.inner y v w) ^ 2 ≠ 0) :
      D.oH y v w = 1 :=
    D.cOk y 1
      (fun a b haa hbb hab => hsec y a b ⟨haa, hbb, hab⟩) v w hn
  obtain ⟨F, hq, hFx, hF, _, hFm⟩ := akh.jfU
    (ady 3) g (ady 3).abj D
    emZ hsec' eVG x
  let c := chartAt (Qa ℝ (Fin 3)) eVG
  let f := F ∘ c.symm
  let U : Set (Qa ℝ (Fin 3)) := c.symm ⁻¹' F.source
  have hU : IsOpen U := F.open_source.preimage
    (cer eVG).continuous
  have hzero : (0 : Qa ℝ (Fin 3)) ∈ U := by
    simpa only [U, mem_preimage, c, a9O] using hq
  have hf : Qj (𝓡 3) (𝓡 3) ∞ f U :=
    hF.comp (cer eVG).contMDiffOn (fun _ hy => hy)
  have hfm (y : Qa ℝ (Fin 3)) (hy : y ∈ U)
      (v w : Qa ℝ (Fin 3)) :
      fYV.inner y v w = g.inner (f y)
        (mfderiv (𝓡 3) (𝓡 3) f y v) (mfderiv (𝓡 3) (𝓡 3) f y w) := by
    have hder := mfderiv_comp y
      ((hF.contMDiffAt (F.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
      ((cer eVG y).mdifferentiableAt (by simp))
    change _ = g.inner (F (c.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (F ∘ c.symm) y v)
      (mfderiv (𝓡 3) (𝓡 3) (F ∘ c.symm) y w)
    rw [hder]
    exact (pQc eVG y v w).trans (hFm _ hy _ _)
  have hinv (y : Qa ℝ (Fin 3)) (hy : y ∈ U) :
      (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible := by
    have hb := fYV.aXJ g y
      (fun v w => (hfm y hy v w).symm)
    let : FiniteDimensional ℝ (Qd (𝓡 3) y) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
        (Qd (𝓡 3) : Qa ℝ (Fin 3) → Type _) _
    let : FiniteDimensional ℝ (Qd (𝓡 3) (f y)) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
        (Qd (𝓡 3) : M → Type _) _
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 3) (𝓡 3) f y).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  have hfzero : f 0 = x := by
    simpa only [f, Function.comp_apply, c, a9O] using hFx
  have he := xT3 fYV.abj 0
    D DH hU hzero hf hinv hfm
    (fun r hr => by simpa only [hfzero, jVS] using lZ r hr)
  simpa only [hfzero, xT5] using he
private theorem xT7
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (x : N.model.carrier) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) N.forward x) := by
  have hopen : IsOpen N.carrier := N.bPm ▸ N.az5.isOpen_range
  have hx : N.forward x ∈ N.carrier := N.bPm ▸ mem_range_self x
  have hi := N.yF.contMDiffAt (hopen.mem_nhds hx)
  have hchain := mfderiv_comp x (hi.mdifferentiableAt (by simp))
    ((N.aa6 x).mdifferentiableAt (by simp))
  have heq : N.inverse ∘ N.forward = id := funext N.tA
  rw [heq, mfderiv_id] at hchain
  intro v w hvw
  have h := congrArg (fun z => mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x) z) hvw
  change ((mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x)).comp
    (mfderiv (𝓡 3) (𝓡 3) N.forward x)) v =
    ((mfderiv (𝓡 3) (𝓡 3) N.inverse (N.forward x)).comp
      (mfderiv (𝓡 3) (𝓡 3) N.forward x)) w at h
  rw [← hchain] at h
  exact h
private def ecV
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon) :
    RiemannianMetric 3 N.model.carrier :=
  RiemannianMetric.Induced.aOU (ac3 g N.scale N.iO)
    N.forward N.aa6 (xT7 N)
private theorem xT8
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (D : aO g) (x : N.model.carrier) :
    (ecV N).abj.aF x =
      N.scale⁻¹ * D.aF (N.forward x) := by
  have h := (ecV N).abj.av9
    (asA g D N.scale N.iO) isOpen_univ
    N.aa6.contMDiffOn (fun _ _ _ _ => rfl) (mem_univ x)
  simpa only [bnW] using h
private theorem pQd
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    {r : ℕ} (hr : r ≤ ⌊epsilon⁻¹⌋₊) (x : N.model.carrier) :
    N.afY.acp
      (N.aCP.aaC
        (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
          (ecV N).inner y (v 0) (v 1) -
            N.afY.inner y (v 0) (v 1)) r) x < epsilon := by
  obtain ⟨b, hb, hbound⟩ := N.aj0
  have hterm := Finset.single_le_sum
    (s := Finset.range (⌊epsilon⁻¹⌋₊ + 1)) (a := r)
    (f := fun j => (N.afY.acp
      (N.aCP.aaC
        (fun y v => N.scale * bax g N.forward y v -
          N.afY.inner y (v 0) (v 1)) j) x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hs := hterm.trans_lt ((hbound x).trans_lt hb)
  change (N.afY.acp
    (N.aCP.aaC
      (fun y (v : Fin 2 → Qd (𝓡 3) y) =>
        (ecV N).inner y (v 0) (v 1) -
        N.afY.inner y (v 0) (v 1)) r) x) ^ 2 < epsilon ^ 2 at hs
  nlinarith [N.epsilon_pos]
private theorem xT9
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (D : aO g) (hepsilon : epsilon ≤ min jVS (1 / 200))
    (x : N.model.carrier) :
    |N.scale⁻¹ * D.aF (N.forward x) - 6| < 1 := by
  let : CompactSpace N.model.carrier := isCompact_univ_iff.mp N.bSX
  have htwo : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply (Nat.le_floor_iff (inv_nonneg.mpr N.epsilon_pos.le)).mpr
    rw [inv_eq_one_div, le_div_iff₀ N.epsilon_pos]
    have he := hepsilon.trans (min_le_right _ _)
    norm_num
    linarith
  have h := xT6 N.aCP
    (ecV N).abj N.bPl x (fun r hr =>
      (pQd N (hr.trans htwo) x).trans_le
        (hepsilon.trans (min_le_left _ _)))
  rwa [xT8 N D x] at h
private theorem xUa
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (hepsilon : epsilon ≤ 1 / 200) (x : N.model.carrier)
    (v : Qd (𝓡 3) x) :
    (ecV N).inner x v v ≤ 2 * N.afY.inner x v v := by
  let : RiemannianBundle (Qd (𝓡 3) : N.model.carrier → Type _) :=
    ⟨N.afY.toRiemannianMetric⟩
  let T : r6 3 N.model.carrier 2 := fun y w =>
    (ecV N).inner y (w 0) (w 1) -
      N.afY.inner y (w 0) (w 1)
  have hT : vX T :=
    (Poincare.bY.ad8.bES
      (ecV N)).sub
        (Poincare.bY.ad8.bES N.afY)
  obtain ⟨A, hA⟩ := hT.1 x
  have heval := bSa N.afY T x A hA ![v, v]
  have hn : 0 ≤ N.afY.inner x v v := by
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  have hnorm : N.afY.acp T x ≤ 1 :=
    (pQd N (Nat.zero_le _) x).le.trans (by linarith)
  have doK : |(ecV N).inner x v v - N.afY.inner x v v| ≤
      N.afY.acp T x * N.afY.inner x v v := by
    simpa only [T, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RiemannianMetric.cV, ← pow_two, Real.sq_sqrt hn] using heval
  have hmul := mul_le_mul_of_nonneg_right hnorm hn
  linarith [le_abs_self ((ecV N).inner x v v -
    N.afY.inner x v v)]
private theorem xUb
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (x y : N.model.carrier) :
    N.afY.edist x y ≤ ENNReal.ofReal (Real.sqrt 15) := by
  let : CompactSpace N.model.carrier := isCompact_univ_iff.mp N.bSX
  let : ConnectedSpace N.model.carrier := connectedSpace_iff_univ.mpr N.ctt
  have hcomplete : mC N.afY := by
    let : RiemannianBundle (Qd (𝓡 3) : N.model.carrier → Type _) :=
      ⟨N.afY.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle (Qa ℝ (Fin 3))
        (Qd (𝓡 3) : N.model.carrier → Type _) :=
      ⟨⟨N.afY.inner, N.afY.toContinuousRiemannianMetric.continuous,
        fun _ _ _ => rfl⟩⟩
    let : EMetricSpace N.model.carrier :=
      EMetricSpace.ofRiemannianMetric (𝓡 3) N.model.carrier
    change CompleteSpace N.model.carrier
    infer_instance
  have m5 (z : N.model.carrier) (v : Qd (𝓡 3) z) :
      2 * N.afY.inner z v v ≤ N.aCP.e4 z v v := by
    have heq := N.aCP.eHF z 1
      (N.aCP.cOk z 1
        (fun a b haa hbb hab => N.bPl z a b ⟨haa, hbb, hab⟩)) v v
    norm_num at heq
    exact heq.ge
  have hd := N.afY.jnu N.aCP hcomplete
    (by norm_num : (0 : ℝ) < 2) m5 x y
  norm_num at hd
  exact hd
private theorem xUc
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
    (hepsilon : epsilon ≤ 1 / 200) {Q : ℝ} (hQ : 0 < Q)
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier) :
    (ac3 g Q hQ).edist x y ≤
      ENNReal.ofReal (2 * Real.sqrt (Q / N.scale) * Real.sqrt 15) := by
  let : RiemannianBundle (Qd (𝓡 3) : N.model.carrier → Type _) :=
    ⟨N.afY.toRiemannianMetric⟩
  have hratio := div_pos hQ N.iO
  have xg : 0 < 2 * Real.sqrt (Q / N.scale) := by positivity
  have hbound (z : N.model.carrier) (v : Qd (𝓡 3) z) :
      (ac3 g Q hQ).inner (N.forward z)
        (mfderiv (𝓡 3) (𝓡 3) N.forward z v)
        (mfderiv (𝓡 3) (𝓡 3) N.forward z v) ≤
      (2 * Real.sqrt (Q / N.scale)) ^ 2 * N.afY.inner z v v := by
    have h := xUa N hepsilon z v
    have hn : 0 ≤ N.afY.inner z v v := by
      change 0 ≤ inner ℝ v v
      exact real_inner_self_nonneg
    have aek : (2 * Real.sqrt (Q / N.scale)) ^ 2 = 4 * (Q / N.scale) := by
      rw [mul_pow, Real.sq_sqrt hratio.le]
      norm_num
    rw [aek]
    have hmul := mul_le_mul_of_nonneg_left h hratio.le
    have aro : (Q / N.scale) * (ecV N).inner z v v =
        (ac3 g Q hQ).inner (N.forward z)
          (mfderiv (𝓡 3) (𝓡 3) N.forward z v)
          (mfderiv (𝓡 3) (𝓡 3) N.forward z v) := by
      change (Q / N.scale) * (N.scale * _) = Q * _
      field_simp [N.iO.ne']
      rfl
    rw [aro] at hmul
    nlinarith [mul_nonneg hratio.le hn]
  have hd := N.afY.bSm
    (ac3 g Q hQ) (N.aa6.of_le (by simp)) xg hbound
    (N.inverse x) (N.inverse y)
  rw [N.z7 hx, N.z7 hy] at hd
  exact hd.trans ((mul_le_mul_right (xUb N _ _) _).trans_eq
    (ENNReal.ofReal_mul xg.le).symm)
private theorem xUd {q m : ℝ} (hq : 0 < q) (hm : 0 < m)
    (hqm : m * q < 7) :
    2 * Real.sqrt q * Real.sqrt 15 < 32 * m ^ (-1 / 2 : ℝ) := by
  have hsq : (2 * Real.sqrt q * Real.sqrt 15 * Real.sqrt m) ^ 2 = 60 * (m * q) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15), Real.sq_sqrt hm.le]
    ring
  have hlt : 2 * Real.sqrt q * Real.sqrt 15 * Real.sqrt m < 32 := by
    nlinarith
  apply (mul_lt_mul_iff_left₀ (Real.sqrt_pos.mpr hm)).mp
  apply hlt.trans_eq
  have hinv : m ^ (-1 / 2 : ℝ) * Real.sqrt m = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm]
    norm_num
  rw [mul_assoc, hinv, mul_one]
theorem xUe :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qc M]
        [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
        {g : RiemannianMetric 3 M} (D : aO g)
        {epsilon : ℝ} (N : amn g epsilon),
        epsilon ≤ oB →
        (∀ x ∈ N.carrier, |N.scale⁻¹ * D.aF x - 6| < 1) ∧
          ∀ {Q m : ℝ} (hQ : 0 < Q), 0 < m → ∀ {o : M}, o ∈ N.carrier →
            m ≤ D.aF o / Q →
            N.carrier ⊆ (ac3 g Q hQ).ball o (32 * m ^ (-1 / 2 : ℝ)) := by
  refine ⟨min jVS (1 / 200),
    lt_min (xT2 _ _) (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ g D epsilon N hepsilon
  have hscalar (x : M) (hx : x ∈ N.carrier) :
      |N.scale⁻¹ * D.aF x - 6| < 1 := by
    simpa only [N.z7 hx] using
      xT9 N D hepsilon (N.inverse x)
  refine ⟨hscalar, ?_⟩
  intro Q m hQ hm o ho aiA y hy
  have j4 : D.aF o < 7 * N.scale := by
    apply (div_lt_iff₀ N.iO).mp
    have h := (abs_lt.mp (hscalar o ho)).2
    rw [div_eq_mul_inv]
    nlinarith only [h]
  have jg : m * (Q / N.scale) < 7 := by
    rw [← mul_div_assoc, div_lt_iff₀ N.iO]
    exact ((le_div_iff₀ hQ).mp aiA).trans_lt j4
  change (ac3 g Q hQ).edist o y < ENNReal.ofReal _
  exact (xUc N (hepsilon.trans (min_le_right _ _)) hQ ho hy).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (xUd (div_pos hQ N.iO) hm jg))
end PoincareMT.M32
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
private noncomputable instance afki :
    Qg (E3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable instance afkj :
    Qi ℝ (E3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable instance wKd :
    Qg (E3 →L[ℝ] E3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable instance wKe :
    Qi ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
variable {F : uO.{u}} {t epsilon : ℝ}
private noncomputable def exH
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) :
    e8 → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier :=
  fun z => N.alC.forward tau kB (N.cO z)
private noncomputable def dFv
    {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) : E3 ≃L[ℝ] V :=
  (RiemannianMetric.alu 2).symm.trans
    (exG tau (lt_of_le_of_lt kB.2 zero_lt_one))
private theorem pP4 (N : zS F t epsilon)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    N.cO z ∈ N.carrier := by
  let w : axX epsilon := (z.1, ⟨z.2, hz⟩)
  have h := (N.coordinate w).property
  simpa only [N.cO_eq w, w] using h
private theorem pP5
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (exH N kB) z := by
  have jU := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)
  have yI := (N.alC.aa6 tau kB).contMDiffAt
    (N.rO.mem_nhds (pP4 N hz))
  exact yI.comp z jU
private theorem pP6
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) {p : V} (hp : p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞
      (fun y => exH N kB ((chartAt E2 q).symm y.1, y.2)) p :=
  (pP5 N kB hp).comp p (byl q p)
private theorem xTL
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) :
    acF epsilon tau (fun z v w => N.scale⁻¹ ^ 2 *
      oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
        (exH N kB) z v w) := by
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := N.aj0
  have lZ : acF epsilon tau
      (avJ N.alC N.cO tau) :=
    ⟨hsmooth tau kB, bound, hbound, nQ tau kB⟩
  apply fYT (lZ := lZ)
  intro z hz v w
  have jU := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
  have yI := ((N.alC.aa6 tau kB).contMDiffAt
    (N.rO.mem_nhds (pP4 N hz))).mdifferentiableAt (by simp)
  simp only [avJ, dif_pos kB, abI.abL,
    oP, exH]
  erw [mfderiv_comp_apply z yI jU v, mfderiv_comp_apply z yI jU w]
private theorem xTM
    {M : Type u} [Qc M] [Qe E3 M] [Qf (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (f : V → M) (L : E3 →L[ℝ] V) (p : V) (x : E3)
    (hf : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) f (p + L x)) :
    g.aiY (fun y => f (p + L y)) x =
      (g.aiY f (p + L x)).bilinearComp L L := by
  have ha : HasFDerivAt (fun y : E3 => p + L y) L x := L.hasFDerivAt.const_add p
  have hd := mfderiv_comp x hf ha.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, ha.fderiv] at hd
  ext v w
  simp only [RiemannianMetric.cGz,
    ContinuousLinearMap.bilinearComp_apply]
  erw [hd]
  rfl
noncomputable def ddN
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  let Q := N.scale⁻¹ ^ 2
  let L := dFv kB
  let f : E3 → (F.slice (t + tau / Q)).carrier := fun y =>
    exH N kB
      ((chartAt E2 q).symm ((0, z) + L y).1, ((0, z) + L y).2)
  (Q / (1 - tau)) • (F.metric (t + tau / Q)).aiY f x
set_option maxHeartbeats 800000 in
private theorem xTN
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) {x : E3}
    (hx : ((0, z) + dFv kB x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    Qk ℝ ∞ (ddN N kB q z) x := by
  have ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞
      (fun y => (0, z) + dFv kB y) x :=
    (contDiffAt_const.add (dFv kB).contDiff.contDiffAt).contMDiffAt
  have hf := (pP6 N kB q hx).comp x ha
  have hcoeff := (F.metric (t + tau / (N.scale⁻¹ ^ 2))).b4O hf
  unfold ddN
  exact hcoeff.const_smul (N.scale⁻¹ ^ 2 / (1 - tau))
private theorem xTO {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (i : Fin 3) :
    dFv kB (afE i) =
      (if i = 2 then Real.sqrt (1 - tau) else 1) • oK i := by
  change exG tau (lt_of_le_of_lt kB.2 zero_lt_one)
    ((RiemannianMetric.alu 2).symm (afE i)) = _
  rw [fkl]
  exact (l3o ⟨kB.1.le, kB.2⟩).2.1 i
private theorem xTP
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) (x : E3)
    (hx : ((0, z) + dFv kB x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (i j : Fin 3) :
    ddN N kB q z x
        (afE i) (afE j) =
      ((1 - tau)⁻¹ * (if i = 2 then Real.sqrt (1 - tau) else 1) *
        (if j = 2 then Real.sqrt (1 - tau) else 1)) *
        vh
          (fun y v w => N.scale⁻¹ ^ 2 *
            oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
              (exH N kB) y v w)
          (chartAt E2 q) ((0, z) + dFv kB x) i j := by
  let g := F.metric (t + tau / (N.scale⁻¹ ^ 2))
  let f := fun p : V => exH N kB ((chartAt E2 q).symm p.1, p.2)
  have hf := (pP6 N kB q hx).mdifferentiableAt (by simp)
  have heq := xTM g f
    (dFv kB).toContinuousLinearMap (0, z) x hf
  have hcoeff := dRk g q
    (exH N kB) ((0, z) + dFv kB x)
    ((pP5 N kB hx).mdifferentiableAt (by simp)) i j
  change (N.scale⁻¹ ^ 2 / (1 - tau)) *
    g.aiY (fun y => f ((0, z) + dFv kB y)) x
      (afE i) (afE j) = _
  erw [heq]
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
    xTO, map_smul, smul_apply, smul_eq_mul]
  change (N.scale⁻¹ ^ 2 / (1 - tau)) *
    ((if j = 2 then Real.sqrt (1 - tau) else 1) *
      ((if i = 2 then Real.sqrt (1 - tau) else 1) *
        g.aiY f ((0, z) + dFv kB x)
          (oK i) (oK j))) =
    _ * (N.scale⁻¹ ^ 2 * vh
      (oP g (exH N kB))
        (chartAt E2 q) ((0, z) + dFv kB x) i j)
  rw [hcoeff]
  simp only [RiemannianMetric.cGz, f, div_eq_mul_inv]
  ring
private theorem xTQ :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : uO.{u}} {t epsilon : ℝ},
      ∀ N : zS F t epsilon, epsilon ≤ 1 / 4 →
        ∀ {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) (q : aZ) {z : ℝ},
          z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ r : ℕ, r ≤ 4 → ∀ i j : Fin 3,
            ‖iteratedFDeriv ℝ r (fun x =>
              ddN N kB q z x
                (afE i) (afE j) -
              aYb x
                (afE i) (afE j)) 0‖ ≤
                  C * epsilon := by
  obtain ⟨C, hC, hbound⟩ := xTD
  let T := (RiemannianMetric.alu 2).symm
  let A := max 1 ‖T.toContinuousLinearMap‖
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨64 * C * A ^ 4, by positivity, ?_⟩
  intro F t epsilon N cQ tau kB q z hz r hr i j
  let L := dFv kB
  let B : abl := fun y v w => N.scale⁻¹ ^ 2 *
    oP (F.metric (t + tau / (N.scale⁻¹ ^ 2)))
      (exH N kB) y v w
  have hB : acF epsilon tau B := xTL N kB
  let E : V → ℝ := fun p => vh B (chartAt E2 q) p i j -
    ab6 tau (chartAt E2 q) p i j
  let m : ℝ := (1 - tau)⁻¹ * (if i = 2 then Real.sqrt (1 - tau) else 1) *
    (if j = 2 then Real.sqrt (1 - tau) else 1)
  have ha : 1 ≤ 1 - tau := by linarith [kB.2]
  have yT : Real.sqrt (1 - tau) ≤ 2 := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - tau)
    have hn := Real.sqrt_nonneg (1 - tau)
    nlinarith [kB.1]
  have aaY (a : Fin 3) : |(if a = 2 then Real.sqrt (1 - tau) else 1)| ≤ 2 := by
    split_ifs
    · simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using yT
    · norm_num
  have hm : |m| ≤ 4 := by
    dsimp only [m]
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    calc
      _ ≤ 1 * 2 * 2 := mul_le_mul
        (mul_le_mul (inv_le_one_of_one_le₀ ha) (aaY i) (abs_nonneg _) zero_le_one)
        (aaY j) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hL : ‖L.toContinuousLinearMap‖ ≤ 2 * A := by
    have hs := (l3o ⟨kB.1.le, kB.2⟩).1
    change ‖(exG tau (lt_of_le_of_lt kB.2 zero_lt_one) : V →L[ℝ] V).comp
      T.toContinuousLinearMap‖ ≤ 2 * A
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hs (le_max_right _ _) (norm_nonneg _) (by norm_num))
  have hpow : ‖L.toContinuousLinearMap‖ ^ r ≤ 16 * A ^ 4 := by
    calc
      _ ≤ (2 * A) ^ r := pow_le_pow_left₀ (norm_nonneg _) hL r
      _ ≤ (2 * A) ^ 4 := pow_le_pow_right₀ (by linarith) hr
      _ = _ := by ring
  have iJ : ∀ᶠ x : E3 in 𝓝 0,
      ((0, z) + L x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    have hc : ContinuousAt (fun x : E3 => ((0, z) + L x).2) 0 :=
      (continuous_snd.comp (continuous_const.add L.continuous)).continuousAt
    exact hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa only [map_zero, add_zero] using hz))
  have heq : (fun x : E3 => m * E ((0, z) + L x)) =ᶠ[𝓝 0]
      (fun x => ddN N kB q z x
          (afE i) (afE j) -
        aYb x
          (afE i) (afE j)) := by
    filter_upwards [iJ] with x hx
    rw [xTP N kB q z x hx i j,
      eSB q 0 x i j]
    have oq := (l3o ⟨kB.1.le, kB.2⟩).2.2
      q z (T x) i j
    change m * ab6 tau (chartAt E2 q) ((0, z) + L x) i j =
      ab6 0 (chartAt E2 q) (T x) i j at oq
    simp only [Prod.mk_zero_zero, zero_add]
    dsimp only [E]
    rw [mul_sub, oq]
  have hE : Qk ℝ ∞ E (0, z) :=
    pPY (lt_of_le_of_lt kB.2 zero_lt_one) hB q hz 0 ![i, j]
  have b4C : ‖iteratedFDeriv ℝ r E (0, z)‖ ≤ C * epsilon :=
    hbound N.epsilon_pos cQ ⟨kB.1.le, kB.2⟩ hB q hz r 0 (by omega) ![i, j]
  have hcomp := Poincare.Analysis.Calculus.fgZ
    L (fun p => E ((0, z) + p)) r 0
  simp only [map_zero, iteratedFDeriv_comp_add_left, add_zero] at hcomp
  have hnorm := hcomp.trans (mul_le_mul b4C hpow (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg hC.le N.epsilon_pos.le))
  have hsmooth : Qk ℝ ∞ (fun x : E3 => E ((0, z) + L x)) 0 := by
    have hE' : Qk ℝ ∞ E ((0, z) + L (0 : E3)) := by
      simpa only [map_zero, add_zero] using hE
    exact hE'.comp 0 (contDiffAt_const.add L.contDiff.contDiffAt)
  rw [← (heq.iteratedFDeriv ℝ r).self_of_nhds]
  change ‖iteratedFDeriv ℝ r (m • fun x : E3 => E ((0, z) + L x)) 0‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hsmooth.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs]
  exact (mul_le_mul hm hnorm (norm_nonneg _) (by norm_num)).trans_eq (by ring)
theorem xTI :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : uO.{u}} {t epsilon : ℝ},
      ∀ N : zS F t epsilon, epsilon ≤ 1 / 4 →
        ∀ {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) (q : aZ) {z : ℝ},
          z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ r : ℕ, r ≤ 4 →
            ‖iteratedFDeriv ℝ r (fun y => ddN N kB q z y -
              aYb y) 0‖ ≤ C * epsilon := by
  obtain ⟨C, hC, hbound⟩ := xTQ.{u}
  refine ⟨9 * C, by positivity, ?_⟩
  intro F t epsilon N cQ tau kB q z hz r hr
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex ((finRotate 3).symm)
  have hb (i : Fin 3) : b i = afE i := by
    simp only [b, afE, OrthonormalBasis.reindex_apply,
      Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis]
  have hN : Qk ℝ ∞ (ddN N kB q z) 0 :=
    xTN N kB q z
      (by simpa only [map_zero, add_zero] using hz)
  have h := aaI.es5 b
    (hN.sub ioe.contDiffAt) r
    (C := C * epsilon) (fun i j => ?_)
  · convert h using 1
    ring
  · simpa only [sub_apply, hb] using hbound N cQ kB q hz r hr i j
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem xVY
    (P : c2Y.{u}) {T₀ : ℝ≥0∞}
    (L : akC.{u} (acV T₀))
    {T : ℝ} (hT : 0 < T) (hsub : Icc (-T) 0 ⊆ acV T₀)
    (gamma : ℝ → L.carrier.carrier)
    (kN : ∀ s t : ℝ,
      (L.flow.metric 0).edist (gamma s) (gamma t) = ENNReal.ofReal |s - t|)
    {K : Set L.carrier.carrier} (hK : Qh K) {R₀ : ℝ}
    (hsep : ∀ t : ℝ, R₀ < t → ¬ JoinedIn Kᶜ (gamma (-t)) (gamma t)) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ∈ Icc (-T) 0, ∀ x,
        |(L.flow.connection t).iQ x| ≤ B) ∧
      ∃ C : d5.{u} 2, CompactSpace C.carrier ∧
        ∃ H : bY 2 C.carrier (Icc (-T) 0),
          (∀ t ∈ Icc (-T) 0, mC (H.metric t)) ∧
          (∀ t ∈ Icc (-T) 0, ∀ y, (H.connection t).aaO y) ∧
          (∀ t ∈ Icc (-T) 0, ∀ y, (H.connection t).iQ y ≤ B) ∧
          ∃ e : (C.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.carrier.carrier,
            (∀ z, (L.flow.metric 0).aiH gamma (e z) = z.2) ∧
            (∀ t ∈ Icc (-T) 0, ∀ (z : C.carrier × ℝ)
              (v w : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
              (L.flow.metric t).inner (e z)
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z v)
                (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e z w) =
                  (H.metric t).inner z.1 v.1 w.1 + v.2 * w.2) ∧
            (∀ t ∈ Icc (-T) 0, ∀ x,
              (H.connection t).aF (e.symm x).1 =
                (L.flow.connection t).aF x) ∧
            (∀ t ∈ Icc (-T) 0, ∀ x,
              (H.connection t).iQ (e.symm x).1 =
                (L.flow.connection t).iQ x) ∧
            (H.connection 0).aF (e.symm L.base).1 = 1 := by
  obtain ⟨B, hB, hbound, C, H, hc, hop, hnorm, e, jU, hm, hs, hn, hbase⟩ :=
    xWW P L hT hsub gamma kN
  let : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
  let : LocallyPathConnectedSpace C.carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) C.carrier
  let : PathConnectedSpace C.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : ConnectedSpace L.carrier.carrier := L.connectedSpace
  have ju (t : ℝ) : (e.toHomeomorph.symm (gamma t)).2 = t := by
    have h := jU (e.symm (gamma t))
    rw [e.apply_symm_apply] at h
    exact h.symm.trans ((L.flow.metric 0).faO kN t)
  have hcompact : Qh (univ : Set C.carrier) :=
    xWX e.toHomeomorph gamma ju hK hsep
  exact ⟨B, hB, hbound, C, ⟨hcompact⟩, H, hc, hop, hnorm, e, jU, hm, hs, hn, hbase⟩
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qe (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, MeasurableSpace (M k)]
  [∀ k, BorelSpace (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
theorem xWq
    (P : c2Y.{u})
    (H : ∀ k, zX (F k) (T k) (M k))
    (Q : ∀ k, arM (H k))
    (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
    (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
    (hdiv : Tendsto (fun k =>
      ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
    {κ r₀ : ℝ}
    (G : ewi
      (a10 H Q x hpos hdiv) κ r₀ ⊤)
    {K B : ℝ} {accuracy : ℕ → ℝ} (hK : 0 < K) (hB : 0 < B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (hconstant : ∀ k, (H k).awW = B)
    (horn : ∀ k, apt (Q k).extension (accuracy k))
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K)
    {pQV : ℝ} (xWS : 0 ≤ pQV)
    (hbound : ∀ t ≤ 0, ∀ y,
      (G.convergence.limit.flow.connection t).iQ y ≤ pQV)
    (γ : ℝ → G.convergence.limit.carrier.carrier)
    (hγ : ∀ s t : ℝ,
      (G.convergence.limit.flow.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ (Φ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
        G.convergence.limit.carrier.carrier) (q : aZ),
      Φ (q, 0) = G.convergence.limit.base ∧
        ∀ t ≤ 0, oP (G.convergence.limit.flow.metric t) Φ =
          ada t := by
  obtain ⟨C, hC⟩ := xWw
    P G xWS hbound γ hγ
  let : ConnectedSpace C.carrier := connectedSpace_iff_univ.mpr C.connected
  obtain ⟨A, _, ⟨aeV⟩, e, d7, _⟩ := hC
  let : CompactSpace C.carrier := aeV.compact
  have hno := xR0 H Q x hpos hdiv
    P.m04 hK hB aix hconstant horn hx fq G.convergence
  exact xWt P.m04 A.flow
    aeV.cSs G.convergence.limit.flow.metric
    (G.convergence.limit.flow.connection 0) e d7 G.convergence.limit.base
    G.convergence.limit.bC9 hno
end PoincareMT.M32
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aho.byV
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem l48
    (D : aO g) (D' : aO h) {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : Qj (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : Qd (𝓡 n) y,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {k : ℕ} {S : r6 n M k} {T : r6 n N k}
    (hS : vX S) (hT : vX T)
    (hST : ∀ y ∈ U, ∀ v,
      S y v = T (f y) (fun i => mfderiv (𝓡 n) (𝓡 n) f y (v i)))
    (m : ℕ) {x : M} (hx : x ∈ U) :
    g.acp (D.aaC S m) x =
      h.acp (D'.aaC T m) (f x) := by
  obtain ⟨e, he⟩ := hinv x hx
  obtain ⟨A, hA⟩ := (D'.bdw hT m).1 (f x)
  apply g.fFh h _ _ x (f x) e.toLinearEquiv
      (fun u v => ?_) (fun v => ?_) A hA
  · change h.inner (f x) (e u) (e v) = g.inner x u v
    have heval (v : Qd (𝓡 n) x) : e v = mfderiv (𝓡 n) (𝓡 n) f x v :=
      congrArg (fun L => L v) he
    simpa only [heval] using (d7 x hx u v).symm
  · have heval (v : Qd (𝓡 n) x) : e v = mfderiv (𝓡 n) (𝓡 n) f x v :=
      congrArg (fun L => L v) he
    simpa only [ContinuousLinearEquiv.coe_toLinearEquiv, heval] using
      D.fFg D' hU hf hinv d7 hS hT hST m hx v
def dE0
    {g₀ : RiemannianMetric n (Qa ℝ (Fin n))}
    (D₀ : aO g₀) (p : Qa ℝ (Fin n))
    {α : ℝ} (hα : 0 < α) : ℝ :=
  (fYU D₀ p hα).choose
theorem x2p
    {g₀ : RiemannianMetric n (Qa ℝ (Fin n))}
    (D₀ : aO g₀) (p : Qa ℝ (Fin n))
    {α : ℝ} (hα : 0 < α) : 0 < dE0 D₀ p hα :=
  (fYU D₀ p hα).choose_spec.1
theorem x2q
    {g₀ : RiemannianMetric n (Qa ℝ (Fin n))}
    (D₀ : aO g₀) (p : Qa ℝ (Fin n))
    {α : ℝ} (hα : 0 < α)
    {gM hM : RiemannianMetric n M} (DM : aO gM) (DH : aO hM)
    {f : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hp : p ∈ U) (hf : Qj (𝓡 n) (𝓡 n) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ v w : Qa ℝ (Fin n),
      g₀.inner y v w = gM.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v)
        (mfderiv (𝓡 n) (𝓡 n) f y w))
    (lZ : ∀ r : ℕ, r ≤ 2 → gM.acp
      (DM.aaC
        (fun y (v : Fin 2 → Qd (𝓡 n) y) =>
          hM.inner y (v 0) (v 1) - gM.inner y (v 0) (v 1)) r)
      (f p) < dE0 D₀ p hα) :
    |DH.aF (f p) - D₀.aF p| < α := by
  have hB : ContDiffOn ℝ ∞ (hM.c7 f) U := by
    intro y hy
    exact (hM.aii
      (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hpos (y : Qa ℝ (Fin n)) (hy : y ∈ U)
      (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
      0 < hM.c7 f y v v := by
    obtain ⟨e, he⟩ := hinv y hy
    apply hM.pos
    intro hz
    apply hv
    apply e.injective
    calc
      e v = mfderiv (𝓡 n) (𝓡 n) f y v := congrArg (fun L => L v) he
      _ = 0 := hz
      _ = e 0 := (map_zero e).symm
  obtain ⟨hE, V, hV, hpV, hVU, cO9⟩ := RiemannianMetric.kNV
    hU hp (hM.c7 f) hB
    (fun y _ v w => hM.symm (f y) _ _) hpos
  let DE := hE.a6k
  have iyF (y : Qa ℝ (Fin n)) (hy : y ∈ V)
      (v w : Qa ℝ (Fin n)) :
      hE.inner y v w = hM.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v)
        (mfderiv (𝓡 n) (𝓡 n) f y w) := by
    change hE.jd y v w = hM.c7 f y v w
    rw [cO9 y hy]
  have nQ (r : ℕ) :
      g₀.acp (D₀.aaC
        (chY g₀ hE) r) p =
      gM.acp (DM.aaC
        (fun y (v : Fin 2 → Qd (𝓡 n) y) =>
          hM.inner y (v 0) (v 1) - gM.inner y (v 0) (v 1)) r) (f p) := by
    apply l48 D₀ DM hV (hf.mono hVU)
      (fun y hy => hinv y (hVU hy)) (fun y hy => d7 y (hVU hy))
      (izA g₀ hE)
      ((Poincare.bY.ad8.bES hM).sub
        (Poincare.bY.ad8.bES gM))
      (fun y hy v => ?_) r hpV
    exact congrArg₂ (· - ·) (iyF y hy (v 0) (v 1))
      (d7 y (hVU hy) (v 0) (v 1))
  have hscalar := (fYU D₀ p hα).choose_spec.2
    hE DE (fun r hr => (nQ r).trans_lt (lZ r hr))
  have aeF := DE.av9 DH hV
    (hf.mono hVU) iyF hpV
  rwa [aeF] at hscalar
end PoincareMT.aho.byV
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x0R
    (H : zX F T M) (g9 : kD.{u})
    (x : H.aej g9) (v w : Qd (𝓡 3) x) :
    Tendsto (fun t => (H.reference.flow.connection t).e4 (x : M) v w) (𝓝[<] T)
      (𝓝 ((H.agV g9).e4 x v w)) := by
  let p := extChartAt (𝓡 3) x x
  have hp : p ∈ (extChartAt (𝓡 3) x).target := mem_extChartAt_target x
  have hi := Poincare.Manifold.VectorField.b4g
    (I := 𝓡 3) hp
  obtain ⟨a, ha⟩ := hi.surjective v
  obtain ⟨b, hb⟩ := hi.surjective w
  have nQ (m : ℕ) (_hm : m ≤ 2) :=
    (H.l41 g9 x m isCompact_singleton
      (singleton_subset_iff.mpr hp)).tendsto_at (mem_singleton p)
  have h := aho.x1e
    H.reference.flow.metric H.reference.flow.connection (H.awp g9)
    (H.agV g9) (x : M) x p a b
    (H.jWx g9 x hp) hp nQ
  have hM : (extChartAt (𝓡 3) (x : M)).symm p = (x : M) := extChartAt_to_inv (x : M)
  have hX : (extChartAt (𝓡 3) x).symm p = x := extChartAt_to_inv x
  have hD := H.jWy g9 x hp
  have hDa := (congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ]
    Qa ℝ (Fin 3) => L a) hD).trans ha
  have hDb := (congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ]
    Qa ℝ (Fin 3) => L b) hD).trans hb
  have hsource (t : ℝ) := congrArg
    (fun z : M × Qa ℝ (Fin 3) × Qa ℝ (Fin 3) =>
      (H.reference.flow.connection t).e4 z.1 z.2.1 z.2.2)
    (show ((extChartAt (𝓡 3) (x : M)).symm p,
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (x : M)).symm p a,
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (x : M)).symm p b) =
        ((x : M), v, w) from Prod.ext hM (Prod.ext hDa hDb))
  have htarget := congrArg
    (fun z : H.aej g9 × Qa ℝ (Fin 3) ×
        Qa ℝ (Fin 3) => (H.agV g9).e4 z.1 z.2.1 z.2.2)
    (show ((extChartAt (𝓡 3) x).symm p,
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm p a,
      mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm p b) = (x, v, w) by
      exact Prod.ext hX (Prod.ext ha hb))
  exact htarget ▸ h.congr hsource
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.aho
structure aXs where
  slice : l5.{u}
  metric : RiemannianMetric 3 slice.carrier
  connection : aO metric
def aXs.jW3 (F : uO.{u}) (t : ℝ) : aXs.{u} :=
  ⟨F.slice t, F.metric t, F.connection t⟩
end PoincareMT.aho
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
def gJm (H : zX F T M)
    (g9 : kD.{u}) : l5.{u} where
  carrier := H.aej g9
  topologicalSpace := inferInstance
  measurableSpace := inferInstance
  borelSpace := inferInstance
  chartedSpace := inferInstance
  isManifold := inferInstance
  t2Space := inferInstance
  t3Space := inferInstance
  abd := inferInstance
def izU (H : zX F T M)
    (g9 : kD.{u}) : aho.aXs.{u} :=
  ⟨H.gJm g9, H.awp g9, H.agV g9⟩
def aYf (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) : aho.aXs.{u} :=
  if t = T then H.izU g9 else aho.aXs.jW3 F t
@[simp] theorem edb
    (H : zX F T M) (g9 : kD.{u}) :
    H.aYf g9 T = H.izU g9 := by
  simp [aYf]
theorem gJv
    (H : zX F T M) (g9 : kD.{u})
    {t : ℝ} (ht : t ≠ T) :
    H.aYf g9 t = aho.aXs.jW3 F t := by
  simp only [aYf, if_neg ht]
def cTH (H : zX F T M)
    (g9 : kD.{u}) : Set ℝ := by
  classical
  exact if H.reference.anV.Nonempty then Icc 0 T else F.interval
theorem x7L
    (H : zX F T M) (g9 : kD.{u}) :
    (H.cTH g9).OrdConnected := by
  unfold cTH
  split_ifs
  · exact ordConnected_Icc
  · exact F.aJd
theorem jWY
    (H : zX F T M) (g9 : kD.{u}) :
    F.interval ⊆ H.cTH g9 := by
  unfold cTH
  split_ifs
  · exact H.dFp.trans Ico_subset_Icc_self
  · exact subset_rfl
theorem l56
    (H : zX F T M) (g9 : kD.{u}) :
    H.cTH g9 ⊆ F.interval ∪ {T} := by
  unfold cTH
  split_ifs
  · intro t ht
    rcases ht.2.eq_or_lt with h | h
    · exact Or.inr h
    · exact Or.inl (H.dFq ⟨ht.1, h⟩)
  · exact subset_union_left
theorem x7M
    (H : zX F T M) (g9 : kD.{u}) :
    (H.cTH g9).Nontrivial :=
  F.cAw.mono (H.jWY g9)
theorem pT4
    (H : zX F T M) (g9 : kD.{u}) :
    T ∈ H.cTH g9 ↔ H.reference.anV.Nonempty := by
  have hT : 0 < T :=
    (H.dU2 H.reference.fYL).trans_lt H.reference.ag9
  simp only [cTH]
  split_ifs with h
  · simp only [h, iff_true]
    exact ⟨hT.le, le_rfl⟩
  · simp only [h, iff_false]
    exact H.eVx
theorem x7N
    (H : zX F T M) (g9 : kD.{u}) (t : ℝ) :
    Nonempty (H.aYf g9 t).slice.carrier ↔ t ∈ H.cTH g9 := by
  classical
  by_cases ht : t = T
  · subst t
    rw [H.edb g9, H.pT4 g9]
    exact nonempty_subtype
  · rw [H.gJv g9 ht]
    change Nonempty (F.slice t).carrier ↔ _
    rw [F.aXf]
    constructor
    · exact fun h => H.jWY g9 h
    · intro h
      rcases H.l56 g9 h with h | h
      · exact h
      · exact (ht h).elim
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem py9 {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (x : (slice J t).carrier) : ¬ Qh (connectedComponent x) := by
  have : ConnectedSpace (slice J t).carrier :=
    (ase ht).toHomeomorph.connectedSpace_iff.mpr inferInstance
  intro hc
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hc
  have him : (ase ht) '' (univ : Set (slice J t).carrier) = univ := by
    rw [image_univ]
    exact (ase ht).surjective.range_eq
  exact noncompact_univ cZ
    (him ▸ hc.image (ase ht).continuous)
theorem pyZ (P : aov) :
    ∃ delta A : ℝ, 0 < delta ∧ 0 < A ∧
      ∀ epsilon C : ℝ, epsilon ≤ delta →
        ∀ (_atlas : a4w) (g₀ : k5)
          (F : anL g₀) (t : ℝ)
          (x : ((aNe F.base.flow).slice t).carrier),
          aRg (F := aNe F.base.flow) t x epsilon C →
          (∀ v : Qd (𝓡 3) x,
            ((aNe F.base.flow).metric t).inner x v v = 1 →
            |mvfderiv (𝓡 3) ((aNe F.base.flow).connection t).aF x v| ≤
              max A C * ((aNe F.base.flow).connection t).aF x ^
                (3 / 2 : ℝ)) ∧
          |(F.connection t).laplacian (F.connection t).aF x.val +
              2 * (F.connection t).z6 x.val| ≤
            max A C * ((F.connection t).aF x.val) ^ 2 := by
  obtain ⟨delta, A, hdelta, hA, ach⟩ := w6D P
  refine ⟨min delta (1 / 4), A, lt_min hdelta (by norm_num), hA, ?_⟩
  intro epsilon C he atlas g₀ F t x ae8
  have bWZ : epsilon ≤ delta := he.trans (min_le_left _ _)
  have aSk : epsilon < 1 / 2 := lt_of_le_of_lt (he.trans (min_le_right _ _)) (by norm_num)
  have ana : Icc (-(1 / 2) : ℝ) 0 ⊆ Ioc (-1 : ℝ) 0 := by
    intro u hu
    exact ⟨by linarith [hu.1], hu.2⟩
  cases ae8 with
  | b9 N hcenter =>
    subst x
    obtain ⟨oD, htime⟩ := ach epsilon bWZ atlas g₀ F t N.center.val _
      (pza P atlas N aSk) ana
    have hs := scalar_eq P F.base.flow N.center.property N.center.val
    constructor
    · intro v hv
      calc
        _ = |mvfderiv (𝓡 3) (F.connection t).aF N.center.val
            (mfderiv (𝓡 3) (𝓡 3)
              (Subtype.val : (slice (Ico 0 F.base.lifetime) t).carrier → cZ)
              N.center v)| :=
          congrArg abs (lSd P F.base.flow N.center.property N.center v)
        _ ≤ A * (F.connection t).aF N.center.val ^ (3 / 2 : ℝ) := oD _ hv
        _ ≤ max A C * (F.connection t).aF N.center.val ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
            (pza P atlas N aSk).ahx.le _)
        _ = _ := congrArg (fun r : ℝ => max A C * r ^ (3 / 2 : ℝ)) hs.symm
    · exact htime.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  | cap N _ hC hD hx =>
    have hb := w6E N hx
    have hxU : x ∈ N.carrier := by
      have hc := N.ar6 ▸ hx
      have hclosed := interior_subset hc
      exact (N.al8 ▸ hclosed).1
    have hpos := N.ahx x hxU
    rw [hD] at hb
    rw [hD] at hpos
    have hs := scalar_eq P F.base.flow x.property x.val
    constructor
    · intro v hv
      exact (hb.1 v hv).trans (mul_le_mul_of_nonneg_right
        (hC.trans (le_max_right _ _)) (Real.rpow_nonneg hpos.le _))
    · calc
        _ = |((aNe F.base.flow).connection t).laplacian
            ((aNe F.base.flow).connection t).aF x +
            2 * ((aNe F.base.flow).connection t).z6 x| :=
          congrArg abs (jOF P F.base.flow x.property x.val).symm
        _ ≤ N.aan *
            (((aNe F.base.flow).connection t).aF x) ^ 2 := hb.2
        _ ≤ max A C * (((aNe F.base.flow).connection t).aF x) ^ 2 :=
          mul_le_mul_of_nonneg_right (hC.trans (le_max_right _ _)) (sq_nonneg _)
        _ = _ := congrArg (fun r : ℝ => max A C * r ^ 2) hs
  | component N _ =>
    exact (py9 x.property N.basepoint
      (N.arX ▸ N.compact)).elim
  | round N _ =>
    exact (py9 x.property N.basepoint
      (N.arX ▸ N.compact)).elim
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem w7c {g₀ : k5}
    (F : anL g₀) (Good : ℝ → cZ → Prop)
    (H : ℝ) (hH : 0 < H)
    (hbad : ∀ B : ℝ, 0 < B → ∃ t ∈ Ico 0 F.base.lifetime,
      ∃ x : cZ, B ≤ (F.connection t).aF x ∧
        ¬Good t x) :
    ∃ t ∈ Ico 0 F.base.lifetime, ∃ x : cZ,
      H ≤ (F.connection t).aF x ∧
      ¬Good t x ∧
      ∀ s ∈ Ico 0 F.base.lifetime, s ≤ t → ∀ y : cZ,
        4 * (F.connection t).aF x ≤ (F.connection s).aF y →
          Good s y := by
  obtain ⟨T, hT, z, hz, w7d⟩ := hbad (2 * H) (by positivity)
  let S : Set ℝ := {r | ∃ s ∈ Icc 0 T, ∃ y : cZ,
    r = (F.connection s).aF y ∧
      ¬Good s y}
  have aqD : (F.connection T).aF z ∈ S :=
    ⟨T, ⟨hT.1, le_rfl⟩, z, rfl, w7d⟩
  have hnonempty : S.Nonempty := ⟨_, aqD⟩
  obtain ⟨K, _, hK⟩ := F.base.bf1 T hT.1 hT.2
  have hbounded : BddAbove S := by
    refine ⟨9 * K, ?_⟩
    rintro r ⟨s, hs, y, rfl, _⟩
    have hn := (le_abs_self _).trans (hK s hs y)
    have hscalar := M10.cS3
      (F.base.flow.metric s) (F.base.flow.connection s) y
    norm_num at hscalar
    change |(F.connection s).aF y| ≤
      9 * (F.connection s).iQ y at hscalar
    change (F.connection s).iQ y ≤ K at hn
    linarith [le_abs_self ((F.connection s).aF y)]
  have hsup : 2 * H ≤ sSup S := hz.trans (le_csSup hbounded aqD)
  have lSm : 0 < sSup S := (by positivity : 0 < 2 * H).trans_le hsup
  obtain ⟨r, ⟨t, ht, x, rfl, fWm⟩, abo⟩ :=
    exists_lt_of_lt_csSup hnonempty (half_lt_self lSm)
  have hQ : H ≤ (F.connection t).aF x := by linarith
  refine ⟨t, ⟨ht.1, ht.2.trans_lt hT.2⟩, x, hQ, fWm, ?_⟩
  intro s hs hst y tW
  by_contra w7e
  have hmem : (F.connection s).aF y ∈ S :=
    ⟨s, ⟨hs.1, hst.trans ht.2⟩, y, rfl, w7e⟩
  have j4 := le_csSup hbounded hmem
  linarith
theorem w7a {g₀ : k5}
    (F : anL g₀) (Good : ℝ → cZ → Prop)
    (H₀ : ℝ) (hH₀ : 0 < H₀)
    (hbad : ∀ B : ℝ, 0 < B → ∃ t ∈ Ico 0 F.base.lifetime,
      ∃ x : cZ, B ≤ (F.connection t).aF x ∧
        ¬Good t x) :
    ∃ (t : ℕ → ℝ) (x : ℕ → cZ),
      (∀ k, t k ∈ Ico 0 F.base.lifetime) ∧
      (∀ k : ℕ, H₀ + (k : ℝ) ≤ (F.connection (t k)).aF (x k)) ∧
      (∀ k, ¬Good (t k) (x k)) ∧
      Tendsto (fun k => (F.connection (t k)).aF (x k)) atTop atTop ∧
      ∀ k, ∀ s ∈ Ico 0 F.base.lifetime, s ≤ t k → ∀ y : cZ,
        4 * (F.connection (t k)).aF (x k) ≤
            (F.connection s).aF y →
          Good s y := by
  have ao3 (k : ℕ) := w7c
    F Good (H₀ + (k : ℝ)) (by positivity) hbad
  choose t ht x hx fWm bFZ using ao3
  refine ⟨t, x, ht, hx, fWm, ?_, bFZ⟩
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b - H₀)]
    with k hk
  linarith [hx k]
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.lN.aiF
private theorem w7v {Q S T : ℝ} (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T)
    (j4 : T ≤ 2 * Q * S) :
    Real.sqrt ((1 + 1 / 2) / Q) * S ^ (-1 / 2 : ℝ) ≤ 2 * T ^ (-1 / 2 : ℝ) ∧
      Real.sqrt ((1 + 1 / 2) / Q) ^ 3 * S ^ (-3 / 2 : ℝ) ≤
        8 * T ^ (-3 / 2 : ℝ) := by
  let m := Real.sqrt ((1 + 1 / 2) / Q)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hmsq : m ^ 2 * Q = 3 / 2 := by
    rw [Real.sq_sqrt (div_nonneg (by norm_num) hQ.le), div_mul_cancel₀ _ hQ.ne']
    norm_num
  have acM : m * Real.sqrt T ≤ 2 * Real.sqrt S := by
    have hmul := mul_le_mul_of_nonneg_left j4 (sq_nonneg m)
    have hs := Real.sq_sqrt hS.le
    have ht := Real.sq_sqrt hT.le
    have hrel : m ^ 2 * T ≤ 3 * S := by
      nlinarith [congrArg (fun z : ℝ => z * S) hmsq]
    nlinarith [sq_nonneg (m * Real.sqrt T - 2 * Real.sqrt S),
      Real.sqrt_nonneg S, Real.sqrt_nonneg T]
  have kF (x : ℝ) (hx : 0 ≤ x) : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  have fO : m * S ^ (-1 / 2 : ℝ) ≤ 2 * T ^ (-1 / 2 : ℝ) := by
    rw [kF S hS.le, kF T hT.le, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr hS) (Real.sqrt_pos.mpr hT)).mpr acM
  have aGy (x : ℝ) (hx : 0 ≤ x) : x ^ (-3 / 2 : ℝ) = (x ^ (-1 / 2 : ℝ)) ^ 3 := by
    rw [show (-3 / 2 : ℝ) = (-1 / 2) * (3 : ℕ) by norm_num]
    exact Real.rpow_mul_natCast hx _ _
  refine ⟨fO, ?_⟩
  have bav := pow_le_pow_left₀ (mul_nonneg hm (Real.rpow_nonneg hS.le _)) fO 3
  rw [mul_pow, mul_pow, ← aGy S hS.le, ← aGy T hT.le] at bav
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using bav
theorem w7w (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (j : ℕ) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    ∀ N : nJ (L.limit.flow.metric 0), N.connection = L.limit.flow.connection 0 →
      IsCompact (closure N.carrier) → closure N.carrier ⊆ L.exhaustion.space j →
      ∃ k₀ : ℕ, j ≤ k₀ ∧ ∀ k ≥ k₀,
        let f : L.limit.rS.carrier → cZ :=
          fun z => ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
        let R := aem (E.flow.metric (t (L.subsequence k)))
          (E.flow.connection (t (L.subsequence k))) (f '' N.carrier)
        aog (E.flow.metric (t (L.subsequence k))) (f '' N.carrier) <
          ENNReal.ofReal (2 * N.aan * R ^ (-1 / 2 : ℝ)) ∧
        m7 (E.flow.metric (t (L.subsequence k))) (f '' N.carrier) <
          ENNReal.ofReal (8 * N.aan * R ^ (-3 / 2 : ℝ)) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  intro N aeS hcompact hU
  obtain ⟨y, hy⟩ := N.aA1
  have hyU : y ∈ N.carrier := by
    have hc := N.ar6 ▸ hy
    exact (N.al8 ▸ interior_subset hc).1
  have hnonempty : N.carrier.Nonempty := ⟨y, hyU⟩
  have hcont : Continuous N.connection.aF :=
    (Proofs.M09.b1D P.curvature N.connection).continuous
  obtain ⟨a, b, _, _, hbounds⟩ := N.lSn hcont
  let S := aem (L.limit.flow.metric 0) N.connection N.carrier
  have hS : 0 < S := by
    apply (N.ahx y hyU).trans_le
    apply le_csSup (a := N.connection.aF y)
      (show BddAbove (range fun z : N.carrier => N.connection.aF z) from ?_)
      ⟨⟨y, hyU⟩, rfl⟩
    refine ⟨b, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (hbounds z (subset_closure z.property)).2
  let f (k : ℕ) : L.limit.rS.carrier → cZ :=
    fun z => ((L.embedding k).forward 0
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let R (k : ℕ) := aem (E.flow.metric (t (L.subsequence k)))
    (E.flow.connection (t (L.subsequence k))) (f k '' N.carrier)
  let Q (k : ℕ) := (afJ P E t x ht hR).scale (L.subsequence k)
  have hlim : Tendsto (fun k => R k / Q k) atTop (𝓝 S) := by
    simpa only [S, aeS] using
      w7m P E t x ht hR L j N.carrier hnonempty hcompact hU
  have adX : ∀ᶠ k in atTop, 0 < R k / Q k ∧ R k / Q k < 2 * S :=
    hlim.eventually (inter_mem (eventually_gt_nhds hS)
      (eventually_lt_nhds (by linarith : S < 2 * S)))
  obtain ⟨ks, hks⟩ := eventually_atTop.mp adX
  obtain ⟨kd, _, hdiam⟩ := w7j
    P E t x ht hR L j (1 / 2) (by norm_num) N hcompact hU
  obtain ⟨kv, _, z9⟩ := w7h
    P E t x ht hR L j (eta := 1 / 2) (by norm_num) (by norm_num) N hcompact hU
  refine ⟨max j (max ks (max kd kv)), le_max_left _ _, ?_⟩
  intro k hk
  have hkS : ks ≤ k := by omega
  have hkD : kd ≤ k := by omega
  have hkV : kv ≤ k := by omega
  have hQ : 0 < Q k := (L.embedding k).iO
  have aja : 0 < R k := by
    have h := (lt_div_iff₀ hQ).mp (hks k hkS).1
    simpa only [zero_mul] using h
  have etb : R k ≤ 2 * Q k * S := by
    have h := (div_lt_iff₀ hQ).mp (hks k hkS).2
    nlinarith
  obtain ⟨hsize, w7x⟩ := w7v hQ hS aja etb
  constructor
  · refine (hdiam k hkD).trans_le (ENNReal.ofReal_le_ofReal ?_)
    change Real.sqrt ((1 + 1 / 2) / Q k) * (N.aan * S ^ (-1 / 2 : ℝ)) ≤
      2 * N.aan * R k ^ (-1 / 2 : ℝ)
    nlinarith [mul_le_mul_of_nonneg_left hsize N.axN.le]
  · have hv := z9 k hkV
    change m7 (E.flow.metric (t (L.subsequence k))) (f k '' N.carrier) <
      ENNReal.ofReal (Real.sqrt ((1 + 1 / 2) / Q k) ^ 3) *
        (ENNReal.ofReal N.aan * ENNReal.ofReal (S ^ (-3 / 2 : ℝ))) at hv
    rw [← ENNReal.ofReal_mul N.axN.le,
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) 3)] at hv
    refine hv.trans_le (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_left w7x N.axN.le]
end PoincareMT.lN.aiF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "E3" => EuclideanSpace ℝ (Fin 3)
private theorem lTv
    {M : Type*} [Qc M] [Qe E3 M] [Qf (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (heq : g = h)
    (D : aO g) (D' : aO h) (x : M) :
    D.aF x = D'.aF x := by
  subst h
  exact D.aMm D' x
theorem xb6 (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (kappa : ℝ)
    (A : bPZ L.limit kappa) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∀ (epsilon : ℝ) (N : amh A.solution 0 epsilon)
      (_he : epsilon ≤ 1 / 24) (_hcenter : N.center = L.limit.base)
      (j : ℕ) (_hstage : closure N.adU.carrier ⊆ L.exhaustion.space j) (C : ℝ),
      ∀ᶠ k in atTop, aRg
        (F := aNe E.flow.base.flow) (t (L.subsequence k))
        ((ase (ht (L.subsequence k))).symm (x (L.subsequence k))) epsilon C := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace E3 L.limit.carrier.carrier := L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  intro epsilon N he hcenter j agz C
  have hscalar : (A.solution.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact (lTv (A.ahN 0 le_rfl)
      (A.solution.flow.connection 0) (L.limit.flow.connection 0) L.limit.base).trans
        L.limit.bC9
  have mK : aiP epsilon (Ioc (-1 : ℝ) 0)
      (fun u => oP (L.limit.flow.metric u) N.adU.cO) := by
    apply jRh _ N.aj0
    intro u hu z _ v w
    rw [hscalar, div_one, zero_add, one_mul, A.ahN u hu.2]
  have lS0 := xck P E.atlas E t x ht hR L
    (A.solution.flow.metric 0) N.adU (A.ahN 0 le_rfl)
    (N.aZU.symm ▸ he) (N.bhz.trans hcenter)
    (N.adU.isCompact_closure (A.solution.complete 0 le_rfl)) j agz
    (Ioc (-1 : ℝ) 0) (Icc (-1 : ℝ) 0) isCompact_Icc
    (fun _ hu => hu.2) (fun _ hu => ⟨hu.1.le, hu.2⟩)
    (N.aZU.symm ▸ mK)
  filter_upwards [lS0] with k hk
  obtain ⟨K⟩ := hk
  exact N.aZU ▸ K.lSt P subset_rfl
end PoincareMT.lN.aiF
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem sG2
    (g9 : kD.{u})
    (P58 : bR3.{u}) :
    kJZ.{u} := by
  have core :
      (∀ (n : ℕ) (M : Type u) [Qc M]
        [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g), D.adt) →
      (∀ (n : ℕ) (M : Type u) [Qc M]
        [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        (J : Set ℝ) (F : bY n M J),
        Qj ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × M => (F.connection p.1).aF p.2) (J ×ˢ Set.univ)) →
      kJX.{u} := by
    intro tensor scalar
    exact sGF tensor scalar sG3
  exact { tokJX := core g9.acO g9.azp
          d3k := sGh P58 }
theorem sG4 : kJZ.{u} :=
  sG2 aXQ gl3
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open ahp adw Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qb E2 S2}
theorem zP9
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real)
    (H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh)
    (E F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aRv : ∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y)
    (cUB : ∀ D ∈ data.ends.caps, EqOn (E ∘ g) g (D.chart '' closedBall (0 : E2) 1))
    (brA : EqOn F id data.toalJ.aqh)
    (bkx : ∀ q : S2, F (H (data.toalJ.flatten (g q))) =
      data.toalJ.flatten (E (g q)))
    (btA : ∀ i, ∃ U : Set E3, IsOpen U ∧
      (fun x => data.toalJ.aa7 (data.am9 i x)) ''
        sphere (0 : E2) 1 ⊆ U ∧
      (E '' range g) ∩ U =
        (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U)
    {c : Real} (hlc : data.ends.adT < c) (_hcu : c < data.ends.adM) :
    ∃ K : Set E3, Qh K ∧
      ∃ R : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, R y = y) ∧
        EqOn R id (data.toalJ.flatten.symm ''
          data.toalJ.aqh ∪ {y | c ≤ inner Real (M.v : E3) y}) ∧
        ∀ j : data.ends.aE1,
          R '' ((E ∘ g) '' aQL data.ends (.inl j)) =
            data.toalJ.flatten.symm ''
              data.toalJ.awq (data.labels.symm (.inl j)) := by
  classical
  obtain ⟨r, δ, hr, hδ, hδr, Q, C, hQ, hQc, bTi, lP, hCs,
      aAA, bwB, coi, hconstant, hnormal⟩ :=
    zO3 data hg Φ χ H hH hχ
      apm ae0 E F aRv cUB brA bkx btA
  choose a s hs ha A Na Nm mvN mvO adr hA hNa hNm using hnormal
  choose η hη kF using adr
  let idx : data.ends.aE1 → Fin 3 := fun j => data.labels.symm (.inl j)
  have hidx : Injective idx := data.labels.symm.injective.comp Sum.inl_injective
  let actual : data.ends.aE1 → Set E3 :=
    fun j => (E ∘ g) '' aQL data.ends (.inl j)
  let model : data.ends.aE1 → Set E3 :=
    fun j => (fun q : S2 => data.toalJ.aa7 q) ''
      data.toalJ.a8e (idx j)
  let rE := data.toalJ.flatten.symm '' data.toalJ.aqh
  have zQd : IsClosed rE :=
    ((qwY data).image
      data.toalJ.flatten.symm.contMDiff.continuous).isClosed
  have mvQ : ∀ y ∈ rE, data.ends.adT ≤ inner Real (M.v : E3) y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hy
    apply ((frw data _).mp ?_).2.1
    simpa only [Diffeomorph.apply_symm_apply] using hz
  have hcard : Nat.card data.ends.aE1 = 1 ∨ Nat.card data.ends.aE1 = 2 :=
    (qw6 data).imp And.left And.left
  obtain ⟨K, hK, R, iJc, bfi, b0t⟩ :=
    qx0 hcard
      (norm_eq_of_mem_sphere M.v) data.ends.adT A actual model
      (by
        intro i j hij
        have hh := qx4 data E (fun h => hij (hidx h))
        simpa only [idx, data.labels.apply_symm_apply] using hh)
      (fun _ _ hij => qx5 data (fun h => hij (hidx h)))
      (by
        intro j y hy
        obtain ⟨q, hq, rfl⟩ := hy
        simpa only [comp_apply, aRv] using qx2 data j hq)
      (by
        intro j y hy
        obtain ⟨q, hq, rfl⟩ := hy
        exact zP6 data (idx j)
          (j70 data Φ χ H hH hχ apm ae0
            (idx j) j (data.labels.apply_symm_apply _)).1 hq)
      a s ha hs Na Nm Q hQ η hη
      (fun j y hy => (kF j y hy).1) (fun j y hy => (kF j y hy).2)
      mvN mvO
      (by
        intro j
        simpa only [data.labels.apply_symm_apply, ← hA j] using hNa j)
      (by intro j; simpa only [← hA j] using hNm j)
      (show IsClosed (rE ∪ {y : E3 | c ≤ inner Real (M.v : E3) y}) from
        zQd.union (isClosed_le continuous_const (by fun_prop)))
      (by
        intro y hy
        rcases hy with hy | hy
        · exact mvQ y hy
        · exact hlc.le.trans hy)
      (by
        intro j arx
        obtain ⟨w, hw, _, kO⟩ := zO4
          data Φ χ H hH hχ apm ae0 hr Q hQ C hCs aAA bwB
          A (fun k => (hA k).symm) j arx
        obtain ⟨u, hu, _, _, auI⟩ := qxN hlc Q (A j) hw kO
        exact ⟨u, hu, auI⟩)
  refine ⟨K, hK, R, iJc, bfi, ?_⟩
  intro j
  rw [j8d]
  exact b0t j
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
  {h : Qb (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
theorem abfS
    (hS : S.space = source)
    (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q, (f x : V3) = h (coordinates x))
    (period : Circle ≃ₜ Q) {R : Set s.Carrier} (he : j3 s.charts R)
    (f₀ : P2 → s.Carrier) (hf : e5 s.charts f₀ Ann)
    (hin : MapsTo f₀ Ann R)
    (kZ : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (oL : ∀ b z, f₀ (ab3 b z) = s.aRB hS b (period z))
    (M : Annuli.asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (Annuli.arZ s.charts f₀ Ann R x y)) :
    ∃ g : P2 → s.Carrier, e5 s.charts g Ann ∧
      IsEmbedding (fun x : Ann ↦ g x) ∧ MapsTo g Ann R ∧
      (∀ x ∈ Ann, g x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      ∀ b z, g (ab3 b z) = s.aRB hS b (period z) := by
  classical
  generalize hn : Nat.card (ConnectedComponents (aac f₀ Ann)) = n
  induction n using Nat.strong_induction_on generalizing f₀ with
  | h n ih =>
    by_cases hz : Nat.card (ConnectedComponents (aac f₀ Ann)) = 0
    · exact ⟨f₀, hf, M.q5o
        Annuli.dJr hf.continuousOn hz, hin, kZ, oL⟩
    obtain ⟨g, hg, aEK, aQQ, c5A, f9T, dho, ⟨N⟩, hdec⟩ :=
      abfT L retained s hS ae5 period he f₀ hf hin
        kZ oL M hinterior mD (Nat.pos_of_ne_zero hz)
    rw [hn] at hdec
    exact ih _ hdec g hg aEK aQQ c5A N f9T dho rfl
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem q1v
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qb X V3) (R : Set X) (hR : j3 e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D2, R)) (gamma : C(Q2, F))
    (kN : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (J : Subgroup (FundamentalGroup F (gamma ajf))) (hJ : J.Normal)
    (abY : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ∉ J) :
    Nonempty (khJ e R F (gamma ajf) J) := by
  let := hJ
  obtain ⟨g, S, r, C, s0, st, _hS, hs0, hreach, ⟨terminal⟩⟩ :=
    aaU.aa3D hR hF aRc f gamma kN J abY
  obtain ⟨folded⟩ := aaU.aa3E hR hF aRc hreach terminal
  exact ⟨folded.project hs0⟩
theorem aa3l
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qb X V3) (R : Set X) (hR : j3 e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D2, R)) (gamma : C(Q2, F))
    (kN : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (J : Subgroup (FundamentalGroup F (gamma ajf))) (hJ : J.Normal)
    (abY : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ∉ J) :
    ∃ (j : V2 → X) (mQC : C(Q2, F)),
      e5 e j D2 ∧ IsEmbedding (fun x : D2 ↦ j x) ∧ MapsTo j D2 R ∧
      (∀ x : Q2, j x = (mQC x : X)) ∧
      (∀ x : D2, j x ∈ frontier R ↔ (x : V2) ∈ Q2) ∧
      ∃ p : Path (gamma ajf) (mQC ajf),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((p.trans (acZ.map mQC.continuous)).trans p.symm)) ∉ J := by
  obtain ⟨disk⟩ := q1v e R hR F hF aRc
    f gamma kN J hJ abY
  exact ⟨disk.map, disk.rim, disk.afd, disk.embedding, disk.inside,
    disk.brW, disk.bYU, disk.aFh, disk.outside⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] PoincareMT.aY.aeQ.axw.qXC PoincareMT.aY.aeQ.axw.qXF
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem axw.egx
    {E X : Type*} [Qg E] [Qi ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (hs : s ∈ K.faces) (hgi : InjOn g K.space) :
    convexHull ℝ (s : Set E) \ ⋃ i, D.arc i ⊆ K.space \ g ⁻¹' S := by
  rintro x ⟨hx,bYz⟩
  refine ⟨K.convexHull_subset_space hs hx,?_⟩
  intro hxS
  obtain ⟨y,hy,hgy⟩ := D.cLS.symm.subset ⟨hxS,mem_image_of_mem g hx⟩
  have hyK := K.convexHull_subset_space hs (D.dXU hy)
  exact bYz ((hgi hyK (K.convexHull_subset_space hs hx) hgy) ▸ hy)
theorem aazF
    {E X : Type*} [Qg E] [Qi ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgi : InjOn g K.space) (S : Set X)
    (D : ∀ s : K.acf 3, axw K g S s.1) :
    ∃ bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)),
      bad.Finite ∧ bad.ncard ≤ 4 * Nat.card (K.acf 3) ∧
      (∀ (s : K.acf 3)
        (x : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
        ConnectedComponents.mk x ∈ (D s).exceptional →
        ConnectedComponents.mk
          (⟨x,(D s).egx s.2.1 hgi x.property⟩ :
            (K.space \ g ⁻¹' S : Set E)) ∈ bad) ∧
      ∀ c ∈ bad, ∃ (s : K.acf 3)
        (x : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
        ConnectedComponents.mk x ∈ (D s).exceptional ∧
        ConnectedComponents.mk
          (⟨x,(D s).egx s.2.1 hgi x.property⟩ :
            (K.space \ g ⁻¹' S : Set E)) = c := by
  classical
  let := K.bwK hK 3
  let := Fintype.ofFinite (K.acf 3)
  let C (s : K.acf 3) := convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i
  let inc (s : K.acf 3) : C s → (K.space \ g ⁻¹' S : Set E) :=
    fun x => ⟨x,(D s).egx s.2.1 hgi x.property⟩
  have hc (s : K.acf 3) : Continuous (inc s) :=
    continuous_subtype_val.subtype_mk _
  let point (s : K.acf 3) (c : ConnectedComponents (C s)) : C s :=
    Classical.choose (ConnectedComponents.surjective_coe c)
  have hpoint (s : K.acf 3) (c : ConnectedComponents (C s)) :
      ConnectedComponents.mk (point s c) = c :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  letI (s : K.acf 3) : Finite ((D s).exceptional) := (D s).qQO.to_subtype
  let Token := Σ s : K.acf 3, (D s).exceptional
  let mark (z : Token) := ConnectedComponents.mk (inc z.1 (point z.1 z.2))
  have hmark (s : K.acf 3) (x : C s)
      (hx : ConnectedComponents.mk x ∈ (D s).exceptional) :
      ConnectedComponents.mk (inc s x) = mark ⟨s,⟨ConnectedComponents.mk x,hx⟩⟩ := by
    have heq := ConnectedComponents.coe_eq_coe.mp (hpoint s (ConnectedComponents.mk x))
    have lmf : x ∈ connectedComponent (point s (ConnectedComponents.mk x)) := by
      rw [heq]
      exact mem_connectedComponent
    exact ConnectedComponents.coe_eq_coe'.mpr
      ((hc s).mapsTo_connectedComponent (point s (ConnectedComponents.mk x)) lmf)
  have hcard : Nat.card Token ≤ 4 * Nat.card (K.acf 3) := by
    calc
      Nat.card Token = ∑ s : K.acf 3, Nat.card ((D s).exceptional) := Nat.card_sigma
      _ ≤ ∑ _s : K.acf 3, 4 := Finset.sum_le_sum
        (fun s _ => by simpa only [Nat.card_coe_set_eq] using (D s).qQP)
      _ = 4 * Nat.card (K.acf 3) := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]
  refine ⟨range mark,finite_range mark,?_,?_,?_⟩
  · have hle : (range mark).ncard ≤ Nat.card Token := by
      simpa only [image_univ,ncard_univ] using
        (ncard_image_le (s := (univ : Set Token)) (f := mark))
    exact hle.trans hcard
  · intro s x hx
    exact ⟨⟨s,⟨ConnectedComponents.mk x,hx⟩⟩,(hmark s x hx).symm⟩
  · rintro c ⟨⟨s,z⟩,rfl⟩
    exact ⟨s,point s z,(hpoint s z).symm ▸ z.property,rfl⟩
theorem aazG
    {E X : Type*} [Qg E] [Qi ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) {S : Set X}
    {t : Finset E} (ht : t ∈ K.faces) {B : Set E}
    (hB : B ⊆ convexHull ℝ (t : Set E))
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    {x y : E} (hx : x ∈ B \ g ⁻¹' S) (hy : y ∈ B \ g ⁻¹' S) :
    ConnectedComponents.mk
      (⟨y,K.convexHull_subset_space ht (hB hy.1),hy.2⟩ : (K.space \ g ⁻¹' S : Set E)) =
    ConnectedComponents.mk
      (⟨x,K.convexHull_subset_space ht (hB hx.1),hx.2⟩ : (K.space \ g ⁻¹' S : Set E)) := by
  apply (Topology.cU7
    (show x ∈ K.space \ g ⁻¹' S from ⟨K.convexHull_subset_space ht (hB hx.1),hx.2⟩)
    (show y ∈ K.space \ g ⁻¹' S from ⟨K.convexHull_subset_space ht (hB hy.1),hy.2⟩)).mp
  exact connectedComponentIn_mono x
    (sdiff_subset_sdiff_left (K.convexHull_subset_space ht)) ((hcomp x hx).symm.subset hy)
end PoincareMT.aY.aeQ
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
theorem aam3
    {X E ι κ ν : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] [Finite ν]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X} {M : Set E}
    (P : uY e R j) (hR : IsCompact R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    (hPL : j3 e P.vY)
    (a : Bool → X) (ha : ∀ b, a b ∈ P.adB b)
    (A r : κ → Set V4) (hA : ∀ i, c8 V3 (A i) (r i))
    (hAS : ∀ i, A i ⊆ Sphere)
    (aSX : Pairwise fun i j => Disjoint (A i) (A j))
    (hAo : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (A i \ r i)))
    (f : X → E)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (G : connectedComponentIn R (a false) ≃ₜ M)
    (hG : ∀ x : connectedComponentIn R (a false), (G x : E) = f x)
    (C : M ≃ₜ (Sphere \ ⋃ i, A i \ r i : Set V4)) (hC : C.f8)
    (hmark : ∀ x : connectedComponentIn R (a false),
      (x : X) ∈ frontier (connectedComponentIn R (a false)) ↔
        (C (G x) : V4) ∈ ⋃ i, r i)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (cW : frontier P.vY = ⋃ i, S i) :
    let D := fun b => connectedComponentIn P.vY (a b)
    Disjoint (D false) (D true) ∧
      connectedComponentIn R (a false) = (D false ∪ D true) ∪ P.wR ∧
      ∀ b : Bool,
        let J := {i : ν // S i ⊆ D b}
        let T := fun i : J => (fun x : connectedComponentIn R (a false) =>
          (C (G x) : V4)) '' ((Subtype.val : connectedComponentIn R (a false) → X) ⁻¹' S i)
        ∃ B : J → Set V4,
          (∀ i, c8 V3 (B i) (T i) ∧ B i ⊆ Sphere ∧
            IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B i \ T i))) ∧
          Pairwise (fun i j => Disjoint (B i) (B j)) ∧
          ∃ (u : D b ≃ₜ (f '' D b))
            (H : (f '' D b) ≃ₜ (Sphere \ ⋃ i, B i \ T i : Set V4)),
            H.f8 ∧ (∀ x : D b, (u x : E) = f x) ∧
            (∀ (i : J) (x : D b), (x : X) ∈ S i ↔ (H (u x) : V4) ∈ T i) ∧
            ∀ x : D b, (x : X) ∈ frontier (D b) ↔ (H (u x) : V4) ∈ ⋃ i, T i := by
  classical
  let D := fun b => connectedComponentIn P.vY (a b)
  obtain ⟨hQ, _, _, aph, _, _⟩ := P.a9y hR hopen
  have ds5 (b : Bool) : a b ∈ P.vY := by
    apply (aph.symm.subset ?_).2
    rw [P.aZb]
    cases b
    · exact Or.inl (ha false)
    · exact Or.inr (ha true)
  have hneq : D false ≠ D true := by
    intro heq
    have aap : a true ∈ connectedComponentIn P.vY (a false) := by
      change a true ∈ D false
      rw [heq]
      exact mem_connectedComponentIn (ds5 true)
    exact P.aalk
      hR hopen hPL (ha false) (ha true) aap A r hA hAS aSX hAo ⟨G.trans C⟩
  have hdis : Disjoint (D false) (D true) := by
    apply disjoint_left.mpr
    intro x hxf hxt
    exact hneq ((connectedComponentIn_eq hxf).trans (connectedComponentIn_eq hxt).symm)
  have hrec := (P.fsF hR hopen hPL (ha false) (ha true)).1
  refine ⟨hdis, hrec, ?_⟩
  intro b
  obtain ⟨_, bjI, hDc, _, hDf⟩ :=
    hPL.qMb hQ S sS cW (ds5 b)
  have hDR : D b ⊆ connectedComponentIn R (a false) := by
    rw [hrec]
    cases b
    · exact subset_union_of_subset_left subset_union_left _
    · exact subset_union_of_subset_left subset_union_right _
  obtain ⟨B, hB, avM, u, H, hH, hu, _, lW, fq⟩ :=
    bjI.qMc hDc hDR
      A r hA hAS aSX hAo f hf G hG C hC hmark
      (fun i : {i : ν // S i ⊆ D b} => S i) (fun i => sS i)
      (fun i j hij => aP4 (Subtype.val_injective.ne hij)) hDf
  exact ⟨B, hB, avM, u, H, hH, hu, lW, fq⟩
end PoincareMT.aY.uY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.mC7
    {X ι ν : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {Q F : Set X}
    (hQ : Qh Q) (hPL : j3 e Q)
    (S : ν → Set X) (sS : ∀ i, oG e (S i))
    (cW : frontier Q = F ∪ ⋃ i, S i) {x : X} (hx : x ∈ Q)
    (aHg : Disjoint (_root_.connectedComponentIn Q x) F) :
    Qh (_root_.connectedComponentIn Q x) ∧
      j3 e (_root_.connectedComponentIn Q x) ∧
      IsConnected (_root_.connectedComponentIn Q x) ∧
      frontier (_root_.connectedComponentIn Q x) =
        ⋃ i : {i : ν // S i ⊆ _root_.connectedComponentIn Q x}, S i := by
  classical
  have hS (i) : IsConnected (S i) := isConnected_iff_connectedSpace.mpr
    ((sS i).parametrization.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by simp) (0 : V3) zero_le_one)))
  obtain ⟨_,D,owner,hD,hdis,_,ayR,hsep,adD⟩ :=
    kbT hQ hPL S hS
      (fun i => (subset_iUnion S i).trans (subset_union_right.trans cW.symm.subset))
  let c := ConnectedComponents.mk (⟨x,hx⟩ : Q)
  have hDc : D c = _root_.connectedComponentIn Q x := adD ⟨x,hx⟩
  have oL (i) : S i ⊆ D c ∨ Disjoint (S i) (D c) := by
    by_cases hi : owner i = c
    · exact Or.inl ((ayR i c).mpr hi)
    · exact Or.inr (hsep i c hi)
  have fq : frontier (D c) = ⋃ i : {i : ν // S i ⊆ D c}, S i := by
    rw [(hD c).2.2.2.2,cW]
    apply Subset.antisymm
    · rintro y ⟨hyD,hyF | hyS⟩
      · exact False.elim (disjoint_left.mp aHg (hDc.subset hyD) hyF)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hyS
        rcases oL i with hsub | aso
        · exact mem_iUnion.mpr ⟨⟨i,hsub⟩,hi⟩
        · exact False.elim (disjoint_left.mp aso hi hyD)
    · intro y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact ⟨i.property hi,Or.inr (mem_iUnion.mpr ⟨i,hi⟩)⟩
  rw [hDc] at fq
  exact ⟨hDc ▸ (hD c).1,hDc ▸ (hD c).2.1,hDc ▸ (hD c).2.2.1,fq⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0:V2) 1
local notation "Q2" => sphere (0:V2) 1
theorem aiV.keD
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ→ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α→Qb (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι+Fintype.card κ=3) (hi : Fintype.card ι=1)
    {x : lY ι κ L} (hx : x∈frontier (p7 ι κ L))
    (hno : x.2 ∉ (QuotientAddGroup.mk : (κ→ℝ)→(κ→ℝ)⧸L.toAddSubgroup) ''
      Metric.ball (0:κ→ℝ) (3/2)) : x∈closure (p7 ι κ L \ D) := by
  by_cases hxD : x∈D
  · have hmark : D∩frontier (p7 ι κ L)=aCn ι κ L (3/2) := by
      rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
      · omega
      · exact hm
    obtain ⟨z,hz,hzx⟩ := hmark.subset ⟨hxD,hx⟩
    have hn : ‖z.2‖=(3/2:ℝ) := by
      apply le_antisymm (mem_closedBall_zero_iff.mp hz.2)
      apply le_of_not_gt
      intro hh
      exact hno ⟨z.2,mem_ball_zero_iff.mpr hh,congrArg Prod.snd hzx⟩
    have ag8 : x∈frontier D :=
      ((b.ball.ftK b.a0c).symm.subset ⟨hxD,hx⟩).1
    have hxT : x∈frontier D \ (aCn ι κ L (3/2) \
      awr ι κ L ''
        (sphere (0:ι→ℝ) 1 ×ˢ sphere (0:κ→ℝ) (3/2))) :=
      ⟨ag8,fun hh => hh.2 ⟨z,⟨hz.1,mem_sphere_zero_iff_norm.mpr hn⟩,hzx⟩⟩
    exact ((b.iOz he hdim hi).symm.subset hxT).1
  · exact subset_closure ⟨he.closed.frontier_subset hx,hxD⟩
private theorem aaPE {d:ℝ} (hd:3<d) :
    let c:=(d-3)/(d-2)
    0<c ∧ c<1 ∧
      (∀t:ℝ, (d⁻¹+(1-2*d⁻¹)*((t+1)/2)) = (1+(1-2/d)*t)/2) ∧
      (∀t:ℝ, -c≤t ∧ t≤c →
        (3/2)/d ≤ d⁻¹+(1-2*d⁻¹)*((t+1)/2) ∧
        d⁻¹+(1-2*d⁻¹)*((t+1)/2) ≤ 1-(3/2)/d) := by
  dsimp only
  have hd0 : 0<d := by linarith
  have hd2 : 0<d-2 := by linarith
  refine ⟨div_pos (by linarith) hd2,(div_lt_one hd2).mpr (by linarith),?_,?_⟩
  · intro t
    rw [div_eq_mul_inv]
    ring
  · intro t ht
    have hc : ((d-3)/(d-2))*(d-2)=d-3 := div_mul_cancel₀ _ (ne_of_gt hd2)
    have hm := mul_le_mul_of_nonneg_right ht.1 hd2.le
    have hp := mul_le_mul_of_nonneg_right ht.2 hd2.le
    have hmul : (d⁻¹+(1-2*d⁻¹)*((t+1)/2))*d = (d+(d-2)*t)/2 := by
      field_simp
      ring
    constructor
    · apply (div_le_iff₀ hd0).mpr
      rw [hmul]
      nlinarith
    · have hh : (d⁻¹+(1-2*d⁻¹)*((t+1)/2))*d ≤ d-3/2 := by
        rw [hmul]
        nlinarith
      have hc2 : ((3/2:ℝ)/d)*d=3/2 := div_mul_cancel₀ _ (ne_of_gt hd0)
      nlinarith
private theorem qV8
    {κ : Type*} [Fintype κ] (L:Submodule ℤ (κ→ℝ))
    {v:κ→ℝ} (hv:v∈L) {t r:ℝ} (ht:0≤t ∧ t≤1)
    (cQ:t*‖v‖≤r ∨ (1-t)*‖v‖≤r) :
    ∃ z:κ→ℝ, z∈closedBall (0:κ→ℝ) r ∧
      (QuotientAddGroup.mk z : (κ→ℝ)⧸L.toAddSubgroup)=QuotientAddGroup.mk (t • v) := by
  rcases cQ with h | h
  · refine ⟨t • v,?_,rfl⟩
    simpa [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
  · refine ⟨(t-1) • v,?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      nlinarith
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hh : (t-1) • v-t • v= -v := by module
      rw [hh]
      exact L.neg_mem hv
theorem aiV.aaNO
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ→ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α→OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι+Fintype.card κ=3) (hi : Fintype.card ι=1) :
    let E:=closure (p7 ι κ L \ D)
    ∃ (v:κ→ℝ) (f:C(D2,E)) (gamma:C(Q2,frontier E))
      (F:C(frontier E,(κ→ℝ)⧸L.toAddSubgroup)),
      v∈L ∧ v≠0 ∧ 3<‖v‖ ∧
      (∀ x:Q2, (f ⟨x,sphere_subset_closedBall x.property⟩ : lY ι κ L)=gamma x) ∧
      (∀ x:Q2, x.val 0= -1 → |x.val 1|≤(‖v‖-3)/(‖v‖-2) →
        F (gamma x)=QuotientAddGroup.mk
          ((‖v‖⁻¹+(1-2*‖v‖⁻¹)*((x.val 1+1)/2)) • v)) ∧
      ∀ x:Q2, ¬(x.val 0= -1 ∧ |x.val 1|<(‖v‖-3)/(‖v‖-2)) →
        F (gamma x) ∈ (QuotientAddGroup.mk : (κ→ℝ)→(κ→ℝ)⧸L.toAddSubgroup) ''
          closedBall (0:κ→ℝ) (3/2) := by
  classical
  dsimp only
  let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let X:=lY ι κ L
  let R:=p7 ι κ L
  let E:=closure (R \ D)
  obtain ⟨v,f,hv,hv0,hlen,hmin,hfix,hout,hin,lW⟩ :=
    b.aaPv he hdim hi
  obtain ⟨F,aaPF,f35⟩ := b.aaOa he hdim hi
  let gamma:C(Q2,frontier E):=
    ⟨fun x=>⟨f ⟨x,sphere_subset_closedBall x.property⟩,lW x⟩,by fun_prop⟩
  let theta:V2→ℝ:=fun x=>‖v‖⁻¹+(1-2*‖v‖⁻¹)*((x 1+1)/2)
  have hn:0<‖v‖:=norm_pos_iff.mpr hv0
  obtain ⟨hc0,hc1,afyN,agO⟩ := aaPE hlen
  have hinv:0<‖v‖⁻¹ ∧ ‖v‖⁻¹<1/2 :=
    ⟨inv_pos.mpr hn,(inv_lt_comm₀ hn (by norm_num)).mpr (by norm_num; linarith)⟩
  have jU (x:D2) (i:Fin 2) : |x.val i|≤1 :=
    (Real.norm_eq_abs _).symm ▸ (norm_le_pi_norm _ i).trans
      (mem_closedBall_zero_iff.mp x.property)
  have fuc (x:D2) : 0≤theta x ∧ theta x≤1 := by
    have hh:=abs_le.mp (jU x 1)
    dsimp [theta]
    constructor <;> nlinarith [hinv.1,hinv.2]
  have hmark : D∩frontier R=aCn ι κ L (3/2) := by
    rcases b.position with ⟨hz,_⟩ | ⟨_,_,_,_,_,hm⟩
    · omega
    · exact hm
  have aaPG (x:D2) (hs:|x.val 0|=1)
      (ht:theta x*‖v‖≤3/2 ∨ (1-theta x)*‖v‖≤3/2) :
      cL8 (ι:=ι) L v x∈D := by
    obtain ⟨z,hz,hzq⟩ := qV8 L hv (fuc x) ht
    apply (hmark.symm.subset ?_).1
    refine ⟨((fun _:ι=>x.val 0),z),⟨?_,hz⟩,?_⟩
    · rw [mem_sphere_zero_iff_norm,pi_norm_const,Real.norm_eq_abs]
      exact hs
    · change ((fun _:ι=>x.val 0),(QuotientAddGroup.mk z : (κ→ℝ)⧸L.toAddSubgroup)) =
        ((fun _:ι=>x.val 0),QuotientAddGroup.mk (theta x • v))
      exact congrArg (Prod.mk (fun _:ι=>x.val 0)) hzq
  have aaPH (x:D2) (ht:|x.val 1|=1) : cL8 (ι:=ι) L v x∈D := by
    have cQ : theta x*‖v‖≤1 ∨ (1-theta x)*‖v‖≤1 := by
      rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp ht with ht | ht
      · right
        have hth:theta x=1-‖v‖⁻¹:=by dsimp [theta]; rw [ht]; ring
        rw [hth]
        simpa using (le_of_eq (inv_mul_cancel₀ (ne_of_gt hn)))
      · left
        have hth:theta x=‖v‖⁻¹:=by dsimp [theta]; rw [ht]; ring
        rw [hth,inv_mul_cancel₀ (ne_of_gt hn)]
    obtain ⟨z,hz,hzq⟩ := qV8 L hv (fuc x) cQ
    have hKD : bD1 ι κ L 1⊆D := by
      rcases b.position with ⟨hz,_⟩ | ⟨_,lP,_⟩
      · omega
      · exact lP
    apply hKD
    refine ⟨((fun _:ι=>x.val 0),z),⟨?_,hz⟩,?_⟩
    · rw [mem_closedBall_zero_iff,pi_norm_const,Real.norm_eq_abs]
      exact jU x 0
    · exact congrArg (Prod.mk (fun _:ι=>x.val 0)) hzq
  refine ⟨v,f,gamma,F,hv,hv0,hlen,(fun _=>rfl),?_,?_⟩
  · intro x hs ht
    let y:D2:=⟨x,sphere_subset_closedBall x.property⟩
    have ht' := agO (x.val 1) (abs_le.mp ht)
    have hno : (cL8 (ι:=ι) L v y).2 ∉
        (QuotientAddGroup.mk : (κ→ℝ)→(κ→ℝ)⧸L.toAddSubgroup) ''
          Metric.ball (0:κ→ℝ) (3/2) := by
      rintro ⟨z,hz,hzq⟩
      have hw:theta y • v-z∈L:=QuotientAddGroup.eq_iff_sub_mem.mp hzq.symm
      have hh:=mLj L hv hv0 hmin
        (r:=3/2) (by norm_num) (by linarith) ht' _ hw
      change (3/2:ℝ)≤‖theta y • v-(theta y • v-z)‖ at hh
      simp only [sub_sub_cancel] at hh
      exact (not_lt_of_ge hh) (mem_ball_zero_iff.mp hz)
    have aCe:cL8 (ι:=ι) L v y∈frontier R := by
      change _∈frontier (closedBall (0:ι→ℝ) 1 ×ˢ univ)
      rw [frontier_prod_univ_eq,frontier_closedBall _ (by norm_num : (1:ℝ)≠0)]
      refine ⟨?_,mem_univ _⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖fun _:ι=>x.val 0‖=1
      rw [hs,pi_norm_const,Real.norm_eq_abs]
      norm_num
    have hqE:=b.keD he hdim hi aCe hno
    have hfv:=hfix y hqE
    have nW : (gamma x).val.1=(fun _:ι=>-1) := by
      change (f y).val.1=_
      rw [hfv]
      change (fun _:ι=>x.val 0)=(fun _:ι=>-1)
      rw [hs]
    exact (aaPF (gamma x) nW).trans (congrArg Prod.snd hfv)
  · intro x hx
    let y:D2:=⟨x,sphere_subset_closedBall x.property⟩
    by_cases hyD:cL8 (ι:=ι) L v y∈D
    · exact f35 (gamma x) (Or.inl (hin y hyD).1)
    have hfv:=hout y hyD
    have htne:|x.val 1|≠1:=fun hh=>hyD (aaPH y hh)
    have dCh:|x.val 0|=1 := by
      by_contra hh
      have cQ:‖x.val‖<1 := (pi_norm_lt_iff (by norm_num)).mpr (by
        intro i
        fin_cases i
        · exact (Real.norm_eq_abs _).symm ▸ lt_of_le_of_ne (jU y 0) hh
        · exact (Real.norm_eq_abs _).symm ▸ lt_of_le_of_ne (jU y 1) htne)
      rw [mem_sphere_zero_iff_norm.mp x.property] at cQ
      exact lt_irrefl _ cQ
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp dCh with hs | hs
    · apply f35 (gamma x) (Or.inr ?_)
      change (f y).val.1=_
      rw [hfv]
      change (fun _:ι=>x.val 0)=(fun _:ι=>1)
      rw [hs]
    · exfalso
      apply hyD
      apply aaPG y dCh
      have htc : (‖v‖-3)/(‖v‖-2) ≤ |x.val 1| := le_of_not_gt (fun h=>hx ⟨hs,h⟩)
      have hc : ((‖v‖-3)/(‖v‖-2))*(‖v‖-2)=‖v‖-3 :=
        div_mul_cancel₀ _ (by linarith)
      have hmul : theta y*‖v‖=(‖v‖+(‖v‖-2)*x.val 1)/2 := by
        dsimp [theta,y]
        field_simp
        ring
      rcases le_abs.mp htc with ht | ht
      · right
        have hh:=mul_le_mul_of_nonneg_right ht (show 0≤‖v‖-2 by linarith)
        nlinarith
      · left
        have hh:=mul_le_mul_of_nonneg_right ht (show 0≤‖v‖-2 by linarith)
        nlinarith
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aaCo
    {X ι κ : Type*} [Qc X] [T2Space X] [Finite κ]
    {e : ι → Qb X V3}
    (S : κ → Set X) (s : ∀i,oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀x,∃i,x∈(e i).source) (Q : Qb X V3)
    (hQ : ∀i,(e i).symm.trans Q∈jz V3)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite) (hJQ : J.space⊆Q.target)
    (bze : Convex ℝ J.space) (H : V3 ≃ᴬ[ℝ] P3) (t : ℝ)
    (hpres : asa
      ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t}))
    (lU : ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t})⊆interior J.space)
    (mD : ∀w∈(Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t},
      ∀O : Set V3,IsOpen O → w∈O →
        ∃B : Qb V3 P3,
          w∈B.source ∧ B.source⊆O∩interior J.space ∧ B w=0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀x∈B.source,Q.symm x∈⋃i,S i ↔ (B x).2=0) ∧
          ∀x∈B.source,(H x).2-t=(B x).1.1)
    (hne : ((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t}).Nonempty) :
    ∃(i : κ) (n : ℕ) (L : Polygon V3 (n+3)) (rho : V2 × ℝ → X),
      Function.Injective L ∧ L.vH ∧
      L.boundary ℝ⊆(Q '' (S i∩Q.source)∩interior J.space)∩{x | (H x).2=t} ∧
      Qh (((Q '' ((⋃i,S i)∩Q.source)∩J.space)∩{x | (H x).2=t})\L.boundary ℝ) ∧
      e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) (Q.symm '' interior J.space) ∧
      (∀z∈Disk ×ˢ Icc (-1 : ℝ) 1,rho z∈S i ↔ z.1∈Rim) ∧
      (∀j,j≠i → Disjoint (rho '' (Disk ×ˢ Icc (-1 : ℝ) 1)) (S j)) ∧
      (∀c : Bool,Disjoint (rho '' (Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)}))
        (Q.symm '' (Q.target∩{x | (H x).2=t}))) ∧
      (rho '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2)))∩
        (Q.symm '' (Q.target∩{x | (H x).2=t}))=Q.symm '' L.boundary ℝ := by
  obtain ⟨i,n,L,D,U,hLi,hL,hD,aBz,_,kS,awd,hU,hDU,hUJ,abZ,aZ6,abp⟩ :=
    aaBQ S s hdis Q J hJQ bze H t
      hpres lU mD hne
  obtain ⟨rho,hρ,hρi,hρU,hρS,hcap,aa9⟩ :=
    (s i).aaCp hcover Q hQ J hJ hJQ H t
      L hLi hL hD aBz kS hU hDU hUJ aZ6 abp
  have hLS : L.boundary ℝ⊆(Q '' (S i∩Q.source)∩interior J.space)∩{x | (H x).2=t} :=
    fun x hx => ⟨⟨(kS.symm.subset hx).2,(aBz (hD.1 hx)).1⟩,(aBz (hD.1 hx)).2⟩
  refine ⟨i,n,L,rho,hLi,hL,hLS,awd,hρ,hρi,
    (fun z hz => image_mono hUJ (hρU hz)),hρS,?_,hcap,aa9⟩
  intro j hji
  apply (abZ j hji).mono_left
  rintro _ ⟨z,hz,rfl⟩
  exact hρU hz
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aaB5
    {X : Type*} [Qc X] {D L S T U : Set X}
    (hS : IsClosed S) (hDT : D ⊆ T) (kS : D ∩ S = L)
    (iA4 : IsOpen ((Subtype.val : (S ∩ T : Set X) → X) ⁻¹' L))
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ D ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V, x ∈ L ↔ x ∈ S ∧ x ∈ T := by
  obtain ⟨O, hO, bnl⟩ := isOpen_induced_iff.mp iA4
  have hmem (x : X) (hxS : x ∈ S) (hxT : x ∈ T) : x ∈ O ↔ x ∈ L := by
    change (⟨x, hxS, hxT⟩ : (S ∩ T : Set X)) ∈ (Subtype.val ⁻¹' O) ↔ _
    rw [bnl]
    rfl
  refine ⟨(O ∪ Sᶜ) ∩ U, (hO.union hS.isOpen_compl).inter hU, ?_,
    inter_subset_right, ?_⟩
  · intro x hx
    refine ⟨?_, hDU hx⟩
    by_cases hxS : x ∈ S
    · exact Or.inl ((hmem x hxS (hDT hx)).mpr (kS.subset ⟨hx, hxS⟩))
    · exact Or.inr hxS
  · intro x hx
    constructor
    · intro hxL
      have hh := kS.symm.subset hxL
      exact ⟨hh.2, hDT hh.1⟩
    · rintro ⟨hxS, hxT⟩
      apply (hmem x hxS hxT).mp
      exact hx.1.resolve_right (fun h => h hxS)
theorem oG.aaB6
    {X E ι : Type*} [MetricSpace X]
    [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {P T S U : Set X}
    (t : oG e T) (s : oG e S)
    (hP : Qh P) (he : j3 e P) (hTP : T ⊆ interior P)
    {d r : Set E} (hd : c8 P2 d r) (p : E → X)
    (hp : e5 e p d) (hpi : InjOn p d)
    (hpT : p '' d ⊆ T) (kS : p '' d ∩ S = p '' r)
    (pole : X) (egA : pole ∈ T) (bdt : pole ∉ p '' d)
    (hU : IsOpen U) (hpU : p '' d ⊆ U)
    (dXX : IsOpen ((Subtype.val : (S ∩ T : Set X) → X) ⁻¹' (p '' r)))
    (Q₀ : Qb X V3)
    (hQ₀ : ∀ i, (e i).symm.trans Q₀ ∈ jz V3)
    (mIA : p '' r ⊆ Q₀.source)
    (mD : ∀ w ∈ Q₀ '' (p '' r), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qb V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ Q₀.target ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q₀.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, Q₀.symm x ∈ T ↔ (B x).1.1 = 0) :
    ∃ (Q : Qb X V3) (n : ℕ) (L : Polygon V3 (n + 3))
      (J : SimplicialComplex ℝ V3) (D : Set V3),
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      Q.source ⊆ interior P ∧
      J.faces.Finite ∧ J.space ⊆ Q.target ∧
      Function.Injective L ∧ L.vH ∧
      c8 P2 D (L.boundary ℝ) ∧
      D ⊆ interior J.space ∩ {x | (bbq x).2 = 0} ∧
      D ∩ Q '' (S ∩ Q.source) = L.boundary ℝ ∧
      Q.symm '' D = p '' d ∧
      Q.symm '' L.boundary ℝ = p '' r ∧
      Q.symm '' interior J.space ⊆ U ∧
      (∀ x ∈ Q.target, Q.symm x ∈ T ↔ x 2 = 0) ∧
      Q.target = ball (0 : V3) 1 ∧
      (∀ x ∈ interior J.space, x ∈ L.boundary ℝ ↔
        Q.symm x ∈ S ∧ (bbq x).2 = 0) ∧
      ∀ w ∈ L.boundary ℝ, ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qb V3 C3,
          w ∈ B.source ∧ B.source ⊆ O ∩ interior J.space ∧ B w = 0 ∧
          k7 B B.source ∧ k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, (bbq x).2 = 0 ↔ (B x).1.1 = 0 := by
  obtain ⟨Q, n, L, hpQ, hQP, hQ, hQT, _, _, hLi, hL, hD, hLr, hDT,
    c0j, qRt, kee, cJm⟩ :=
    t.aaB7 hP he hTP hd p hp hpi hpT kS pole egA bdt
  obtain ⟨V, hV, hpV, hVU, aaB8⟩ :=
    aaB5 s.isCompact.isClosed hpT kS dXX hU hpU
  let D := (Q ∘ p) '' d
  let W := Q.target ∩ Q.symm ⁻¹' V
  have hW : IsOpen W := Q.symm.isOpen_inter_preimage hV
  have hDW : D ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Q.map_source (hpQ ⟨x, hx, rfl⟩), ?_⟩
    change Q.symm (Q (p x)) ∈ V
    rw [Q.left_inv (hpQ ⟨x, hx, rfl⟩)]
    exact hpV ⟨x, hx, rfl⟩
  obtain ⟨J, hJ, hDJ, hJW⟩ :=
    SimplicialComplex.a3s hD.isCompact hW hDW
  have hJQ : J.space ⊆ Q.target := fun _ hx => (hJW hx).1
  have hLT : L.boundary ℝ ⊆ Q.target := hD.1.trans (fun _ hx => (hDT hx).1)
  have hLmem (x : V3) (hx : x ∈ Q.target) : x ∈ L.boundary ℝ ↔ Q.symm x ∈ p '' r := by
    rw [← kee]
    exact (Q.symm.injOn.mem_image_iff hLT hx).symm
  have cY9 (x : V3) (hx : x ∈ Q.target) : Q.symm x ∈ T ↔ x 2 = 0 := by
    rw [hQT (Q.symm x) (Q.map_target hx), Q.right_inv hx]
  have aZ6 (x : V3) (hx : x ∈ interior J.space) :
      x ∈ L.boundary ℝ ↔ Q.symm x ∈ S ∧ (bbq x).2 = 0 := by
    rw [hLmem x (hJQ (interior_subset hx)), aaB8 _ (hJW (interior_subset hx)).2,
      cY9 x (hJQ (interior_subset hx))]
    rfl
  have iue : ∀ w ∈ L.boundary ℝ, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qb V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ interior J.space ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, (bbq x).2 = 0 ↔ (B x).1.1 = 0 := by
    intro w hw O hO hwO
    have hwQ := hLT hw
    have hwr := (hLmem w hwQ).mp hw
    have hwS := (kS.symm.subset hwr).2
    have hwT := hpT (kS.symm.subset hwr).1
    have hwQ₀ := mIA hwr
    obtain ⟨B, hwB, _, hB0, hB, hBi, hBS, hBT⟩ :=
      mD (Q₀ (Q.symm w)) ⟨Q.symm w, hwr, rfl⟩
        univ isOpen_univ (mem_univ _)
    obtain ⟨C, hwC, hCO, hC0, hC, hCi, hCS, hCT⟩ :=
      aaB0 Q₀ Q hQ₀ hQ (he.cover _)
        hwQ₀ (Q.map_target hwQ) B hwB hB0 hB hBi hBS hBT
        (hO.inter isOpen_interior)
        (by rw [Q.right_inv hwQ]; exact ⟨hwO, hDJ (hD.1 hw)⟩)
    rw [Q.right_inv hwQ] at hwC hC0
    refine ⟨C, hwC, fun x hx => (hCO hx).1, hC0, hC, hCi, hCS, ?_⟩
    intro x hx
    exact (cY9 x (hCO hx).2).symm.trans (hCT x hx)
  refine ⟨Q, n, L, J, D, hQ, hQP, hJ, hJQ, hLi, hL, hD,
    (fun x hx => ⟨hDJ hx, (hDT hx).2⟩), c0j, qRt, kee, ?_,
    cY9, cJm, aZ6, iue⟩
  rintro x ⟨y, hy, rfl⟩
  exact hVU (hJW (interior_subset hy)).2
theorem oG.aaCa
    {X E ι : Type*} [MetricSpace X]
    [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {P T S U : Set X}
    (t : oG e T) (s : oG e S)
    (hP : Qh P) (he : j3 e P) (hTP : T ⊆ interior P)
    {d r : Set E} (hd : c8 P2 d r) (p : E → X)
    (hp : e5 e p d) (hpi : InjOn p d)
    (hpT : p '' d ⊆ T) (kS : p '' d ∩ S = p '' r)
    (pole : X) (egA : pole ∈ T) (bdt : pole ∉ p '' d)
    (hU : IsOpen U) (hpU : p '' d ⊆ U)
    (dXX : IsOpen ((Subtype.val : (S ∩ T : Set X) → X) ⁻¹' (p '' r)))
    (Q₀ : Qb X V3)
    (hQ₀ : ∀ i, (e i).symm.trans Q₀ ∈ jz V3)
    (mIA : p '' r ⊆ Q₀.source)
    (mD : ∀ w ∈ Q₀ '' (p '' r), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qb V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ Q₀.target ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q₀.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, Q₀.symm x ∈ T ↔ (B x).1.1 = 0) :
    ∃ rho : V2 × ℝ → X,
      e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) U ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, rho z ∈ S ↔ z.1 ∈ Rim) ∧
      (∀ c : Bool, Disjoint (rho '' (Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)})) T) ∧
      (rho '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩ T = p '' r := by
  obtain ⟨Q, n, L, J, D, hQ, hQP, hJ, hJQ, hLi, hL, hD, aBz,
    c0j, qRt, kee, hJU, cY9, cJm, aZ6, iue⟩ :=
    t.aaB6 s hP he hTP hd p hp hpi hpT kS
      pole egA bdt hU hpU dXX Q₀ hQ₀ mIA mD
  obtain ⟨rho, hρ, hρi, hρQ, hρS, e0A, e0B⟩ :=
    s.qRv he.cover Q hQ J hJ hJQ
      bbq 0 L hLi hL hD
      aBz c0j
      isOpen_interior (fun _ hx => (aBz hx).1) subset_rfl aZ6 iue
  have iHF : MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) Q.source := by
    intro z hz
    obtain ⟨x, hx, hxeq⟩ := hρQ hz
    exact hxeq ▸ Q.map_target (hJQ (interior_subset hx))
  have oW (x : X) (hx : x ∈ Q.source) :
      x ∈ T ↔ x ∈ Q.symm '' (Q.target ∩ {y | (bbq y).2 = 0}) := by
    constructor
    · intro hxT
      refine ⟨Q x, ⟨Q.map_source hx, ?_⟩, Q.left_inv hx⟩
      exact (cY9 (Q x) (Q.map_source hx)).mp (by rwa [Q.left_inv hx])
    · rintro ⟨y, hy, rfl⟩
      exact (cY9 y hy.1).mpr hy.2
  have aaCb (c : Bool) : Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)} ⊆
      Disk ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hzt : z.2 = if c then (1/2 : ℝ) else -(1/2) := hz.2
    rw [hzt]
    cases c <;> norm_num
  have frD : Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2) ⊆ Disk ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨sphere_subset_closedBall hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  refine ⟨rho, hρ, hρi, ?_, hρS, ?_, ?_⟩
  · intro z hz
    exact hJU (hρQ hz)
  · intro c
    apply disjoint_left.mpr
    rintro x hx hxT
    exact disjoint_left.mp (e0A c) hx ((oW x (by
      obtain ⟨z, hz, rfl⟩ := hx
      exact iHF (aaCb c hz))).mp hxT)
  · rw [← kee, ← e0B]
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      exact ⟨hx, (oW x (by
        obtain ⟨z, hz, rfl⟩ := hx
        exact iHF (frD hz))).mp hxT⟩
    · rintro ⟨hx, hxT⟩
      exact ⟨hx, (oW x (by
        obtain ⟨z, hz, rfl⟩ := hx
        exact iHF (frD hz))).mpr hxT⟩
theorem oG.aaCc
    {X E ι : Type*} [MetricSpace X]
    [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {P T S U : Set X}
    (t : oG e T) (s : oG e S)
    (hP : Qh P) (he : j3 e P) (hTP : T ⊆ interior P)
    {d r : Set E} (hd : c8 P2 d r) (p : E → X)
    (hp : e5 e p d) (hpi : InjOn p d)
    (hpT : p '' d ⊆ T) (kS : p '' d ∩ S = p '' r)
    (pole : X) (egA : pole ∈ T) (bdt : pole ∉ p '' d)
    (hU : IsOpen U) (hpU : p '' d ⊆ U)
    (dXX : IsOpen ((Subtype.val : (S ∩ T : Set X) → X) ⁻¹' (p '' r)))
    (Q₀ : Qb X V3)
    (hQ₀ : ∀ i, (e i).symm.trans Q₀ ∈ jz V3)
    (mIB : T ⊆ Q₀.source)
    (mD : ∀ w ∈ Q₀ '' (p '' r), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qb V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ Q₀.target ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q₀.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, Q₀.symm x ∈ T ↔ (B x).1.1 = 0) :
    ∃ rho : V2 × ℝ → X,
      e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) U ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, rho z ∈ S ↔ z.1 ∈ Rim) ∧
      (∀ c : Bool, Disjoint (rho '' (Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)})) T) ∧
      (rho '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩ T = p '' r := by
  exact t.aaCa s hP he hTP
    hd p hp hpi hpT kS pole egA bdt hU hpU dXX Q₀ hQ₀
    ((image_mono hd.1).trans (hpT.trans mIB)) mD
theorem oG.aaCd
    {X E ι : Type*} [MetricSpace X]
    [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {R T S U : Set X}
    (t : oG e T) (s : oG e S)
    (hR : Qh R) (he : j3 e R) (hTR : T ⊆ R)
    {d r : Set E} (hd : c8 P2 d r) (p : E → X)
    (hp : e5 e p d) (hpi : InjOn p d)
    (hpT : p '' d ⊆ T) (kS : p '' d ∩ S = p '' r)
    (pole : X) (egA : pole ∈ T) (bdt : pole ∉ p '' d)
    (hU : IsOpen U) (hpU : p '' d ⊆ U)
    (dXX : IsOpen ((Subtype.val : (S ∩ T : Set X) → X) ⁻¹' (p '' r)))
    (Q₀ : Qb X V3)
    (hQ₀ : ∀ i, (e i).symm.trans Q₀ ∈ jz V3)
    (mIB : T ⊆ Q₀.source)
    (mD : ∀ w ∈ Q₀ '' (p '' r), ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qb V3 C3,
        w ∈ B.source ∧ B.source ⊆ O ∩ Q₀.target ∧ B w = 0 ∧
        k7 B B.source ∧ k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q₀.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, Q₀.symm x ∈ T ↔ (B x).1.1 = 0) :
    ∃ rho : V2 × ℝ → X,
      e5 e rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn rho (Disk ×ˢ Icc (-1 : ℝ) 1) ∧
      MapsTo rho (Disk ×ˢ Icc (-1 : ℝ) 1) U ∧
      (∀ z ∈ Disk ×ˢ Icc (-1 : ℝ) 1, rho z ∈ S ↔ z.1 ∈ Rim) ∧
      (∀ c : Bool, Disjoint (rho '' (Disk ×ˢ {if c then (1/2 : ℝ) else -(1/2)})) T) ∧
      (rho '' (Rim ×ˢ Icc (-(1/2 : ℝ)) (1/2))) ∩ T = p '' r := by
  obtain ⟨P, hP, hRP, heP⟩ := he.mDa hR
  exact t.aaCc s hP heP (hTR.trans hRP)
    hd p hp hpi hpT kS pole egA bdt hU hpU dXX Q₀ hQ₀ mIB mD
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef cpf
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaJC
    {X ι : Type*} [Qc X] [T2Space X]
    {e : ι → Qb X V3} {R O : Set X}
    (hR : Qh R) (he : j3 e R) (hO : IsOpen O)
    {c₀ c₁ : P2 → P2}
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    {D U Q N U' B V D₁ E₁ S₀ S₁ : Set P2}
    (hD : c8 P2 D (U ∪ c₀ '' arm 0))
    (hB : c8 P2 B (V ∪ c₁ '' arm 1))
    (hU : c8 ℝ U {c₀ (0, 0), c₀ (1, 0)})
    (hV : c8 ℝ V {c₁ (0, 1), c₁ (1, 1)})
    (hUW : U ∩ (c₀ '' arm 0) = {c₀ (0, 0), c₀ (1, 0)})
    (hVZ : V ∩ (c₁ '' arm 1) = {c₁ (0, 1), c₁ (1, 1)})
    (kS : D ∩ (c₀ '' aow false) = c₀ '' arm 0)
    (o9 : D ∩ Q = U) (ft0 : N ∩ Q = U')
    (hcQ : ∀ p ∈ source, c₀ p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1)
    (hN : N = D ∪ c₀ '' aow false)
    (bJy : c8 P2 N (U' ∪ c₀ '' arm (-1)))
    (hU' : c8 ℝ U' {c₀ (0, -1), c₀ (1, -1)})
    (gSA : U' ∩ (c₀ '' arm (-1)) = {c₀ (0, -1), c₀ (1, -1)})
    (hS₀ : Qh S₀) (hS₁ : Qh S₁) (hE₁ : Qh E₁)
    (dIj : N ⊆ S₀) (dIk : B ⊆ S₁) (cL1 : MapsTo c₁ source S₁)
    (hsource : S₁ ⊆ E₁ ∪ D₁) (hED : E₁ ∩ D₁ = c₁ '' arm 0)
    (aIF : B ∩ (c₁ '' aow true) = c₁ '' arm 1)
    (ft2 : (c₁ '' aow true) ∪ B = D₁)
    {f₀ f₁ : P2 → X}
    (hf₀ : e5 e f₀ S₀) (hf₁ : e5 e f₁ S₁)
    (mKw : InjOn f₀ S₀) (eCk : InjOn f₁ S₁)
    (b3l : MapsTo f₀ S₀ R) (b7M : MapsTo f₁ S₁ R)
    (e1x : MapsTo f₀ N O) (e1y : MapsTo f₁ B O)
    (mKx : ∀ x ∈ N, f₀ x ∈ frontier R ↔ x ∈ U')
    (mKy : ∀ x ∈ B, f₁ x ∈ frontier R ↔ x ∈ V)
    {τ : C3 → X} (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (hτR : MapsTo τ iG R) (hτO : MapsTo τ iG O)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (hA : ∀ z ∈ iG, τ z ∈ f₁ '' S₁ ↔ z.1.2 = z.1.1)
    (hT : ∀ z ∈ iG, τ z ∈ f₀ '' S₀ ↔ z.1.2 = -z.1.1)
    (hBT : Disjoint (f₁ '' B) (f₀ '' S₀))
    (f7k : ∀ t : I, f₀ (c₀ ((t : ℝ), -1)) = τ ((-1, 1), (t : ℝ)))
    (dYc : ∀ p ∈ source, f₁ (c₁ p) = τ ((p.2, p.2), p.1)) :
    ∃ v k : P2 → X,
      e5 e v N ∧ InjOn v N ∧
      EqOn v f₀ (c₀ '' arm (-1)) ∧
      (v '' N) ∩ (f₁ '' S₁) = f₁ '' B ∧
      (v '' N) ∩ (f₀ '' S₀) = f₀ '' (c₀ '' arm (-1)) ∧
      v '' N = f₁ '' B ∪ τ '' (cpf.bNn '' aow false) ∧
      MapsTo v N R ∧ (∀ x ∈ N,v x ∈ frontier R ↔ x ∈ U') ∧
      e5 e k N ∧ InjOn k N ∧
      MapsTo k N R ∧ MapsTo k N O ∧ EqOn k f₀ (c₀ '' arm (-1)) ∧
      Disjoint (k '' N) (f₁ '' S₁) ∧
      (∀ x ∈ N, k x ∈ f₀ '' S₀ ↔ x ∈ c₀ '' arm (-1)) ∧
      (∀ x ∈ N, k x ∈ frontier R ↔ x ∈ U') ∧
      ∃ H : C(I × ↥N,X),
        (∀ x : N,H (⟨0,by norm_num⟩,x) = v x) ∧
        (∀ x : N,H (⟨1,by norm_num⟩,x) = k x) ∧
        (∀ z,H z ∈ R) ∧
        (∀ z,H z ∈ frontier R ↔ v z.2 ∈ frontier R) ∧
        ∀ z,(z.2:P2) ∈ c₀ '' arm (-1) → H z = v z.2 := by
  have iO7 (t : I) : f₁ (c₁ ((t : ℝ), 1)) = τ ((1, 1), (t : ℝ)) :=
    dYc _ ⟨t.property, by norm_num⟩
  have mKz : e5 e f₁ B := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hB
    rw [← hKs]
    exact hf₁.restrict_finite K hK (hKs.subset.trans dIk)
  have mKA : e5 e f₀ N := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := bJy
    rw [← hKs]
    exact hf₀.restrict_finite K hK (hKs.subset.trans dIj)
  obtain ⟨v, hv, hvi, aas, bFC, coU, himage, hvR, dIl⟩ :=
    qUf he.compatible hc₀ hi₀ hc₁ hi₁ hD hB hU hV hUW hVZ
      kS o9 hcQ f₀ f₁ mKz (eCk.mono dIk) hτ hτi (image_mono dIk)
      hBT hA hT (fun x hx ↦ b7M (dIk hx)) hτR mKy a4U f7k iO7
  rw [← hN] at hv hvi bFC coU himage hvR dIl
  have hW : c8 ℝ (c₀ '' arm (-1)) {c₀ (0, -1), c₀ (1, -1)} := by
    have hh := (cVw (-1)).1.aqT hc₀
      (b7L false) hi₀
    simpa only [image_pair] using hh
  have rP : c₀ (0, -1) ≠ c₀ (1, -1) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst
      (hi₀ (by norm_num [source]) (by norm_num [source]) h)
    norm_num at h01
  have hWN : c₀ '' arm (-1) ⊆ N := subset_union_right.trans bJy.1
  have gSB (x : P2) (hx : x ∈ N) : v x ∈ frontier R ↔ x ∈ U' :=
    (dIl x hx).trans ⟨fun h ↦ ft0.subset ⟨hx, h⟩, fun h ↦ (ft0.superset h).2⟩
  have bcj : (v '' N) ∩ (f₀ '' N) = f₀ '' (c₀ '' arm (-1)) := by
    apply Subset.antisymm
    · intro z hz
      exact coU.subset ⟨hz.1, image_mono dIj hz.2⟩
    · rintro z ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWN hx, aas hx⟩, ⟨x, hWN hx, rfl⟩⟩
  obtain ⟨g, hg, hgi, hgR, aQQ, ax9⟩ := qUg
    he.compatible bJy hU' hW gSA rP hv mKA hvi (mKw.mono dIj)
      aas bcj hvR (fun x hx ↦ b3l (dIj hx)) gSB mKx
  let Sigma := g '' ccZ.whole
  have hCS : f₁ '' B ⊆ Sigma := fun _ hx ↦ ax9.superset (Or.inl (bFC.superset hx).1)
  have hSC : Sigma ⊆ (v '' N) ∪ (f₀ '' S₀) :=
    ax9.subset.trans (union_subset_union_right _ (image_mono dIj))
  obtain ⟨p, hp, hpR, hp0, hpzero, _, aSN⟩ := qUh
    hc₁ hi₁ cL1 dIk aIF hf₁.continuousOn eCk dYc hT b7M bFC hCS hSC
  obtain ⟨Z, hZ, hCZ, hcover⟩ := qUi hc₁ hi₁ hS₁ hE₁
    dIk hsource hED aIF ft2 hf₁.continuousOn eCk bFC hCS aSN
  have hgO : Sigma ⊆ O := by
    intro z hz
    rcases ax9.subset hz with hz | hz
    · rcases himage.subset hz with hz | hz
      · exact e1y.image_subset hz
      · obtain ⟨w, hw, rfl⟩ := hz
        exact hτO ⟨⟨hw.1.1, by rw [show w.1.2 = 1 from hw.1.2]; norm_num⟩, hw.2⟩
    · exact e1x.image_subset hz
  have hWA : Disjoint (v '' (c₀ '' arm (-1))) (f₁ '' S₁) := by
    rw [image_congr aas]
    apply Set.disjoint_left.mpr
    rintro z ⟨x, ⟨q, hq, rfl⟩, rfl⟩ hz
    have hX3 : q = (q.1, -1) := Prod.ext rfl hq.2
    rw [hX3, f7k ⟨_, hq.1⟩] at hz
    have hh := (hA ((-1, 1), q.1) (by exact ⟨by norm_num, hq.1⟩)).mp hz
    norm_num at hh
  have hvT (x : P2) (hx : x ∈ N) : v x ∈ f₀ '' S₀ ↔ x ∈ c₀ '' arm (-1) := by
    constructor
    · intro ht
      obtain ⟨y, hy, hyx⟩ := coU.subset ⟨⟨x, hx, rfl⟩, ht⟩
      exact (hvi (hWN hy) hx ((aas hy).trans hyx)) ▸ hy
    · intro hxW
      exact ⟨x, dIj hx, (aas hxW).symm⟩
  obtain ⟨k, hk, hki, hkR, hkO, hkv, hkA, hkT, aRx,H,hH0,hH1,hHR,bDZ,auH⟩ :=
    aaFl hR he ccZ.gR7
      hg hgi hgR aQQ hO hgO bJy hW subset_union_right rP hv hvi
      (fun _ hx ↦ ax9.superset (Or.inl hx))
      (hS₁.image_of_continuousOn hf₁.continuousOn).isClosed
      (hS₀.image_of_continuousOn hf₀.continuousOn).isClosed hZ hWA hCZ hvT
      p hp hpR (fun t ↦ hCS (hp0 t)) hpzero hcover
  refine ⟨v,k,hv,hvi,aas,bFC,coU,?_,hvR,gSB,
    hk,hki,hkR,hkO,fun x hx => (hkv hx).trans (aas hx),hkA,hkT,
    fun x hx => (aRx x hx).trans (gSB x hx),H,hH0,hH1,hHR,bDZ,auH⟩
  simpa only [cpf.qUj] using himage
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem ftB
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {S M : Set X}
    (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (C : Qb V3 C3)
    (hC : k7 C C.source)
    {x : X} (hxQ : x ∈ Q.source) (hxC : Q x ∈ C.source) (hCx : C (Q x) = 0)
    (hS : ∀ z ∈ C.source, Q.symm z ∈ S ↔ (C z).2 = 0)
    (hM : ∀ z ∈ C.source, Q.symm z ∈ M ↔ (C z).1.1 = 0) :
    ∃ H : Qb X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source, y ∈ M ↔ H y 0 = 0 := by
  let A := cLQ.toHomeomorph.toOpenPartialHomeomorph
  let B := C.trans A
  have hB : B ∈ jz V3 := by
    apply (amL _).mpr
    exact (adV
      cLQ.toContinuousAffineMap isOpen_univ).comp hC
  let H := Q.trans B
  have hH (i : ι) : (e i).symm.trans H ∈ jz V3 := by
    simpa only [H,OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (hQ i) hB
  refine ⟨H,⟨hxQ,hxC,mem_univ _⟩,?_,hH,?_,?_⟩
  · change cLQ (C (Q x)) = 0
    rw [hCx]
    funext i
    fin_cases i <;> simp [mHD]
  · intro y hy
    have hh := hS (Q y) hy.2.1
    change y ∈ S ↔ cLQ (C (Q y)) 1 = 0
    rw [mHD]
    simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,Q.left_inv hy.1] using hh
  · intro y hy
    have hh := hM (Q y) hy.2.1
    change y ∈ M ↔ cLQ (C (Q y)) 0 = 0
    rw [mHD]
    simpa only [Matrix.cons_val_zero,Q.left_inv hy.1] using hh
theorem oG.qSH
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {E S : Set X}
    (s : oG e S) (he : j3 e E)
    (mD : ∀ x ∈ S ∩ frontier E, ∃ H : Qb X V3,
      x ∈ H.source ∧ H x = 0 ∧
      (∀ i, (e i).symm.trans H ∈ jz V3) ∧
      (∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0) ∧
      ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0) :
    ∀ x ∈ S ∩ E, ∃ T : Qb X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ∩ E ↔ ell (T y) = 0) ∧
          Disjoint T.source (S ∩ frontier E)) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ∩ E ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ S ∩ frontier E ↔ ell (T y) = 0 ∧ psi (T y) = 0) := by
  intro x hx
  by_cases hxf : x ∈ frontier E
  · obtain ⟨H,hxH,hHz,hHe,hHS,hHE⟩ := mD x ⟨hx.1,hxf⟩
    obtain ⟨T,hxT,_,hcv,hTH,_,_,hval,_⟩ :=
      H.eBu hxH hHz isClosed_empty (notMem_empty x)
    have hTe (i : ι) : (e i).symm.trans T ∈ jz V3 := by
      apply (amL _).mpr
      have h := (hHe i).1.mono ((e i).symm.trans T).open_source
        (fun _ hz => ⟨hz.1,hTH hz.2⟩)
      exact h.congr (fun z _ => (hval ((e i).symm z)).symm)
    let ell : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj 1).toContinuousAffineMap
    let psi : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hS (y : X) (hy : y ∈ T.source) : y ∈ S ↔ ell (T y) = 0 := by
      change y ∈ S ↔ T y 1 = 0
      rw [hval]
      exact hHS y (hTH hy)
    have hE (y : X) (hy : y ∈ T.source) : y ∈ frontier E ↔ psi (T y) = 0 := by
      change y ∈ frontier E ↔ T y 0 = 0
      rw [hval]
      exact hHE y (hTH hy)
    rcases dXw he.closed he.aJn
      hxf T hxT psi hcv hE with hpos | hneg
    · refine ⟨T,hxT,hTe,Or.inr ⟨ell,psi.toContinuousAffineMap,
        Pi.single 0 1,Pi.single 1 1,?_,?_,?_,?_,?_⟩⟩
      · simp [psi]
      · simp [ell]
      · simp [psi]
      · intro y hy
        exact and_congr (hS y hy) (hpos y hy)
      · intro y hy
        exact and_congr (hS y hy) (hE y hy)
    · refine ⟨T,hxT,hTe,Or.inr ⟨ell,-psi.toContinuousAffineMap,
        Pi.single 0 (-1),Pi.single 1 1,?_,?_,?_,?_,?_⟩⟩
      · simp [psi]
      · simp [ell]
      · simp [psi]
      · intro y hy
        change (y ∈ S ∧ y ∈ E) ↔ ell (T y) = 0 ∧ 0 ≤ -psi (T y)
        simpa only [neg_nonneg] using
          and_congr (hS y hy) (hneg y hy)
      · intro y hy
        change (y ∈ S ∧ y ∈ frontier E) ↔ ell (T y) = 0 ∧ -psi (T y) = 0
        simpa only [neg_eq_zero] using
          and_congr (hS y hy) (hE y hy)
  · have aga : x ∈ interior E := (mem_interior_iff_notMem_frontier hx.2).mpr hxf
    obtain ⟨H,hxH,hHz,hHe,hHS⟩ := s.gQH he.compatible
      (fun y _ => he.cover y) hx.1
    obtain ⟨T,hxT,_,_,hTH,_,hdis,hval,_⟩ :=
      H.eBu hxH hHz (isOpen_interior (s := E)).isClosed_compl
        (by simpa only [mem_compl_iff,not_not] using aga)
    have hTe (i : ι) : (e i).symm.trans T ∈ jz V3 := by
      apply (amL _).mpr
      have h := (hHe i).1.mono ((e i).symm.trans T).open_source
        (fun _ hz => ⟨hz.1,hTH hz.2⟩)
      exact h.congr (fun z _ => (hval ((e i).symm z)).symm)
    have bO7 (y : X) (hy : y ∈ T.source) : y ∈ interior E := by
      by_contra hn
      exact disjoint_left.mp hdis hy hn
    refine ⟨T,hxT,hTe,Or.inl ⟨(ContinuousLinearMap.proj 0).toContinuousAffineMap,
      Pi.single 0 1,by simp,?_,?_⟩⟩
    · intro y hy
      change (y ∈ S ∧ y ∈ E) ↔ T y 0 = 0
      rw [and_iff_left (interior_subset (bO7 y hy)),hval]
      exact hHS y (hTH hy)
    · exact disjoint_left.mpr (fun y hy hm => hm.2.2 (bO7 y hy))
theorem qSc
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3} {E S : Set X}
    (he : j3 e E) {x : X} (hx : x ∈ frontier E)
    (H : Qb X V3) (hxH : x ∈ H.source) (hHz : H x = 0)
    (hHe : ∀ i, (e i).symm.trans H ∈ jz V3)
    (hHS : ∀ y ∈ H.source, y ∈ S ↔ H y 1 = 0)
    (hHE : ∀ y ∈ H.source, y ∈ frontier E ↔ H y 0 = 0) :
    ∃ T : Qb X V3,
      x ∈ T.source ∧ T x = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ y ∈ T.source, y ∈ S ↔ T y 1 = 0) ∧
      (∀ y ∈ T.source, y ∈ frontier E ↔ T y 0 = 0) ∧
      ((∀ y ∈ T.source, y ∈ E ↔ 0 ≤ T y 0) ∨
        (∀ y ∈ T.source, y ∈ E ↔ T y 0 ≤ 0)) := by
  obtain ⟨T,hxT,hTz,hcv,hTH,_,_,hval,_⟩ :=
    H.eBu hxH hHz isClosed_empty (notMem_empty x)
  have hTe (i : ι) : (e i).symm.trans T ∈ jz V3 := by
    apply (amL _).mpr
    have h := (hHe i).1.mono ((e i).symm.trans T).open_source
      (fun _ hz => ⟨hz.1,hTH hz.2⟩)
    exact h.congr (fun z _ => (hval ((e i).symm z)).symm)
  have cW (y : X) (hy : y ∈ T.source) : y ∈ frontier E ↔ T y 0 = 0 := by
    rw [hval]
    exact hHE y (hTH hy)
  refine ⟨T,hxT,hTz,hTe,?_,cW,?_⟩
  · intro y hy
    rw [hval]
    exact hHS y (hTH hy)
  · exact dXw he.closed he.aJn
      hx T hxT (ContinuousLinearMap.proj 0) hcv cW
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaRc
    {E : Type u} {X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4) :
    ∃ γ : Type u, Finite γ ∧ ∃ C : γ → SimplicialComplex ℝ E,
      (∀ c, (C c).faces.Finite ∧ IsConnected (C c).space ∧
        (C c).space ⊆ convexHull ℝ (t : Set E)) ∧
      Pairwise (fun c d => Disjoint (C c).space (C d).space) ∧
      (⋃ c, (C c).space) = convexHull ℝ (t : Set E) ∩ g ⁻¹' (⋃ i, S i) ∧
      ∃ β : Type, Finite β ∧ ∃ B R : β → Set E,
        let Q := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
        let disk := fun c => c8 (ℝ × ℝ) (C c).space ((C c).space ∩ Q)
        let cuts := ⋃ c : {c : γ // disk c}, (C c).space
        Nat.card β = Nat.card {c : γ // disk c} + 1 ∧
        (∀ b, c8 V3 (B b) (R b)) ∧
        (∀ b, R b = B b ∩ (Q ∪ cuts)) ∧
        (⋃ b, B b) = convexHull ℝ (t : Set E) ∧
        Pairwise (fun b d => B b ∩ B d ⊆ cuts) ∧
        ∀ c, ¬ disk c → ∃! b, (C c).space ⊆ B b ∧
          (C c).space ∩ R b = (C c).space ∩ Q := by
  classical
  obtain ⟨γ,hγ,C,P,hC,bgc,_,hcover,_,_,_⟩ :=
    mLX he K hK g hg hgi S sS hS hdis ht
  let : Finite γ := hγ
  let Q := intrinsicFrontier ℝ (convexHull ℝ (t : Set E))
  let disk := fun c => c8 (ℝ × ℝ) (C c).space ((C c).space ∩ Q)
  let D := {c : γ // disk c}
  let cuts := ⋃ c : D, (C c).space
  have hball := dgI t (K.indep ht) ht4
  obtain ⟨β,hβ,B,R,hcard,hB,hR,dfV,hinter⟩ :=
    aaQ7 hball
      (fun c : D => (C c).space) (fun c : D => (C c).space ∩ Q)
      (fun c => c.property) (fun c => (hC c).2.2.1) (fun _ => rfl)
      (fun c d hcd => bgc (fun heq => hcd (Subtype.ext heq)))
  let : Finite β := hβ
  refine ⟨γ,hγ,C,fun c => ⟨(hC c).1,(hC c).2.1,(hC c).2.2.1⟩,
    bgc,hcover,β,hβ,B,R,hcard,hB,hR,dfV,hinter,?_⟩
  intro c hnot
  have aso : Disjoint (C c).space cuts := by
    apply disjoint_left.mpr
    intro x hxc hxt
    obtain ⟨d,hxd⟩ := mem_iUnion.mp hxt
    have hcd : c ≠ d := fun heq => hnot (heq ▸ d.property)
    exact disjoint_left.mp (bgc hcd) hxc hxd
  obtain ⟨b,hcb,hunique⟩ := fuf B
    (fun b => (hB b).isCompact.isClosed) dfV hinter
    (hC c).2.1 (hC c).2.2.1 aso
  refine ⟨b,⟨hcb,?_⟩,fun d hd => hunique d hd.1⟩
  rw [hR b]
  ext x
  constructor
  · rintro ⟨hxc,_,hxQ | bIB⟩
    · exact ⟨hxc,hxQ⟩
    · exact (disjoint_left.mp aso hxc bIB).elim
  · rintro ⟨hxc,hxQ⟩
    exact ⟨hxc,hcb hxc,Or.inl hxQ⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem aaTC
    {E : Type*} {κ : Type u} [Qg E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Finite κ]
    {S Q T W q : Set E} (B R : κ → Set E)
    (hB : ∀ k, c8 V3 (B k) (R k))
    (hR : ∀ k, R k = B k ∩ (Q ∪ T))
    (hcover : (⋃ k, B k) = S)
    (hinter : Pairwise fun k l => B k ∩ B l ⊆ T)
    (hW : c8 (ℝ × ℝ) W q)
    (hWS : W ⊆ S) (egH : W ∩ Q = q) (hWT : Disjoint W T) :
    ∃ κ' : Type u, Finite κ' ∧ ∃ B' R' : κ' → Set E,
      Nat.card κ' = Nat.card κ + 1 ∧
      (∀ k, c8 V3 (B' k) (R' k)) ∧
      (∀ k, R' k = B' k ∩ (Q ∪ (T ∪ W))) ∧
      (⋃ k, B' k) = S ∧
      Pairwise (fun k l => B' k ∩ B' l ⊆ T ∪ W) ∧
      eCu B' W ∧
      ∀ D, IsConnected D → Disjoint D W →
        eCu B D → eCu B' D := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨k,hWB,_⟩ := fuf B
    (fun l => (hB l).isCompact.isClosed) hcover hinter hW.isConnected hWS hWT
  have kZ : W ∩ R k = q := by
    rw [hR k,←egH]
    ext x
    constructor
    · rintro ⟨hxW,hxB,hxQ | hxT⟩
      · exact ⟨hxW,hxQ⟩
      · exact (disjoint_left.mp hWT hxW hxT).elim
    · intro hx
      exact ⟨hx.1,hWB hx.1,Or.inl hx.2⟩
  obtain ⟨C,hC,ctc,e1M⟩ := qWw (hB k) hW hWB kZ
  have hCB (b : Bool) : C b ⊆ B k := by
    intro x hx
    apply ctc.subset
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have hWC (b : Bool) : W ⊆ C b := by
    intro x hx
    have hh := e1M.symm.subset hx
    cases b
    · exact hh.1
    · exact hh.2
  have abZ (l : {l : κ // l ≠ k}) : Disjoint (B l) W := by
    apply disjoint_left.mpr
    intro x hxl hxW
    exact disjoint_left.mp hWT hxW (hinter l.property ⟨hxl,hWB hxW⟩)
  let κ' := {l : κ // l ≠ k} ⊕ Bool
  let B' : κ' → Set E := Sum.elim (fun l => B l) C
  let R' : κ' → Set E := fun z => B' z ∩ (Q ∪ (T ∪ W))
  have hnew (b : Bool) : R' (Sum.inr b) = (C b ∩ R k) ∪ W := by
    change C b ∩ (Q ∪ (T ∪ W)) = _
    rw [hR k]
    ext x
    have hc := @hCB b x
    have hw := @hWC b x
    simp only [mem_inter_iff,mem_union]
    tauto
  have hold (l : {l : κ // l ≠ k}) : R' (Sum.inl l) = R l := by
    change B l ∩ (Q ∪ (T ∪ W)) = _
    rw [hR l]
    ext x
    have aso : x ∈ B l → x ∉ W := fun hx => disjoint_left.mp (abZ l) hx
    simp only [mem_inter_iff,mem_union]
    tauto
  refine ⟨κ',inferInstance,B',R',?_,?_,fun _ => rfl,?_,?_,?_,?_⟩
  · have hc : Fintype.card {l : κ // l ≠ k} = Fintype.card κ - 1 := by
      simpa using Fintype.card_subtype_compl (fun l : κ => l = k)
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨k⟩
    simp only [κ',Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_bool,hc]
    omega
  · intro z
    cases z with
    | inl l => simpa only [hold,B',Sum.elim_inl] using hB l
    | inr b => simpa only [hnew,B',Sum.elim_inr] using hC b
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      apply hcover.subset
      cases z with
      | inl l => exact mem_iUnion.mpr ⟨l,hz⟩
      | inr b => exact mem_iUnion.mpr ⟨k,hCB b hz⟩
    · intro x hx
      obtain ⟨l,hl⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      by_cases hlk : l = k
      · rcases ctc.symm.subset (hlk ▸ hl) with h0 | h1
        · exact mem_iUnion.mpr ⟨Sum.inr false,h0⟩
        · exact mem_iUnion.mpr ⟨Sum.inr true,h1⟩
      · exact mem_iUnion.mpr ⟨Sum.inl ⟨l,hlk⟩,hl⟩
  · intro z w hzw x hx
    cases z with
    | inl l =>
      cases w with
      | inl m =>
        have hlm : (l : κ) ≠ m := fun he => hzw (congrArg Sum.inl (Subtype.ext he))
        exact Or.inl (hinter hlm hx)
      | inr b => exact Or.inl (hinter l.property ⟨hx.1,hCB b hx.2⟩)
    | inr b =>
      cases w with
      | inl l => exact Or.inl (hinter l.property ⟨hx.2,hCB b hx.1⟩)
      | inr c =>
        apply Or.inr
        cases b <;> cases c
        · exact (hzw rfl).elim
        · exact e1M.subset hx
        · exact e1M.subset ⟨hx.2,hx.1⟩
        · exact (hzw rfl).elim
  · exact aaT8 k C e1M (fun l hl => (abZ ⟨l,hl⟩).symm)
  · intro D hD hDW cwI
    exact cwI.refine k C (fun b => (hC b).isCompact.isClosed) ctc e1M hD hDW
end PoincareMT.aY.aeQ
end
section
attribute [local instance] PoincareMT.aY.aeQ.axw.qXC PoincareMT.aY.aeQ.axw.qXF
open Set Geometry
namespace PoincareMT.aY.aeQ.axw
variable {E X : Type*} [Qg E] [Qi ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s u : Finset E}
def side (D : axw K g S s) (k : D.aP7) (b : Bool) : Set E :=
  D.edge k b '' Icc (D.lo k b) (D.hi k b)
def ci1 (D : axw K g S s) (k : D.aP7) (b : Bool) : Set E :=
  D.edge k b '' Ioo (D.lo k b) (D.hi k b)
theorem cMb (D : axw K g S s) (k : D.aP7) (b : Bool) :
    D.ci1 k b ⊆ D.side k b := image_mono Ioo_subset_Icc_self
theorem cVD (D : axw K g S s) (k : D.aP7) (b : Bool) :
    D.side k b ⊆ D.carrier k := by
  intro x hx
  apply (D.gS3 k).symm.subset
    (show x ∈ D.side k false ∪ D.side k true from ?_) |>.1
  cases b
  · exact Or.inl hx
  · exact Or.inr hx
theorem aaTX (D : axw K g S s) (k : D.aP7) (b : Bool) :
    D.side k b ⊆ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  intro x hx
  apply (D.gS3 k).symm.subset
    (show x ∈ D.side k false ∪ D.side k true from ?_) |>.2
  cases b
  · exact Or.inl hx
  · exact Or.inr hx
theorem eg3 (D : axw K g S s) (k : D.aP7) :
    Disjoint (D.side k false) (D.side k true) := by
  obtain ⟨G,_,_,_,hL,hR⟩ := D.rectangle k
  refine disjoint_left.mpr ?_
  intro x hxL hxR
  let z : D.carrier k := ⟨x,D.cVD k false hxL⟩
  have he : (G (G.symm z) : E) = x := congrArg Subtype.val (G.apply_symm_apply z)
  have h0 := (hL (G.symm z)).mp (he.symm ▸ hxL)
  have h1 := (hR (G.symm z)).mp (he.symm ▸ hxR)
  exact zero_ne_one (h0.symm.trans h1)
theorem qXR (D : axw K g S s) (k : D.aP7) (b : Bool) :
    (D.ci1 k b).Nonempty := by
  obtain ⟨_,_,_,_,_,_,hlt,_⟩ := D.cc3 k b
  exact (nonempty_Ioo.mpr hlt).image _
theorem e1T (D : axw K g S s)
    (hgi : InjOn g K.space) (hs : s ∈ K.faces) (k : D.aP7) (b : Bool) :
    D.side k b \ g ⁻¹' S = D.ci1 k b := by
  obtain ⟨_,_,hes,_,hlo,hhi,_,o8,hleft,hright⟩ := D.cc3 k b
  obtain ⟨hl,hr,kO⟩ := mMP K g hgi hs
    D.dXU D.cLS (D.edge k b) hes hlo.1.le hhi.2.le hleft hright o8
  ext x
  constructor
  · exact fun hx => aaTY _ hl hr hx.1 hx.2
  · exact fun hx => ⟨D.cMb k b hx,fun hxS => disjoint_left.mp kO hx hxS⟩
theorem kgj (D : axw K g S s)
    (hgi : InjOn g K.space) (hs : s ∈ K.faces) (k : D.aP7)
    {x : E} (hx : x ∈ D.carrier k)
    (hxF : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) (hxS : g x ∉ S) :
    ∃! b : Bool, x ∈ D.ci1 k b := by
  have hxU := (D.gS3 k).subset ⟨hx,hxF⟩
  have hclosed : ∃ b, x ∈ D.side k b := by
    rcases hxU with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := hclosed
  refine ⟨b,(D.e1T hgi hs k b).subset ⟨hb,hxS⟩,?_⟩
  intro c hc
  have hc' := D.cMb k c hc
  cases b <;> cases c <;> try rfl
  · exact False.elim (disjoint_left.mp (D.eg3 k) hb hc')
  · exact False.elim (disjoint_left.mp (D.eg3 k) hc' hb)
theorem iPZ
    (D : axw K g S s) (P : axw K g S u)
    (hgi : InjOn g K.space) (hs : s ∈ K.faces) (hu : u ∈ K.faces)
    (k : D.aP7) (b : Bool) (l : P.aP7) (c : Bool)
    (nZ : (D.ci1 k b ∩ P.ci1 l c).Nonempty) :
    ({D.edge k b 0,D.edge k b 1} : Finset E) = {P.edge l c 0,P.edge l c 1} ∧
      D.side k b = P.side l c ∧ D.ci1 k b = P.ci1 l c := by
  obtain ⟨hei,heK,hes,_,hlo,hhi,_,o8,hleft,hright⟩ := D.cc3 k b
  obtain ⟨hfi,hfK,hfu,_,plo,phi,_,pgap,aaT1,aaT2⟩ := P.cc3 l c
  obtain ⟨u6,kH,_⟩ := aaTO K g hgi hs hu
    D.dXU P.dXU D.cLS P.cLS (D.edge k b) (P.edge l c)
    hei hfi heK hfK hes hfu hlo.1.le hhi.2.le plo.1.le phi.2.le
    hleft hright aaT1 aaT2 o8 pgap nZ
  refine ⟨u6,kH,?_⟩
  rw [←D.e1T hgi hs,←P.e1T hgi hu]
  exact congrArg (fun A => A \ g ⁻¹' S) kH
theorem aaT3
    (D : axw K g S s) (P : axw K g S u)
    (hgi : InjOn g K.space) (hs : s ∈ K.faces) (hu : u ∈ K.faces)
    (k : D.aP7) (b : Bool) {x : E} (hx : x ∈ D.ci1 k b)
    (hxU : x ∈ convexHull ℝ (u : Set E) \ ⋃ i, P.arc i)
    (hxF : x ∈ intrinsicFrontier ℝ (convexHull ℝ (u : Set E)))
    (l7 : ConnectedComponents.mk (⟨x,hxU⟩ :
      (convexHull ℝ (u : Set E) \ ⋃ i, P.arc i : Set E)) ∉ P.exceptional) :
    ∃! z : P.aP7 × Bool, x ∈ P.ci1 z.1 z.2 ∧
      D.side k b = P.side z.1 z.2 ∧ D.ci1 k b = P.ci1 z.1 z.2 := by
  obtain ⟨l,hl,hlu⟩ := (P.iPV ⟨x,hxU⟩).mp l7
  have hxS : g x ∉ S := fun h => hxU.2
    ((c40 K g hgi hu P.dXU P.cLS hxU.1).mpr h)
  obtain ⟨c,hc,hcu⟩ := P.kgj hgi hu l hl.1 hxF hxS
  obtain ⟨_,kH,hopen⟩ := D.iPZ P hgi hs hu k b l c ⟨x,hx,hc⟩
  refine ⟨(l,c),⟨hc,kH,hopen⟩,?_⟩
  rintro ⟨l',c'⟩ ⟨hc',_,_⟩
  have hl' : l' = l := hlu l' ⟨P.cVD l' c'
    (P.cMb l' c' hc'),hxU.2⟩
  subst l'
  exact Prod.ext rfl (hcu c' hc')
end PoincareMT.aY.aeQ.axw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acyq
    {X ι : Type*} [Qc X] [T2Space X]
    (e : ι → Qb X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (period : Circle ≃ₜ Q) {R : Set X} (he : j3 e R)
    (f₀ : P2 → X) (hf : e5 e f₀ Ann)
    (hin : MapsTo f₀ Ann R)
    (kZ : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1)
    (rim : C(Q, R)) (anv : ¬ rim.Nullhomotopic)
    (lW : ∀ u : Q, f₀ (ab3 false (period.symm u)) = (rim u : X))
    (M : asJ f₀ Ann)
    (hinterior : MapsTo f₀ (aac f₀ Ann) (interior R))
    (mD : ∀ x ∈ Ann, ∀ y ∈ Ann, x ≠ y → f₀ x = f₀ y →
      Nonempty (arZ e f₀ Ann R x y)) :
    ∃ (g : P2 → X) (q : Bool → Circle ≃ₜ Circle),
      e5 e g Ann ∧ IsEmbedding (fun x : Ann ↦ g x) ∧
      MapsTo g Ann R ∧
      (∀ x ∈ Ann, g x ∈ frontier R ↔ depth 8 x = -1 ∨ depth 8 x = 1) ∧
      ∀ b z, g (ab3 b z) = f₀ (ab3 b (q b z)) := by
  classical
  generalize hn : Nat.card (ConnectedComponents (aac f₀ Ann)) = n
  induction n using Nat.strong_induction_on generalizing f₀ rim with
  | h n ih =>
    by_cases hz : Nat.card (ConnectedComponents (aac f₀ Ann)) = 0
    · exact ⟨f₀, fun _ ↦ Homeomorph.refl _, hf,
        M.q5o dJr hf.continuousOn hz,
        hin, kZ, fun _ _ ↦ rfl⟩
    obtain ⟨g, q, hg, aEK, aQQ, c5A, f9T, dho, ⟨N⟩, hdec⟩ :=
      acyr e lV period he f₀ hf hin
        kZ rim anv lW M hinterior mD (Nat.pos_of_ne_zero hz)
    let p : Q ≃ₜ Q := (period.symm.trans (q false)).trans period
    let aWJ : C(Q, R) := rim.comp (p : C(Q, Q))
    have b3k (u : Q) : g (ab3 false (period.symm u)) = (aWJ u : X) := by
      rw [c5A]
      change f₀ (ab3 false (q false (period.symm u))) = (rim (p u) : X)
      have hh := lW (p u)
      simpa only [p, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using hh
    have ncz : ¬ aWJ.Nullhomotopic := by
      intro hh
      have heq : aWJ.comp (p.symm : C(Q, Q)) = rim := by
        ext u
        exact congrArg (fun v ↦ (rim v : X)) (p.apply_symm_apply u)
      exact anv (heq ▸ hh.comp_left (p.symm : C(Q, Q)))
    rw [hn] at hdec
    obtain ⟨G, q', hG, hGi, aWl, acys, f9g⟩ :=
      ih _ hdec g hg aEK aQQ aWJ ncz b3k N f9T dho rfl
    refine ⟨G, fun b ↦ (q' b).trans (q b), hG, hGi, aWl, acys, ?_⟩
    intro b z
    exact (f9g b z).trans (c5A b (q' b z))
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem qUm
    {X ι E κ : Type*} [Qc X] [T2Space X] [Finite κ]
    [Qg E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qb X V3} {A : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {N C qN qC W : Set E} (hN : c8 P2 N qN)
    (hC : c8 P2 C qC) (hNJ : N ⊆ J.space)
    (hcover : J.space ⊆ N ∪ C) (ajN : N ∩ C = W)
    {f g : E → X} (hf : e5 e f J.space) (hfi : InjOn f J.space)
    (hg : e5 e g N) (hgi : InjOn g N) (hfix : EqOn g f W)
    (htrace : ∀ x ∈ N, g x ∈ f '' J.space ↔ x ∈ W) (kO : Disjoint (g '' N) A)
    (pieces : κ → Set E) (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j)))
    (aiE : ⋃ i, pieces i = J.space ∩ f ⁻¹' A) (hconn : ∀ i, IsConnected (pieces i))
    (a3i : ((J.space ∩ f ⁻¹' A) \ C).Nonempty) :
    ∃ k : E → X, e5 e k J.space ∧ InjOn k J.space ∧
      IsEmbedding (fun x : J.space ↦ k x) ∧
      EqOn k g N ∧ EqOn k f (J.space ∩ C) ∧
      k '' J.space = (g '' N) ∪ (f '' (J.space ∩ C)) ∧
      J.space ∩ k ⁻¹' A = (J.space ∩ f ⁻¹' A) ∩ C ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' A : Set E)) <
        Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' A : Set E)) := by
  have mKB := hN
  have cVf := hC
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKN, _⟩, _⟩, _⟩ := mKB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLC, _⟩, _⟩, _⟩ := cVf
  obtain ⟨M, hM, hMs⟩ := J.a2f L hJ hL
  rw [hLC] at hMs
  have oL : N ∪ (J.space ∩ C) = J.space := by
    apply Subset.antisymm (union_subset hNJ inter_subset_left)
    intro x hx
    rcases hcover hx with hn | hc
    · exact Or.inl hn
    · exact Or.inr ⟨hx, hc⟩
  have agh : N ∩ (J.space ∩ C) = W := by
    rw [← ajN]
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hNJ h.1, h.2⟩⟩
  have hgK : e5 e g K.space := hKN.symm ▸ hg
  have hfM : e5 e f M.space :=
    hf.restrict_finite M hM (hMs.subset.trans inter_subset_left)
  obtain ⟨k, hk, hkN, hkC⟩ := _root_.dO.bJ8 he K M hK hM
    hgK hfM (fun x hx hy ↦ hfix (agh.subset ⟨hKN.subset hx, hMs.subset hy⟩))
  have dYe : EqOn k g N := hKN ▸ hkN
  have dIm : EqOn k f (J.space ∩ C) := hMs ▸ hkC
  have hkJ : e5 e k J.space := by
    simpa only [hKN, hMs, oL] using hk
  have mD (x y : E) (hx : x ∈ N) (hy : y ∈ J.space ∩ C) (hxy : k x = k y) : x = y := by
    have hgxy : g x = f y := (dYe hx).symm.trans (hxy.trans (dIm hy))
    have hxW : x ∈ W := (htrace x hx).mp ⟨y, hy.1, hgxy.symm⟩
    exact hfi (hNJ hx) hy.1 ((hfix hxW).symm.trans hgxy)
  have hki : InjOn k J.space := by
    intro x hx y hy hxy
    rcases oL.superset hx with hx | hx <;> rcases oL.superset hy with hy | hy
    · exact hgi hx hy ((dYe hx).symm.trans (hxy.trans (dYe hy)))
    · exact mD x y hx hy hxy
    · exact (mD y x hy hx hxy.symm).symm
    · exact hfi hx.1 hy.1 ((dIm hx).symm.trans (hxy.trans (dIm hy)))
  let : CompactSpace J.space := isCompact_iff_compactSpace.mp (J.adC hJ)
  have hke : IsEmbedding (fun x : J.space ↦ k x) :=
    (hkJ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy ↦ Subtype.ext (hki x.property y.property hxy))).isEmbedding
  have hsource : J.space ∩ k ⁻¹' A = (J.space ∩ f ⁻¹' A) ∩ C := by
    ext x
    constructor
    · intro hx
      have acwL : x ∉ N := fun hn ↦ Set.disjoint_left.mp kO
        ⟨x, hn, (dYe hn).symm⟩ hx.2
      have hxC := (hcover hx.1).resolve_left acwL
      refine ⟨⟨hx.1, ?_⟩, hxC⟩
      change f x ∈ A
      rw [← dIm ⟨hx.1, hxC⟩]
      exact hx.2
    · intro hx
      refine ⟨hx.1.1, ?_⟩
      change k x ∈ A
      rw [dIm ⟨hx.1.1, hx.2⟩]
      exact hx.1.2
  have fq : Disjoint (J.space ∩ f ⁻¹' A) (N ∩ C) := by
    apply Set.disjoint_left.mpr
    intro x hx rBr
    exact Set.disjoint_left.mp kO ⟨x, rBr.1, hfix (ajN.subset rBr)⟩ hx.2
  refine ⟨k, hkJ, hki, hke, dYe, dIm, ?_, hsource, ?_⟩
  · conv_lhs => rw [← oL, image_union, image_congr dYe, image_congr dIm]
  · rw [hsource]
    exact acu0 pieces hclosed hdis aiE hconn
      hN.isCompact.isClosed hC.isCompact.isClosed (inter_subset_left.trans hcover) fq a3i
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
theorem acqo
    {X : Type*} {f g : P2 → X} {S T C D : Set P2}
    (hC : Qh C) (hD : Qh D)
    (hCS : C ⊆ interior S) (hDT : D ⊆ interior T)
    (himage : f '' C = g '' D)
    (acqG : IsClosed ({x | x ∈ S ∧ f x ∈ g '' T} \ C))
    (acqH : IsClosed ({y | y ∈ T ∧ g y ∈ f '' S} \ D)) :
    ∃ K L : SimplicialComplex ℝ P2, K.faces.Finite ∧ L.faces.Finite ∧
      K.space ⊆ interior S ∧ L.space ⊆ interior T ∧
      C ⊆ interior K.space ∧ D ⊆ interior L.space ∧
      {x | x ∈ K.space ∧ f x ∈ g '' L.space} = C ∧
      {y | y ∈ L.space ∧ g y ∈ f '' K.space} = D := by
  obtain ⟨K,hK,hCK,hKS⟩ := SimplicialComplex.a3s
    hC (isOpen_interior.sdiff acqG) (fun x hx => ⟨hCS hx,fun h => h.2 hx⟩)
  obtain ⟨L,hL,hDL,hLT⟩ := SimplicialComplex.a3s
    hD (isOpen_interior.sdiff acqH) (fun x hx => ⟨hDT hx,fun h => h.2 hx⟩)
  have hKi : K.space ⊆ interior S := fun _ h => (hKS h).1
  have hLi : L.space ⊆ interior T := fun _ h => (hLT h).1
  refine ⟨K,L,hK,hL,hKi,hLi,hCK,hDL,?_,?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hx,hy⟩
      by_contra hxc
      exact (hKS hx).2 ⟨⟨interior_subset (hKi hx),
        image_mono (hLi.trans interior_subset) hy⟩,hxc⟩
    · intro x hx
      exact ⟨interior_subset (hCK hx), image_mono (hDL.trans interior_subset)
        (himage.subset ⟨x,hx,rfl⟩)⟩
  · apply Subset.antisymm
    · rintro y ⟨hy,hx⟩
      by_contra hyd
      exact (hLT hy).2 ⟨⟨interior_subset (hLi hy),
        image_mono (hKi.trans interior_subset) hx⟩,hyd⟩
    · intro y hy
      exact ⟨interior_subset (hDL hy), image_mono (hCK.trans interior_subset)
        (himage.symm.subset ⟨y,hy,rfl⟩)⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acqL {S T : Set P2}
    (hS : Qh S) (hT : Qh T) :
    ∃ a : P2 ≃ᴬ[ℝ] P2, Disjoint S (a '' T) := by
  obtain ⟨r,hr,hbound⟩ := (hS.union hT).isBounded.exists_pos_norm_le
  let a := ContinuousAffineEquiv.constVAdd ℝ P2 (3 * r, 0)
  refine ⟨a,disjoint_left.mpr ?_⟩
  rintro z hz ⟨w,hw,rfl⟩
  have bXe := hbound _ (Or.inl hz)
  have a8M := hbound _ (Or.inr hw)
  have jra : |(a w).1| ≤ r :=
    (show ‖(a w).1‖ ≤ ‖a w‖ from norm_fst_le _).trans bXe
  have acqM : |w.1| ≤ r := (norm_fst_le w).trans a8M
  change |3 * r + w.1| ≤ r at jra
  have := (abs_le.mp jra).2
  have := (abs_le.mp acqM).1
  linarith
theorem rzy
    {X ι : Type*} [Qc X]
    {e : ι → Qb X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K₀ K₁ : SimplicialComplex ℝ P2) (hK₀ : K₀.faces.Finite) (hK₁ : K₁.faces.Finite)
    (f₀ f₁ : P2 → X) (hf₀ : e5 e f₀ K₀.space)
    (hf₁ : e5 e f₁ K₁.space) :
    ∃ (a : P2 ≃ᴬ[ℝ] P2) (L : SimplicialComplex ℝ P2) (f : P2 → X),
      Disjoint K₀.space (a '' K₁.space) ∧ L.faces.Finite ∧
      L.space = K₀.space ∪ a '' K₁.space ∧ e5 e f L.space ∧
      EqOn f f₀ K₀.space ∧ (∀ x ∈ K₁.space, f (a x) = f₁ x) := by
  classical
  obtain ⟨a,hdis⟩ := acqL
    (K₀.adC hK₀) (K₁.adC hK₁)
  have ha := K₁.wY a.toContinuousAffineMap
  let J := ha.afc a.injective.injOn
  have hJ : J.faces.Finite := ha.apx _ hK₁
  have hJs : J.space = a '' K₁.space := ha.akX _
  let f := K₀.space.piecewise f₀ (f₁ ∘ a.symm)
  have a4Y : EqOn f f₀ K₀.space := by
    intro x hx
    exact piecewise_eq_of_mem _ _ _ hx
  have beD (x : P2) (hx : x ∈ K₁.space) : f (a x) = f₁ x := by
    have hn : a x ∉ K₀.space := fun h => disjoint_left.mp hdis h ⟨x,hx,rfl⟩
    simp only [f,piecewise_eq_of_notMem _ _ _ hn,Function.comp_apply,a.symm_apply_apply]
  have wL : e5 e (f₁ ∘ a.symm) J.space :=
    hf₁.afH J hJ
      ⟨J,hJ,rfl,J.wY a.symm.toContinuousAffineMap⟩ (by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := hJs.subset hx
        simpa only [a.symm_apply_apply] using hy)
  have hfJ : e5 e f J.space := wL.congr (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hJs.subset hx
    simpa only [Function.comp_apply,a.symm_apply_apply] using (beD y hy).symm)
  obtain ⟨L,hL,hLs⟩ := K₀.a8k J hK₀ hJ
  refine ⟨a,L,f,hdis,hL,by rw [hLs,hJs],?_,a4Y,beD⟩
  rw [hLs]
  exact (hf₀.congr a4Y.symm).cL6 he K₀ J hK₀ hJ hfJ
end PoincareMT.aY.dO.Annuli.aH2
end
