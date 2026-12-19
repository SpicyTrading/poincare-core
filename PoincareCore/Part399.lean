/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part394
import PoincareCore.Part395
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem lwZ {a b : G.Point} (h : a = b)
    (A : G.Horizontal x →L[ℝ] G.Horizontal a) (B : G.Horizontal x →L[ℝ] G.Horizontal b)
    (hval : ∀ W, (A W).val = (B W).val) : Function.Bijective A ↔ Function.Bijective B := by
  cases h
  have heq : A = B := ContinuousLinearMap.ext (fun W => Subtype.ext (hval W))
  rw [heq]
theorem lw0 (E : acB G T x)
    {τ : ℝ} (hτ : 0 ≤ τ) (q₀ : (G.slices (T - τ)).Point)
    {Z : G.Horizontal x} (hZ : (Z, Real.sqrt τ) ∈ E.domain) :
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨G.e9.q8.toRiemannianMetric⟩
    Function.Bijective
      (mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n) (dCz E τ hτ q₀) Z) ↔
        Function.Bijective (E.differential Z (Real.sqrt τ) hZ) := by
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  let f := dCz E τ hτ q₀
  let A : G.Horizontal x →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n) f Z
  let L := (G.slices (T - τ)).aoE (f Z)
  have hcomp := lwZ (gAq E hτ q₀ hZ)
    (L.toContinuousLinearMap.comp A) (E.differential Z (Real.sqrt τ) hZ)
    (fun W => o0O E hτ q₀ hZ W)
  exact (Function.Bijective.of_comp_iff' L.bijective A).symm.trans hcomp
theorem o0N (E : acB G T x)
    {τ : ℝ} (hτ : 0 ≤ τ) (q₀ : (G.slices (T - τ)).Point)
    {S : Set (G.Horizontal x)} (hS : IsOpen S)
    (hSD : ∀ Z ∈ S, (Z, Real.sqrt τ) ∈ E.domain)
    {Z : G.Horizontal x} (hZS : Z ∈ S)
    (hbij : Function.Bijective (E.differential Z (Real.sqrt τ) (hSD Z hZS))) :
    ∃ e : OpenPartialHomeomorph (G.Horizontal x) (G.slices (T - τ)).Point,
      Z ∈ e.source ∧ e.source ⊆ S ∧
      EqOn (e : G.Horizontal x → (G.slices (T - τ)).Point)
        (dCz E τ hτ q₀) e.source ∧
      ltK G e.symm e.target ∧
      ∀ W ∈ e.source, ∃ hW : (W, Real.sqrt τ) ∈ E.domain,
        Function.Bijective (E.differential W (Real.sqrt τ) hW) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  let : FiniteDimensional ℝ (G.Horizontal x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) G.Horizontal x
  have hsm : ContMDiffOn (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞
      (dCz E τ hτ q₀) S :=
    fun W hW => (jF8 E hτ q₀ (hSD W hW)).contMDiffWithinAt
  obtain ⟨e, hZe, heS, hef, hinv, vHc⟩ := Proofs.M09.fiE
    (dCz E τ hτ q₀) S hS hsm Z hZS
    ((lw0 E hτ q₀ (hSD Z hZS)).mpr hbij)
  refine ⟨e, hZe, heS, hef, hinv, ?_⟩
  intro W hW
  exact ⟨hSD W (heS hW),
    (lw0 E hτ q₀ (hSD W (heS hW))).mp (vHc W hW)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem cbk.o0r
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : ℝ × P → G.Point} {U : Set P} {T a b c : ℝ} {p₀ : P}
    {j : G.jN.index}
    {lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j}
    (D : cbk f U T a b c p₀ j lift) :
    ∀ᶠ r in 𝓝 p₀, (r, (lift (f (c, r))).2.val) ∈ D.parameters :=
  (continuousAt_id.prodMk D.av5.continuousAt).preimage_mem_nhds
    (D.cgK.mem_nhds D.aCc)
theorem o0o
    (jo : kD.{0}) (j5 : aaM.{u} n)
    {T : ℝ} {x : G.Point} (E : acB G T x) (Z W : G.Horizontal x)
    {b c : ℝ} (hb : (Z, b) ∈ E.domain) (hc : c ∈ Ioo 0 b)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j) {V : Set G.Point} (hV : IsOpen V)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift V)
    (hright : ∀ q ∈ V, (G.jN.cylinder j).tol9 (lift q) = q)
    (hcenter : E.gamma Z c ∈ V) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧
      (∀ r ∈ U, (Z + r • W, b) ∈ E.domain) ∧
      Nonempty (cbk (fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1)
        U T 0 b c 0 j lift) := by
  have hbpos : 0 < b := hc.1.trans hc.2
  obtain ⟨A, cIb, hA⟩ := lwq jo j5 E Z W hb hbpos
  have hU : IsOpen A.afZ := A.afZ_eq ▸ isOpen_Ioo
  have hzero : (0 : ℝ) ∈ A.afZ := by
    rw [A.afZ_eq]
    exact ⟨neg_lt_zero.mpr A.radius_pos, A.radius_pos⟩
  have hC : nU 0 (b ^ 2) = Icc 0 b := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hbpos.le]
  have hf : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞
      (fun z : ℝ × ℝ => E.gamma (Z + z.2 • W) z.1) (Icc 0 b ×ˢ A.afZ) := by
    have h := A.azM.mono A.aA2
    rw [hC] at h
    exact h.congr (fun z hz => (hA z.1 (hC.symm ▸ hz.1) z.2).symm)
  have lB (s : ℝ) (hs : s ∈ Icc 0 b) (r : ℝ) (hr : r ∈ A.afZ) :
      G.e9.rW (E.gamma (Z + r • W) s) = T - s ^ 2 :=
    E.clock _ _ ((E.bIZ _).out (E.bkW _) (cIb r hr) hs)
  refine ⟨A.afZ, hU, hzero, cIb, ?_⟩
  exact oZv _ hU hzero hc hf lB j lift hV hlift hright
    (by simpa only [zero_smul, add_zero] using hcenter)
end PoincareMT.k6
end
