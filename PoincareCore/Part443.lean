/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Sigma.Basic
import PoincareCore.Part441
import PoincareCore.Part442
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => IsManifold
local notation:max "Qh" => BorelSpace
local notation:max "Qi" => IsCompact
local notation:max "Qj" => Diffeomorph
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => PartialDiffeomorph
local notation:max "Qm" => LocallyPathConnectedSpace
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => TendstoUniformlyOn
local notation:max "Qp" => AffineBasis
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff SchwartzMap
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
theorem uth {N : ℕ} {R C H beta Lambda : ℝ}
    (hR : 0 < R) (u : aW → Qc ℝ (Fin N))
    (V : Fin 2 → aW → Qc ℝ (Fin N))
    (hu : MemLp u 2 (volume.restrict (ball (0 : aW) R)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball (0 : aW) R)))
    (aaj : ∀ i j, aaK i (fun z => V i z j) (fun z => u z j)
      (ball (0 : aW) R))
    (hsmooth : ContDiffOn ℝ 2 u (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hc : ContinuousOn u (closedBall (0 : aW) (R / 2)))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (aam : 0 < beta) (aA9 : 0 ≤ Lambda)
    (aru : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2),
      ‖u z - u x‖ ≤ H * dist z x ^ beta)
    (hzero : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 → u z = 0)
    (hgrowth : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2)
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4),
      ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤
        Lambda * r ^ (2 * beta)) :
    ContDiffOn ℝ 1 u (closedBall (0 : aW) (R / 64) ∩ {z | 0 ≤ z 1}) := by
  let X : atO (id : Qc ℝ (Fin N) → Qc ℝ (Fin N))
      (ball (0 : aW) R) := {
    value := u
    derivative := V
    bmw := fun _ _ hK => hu.mono_measure (Measure.restrict_mono_set volume hK)
    a0B := fun i _ _ hK =>
      (hV i).mono_measure (Measure.restrict_mono_set volume hK)
    aUg := by
      intro phi hcompact hs i j
      have hh := aaj i j phi (phi.smooth ⊤) hcompact hs
      simpa only [neg_neg, mul_comm, EuclideanSpace.basisFun_apply, id_eq] using
        (congrArg Neg.neg hh).symm }
  exact ueS hR X hsmooth hc
    hC hH aam aA9 aru hzero
    (by simpa only [X, EuclideanSpace.basisFun_apply] using hgrowth) avF
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M] [T2Space M]
  [Qe (Qc ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem upU
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (hR : ∀ q, R (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e R c0 c1 H0 H1 (c9 / circumference) degree)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (bO1 : Function.Periodic c0 c9)
    (bLF : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + degree)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + degree)
    (hdegree : lO ((c9 / circumference) * degree) = lO 0)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound) (hpos : ∀ q v, 0 ≤ B q v v)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ s : ℝ, 0 < s →
      ∀ C : ah9 (n := (n + 1) + 1)
          e R c0 c1 H0 H1 (c9 / circumference) degree,
        A.annulus.anI B r ≤ C.annulus.anI B s) :
    let U := fun p =>
      r * B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) -
        r⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)
    let V := fun p => r⁻¹ *
      (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
        B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))
    U =ᵐ[mu] (fun _ => 0) ∧ V =ᵐ[mu] (fun _ => 0) := by
  let U := fun p =>
    r * B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) -
      r⁻¹ * B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)
  let V := fun p => r⁻¹ *
    (B (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
      B (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))
  have hi (i j : Fin 2) : Integrable (fun p =>
      B (A.annulus.map p) (A.annulus.column i p) (A.annulus.column j p)) mu :=
    A.annulus.fKq B hB hei.isEmbedding hb i j
  have hUi : Integrable U mu := ((hi 0 0).const_mul r).sub ((hi 1 1).const_mul r⁻¹)
  have hVi : Integrable V mu := ((hi 0 1).add (hi 1 0)).const_mul r⁻¹
  apply uqx hUi hVi (sq_nonneg r)
  · intro eta rho jh hper jD hcompact
    have h := A.upF hc0 hc1 bO1 bLF hH0 hH1 hdegree
      B hB hei.isEmbedding hb r (ai4 r hr) jh hper jD hcompact
    convert h using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by dsimp only [U, V]; ring
  · intro eta rho jh hper jD _ hsupp
    exact uqj P Q e he hei yA R hR A
      hc0 hc1 bO1 bLF hH0 hH1 hdegree g B hB hb hpos hdiag hr ai4
      jh hper jD hsupp
  · dsimp only [U]
    rw [integral_sub ((hi 0 0).const_mul r) ((hi 1 1).const_mul r⁻¹),
      integral_const_mul, integral_const_mul]
    exact sub_eq_zero.mpr (A.annulus.unF B hB hei.isEmbedding hb
      hr (fun s hs => ai4 s hs A))
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
def fex (J : Plane → Plane →L[ℝ] ℝ) (z : Cover) :
    Cover →L[ℝ] ℝ := (J (afM z)).comp (fderiv ℝ afM z)
theorem k8E
    {H : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} (hHc : Continuous H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hJc : ContinuousOn J (closure aaP))
    (bi1 : EqOn J (fderiv ℝ H) aaP) {z : Cover}
    (hz : z ∈ closure ajY) :
    HasFDerivWithinAt (H ∘ afM) (fex J z)
      (closure ajY) z := by
  have hmaps : MapsTo afM (closure ajY) (closure aaP) :=
    (show MapsTo afM ajY aaP from
      fun _ hy => bWw hy).closure_of_continuousOn
        bfx.continuous.continuousOn
  have hBc : ContinuousOn (fex J) (closure ajY) :=
    (hJc.comp bfx.continuous.continuousOn hmaps).clm_comp
      (bfx.continuous_fderiv (by simp)).continuousOn
  have hdiff (y : Cover) (hy : y ∈ ajY) :
      HasFDerivAt (H ∘ afM) (fex J y) y := by
    have hHy := (contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
      (a5t.mem_nhds (bWw hy))
    have h := (hHy.differentiableAt (by simp)).hasFDerivAt.comp y
      (bfx.differentiable (by simp) y).hasFDerivAt
    simpa only [fex, bi1 (bWw hy)] using h
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
    h7w bO2
    (fun _ _ => (hHc.comp bfx.continuous).continuousWithinAt)
  apply ((hBc z hz).mono subset_closure).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hdiff y hy).fderiv.symm
theorem oxC
    {W : Cover → ℝ} {B : Cover → Cover →L[ℝ] ℝ}
    (hdW : ∀ z ∈ closure ajY,
      HasFDerivWithinAt W (B z) (closure ajY) z)
    {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => W (r, s)) (B (r, t) (0, 1)) t := by
  have w8 (s : ℝ) : (r, s) ∈ closure ajY := by
    rw [erb]
    exact hr
  exact (hdW (r, t) (w8 t)).comp_hasDerivAt t
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id t)) (Eventually.of_forall w8)
theorem ukQ
    {H : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} (hHc : Continuous H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hJc : ContinuousOn J (closure aaP))
    (bi1 : EqOn J (fderiv ℝ H) aaP)
    {r : ℝ} (hr : r = 1 ∨ r = 2) (t : ℝ) :
    fex J (r, t) (0, 1) = 0 := by
  have hd := oxC
    (fun z hz => k8E hHc hHs hJc bi1 hz)
    (r := r) (by rcases hr with rfl | rfl <;> norm_num) t
  rcases hr with rfl | rfl
  · have heq : (fun s : ℝ => H (afM (1, s))) = fun _ => 0 := by
      funext s
      apply hinner
      simp only [afM, csN, abs_one]
    change HasDerivAt (fun s : ℝ => H (afM (1, s))) _ t at hd
    rw [heq] at hd
    exact hd.unique (hasDerivAt_const t 0)
  · have heq : (fun s : ℝ => H (afM (2, s))) = fun _ => 1 := by
      funext s
      apply o9
      norm_num [afM, csN]
    change HasDerivAt (fun s : ℝ => H (afM (2, s))) _ t at hd
    rw [heq] at hd
    exact hd.unique (hasDerivAt_const t 1)
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uGa
    {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {A0 A B B1 s t speed : ℝ} (ha0 : A0 < s) (hsA : s < A)
    (hBt : B < t) (hb1 : t < B1) (oM : 0 < speed)
    (hai : InjOn alpha (Icc A0 A)) (hbi : InjOn beta (Icc B B1))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = speed • deriv alpha A)
    (nZ : ∀ x ∈ Icc A0 A, ∀ y ∈ Icc B B1,
      alpha x = beta y → x = A ∧ y = B)
    (ffc : ∀ x ∈ Ioo A0 A, deriv alpha x ≠ 0)
    (ffd : ∀ y ∈ Ioo B B1, deriv beta y ≠ 0)
    {K U V : Set d6} (hK : Qi K) (hpK : alpha A ∉ K)
    (cHL : ∀ x ∈ Ioo A0 A, alpha x ∉ K)
    (cAb : ∀ y ∈ Ioo B B1, beta y ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc A0 A ∪ beta '' Icc B B1 ∪ K)
    (hfV : frontier V = frontier U)
    (L R : (ℝ × ℝ) ≃L[ℝ] d6)
    {f g : ℝ → ℝ} {a b c d ua wa ub wb uc wc ud wd ra r rb : ℝ}
    (hab : a < b) (hcd : c < d)
    (C : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a b ua wa ub wb ra r)
    (D : ajc
      (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
      g c d uc wc ud wd r rb)
    (uGb : L (a, f a) = alpha s) (b0P : L (b, f b) = alpha A)
    (eNG : R (c, g c) = alpha A) (ldu : R (d, g d) = beta t)
    {w : d6} (jxk : L (ub, wb) = w) (oEW : R (uc, wc) = w)
    (h9F : C.akz = alpha '' Icc s A)
    (h9G : D.akz = beta '' Icc B t)
    (ldv : C.carrier ⊆ closure U) (h9H : D.carrier ⊆ closure U)
    (erD : C.carrier \ C.akz ⊆ U) (ldw : D.carrier \ D.akz ⊆ U)
    (hinter : C.carrier ∩ D.carrier = segment ℝ (alpha A) (alpha A + r • w)) :
    ∃ cutoff > 0, ∀ sa ∈ Ioo (0 : ℝ) cutoff, ∀ z ∈ Ioo (0 : ℝ) cutoff,
      ∀ sb ∈ Ioo (0 : ℝ) cutoff,
        ∃ (C' : ajc
          (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
          f a b ua wa ub wb sa z)
          (D' : ajc
          (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
          g c d uc wc ud wd z sb),
          (∀ q, C'.coordinates q = C.coordinates q) ∧
          (∀ q, D'.coordinates q = D.coordinates q) ∧
          C'.akz = alpha '' Icc s A ∧ D'.akz = beta '' Icc B t ∧
          C'.rE ⊆ C.rE ∧ D'.rE ⊆ D.rE ∧
          C'.carrier ⊆ C.carrier ∧ D'.carrier ⊆ D.carrier ∧
          C'.carrier ⊆ closure U ∧ D'.carrier ⊆ closure U ∧
          C'.carrier \ C'.akz ⊆ U ∧ D'.carrier \ D'.akz ⊆ U ∧
          C'.carrier ∩ C.akV = C'.akV ∧
          D'.carrier ∩ D.ajW = D'.ajW ∧
          C'.ajW = segment ℝ (alpha A) (alpha A + z • w) ∧
          D'.akV = segment ℝ (alpha A) (alpha A + z • w) ∧
          C'.carrier ∩ D'.carrier = segment ℝ (alpha A) (alpha A + z • w) ∧
          (∀ x ∈ Ioc s A, ∃ W : Set d6, IsOpen W ∧ alpha x ∈ W ∧
            W ∩ closure U ⊆ C'.carrier ∪ D'.carrier) ∧
          ∀ y ∈ Ico B t, ∃ W : Set d6, IsOpen W ∧ beta y ∈ W ∧
            W ∩ closure U ⊆ C'.carrier ∪ D'.carrier := by
  obtain ⟨cutoff, aix, amm⟩ := uF9
    L R hab hcd C D b0P eNG jxk oEW hinter
  refine ⟨cutoff, aix, ?_⟩
  intro sa hsa z hz sb hsb
  obtain ⟨C', D', hCc, hDc, hCl, hDl, hCb, hDb, hCk, hDk,
      dAM, c0j, uGc, ldy, hCD⟩ := amm sa hsa z hz sb hsb
  have d5H : C'.akz = alpha '' Icc s A := hCl.trans h9F
  have dOZ : D'.akz = beta '' Icc B t := hDl.trans h9G
  have oEX : C'.akz ⊆ alpha '' Icc A0 A :=
    d5H.subset.trans (image_mono (Icc_subset_Icc ha0.le le_rfl))
  have oEY : D'.akz ⊆ beta '' Icc B B1 :=
    dOZ.subset.trans (image_mono (Icc_subset_Icc le_rfl hb1.le))
  have erE : C'.carrier ⊆ closure U := hCk.trans ldv
  have gvC : D'.carrier ⊆ closure U := hDk.trans h9H
  have hCopen : C'.carrier \ C'.akz ⊆ U := by
    rintro q ⟨hq, hn⟩
    exact erD ⟨hCk hq, fun h => hn (hCl.symm ▸ h)⟩
  have bLP : D'.carrier \ D'.akz ⊆ U := by
    rintro q ⟨hq, hn⟩
    exact ldw ⟨hDk hq, fun h => hn (hDl.symm ▸ h)⟩
  have hjoin := oEZ ha hb
    (ha0.trans hsA) (hBt.trans hb1) oM hai hbi j6 hreg aks
    hK hpK hU hV hUV cW hfV L R C' D'
    b0P eNG jxk oEW hCD oEX oEY erE gvC
  refine ⟨C', D', hCc, hDc, d5H, dOZ, hCb, hDb, hCk, hDk,
    erE, gvC, hCopen, bLP, dAM, c0j, uGc, ldy, hCD, ?_, ?_⟩
  · intro x hx
    by_cases hxA : x = A
    · exact hxA.symm ▸ hjoin
    have hx' : x ∈ Ioo A0 A := ⟨ha0.trans hx.1, lt_of_le_of_ne hx.2 hxA⟩
    have abZ : alpha x ∉ beta '' Icc B B1 ∪ K := by
      rintro (⟨y, hy, he⟩ | hk)
      · exact hxA (nZ x (Ioo_subset_Icc_self hx') y hy he.symm).1
      · exact cHL x hx' hk
    have hf : frontier U = alpha '' Icc A0 A ∪ (beta '' Icc B B1 ∪ K) := by
      simpa only [union_assoc] using cW
    have hpoint : alpha x ∈ C'.akz := d5H.symm ▸ ⟨x, Ioc_subset_Icc_self hx, rfl⟩
    have rP (e : Bool) : alpha x ≠ (C'.ajE e).map 0 := by
      cases e
      · rw [erC, uGb]
        intro he
        exact hx.1.ne' (hai (Ioo_subset_Icc_self hx') ⟨ha0.le, hsA.le⟩ he)
      · rw [d65, b0P]
        intro he
        exact hxA (hai (Ioo_subset_Icc_self hx') ⟨(ha0.trans hsA).le, le_rfl⟩ he)
    obtain ⟨W, hW, hpW, hcover⟩ := oE0 ha hai
      ffc hx' ((isCompact_Icc.image hb.continuous).union hK) abZ
      hU hV hUV hf hfV C' oEX hpoint rP erE
    exact ⟨W, hW, hpW, hcover.trans subset_union_left⟩
  · intro y hy
    by_cases hyB : y = B
    · obtain ⟨W, hW, hpW, hcover⟩ := hjoin
      exact ⟨W, hW, by simpa only [hyB, ← j6] using hpW, hcover⟩
    have hy' : y ∈ Ioo B B1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hyB), hy.2.trans hb1⟩
    have abZ : beta y ∉ alpha '' Icc A0 A ∪ K := by
      rintro (⟨x, hx, he⟩ | hk)
      · exact hyB (nZ x hx y (Ioo_subset_Icc_self hy') he).2
      · exact cAb y hy' hk
    have hf : frontier U = beta '' Icc B B1 ∪ (alpha '' Icc A0 A ∪ K) := by
      rw [cW]
      ac_rfl
    have hpoint : beta y ∈ D'.akz := dOZ.symm ▸ ⟨y, Ico_subset_Icc_self hy, rfl⟩
    have rP (e : Bool) : beta y ≠ (D'.ajE e).map 0 := by
      cases e
      · rw [erC, eNG, j6]
        intro he
        exact hyB (hbi (Ioo_subset_Icc_self hy') ⟨le_rfl, (hBt.trans hb1).le⟩ he)
      · rw [d65, ldu]
        intro he
        exact hy.2.ne (hbi (Ioo_subset_Icc_self hy') ⟨hBt.le, hb1.le⟩ he)
    obtain ⟨W, hW, hpW, hcover⟩ := oE0 hb hbi
      ffd hy' ((isCompact_Icc.image ha.continuous).union hK) abZ
      hU hV hUV hf hfV D' oEY hpoint rP gvC
    exact ⟨W, hW, hpW, hcover.trans subset_union_right⟩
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
theorem uKo
    {I : Type*} [Finite I] (face : I → auq d6)
    (F : I → Qb d6 d6)
    (b : I → Qp (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i v)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (kN : ContinuousOn gamma (Icc 0 T)) (j6 : gamma 0 = gamma T)
    (hginj : InjOn gamma (Ico 0 T))
    (htrace : frontier (⋃ i, (face i).carrier) = gamma '' Icc 0 T)
    (v : Euler.ali F b) (hv : v.1 ∈ frontier (⋃ i, (face i).carrier)) :
    Nat.card {e : {e : aSA face // Nat.card {p : I × Fin 3 //
      au9 face p.1 p.2 = e} = 1} //
      (Euler.bx8 face F b e.1).1 = v ∨
        (Euler.bx8 face F b e.1).2 = v} = 2 := by
  classical
  let E := {e : aSA face // Nat.card {p : I × Fin 3 //
    au9 face p.1 p.2 = e} = 1}
  let f (e : E) := (btd face e.1).map
  have hcover : (⋃ e : E, f e '' Icc (0 : ℝ) 1) = gamma '' Icc 0 T :=
    (uD2 face F b hsource o7
      fq hinter cW).symm.trans htrace
  have hinj (i : I) (k : Fin 3) : InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1) :=
    jw2 face F b hsource fq i k
  have nZ (e d : E) (hed : e ≠ d) :
      f e '' Icc (0 : ℝ) 1 ∩ f d '' Icc (0 : ℝ) 1 ⊆ {f e 0, f e 1} := by
    apply Euler.iaj face F b hsource fq hinj hinter
      e.1.out.1 d.1.out.1 e.1.out.2 d.1.out.2
    intro h
    apply hed
    apply Subtype.ext
    exact (Quotient.out_eq e.1).symm.trans
      (((dkW face _ _ _ _).mpr h).trans (Quotient.out_eq d.1))
  have agu (e : E) : v.1 ∈ f e '' Icc (0 : ℝ) 1 ↔ v.1 = f e 0 ∨ v.1 = f e 1 :=
    oDZ face F b hsource o7
      fq hinter e.1 e.2 v
  have hp : ∃ e : E, v.1 = f e 0 ∨ v.1 = f e 1 := by
    have bE0 : v.1 ∈ ⋃ e : E, f e '' Icc (0 : ℝ) 1 := by
      rw [hcover, ← htrace]
      exact hv
    obtain ⟨e, he⟩ := mem_iUnion.mp bE0
    exact ⟨e, (agu e).mp he⟩
  obtain ⟨e, d, hed, cHN⟩ := uKx
    hT kN j6 hginj f
    (fun e => (btd face e.1).smooth.continuousOn)
    (fun e => hinj e.1.out.1 e.1.out.2) nZ hcover hp
  let P (e : E) := (Euler.bx8 face F b e.1).1 = v ∨
    (Euler.bx8 face F b e.1).2 = v
  have hleft (e : E) : (Euler.bx8 face F b e.1).1.1 = f e 0 := by
    simp [Euler.bx8, Euler.crz, f, btd,
      fq, adz]
  have hright (e : E) : (Euler.bx8 face F b e.1).2.1 = f e 1 := by
    simp [Euler.bx8, Euler.crz, f, btd,
      fq, adz]
  have hP (e : E) : P e ↔ v.1 ∈ f e '' Icc (0 : ℝ) 1 := by
    rw [agu]
    constructor
    · rintro (h | h)
      · exact Or.inl ((congrArg Subtype.val h).symm.trans (hleft e))
      · exact Or.inr ((congrArg Subtype.val h).symm.trans (hright e))
    · rintro (h | h)
      · exact Or.inl (Subtype.ext ((hleft e).trans h.symm))
      · exact Or.inr (Subtype.ext ((hright e).trans h.symm))
  have hPe : P e := (hP e).mpr ((cHN e).mpr (Or.inl rfl))
  have hPd : P d := (hP d).mpr ((cHN d).mpr (Or.inr rfl))
  let a : {e : E // P e} := ⟨e, hPe⟩
  let z : {e : E // P e} := ⟨d, hPd⟩
  let _ := Fintype.ofFinite {e : E // P e}
  have haz : a ≠ z := fun h => hed (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset {e : E // P e}) = {a, z} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (cHN c.1).mp ((hP c.1).mp c.2) with hc | hc
    · exact Or.inl (Subtype.ext hc)
    · exact Or.inr (Subtype.ext hc)
  change Nat.card {e : E // P e} = 2
  rw [Nat.card_eq_fintype_card, Fintype.card, huniv, Finset.card_pair haz]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem oIN
    {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v 0) (hzero : f 0 = 0) (hv : 0 < v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < f r := by
  have hs := hf.tendsto_slope_zero_right.eventually_const_lt hv
  filter_upwards [hs, self_mem_nhdsWithin] with r hr hrpos
  have cz9 : 0 < r := hrpos
  simp only [zero_add, hzero, sub_zero, smul_eq_mul] at hr
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr cz9)).mp hr
private theorem uP2
    (F : Qb d6 d6)
    (b : Qp (Fin 3) ℝ d6)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {q : d6} (hq : q ∈ F.target) (k : Fin 3) :
    DifferentiableAt ℝ (fun x => b.coord k (F.symm x)) q := by
  let c : d6 →ᴬ[ℝ] ℝ :=
    { toAffineMap := b.coord k, cont := (b.coord k).continuous_of_finiteDimensional }
  have hdi : DifferentiableAt ℝ F.symm q :=
    (((contMDiffOn_iff_contDiffOn.mp hFi) q hq).contDiffAt
      (F.open_target.mem_nhds hq)).differentiableAt (by simp)
  exact ((c.contDiff : ContDiff ℝ ∞ c).differentiable (by simp)).differentiableAt.comp q hdi
private theorem oIO
    (F : Qb d6 d6)
    (b : Qp (Fin 3) ℝ d6)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {q : d6} (hq : q ∈ F.target) (w : d6) (k : Fin 3) :
    HasDerivAt (fun r : ℝ => b.coord k (F.symm (q + r • w)))
      (fderiv ℝ (fun x => b.coord k (F.symm x)) q w) 0 := by
  have acX : HasDerivAt (fun r : ℝ => q + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have hd := (uP2 F b hFi hq k).hasFDerivAt
  have hd' : HasFDerivAt (fun x => b.coord k (F.symm x))
      (fderiv ℝ (fun x => b.coord k (F.symm x)) q) (q + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hd
  convert! hd'.comp_hasDerivAt 0 acX using 1
theorem jw7
    (F : Qb d6 d6)
    (b : Qp (Fin 3) ℝ d6)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source) {q w : d6}
    (hq : q ∈ F '' convexHull ℝ (range b))
    (mo : ∀ k, b.coord k (F.symm q) = 0 →
      0 < fderiv ℝ (fun x => b.coord k (F.symm x)) q w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), q + r • w ∈ interior (F '' convexHull ℝ (range b)) := by
  have hqt : q ∈ F.target := by
    obtain ⟨z, hz, rfl⟩ := hq
    exact F.map_source (hsource hz)
  have bZr : F.symm q ∈ convexHull ℝ (range b) := by
    obtain ⟨z, hz, rfl⟩ := hq
    rwa [F.left_inv (hsource hz)]
  have hnonneg (k : Fin 3) : 0 ≤ b.coord k (F.symm q) := by
    have h : ∀ j, 0 ≤ b.coord j (F.symm q) := by
      simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using bZr
    exact h k
  have aae (k : Fin 3) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < b.coord k (F.symm (q + r • w)) := by
    have hd := oIO F b hFi hqt w k
    by_cases hzero : b.coord k (F.symm q) = 0
    · exact oIN hd
        (by simpa only [zero_smul, add_zero] using hzero) (mo k hzero)
    · have hbase : 0 < b.coord k (F.symm (q + (0 : ℝ) • w)) := by
        simpa only [zero_smul, add_zero] using lt_of_le_of_ne (hnonneg k) (Ne.symm hzero)
      exact (hd.continuousAt.tendsto.eventually_const_lt hbase).filter_mono nhdsWithin_le_nhds
  have acX : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
  have htarget : ∀ᶠ r in 𝓝 (0 : ℝ), q + r • w ∈ F.target :=
    acX.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using (F.open_target.mem_nhds hqt))
  filter_upwards [eventually_all.mpr aae, htarget.filter_mono nhdsWithin_le_nhds]
    with r hr hrt
  rw [gpp F hsource]
  refine ⟨F.symm (q + r • w), ?_, F.right_inv hrt⟩
  rw [b.interior_convexHull]
  exact hr
theorem oIP
    (F : Qb d6 d6)
    (b : Qp (Fin 3) ℝ d6)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source) {q w : d6}
    (hq : q ∈ F.target) (k : Fin 3) (hzero : b.coord k (F.symm q) = 0)
    (abH : fderiv ℝ (fun x => b.coord k (F.symm x)) q w < 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), q + r • w ∉ F '' convexHull ℝ (range b) := by
  have hd := oIO F b hFi hq w k
  have hneg := oIN hd.neg
    (by
      change -(b.coord k (F.symm (q + (0 : ℝ) • w))) = 0
      simp only [zero_smul, add_zero, hzero, neg_zero]) (neg_pos.mpr abH)
  filter_upwards [hneg] with r hr
  change 0 < -(b.coord k (F.symm (q + r • w))) at hr
  rintro ⟨z, hz, hzq⟩
  have hnonneg : 0 ≤ b.coord k z := by
    have h : ∀ j, 0 ≤ b.coord j z := by
      simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using hz
    exact h k
  rw [← hzq, F.left_inv (hsource hz)] at hr
  linarith
theorem oIQ
    (F G : Qb d6 d6)
    (b c : Qp (Fin 3) ℝ d6)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hGi : Qf (𝓡 2) (𝓡 2) ∞ G.symm G.target)
    (bLS : convexHull ℝ (range b) ⊆ F.source)
    (caK : convexHull ℝ (range c) ⊆ G.source)
    (cW : (F '' convexHull ℝ (range b)) ∩ (G '' convexHull ℝ (range c)) ⊆
      frontier (F '' convexHull ℝ (range b))) {q w : d6}
    (hqF : q ∈ F '' convexHull ℝ (range b))
    (hqG : q ∈ G '' convexHull ℝ (range c))
    (uP3 : ∀ k, b.coord k (F.symm q) = 0 →
      0 < fderiv ℝ (fun x => b.coord k (F.symm x)) q w) :
    ¬ (∀ k, c.coord k (G.symm q) = 0 →
      0 < fderiv ℝ (fun x => c.coord k (G.symm x)) q w) := by
  intro uP4
  have hF := jw7 F b hFi bLS hqF uP3
  have hG := jw7 G c hGi caK hqG uP4
  obtain ⟨r, hrF, hrG⟩ := (hF.and hG).exists
  exact (cW ⟨interior_subset hrF, interior_subset hrG⟩).2 hrF
theorem uP5
    {I : Type*} [Finite I]
    (F : I → Qb d6 d6)
    (b : I → Qp (Fin 3) ℝ d6)
    (hFi : ∀ i, Qf (𝓡 2) (𝓡 2) ∞ (F i).symm (F i).target)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (cW : ∀ i j, i ≠ j →
      (F i '' convexHull ℝ (range (b i))) ∩ (F j '' convexHull ℝ (range (b j))) ⊆
        frontier (F i '' convexHull ℝ (range (b i)))) {q w : d6}
    (hq : q ∈ interior (⋃ i, F i '' convexHull ℝ (range (b i))))
    (a95 : ∀ i, q ∈ F i '' convexHull ℝ (range (b i)) →
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w ≠ 0) :
    ∃! i, q ∈ F i '' convexHull ℝ (range (b i)) ∧
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w := by
  classical
  have hex : ∃ i, q ∈ F i '' convexHull ℝ (range (b i)) ∧
      ∀ k, (b i).coord k ((F i).symm q) = 0 →
        0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w := by
    by_contra hnone
    have kO (i : I) :
        ∀ᶠ r in 𝓝[>] (0 : ℝ), q + r • w ∉ F i '' convexHull ℝ (range (b i)) := by
      by_cases hqi : q ∈ F i '' convexHull ℝ (range (b i))
      · have hnot : ¬ ∀ k, (b i).coord k ((F i).symm q) = 0 →
            0 < fderiv ℝ (fun x => (b i).coord k ((F i).symm x)) q w :=
          fun h => hnone ⟨i, hqi, h⟩
        push Not at hnot
        obtain ⟨k, hzero, hle⟩ := hnot
        have hqt : q ∈ (F i).target := by
          obtain ⟨z, hz, rfl⟩ := hqi
          exact (F i).map_source (hsource i hz)
        exact oIP (F i) (b i) (hFi i) (hsource i)
          hqt k hzero (lt_of_le_of_ne hle (a95 i hqi k hzero))
      · have hclosed : IsClosed (F i '' convexHull ℝ (range (b i))) :=
          (((finite_range (b i)).isCompact_convexHull ℝ).image_of_continuousOn
            ((F i).continuousOn.mono (hsource i))).isClosed
        have abf : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
        have ae3 : ∀ᶠ r in 𝓝 (0 : ℝ),
            q + r • w ∉ F i '' convexHull ℝ (range (b i)) := by
          change (fun r : ℝ => q + r • w) ⁻¹'
            (F i '' convexHull ℝ (range (b i)))ᶜ ∈ 𝓝 (0 : ℝ)
          exact abf.preimage_mem_nhds (by
            simpa only [zero_smul, add_zero] using (hclosed.isOpen_compl.mem_nhds hqi))
        exact ae3.filter_mono nhdsWithin_le_nhds
    have abf : ContinuousAt (fun r : ℝ => q + r • w) 0 := by fun_prop
    have wD : ∀ᶠ r in 𝓝 (0 : ℝ),
        q + r • w ∈ ⋃ i, F i '' convexHull ℝ (range (b i)) :=
      abf.preimage_mem_nhds (by
        simpa only [zero_smul, add_zero] using (mem_interior_iff_mem_nhds.mp hq))
    obtain ⟨r, hr, hnot⟩ := ((wD.filter_mono nhdsWithin_le_nhds).and
      (eventually_all.mpr kO)).exists
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    exact hnot i hi
  obtain ⟨i, hi, mo⟩ := hex
  refine ⟨i, ⟨hi, mo⟩, ?_⟩
  intro j hj
  by_contra hji
  exact oIQ
    (F i) (F j) (b i) (b j) (hFi i) (hFi j) (hsource i) (hsource j)
    (cW i j (Ne.symm hji)) hi hj.1 mo hj.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem oEE
    (p d : d6) {N : Set d6}
    (hN : IsOpen N) (hp : p ∈ N) :
    ∃ delta > 0, (fun u : ℝ => p + u • d) '' Icc (0 : ℝ) delta ⊆ N := by
  have hc : Continuous (fun u : ℝ => p + u • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hpre : (fun u : ℝ => p + u • d) ⁻¹' N ∈ 𝓝 (0 : ℝ) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [zero_smul, add_zero] using hN.mem_nhds hp
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨epsilon / 2, half_pos hepsilon, ?_⟩
  rintro z ⟨u, hu, rfl⟩
  apply hball
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1] using
    hu.2.trans_lt (half_lt_self hepsilon)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uK0
    {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {A0 A B B1 c eta : ℝ} (haA : A0 < A) (hBb : B < B1) (hc : 0 < c) (jh : 0 < eta)
    (hai : InjOn alpha (Icc A0 A)) (hbi : InjOn beta (Icc B B1))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    (nZ : ∀ s ∈ Icc A0 A, ∀ t ∈ Icc B B1,
      alpha s = beta t → s = A ∧ t = B)
    (l7 : ∀ t ∈ Ioo A0 A, deriv alpha t ≠ 0)
    {K U V O : Set d6} (hK : IsCompact K) (hpK : alpha A ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = alpha '' Icc A0 A ∪ beta '' Icc B B1 ∪ K)
    (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo A0 A, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      alpha t + r • ajJ (deriv alpha t) ∈ U)
    (hO : IsOpen O) (hpO : alpha A ∈ O) :
    let w := ajJ (deriv alpha A)
    ∃ epsilon > 0, epsilon < eta ∧ A0 < A - epsilon ∧ B + epsilon < B1 ∧
      ∃ (L R : (ℝ × ℝ) ≃L[ℝ] d6) (f g : ℝ → ℝ) (a b s t : ℝ),
        a < b ∧ s < t ∧
        L (a, f a) = alpha (A - epsilon) ∧ L (b, f b) = alpha A ∧
        R (s, g s) = alpha A ∧ R (t, g t) = beta (B + epsilon) ∧
        0 < inner ℝ (ajJ (deriv alpha (A - epsilon))) w ∧
        0 < inner ℝ (ajJ (deriv beta (B + epsilon))) w ∧
        (∃ v : ℝ, 0 < v ∧ deriv alpha (A - epsilon) = v • L (1, deriv f a)) ∧
        (∃ v : ℝ, 0 < v ∧ deriv beta (B + epsilon) = v • R (1, deriv g t)) ∧
        ∃ cutoff > 0, ∀ ra ∈ Ioo (0 : ℝ) cutoff, ∀ r ∈ Ioo (0 : ℝ) cutoff,
          ∀ rb ∈ Ioo (0 : ℝ) cutoff,
            ∃ (C : ajc
              (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
              f a b (L.symm w).1 (L.symm w).2 (L.symm w).1 (L.symm w).2 ra r)
              (D : ajc
              (m8.trans R).toHomeomorph.toOpenPartialHomeomorph
              g s t (R.symm w).1 (R.symm w).2 (R.symm w).1 (R.symm w).2 r rb),
              C.akz = alpha '' Icc (A - epsilon) A ∧
              D.akz = beta '' Icc B (B + epsilon) ∧
              C.carrier ⊆ O ∧ D.carrier ⊆ O ∧
              C.carrier ⊆ closure U ∧ D.carrier ⊆ closure U ∧
              C.carrier \ C.akz ⊆ U ∧ D.carrier \ D.akz ⊆ U ∧
              C.akV = segment ℝ (alpha (A - epsilon)) (alpha (A - epsilon) + ra • w) ∧
              C.ajW = segment ℝ (alpha A) (alpha A + r • w) ∧
              D.akV = segment ℝ (alpha A) (alpha A + r • w) ∧
              D.ajW = segment ℝ (beta (B + epsilon)) (beta (B + epsilon) + rb • w) ∧
              C.carrier ∩ D.carrier = segment ℝ (alpha A) (alpha A + r • w) ∧
              ∃ W : Set d6, IsOpen W ∧ alpha A ∈ W ∧
                W ∩ closure U ⊆ C.carrier ∪ D.carrier := by
  intro w
  have eN3 : ∀ᶠ t in 𝓝 A, alpha t ∈ O :=
    ha.continuous.continuousAt.eventually (hO.mem_nhds hpO)
  have fLY : ∀ᶠ t in 𝓝 B, beta t ∈ O :=
    hb.continuous.continuousAt.eventually (hO.mem_nhds (j6 ▸ hpO))
  obtain ⟨rA, hrA, lgC⟩ := Metric.mem_nhds_iff.mp eN3
  obtain ⟨rB, hrB, dlm⟩ := Metric.mem_nhds_iff.mp fLY
  obtain ⟨epsilon, hepsilon, eJu, eN7, d69, L, R, G, H, f, g, hf, hg,
      P, Q, d, hd, _, _, ia2, eN8,
      bIx, bFB, c0g, c0h, d7i, dAO, _, hinter⟩ :=
    oFr ha hb haA hBb hc
      (lt_min jh (lt_min hrA hrB)) hai hbi j6 hreg aks nZ l7
      hK hpK hU hV hUV cW hfV acX
  have fMd : epsilon < eta := eJu.trans_le (min_le_left _ _)
  have heR : epsilon < min rA rB := eJu.trans_le (min_le_right _ _)
  have uNQ : alpha '' Icc (A - epsilon) A ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    apply lgC
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_lt
      (heR.trans_le (min_le_left _ _))
  have uNR : beta '' Icc B (B + epsilon) ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    apply dlm
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans_lt
      (heR.trans_le (min_le_right _ _))
  let S := P.aIh L.symm G.open_target hf
  let T := Q.aIh R.symm H.open_target hg
  obtain ⟨oHN, uNS, _, hSO⟩ := jw0 S
    (fun t ht => (d7i t ht 0 ⟨le_rfl, hd.le⟩).1) hO
    (fun t ht => uNQ (c0g.subset ⟨t, ht, rfl⟩))
  obtain ⟨oHO, uNT, _, hTO⟩ := jw0 T
    (fun t ht => (dAO t ht 0 ⟨le_rfl, hd.le⟩).1) hO
    (fun t ht => uNR (c0h.subset ⟨t, ht, rfl⟩))
  let delta := min d (min oHN oHO)
  have hdelta : 0 < delta := lt_min hd (lt_min uNS uNT)
  have hdd : delta ≤ d := min_le_left _ _
  have hdA : delta ≤ oHN := (min_le_right _ _).trans (min_le_left _ _)
  have hdB : delta ≤ oHO := (min_le_right _ _).trans (min_le_right _ _)
  have heA : A - epsilon < A := sub_lt_self _ hepsilon
  have heB : B < B + epsilon := lt_add_of_pos_right _ hepsilon
  have hpa : L.symm (G (A - epsilon), f (G (A - epsilon))) = alpha (A - epsilon) := by
    rw [← bIx.2.2.2.1 _ (bIx.1 (left_mem_Icc.mpr heA.le)), L.symm_apply_apply]
  have hpb : L.symm (G A, f (G A)) = alpha A := by
    rw [← bIx.2.2.2.1 _ (bIx.1 (right_mem_Icc.mpr heA.le)), L.symm_apply_apply]
  have hpc : R.symm (H B, g (H B)) = alpha A := by
    rw [← bFB.2.2.2.1 _ (bFB.1 (left_mem_Icc.mpr heB.le)), R.symm_apply_apply, j6]
  have hpd : R.symm (H (B + epsilon), g (H (B + epsilon))) = beta (B + epsilon) := by
    rw [← bFB.2.2.2.1 _ (bFB.1 (right_mem_Icc.mpr heB.le)), R.symm_apply_apply]
  have hGab := bIx.2.1 (bIx.1 (left_mem_Icc.mpr heA.le))
    (bIx.1 (right_mem_Icc.mpr heA.le)) heA
  have oHP := bFB.2.1 (bFB.1 (left_mem_Icc.mpr heB.le))
    (bFB.1 (right_mem_Icc.mpr heB.le)) heB
  have bVF : deriv beta (B + epsilon) ≠ 0 := by
    intro hz
    simp only [hz, map_zero, inner_zero_left] at eN8
    exact (lt_irrefl 0) eN8
  have d6T : ∃ v : ℝ, 0 < v ∧
      deriv alpha (A - epsilon) = v • L.symm (1, deriv f (G (A - epsilon))) := by
    refine ⟨deriv G (A - epsilon), lda ha L G
      bIx.2.2.1 hf bIx.2.1 bIx.2.2.2.1
      (bIx.1 (left_mem_Icc.mpr heA.le)) (l7 _ ⟨eN7, heA⟩), ?_⟩
    apply L.injective
    simpa only [map_smul, L.apply_symm_apply] using fK3
      ha L G bIx.2.2.1 hf bIx.2.2.2.1 (bIx.1 (left_mem_Icc.mpr heA.le))
  have d6U : ∃ v : ℝ, 0 < v ∧
      deriv beta (B + epsilon) = v • R.symm (1, deriv g (H (B + epsilon))) := by
    refine ⟨deriv H (B + epsilon), lda hb R H
      bFB.2.2.1 hg bFB.2.1 bFB.2.2.2.1
      (bFB.1 (right_mem_Icc.mpr heB.le)) bVF, ?_⟩
    apply R.injective
    simpa only [map_smul, R.apply_symm_apply] using fK3
      hb R H bFB.2.2.1 hg bFB.2.2.2.1 (bFB.1 (right_mem_Icc.mpr heB.le))
  obtain ⟨cutoff, aix, aQl⟩ := uG2
    L.symm R.symm G.open_target H.open_target hf hg hGab oHP
    bIx.2.2.2.2.2 bFB.2.2.2.2.2 P Q (w := w) hpb hpc
    (by simp only [Prod.eta, L.symm_apply_apply, w])
    (by simp only [Prod.eta, R.symm_apply_apply, w]) hdelta
    (fun t ht z hz => d7i t ht z ⟨hz.1, hz.2.trans hdd⟩)
    (fun t ht z hz => dAO t ht z ⟨hz.1, hz.2.trans hdd⟩)
    (fun h k hh hk => hinter h k (fun t ht => ⟨(hh t ht).1, (hh t ht).2.trans_le hdd⟩)
      (fun t ht => ⟨(hk t ht).1, (hk t ht).2.trans_le hdd⟩))
  refine ⟨epsilon, hepsilon, fMd, eN7, d69, L.symm, R.symm, f, g,
    G (A - epsilon), G A, H B, H (B + epsilon), hGab, oHP, hpa, hpb, hpc, hpd,
    ia2, eN8, d6T, d6U, cutoff, aix, ?_⟩
  intro ra hra r hr rb hrb
  obtain ⟨C, D, d5H, dOZ, hCS, hDT, aBf, aBz, hCopen, bLP,
      c0k, gvI, jya, jyb, hCD⟩ := aQl ra hra r hr rb hrb
  have oHQ : C.akz = alpha '' Icc (A - epsilon) A := d5H.trans c0g
  have oHR : D.akz = beta '' Icc B (B + epsilon) := dOZ.trans c0h
  have hCO : C.carrier ⊆ O := hCS.trans ((image_mono
    (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hdA) hdA))).trans hSO)
  have hDO : D.carrier ⊆ O := hDT.trans ((image_mono
    (prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg hdB) hdB))).trans hTO)
  have hcover := oEZ ha hb haA hBb hc hai hbi
    j6 hreg aks hK hpK hU hV hUV cW hfV L.symm R.symm C D
    hpb hpc (d := w)
    (by simp only [Prod.eta, L.symm_apply_apply, w])
    (by simp only [Prod.eta, R.symm_apply_apply, w]) hCD
    (oHQ.subset.trans (image_mono (Icc_subset_Icc eN7.le le_rfl)))
    (oHR.subset.trans (image_mono (Icc_subset_Icc le_rfl d69.le))) aBf aBz
  refine ⟨C, D, oHQ, oHR, hCO, hDO, aBf, aBz, hCopen, bLP,
    ?_, gvI, jya, ?_, hCD, hcover⟩
  · simpa only [hpa, Prod.eta, L.symm_apply_apply] using c0k
  · simpa only [hpd, Prod.eta, R.symm_apply_apply] using jyb
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem uLO
    {gamma : ℝ → d6} {T : ℝ} (hinj : InjOn gamma (Icc 0 T))
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e) (hrT : ∀ e, r e ≤ T) (e : Bool) :
    ((fun s => gamma (if e then T - s else s)) '' Icc 0 (r e)) ∩
      (gamma '' Icc (r false) (T - r true)) ⊆
        {gamma (if e then T - r e else r e)} := by
  rintro z ⟨⟨s, hs, hsz⟩, t, ht, htz⟩
  have htT : t ∈ Icc (0 : ℝ) T :=
    ⟨(hr false).le.trans ht.1, ht.2.trans (sub_le_self T (hr true).le)⟩
  have hsT : (if e then T - s else s) ∈ Icc (0 : ℝ) T := by
    cases e
    · exact ⟨hs.1, hs.2.trans (hrT false)⟩
    · change T - s ∈ Icc (0 : ℝ) T
      constructor <;> linarith [hs.1, hs.2, hrT true]
  have heq := hinj hsT htT (hsz.trans htz.symm)
  apply mem_singleton_iff.mpr
  rw [← hsz]
  apply congrArg gamma
  cases e
  · change s = r false
    change s = t at heq
    linarith [ht.1, hs.2]
  · change T - s = T - r true
    change T - s = t at heq
    linarith [ht.2, hs.2]
theorem oGW
    {alpha beta : ℝ → d6} {A B : ℝ}
    (hai : InjOn alpha (Icc 0 A))
    (kO : Disjoint (alpha '' Ioo 0 A) (beta '' Icc 0 B))
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e)
    (hrA : ∀ e, r e ≤ A) (hrB : ∀ e, r e ≤ B) (e : Bool)
    (H : Qb (ℝ × ℝ) d6)
    (mJ : ∀ s : ℝ, H (s, 0) = alpha (if e then A - s else s))
    (aEv : ∀ s : ℝ, H (0, s) = beta (if e then B - s else s)) :
    ((fun t : ℝ => H (0, t * r e)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r e, 0)) '' Icc 0 1) ∩
      (alpha '' Icc (r false) (A - r true)) ⊆ {H (r e, 0), H (0, r e)} := by
  rintro z ⟨aQm, hz⟩
  have fLZ : z ∈ alpha '' Ioo 0 A := by
    apply image_mono _ hz
    intro t ht
    exact ⟨(hr false).trans_le ht.1, ht.2.trans_lt (sub_lt_self A (hr true))⟩
  rcases aQm with ⟨t, ht, htz⟩ | ⟨t, ht, htz⟩
  · have htr : t * r e ∈ Icc (0 : ℝ) (r e) :=
      ⟨mul_nonneg ht.1 (hr e).le, mul_le_of_le_one_left (hr e).le ht.2⟩
    have hp : (if e then B - t * r e else t * r e) ∈ Icc (0 : ℝ) B := by
      cases e
      · exact ⟨htr.1, htr.2.trans (hrB false)⟩
      · change B - t * r true ∈ Icc (0 : ℝ) B
        constructor <;> linarith [htr.1, htr.2, hrB true]
    exact False.elim (disjoint_left.mp kO fLZ
      ⟨_, hp, by simpa only [aEv] using htz⟩)
  · have htr : t * r e ∈ Icc (0 : ℝ) (r e) :=
      ⟨mul_nonneg ht.1 (hr e).le, mul_le_of_le_one_left (hr e).le ht.2⟩
    have iJ : z ∈ (fun s => alpha (if e then A - s else s)) '' Icc 0 (r e) :=
      ⟨t * r e, htr, by simpa only [mJ] using htz⟩
    have heq := mem_singleton_iff.mp
      (uLO hai r hr hrA e ⟨iJ, hz⟩)
    exact Or.inl (heq.trans (mJ (r e)).symm)
theorem uLP
    {alpha beta : ℝ → d6} {A B : ℝ}
    (hbi : InjOn beta (Icc 0 B))
    (kO : Disjoint (beta '' Ioo 0 B) (alpha '' Icc 0 A))
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e)
    (hrA : ∀ e, r e ≤ A) (hrB : ∀ e, r e ≤ B) (e : Bool)
    (H : Qb (ℝ × ℝ) d6)
    (mJ : ∀ s : ℝ, H (s, 0) = alpha (if e then A - s else s))
    (aEv : ∀ s : ℝ, H (0, s) = beta (if e then B - s else s)) :
    ((fun t : ℝ => H (0, t * r e)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r e, 0)) '' Icc 0 1) ∩
      (beta '' Icc (r false) (B - r true)) ⊆ {H (r e, 0), H (0, r e)} := by
  let H' := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph.trans H
  have h := oGW
    hbi kO r hr hrB hrA e H' aEv mJ
  change ((fun t : ℝ => H (t * r e, 0)) '' Icc 0 1 ∪
      (fun t : ℝ => H (0, t * r e)) '' Icc 0 1) ∩
      (beta '' Icc (r false) (B - r true)) ⊆ {H (0, r e), H (r e, 0)} at h
  simpa only [union_comm, pair_comm] using h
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
theorem jxb
    {I : Type*} (face : I → auq d6)
    (F : I → Qb d6 d6)
    (b : I → Qp (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ v : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i v)})
    (p : I × Fin 3)
    (dak : ∀ q : I × Fin 3,
      au9 face q.1 q.2 = au9 face p.1 p.2 → q = p)
    {A B : Set d6} (hA : IsClosed A) (hB : IsClosed B)
    (himage : ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ A ∪ B)
    (v0 v1 : Euler.ali F b) (hAB : A ∩ B ⊆ {v0.1, v1.1}) :
    ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ A ∨
      ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 ⊆ B := by
  let eta := ((face p.1).boundary p.2).map
  let e := au9 face p.1 p.2
  have hout : e.out = p := dak e.out (Quotient.out_eq e)
  have ae8 : btd face e = (face p.1).boundary p.2 := by
    change (face e.out.1).boundary e.out.2 = _
    rw [hout]
  have he : Nat.card {q : I × Fin 3 // au9 face q.1 q.2 = e} = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨⟨p, rfl⟩⟩⟩
    intro q r
    exact Subtype.ext ((dak q.1 q.2).trans (dak r.1 r.2).symm)
  have hinj : InjOn eta (Icc (0 : ℝ) 1) :=
    jw2 face F b hsource fq p.1 p.2
  have agu (v : Euler.ali F b) {t : ℝ}
      (ht : t ∈ Ioo (0 : ℝ) 1) : eta t ≠ v.1 := by
    intro htv
    have hmem : v.1 ∈ (btd face e).map '' Icc (0 : ℝ) 1 := by
      rw [ae8]
      exact ⟨t, Ioo_subset_Icc_self ht, htv⟩
    have hv := (oDZ face F b hsource o7
      fq hinter e he v).mp hmem
    rw [ae8] at hv
    rcases hv with hv | hv
    · exact ht.1.ne' (hinj (Ioo_subset_Icc_self ht) (by simp) (htv.trans hv))
    · exact ht.2.ne (hinj (Ioo_subset_Icc_self ht) (by simp) (htv.trans hv))
  have kO (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : eta t ∉ A ∩ B := by
    intro h
    rcases mem_insert_iff.mp (hAB h) with h0 | h1
    · exact agu v0 ht h0
    · exact agu v1 ht (mem_singleton_iff.mp h1)
  have hcont : ContinuousOn eta (Icc (0 : ℝ) 1) :=
    ((face p.1).boundary p.2).smooth.continuousOn
  have hconnected : IsPreconnected (eta '' Ioo (0 : ℝ) 1) :=
    isPreconnected_Ioo.image eta (hcont.mono Ioo_subset_Icc_self)
  have hcover : eta '' Ioo (0 : ℝ) 1 ⊆ A ∪ B :=
    (image_mono Ioo_subset_Icc_self).trans himage
  have kH : eta '' Ioo (0 : ℝ) 1 ⊆ A ∨ eta '' Ioo (0 : ℝ) 1 ⊆ B := by
    by_cases nZ : (eta '' Ioo (0 : ℝ) 1 ∩ A).Nonempty
    · left
      intro z hz
      by_contra hzA
      have hzB := (hcover hz).resolve_left hzA
      obtain ⟨w, ⟨t, ht, rfl⟩, hwA, hwB⟩ :=
        isPreconnected_closed_iff.mp hconnected A B hA hB hcover nZ ⟨z, hz, hzB⟩
      exact kO t ht ⟨hwA, hwB⟩
    · right
      intro z hz
      exact (hcover hz).resolve_left (fun hzA => nZ ⟨z, hz, hzA⟩)
  have kL {C : Set d6} (hC : IsClosed C)
      (hsub : eta '' Ioo (0 : ℝ) 1 ⊆ C) : eta '' Icc (0 : ℝ) 1 ⊆ C := by
    rintro z ⟨t, ht, rfl⟩
    have bWK : t ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ht
    have h := ((hcont t ht).mono Ioo_subset_Icc_self).mem_closure bWK
      (fun s hs => hsub ⟨s, hs, rfl⟩)
    simpa only [hC.closure_eq] using h
  exact kH.elim (fun h => Or.inl (kL hA h)) (fun h => Or.inr (kL hB h))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
private theorem oBS {radius : ℝ} (hr : radius ∈ Icc (1 : ℝ) 2)
    (x : ℝ) : r9 radius x ∈ ap4 := by
  have hsq := feK radius x
  rw [real_inner_self_eq_norm_sq] at hsq
  have hn : ‖r9 radius x‖ = radius := by
    nlinarith [norm_nonneg (r9 radius x), hr.1]
  change 1 ≤ ‖r9 radius x‖ ∧
    ‖r9 radius x‖ ≤ 2
  rw [hn]
  exact ⟨hr.1, hr.2⟩
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M] [CompactSpace M]
  [Qe (Qc ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (time : ℝ)
  {c0 c1 : ℝ → M}
theorem uxT
    (A : agw (F.metric time) c0 c1)
    {modulus : ℝ} (hm : 0 < modulus)
    (ai4 : A.area = aMt (F.metric time) c0 c1)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      modulus * xZ (F.metric time) A.map p 0 0 =
        modulus⁻¹ * xZ (F.metric time) A.map p 1 1 ∧
        xZ (F.metric time) A.map p 0 1 = 0)
    (hAc : Qf (𝓡 2) (𝓡 n) 1 A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : Qf (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {r eta width K mu : ℝ}
    (T : M64.aES.la4 F time A.map r eta width)
    (hsec : ∀ p u v, (F.connection time).oH p u v ≤ K)
    (mK : ∀ N : ajz,
      N.aW9 K →
      r / 4 < aki N.metric 1 0 acA →
      N.bdL (7 / 800) (r / 4) →
      aAU N.metric < mu →
        (3 / 4 : ℝ) * aki N.metric 1 0 acA ≤
          aki N.metric 2 0 acA)
    (aeW : A.area < mu) :
    (3 / 4 : ℝ) * aik F (fun y _ => A.map (g8 y width)) time ≤
      aik F (fun y _ => A.map (g8 y (1 - width))) time := by
  obtain ⟨N, j, hdesc, hj, _hinj, d7, hlo, hhi⟩ :=
    uxU A hAc hAi hinj T.anr T.h8w
  have uxV := uxW (F.connection time) A hm
    ai4 abP hAc hAi hinj T.anr T.h8w N hdesc d7 hsec
  have uxX := uxY A T.anr T.h8w
    hdesc N.metric (fun p hp => (d7 p hp).self_of_nhds)
  have g6q {radius : ℝ} (aao : radius ∈ Icc (1 : ℝ) 2) (x : ℝ) :
      ∀ᶠ q in 𝓝 (r9 radius x), ContMDiffAt (𝓡 2) (𝓡 n) ∞ j q := by
    have hx := la3 T.anr T.h8w
      (oBS aao x)
    filter_upwards [(la2 width).mem_nhds hx] with q hq
    exact hj.contMDiffAt ((la2 width).mem_nhds hq)
  have dzo {radius : ℝ} (aao : radius ∈ Icc (1 : ℝ) 2) (x : ℝ) :=
    d7 _ (oBS aao x)
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have h2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have hlen0 (alpha beta : ℝ) : aki N.metric 1 alpha beta =
      akH F (fun y _ => A.map (g8 y width)) time alpha beta := by
    simpa only [akH, hlo] using oBT F time N
      (fun x => (g6q h1 x).self_of_nhds.mdifferentiableAt (by simp))
      (fun x => (dzo h1 x).self_of_nhds) alpha beta
  have cOM : aki N.metric 2 0 acA =
      aik F (fun y _ => A.map (g8 y (1 - width))) time := by
    simpa only [hhi, c9, acA] using uxZ F time N
      (fun x => (g6q h2 x).self_of_nhds.mdifferentiableAt (by simp))
      (fun x => (dzo h2 x).self_of_nhds)
  have aqn : N.bdL (7 / 800) (r / 4) := by
    intro alpha beta hab hp uj
    have ht := ux0 F time N (by norm_num : (1 : ℝ) ≠ 0)
      (g6q h1) (dzo h1) hab
    have ht' : aMs N.metric N.connection 1 alpha beta ≤
        aNF F (fun y _ => A.map (g8 y width)) time alpha beta := by
      simpa only [aNF, hlo] using ht
    exact ht'.trans_lt (T.jwh alpha beta hab hp ((hlen0 alpha beta) ▸ uj))
  have fO : r / 4 < aki N.metric 1 0 acA := by
    rw [hlen0]
    exact T.jwi
  have h := mK N uxV fO aqn (uxX.trans_lt aeW)
  rw [hlen0, cOM] at h
  exact h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT
theorem tYu
    {M : Type*} [Qa M] [Qe lQ M]
    [Qg (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (connection : aO g)
    (e : M → Qc ℝ (Fin N))
    (he : ContMDiff (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qi (univ : Set M))
    (gamma : yW (M := M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ t, jV (n := 3) (gamma ∘ al7) t ≠ 0)
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ooy g connection e gamma a b c := by
  intro F hmin abP f hf
  apply avb.t2L connection F f hf
  intro p hp
  obtain ⟨r, q, hr, hq, heq, htrace⟩ :=
    avb.t3c g connection he hinj hemb compact
      gamma.continuous hsmooth l7 F
      (F.ooY g he.continuous gamma.continuous hab hac hbc hmin)
      abP hf hp
  exact ⟨r, hr, q, hq, heq, htrace⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem wWD
    (P : b6R.{u}) :
    isB.{u} := by
  let services : M30.p7z.{u} := {
    mixed := M30.j0F.{0, 0}
    flow := M30.j0G.{0}
    slice := M30.j0H.{0, 0, 0, 0, 0}
    short := M30.p7A P.m04
    long := M30.yLo P }
  exact M30.yLf P services
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.nF
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {N : Type*} [Qa N] [Qe E N] [Qg (𝓡 3) ∞ N]
def idJ
    (g : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E N ∞)
    (V : TopologicalSpace.Opens E) [Nonempty V]
    (hsource : (V : Set E) ⊆ e.source) :
    letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    RiemannianMetric 3 V := by
  let := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let W : TopologicalSpace.Opens N :=
    ⟨e '' (V : Set E), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      V.isOpen hsource⟩
  let D := e.llq V W hsource rfl
  exact g.atF ((Subtype.val : W → N) ∘ D)
    (llt W D)
theorem u7I
    (g : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E N ∞)
    (V : TopologicalSpace.Opens E) [Nonempty V]
    (hsource : (V : Set E) ⊆ e.source) :
    letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ (x : V) (v w : E),
      (idJ g e V hsource).inner x v w =
        g.c7 e x v w := by
  let := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro x v w
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : V → E) x :=
    (Poincare.bHw
      (𝓡 3) (V : Set E) V.isOpen ∞ x).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e (x : E) :=
    e.mdifferentiableAt (by simp) (hsource x.property)
  have aSG : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → E) x =
      ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self
  have hderiv (z : E) : mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : V → E)) x z =
      mfderiv (𝓡 3) (𝓡 3) e (x : E) z := by
    have hcomp := mfderiv_comp_apply x he hi z
    have hdz : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → E) x z = z :=
      congrArg (fun L : E →L[ℝ] E => L z) aSG
    exact hcomp.trans (congrArg (mfderiv (𝓡 3) (𝓡 3) e (x : E)) hdz)
  change g.inner (e (x : E))
    (mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : V → E)) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e ∘ (Subtype.val : V → E)) x w) =
      g.inner (e (x : E)) (mfderiv (𝓡 3) (𝓡 3) e (x : E) v)
        (mfderiv (𝓡 3) (𝓡 3) e (x : E) w)
  rw [hderiv v, hderiv w]
theorem oPc
    [T2Space N] (g : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E N ∞)
    (U : TopologicalSpace.Opens N) {a : ℝ} (ha : 0 < a)
    (hsource : Metric.ball (0 : E) a ⊆ e.source)
    (lU : e '' Metric.ball (0 : E) a ⊆ (U : Set N))
    (hbound : ∀ z ∈ Metric.ball (0 : E) a, ∀ v : E,
      (1 / 8 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 e z v v ∧
        g.c7 e z v v ≤ (9 / 2 : ℝ) * ‖v‖ ^ 2) :
    let V : TopologicalSpace.Opens E := ⟨Metric.ball 0 a, Metric.isOpen_ball⟩
    letI : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
    letI := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ (x y : V), x.val ∈ Metric.closedBall (0 : E) (a / 64) →
      y.val ∈ Metric.closedBall (0 : E) (a / 64) →
      (ag0 g U).edist
          ⟨e x, lU ⟨x, x.property, rfl⟩⟩
          ⟨e y, lU ⟨y, y.property, rfl⟩⟩ =
            (idJ g e V hsource).edist x y ∧
        (idJ g e V hsource).edist x y ≤
          ENNReal.ofReal (Real.sqrt (9 / 2 : ℝ)) * edist (x : E) (y : E) ∧
        (idJ g e V hsource).edist x y < ENNReal.ofReal (a / 8) := by
  intro V
  let : Nonempty V := ⟨⟨0, Metric.mem_ball_self ha⟩⟩
  let := V.isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := V.isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro x y hx hy
  let W : TopologicalSpace.Opens N :=
    ⟨e '' (V : Set E), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      V.isOpen hsource⟩
  let D := e.llq V W hsource rfl
  exact u7P
    g e U W ha hsource rfl lU
    (fun z hz v => (hbound z hz v).1) (fun z hz v => (hbound z hz v).2)
    D x y hx hy rfl rfl
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem vsj :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, C.shape = .finite a b →
        ∃ T : ae2 (C.aeA : Set M),
          ∀ i ∈ C.shape.active, at2 (C.aeA : Set M)
            (C.b9 i).lK T.asu := by
  obtain ⟨ε₁, hε₁, cQ, hfinite⟩ := vsg.{u}
  obtain ⟨ε₂, hε₂, _, oq⟩ := vsk.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape
  obtain ⟨D, j, hj, c, hc, asP⟩ := hfinite C
    (hε.trans (min_le_left _ _)) a b hshape
  exact oq C (hε.trans (min_le_right _ _)) D j hj c hc asP
theorem voX :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, C.shape = .finite a b →
        ∀ X : Set M, X ⊆ (C.aeA : Set M) →
        ∃ T : auu g X,
          T.epsilon = ε ∧ HEq T.chain C ∧ T.carrier = (C.aeA : Set M) := by
  obtain ⟨ε₀, hε₀, cQ, oq⟩ := vsj.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape X hX
  obtain ⟨T, hT⟩ := oq C hε a b hshape
  let certificate : auu g X :=
    C.vsl (hε.trans cQ) T hT X hX
  exact ⟨certificate, rfl, HEq.rfl, rfl⟩
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem vvB (N : d9 g) :
    N.reversed.reversed = N := by
  have apV : (b1A.domain N.epsilon).trans
      ((b1A.domain N.epsilon).trans N.coordinate) = N.coordinate := by
    apply Homeomorph.ext
    intro z
    change N.coordinate (b1A.domain N.epsilon
      (b1A.domain N.epsilon z)) = N.coordinate z
    congr 1
    change (z.1, (⟨-(-(z.2 : ℝ)),
      b1A.et5
        (b1A.et5 z.2.property)⟩ :
          Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)) = z
    exact Prod.ext (by rfl) (Subtype.ext (neg_neg _))
  have hmap : (N.cO ∘ b1A.space) ∘
      b1A.space = N.cO := by
    funext z
    exact congrArg N.cO (b1A.ihO z)
  have yQ : b1A.space ∘
      (b1A.space ∘ N.dD) = N.dD := by
    funext x
    exact b1A.ihO (N.dD x)
  cases N
  dsimp only at apV
  simp only [reversed, hmap, yQ]
  congr 1
variable [Qd M] [Qh M] [T2Space M] [T3Space M]
private theorem vvC
    {N dn0 a27 cmj gy6 aQA gy5 : d9 g}
    {γ : ℝ → M} {a b u t v : ℝ}
    (cbc : b1s aQA a27 gy5 (γ := γ) t v)
    (dRM : b1s cmj dn0 gy6
      (γ := fun s => γ (-s)) (-t) (-u))
    (aeB : aQA = N ∨ aQA = N.reversed)
    (aec : cmj = N ∨ cmj = N.reversed)
    (hε : N.epsilon ≤ 1 / 1000) {U : Set M} (hNU : N.carrier ⊆ U)
    (hau : a ≤ u) (htv : t < v) (hvb : v ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b)) :
    cmj = aQA.reversed := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have igr : aQA.epsilon = N.epsilon := by
    rcases aeB with h | h <;> simp only [h, a26]
  have d75 : aQA.carrier ⊆ U := by
    rcases aeB with h | h <;> simpa only [h, bkQ] using hNU
  have agt : 0 < aQA.epsilon⁻¹ := inv_pos.mpr aQA.epsilon_pos
  have hA : (1000 : ℝ) ≤ aQA.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right (igr.trans_le hε) agt.le
    rw [mul_inv_cancel₀ aQA.epsilon_pos.ne'] at h
    linarith only [h]
  have hbad (ayt : cmj = aQA) : False := by
    obtain ⟨d, hd, fPJ, _, _⟩ := cbc.transition
    obtain ⟨e, he, dLY, _, _⟩ := dRM.transition
    have huc : u < -e := by linarith only [he.2]
    have hct : -e < t := by linarith only [he.1]
    have hcd : -e < d := hct.trans hd.1
    have oXf : (aQA.dD (γ (-e))).2 =
        (509 : ℝ) * aQA.epsilon⁻¹ / 512 := by
      change (cmj.dD (γ (-e))).2 =
        (509 : ℝ) * cmj.epsilon⁻¹ / 512 at dLY
      simpa only [ayt] using dLY
    have lti : MapsTo γ (Icc (-e) d) aQA.carrier := by
      intro s hs
      by_cases hst : s ≤ t
      · have hs' : -s ∈ Ico (-t) (-u) :=
          ⟨neg_le_neg hst, by linarith only [hs.1, huc]⟩
        have h := dRM.edge hs'
        simpa only [ayt, neg_neg] using h
      · exact cbc.edge ⟨(lt_of_not_ge hst).le, hs.2.trans_lt hd.2⟩
    have hcN : γ (-e) ∈ aQA.carrier := lti (left_mem_Icc.mpr hcd.le)
    have hdN : γ d ∈ aQA.carrier := lti (right_mem_Icc.mpr hcd.le)
    have ai4 := etC g
      (hau.trans huc.le) hcd.le (hd.2.le.trans hvb) hγ hγU hfinite hmin
    have j4 := (dnx (g := g) d75).trans
      (aQA.cma hcN hdN)
    rw [fPJ, oXf, sub_self, abs_zero, zero_add] at j4
    have hroot : Real.sqrt (1 + aQA.epsilon) ≤ (2 : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, by linarith only [aQA.aiJ]⟩
    have c09 : Real.sqrt 2 ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have aaW : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
      calc
        _ ≤ 2 * (Real.pi + 1) :=
          mul_le_mul_of_nonneg_right c09 (by positivity)
        _ ≤ 10 := by linarith only [Real.pi_le_four]
    have aB6 : Real.sqrt (1 + aQA.epsilon) *
        (Real.sqrt 2 * (Real.pi + 1)) ≤ (20 : ℝ) := by
      have h := mul_le_mul hroot aaW
        (by positivity : 0 ≤ Real.sqrt 2 * (Real.pi + 1)) (by norm_num)
      norm_num at h
      exact h
    have abK : aQA.scale * Real.sqrt (1 + aQA.epsilon) *
        (Real.sqrt 2 * (Real.pi + 1)) ≤ 20 * aQA.scale := by
      have h := mul_le_mul_of_nonneg_left aB6 aQA.iO.le
      nlinarith only [h]
    have tO : adk g U (γ (-e)) (γ d) ≤
        ENNReal.ofReal (20 * aQA.scale) :=
      j4.trans (ENNReal.ofReal_le_ofReal abK)
    have aBR : (aQA.dD (γ t)).2 = 0 := by
      rw [cbc.etL]
      exact (aQA.bqW
        (aQA.abQ aQA.aay)).mp
          aQA.aay
    have aUe := fhi aQA hct.le
      (hγ.mono (Icc_subset_Icc (hau.trans huc.le) (htv.le.trans hvb)))
      (fun s hs => lti ⟨hs.1, hs.2.trans hd.1.le⟩)
    rw [aBR, zero_sub, abs_neg, oXf,
      abs_of_pos (by positivity : 0 < (509 : ℝ) * aQA.epsilon⁻¹ / 512)] at aUe
    have atN : ENNReal.ofReal ((aQA.scale / 2) *
        ((509 : ℝ) * aQA.epsilon⁻¹ / 512)) ≤ g.pathELength γ (-e) d :=
      aUe.trans (Manifold.pathELength_mono le_rfl hd.1.le)
    rw [ai4] at atN
    have o8 : 20 * aQA.scale < (aQA.scale / 2) *
        ((509 : ℝ) * aQA.epsilon⁻¹ / 512) := by
      have h : (20 : ℝ) < (1 / 2 : ℝ) *
          ((509 : ℝ) * aQA.epsilon⁻¹ / 512) := by linarith only [hA]
      have hs := mul_lt_mul_of_pos_left h aQA.iO
      nlinarith only [hs]
    have mo : 0 < (aQA.scale / 2) *
        ((509 : ℝ) * aQA.epsilon⁻¹ / 512) := by
      have := aQA.iO
      have := inv_pos.mpr aQA.epsilon_pos
      positivity
    exact (not_lt_of_ge (atN.trans tO))
      ((ENNReal.ofReal_lt_ofReal_iff mo).mpr o8)
  rcases aeB with hp | hp <;> rcases aec with hm | hm
  · exact False.elim (hbad (hm.trans hp.symm))
  · rw [hm, hp]
  · rw [hm, hp, vvB]
  · exact False.elim (hbad (hm.trans hp.symm))
theorem vpi :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ (N dn0 a27 : d9 g), N.epsilon ≤ l8 →
        dn0.epsilon = N.epsilon → a27.epsilon = N.epsilon →
      ∀ {U : Set M}, N.carrier ⊆ U →
      ∀ {γ : ℝ → M} {a b u t v : ℝ}, a ≤ u → u < t → t < v → v ≤ b →
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b) → MapsTo γ (Icc a b) U →
        g.pathELength γ a b ≠ ⊤ →
        g.pathELength γ a b = adk g U (γ a) (γ b) →
        γ t = N.center → γ u = dn0.center → γ v = a27.center →
        MapsTo γ (Ioc u t) N.carrier → MapsTo γ (Ico t v) N.carrier →
        dn0.center ∈ frontier N.carrier → a27.center ∈ frontier N.carrier →
        ∃ aQA gy5 cmj gy6 : d9 g,
          (aQA = N ∨ aQA = N.reversed) ∧
          (cmj = N ∨ cmj = N.reversed) ∧
          b1s aQA a27 gy5 (γ := γ) t v ∧
          b1s cmj dn0 gy6
            (γ := fun s => γ (-s)) (-t) (-u) ∧ cmj = aQA.reversed := by
  obtain ⟨l8, hpos, cQ, eP3⟩ :=
    oUP.{u}
  have aEn : l8 ≤ (1 / 1000 : ℝ) := cQ.trans (by norm_num)
  refine ⟨l8, hpos, aEn, ?_⟩
  intro M _ _ _ _ _ _ _ g N dn0 a27 hε lq8 igr U hNU
    γ a b u t v hau hut htv hvb hγ hγU hfinite hmin hc hcm hcp
    hleft hright bTn ltj
  obtain ⟨aQA, gy5, aeB, cbc⟩ := eP3 N a27 hε igr htv
    (hγ.mono (Icc_subset_Icc (hau.trans hut.le) hvb)) hc hcp hright ltj
  let η : ℝ → M := fun s => γ (-s)
  have hneg : MapsTo (fun s : ℝ => -s) (Icc (-t) (-u)) (Icc a b) := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2, hau, htv, hvb]
  have hη : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 η (Icc (-t) (-u)) :=
    hγ.comp (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => -s) from
      contMDiff_id.neg).contMDiffOn hneg
  have ihK : η (-t) = N.center := by simpa only [η, neg_neg] using hc
  have vvD : η (-u) = dn0.center := by simpa only [η, neg_neg] using hcm
  have vvE : MapsTo η (Ico (-t) (-u)) N.carrier := by
    intro s hs
    have hs' : -s ∈ Ioc u t := by
      constructor <;> linarith only [hs.1, hs.2]
    exact hleft hs'
  obtain ⟨cmj, gy6, aec, dRM⟩ := eP3 N dn0 hε lq8
    (neg_lt_neg hut) hη ihK vvD vvE bTn
  refine ⟨aQA, gy5, cmj, gy6, aeB, aec, cbc, dRM, ?_⟩
  exact vvC cbc dRM aeB aec
    (hε.trans aEn) hNU hau htv hvb hγ hγU hfinite hmin
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vu4 (N Q : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) (hQε : Q.epsilon = N.epsilon)
    (jg : (0.999 : ℝ) * N.scale < Q.scale)
    (lZ : Q.center ∈ closure
      (N.region ((255 : ℝ) * N.epsilon⁻¹ / 256) N.epsilon⁻¹)) :
    N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      Q.region (-(3 * Q.epsilon⁻¹ / 4)) (3 * Q.epsilon⁻¹ / 4) := by
  have agt : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hA : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε agt.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith only [h]
  have c1l : Q.epsilon ≤ 1 / 1000 := by rw [hQε]; exact hε
  have hroot : (0.999 : ℝ) ≤ Real.sqrt (1 - Q.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - Q.epsilon by linarith only [c1l])
    nlinarith [Real.sqrt_nonneg (1 - Q.epsilon)]
  have hprod : (0.999 : ℝ) ^ 2 * N.scale <
      Q.scale * Real.sqrt (1 - Q.epsilon) := by
    have h₁ := mul_lt_mul_of_pos_left jg (by norm_num : (0 : ℝ) < 0.999)
    have h₂ := mul_le_mul_of_nonneg_left hroot Q.iO.le
    nlinarith only [h₁, h₂]
  have hcoeff : (0.52 : ℝ) * N.scale <
      (3 / 4 : ℝ) * (Q.scale * Real.sqrt (1 - Q.epsilon)) := by
    nlinarith only [hprod, N.iO]
  have htarget : (0.52 : ℝ) * N.scale * N.epsilon⁻¹ <
      (Q.scale * Real.sqrt (1 - Q.epsilon)) * (3 * Q.epsilon⁻¹ / 4) := by
    have h := mul_lt_mul_of_pos_right hcoeff agt
    rw [hQε] at h ⊢
    nlinarith only [h]
  intro x hx
  have hdist := oVG N hε hx.1 hx.2.2.le lZ
  have hnum : (1.0005 : ℝ) *
      (N.epsilon⁻¹ - (N.dD x).2 + N.epsilon⁻¹ / 256 + 7.1) ≤
      (0.52 : ℝ) * N.epsilon⁻¹ := by
    linarith only [hx.2.1, hA]
  have j4 : g.edist x Q.center ≤
      ENNReal.ofReal ((0.52 : ℝ) * N.scale * N.epsilon⁻¹) := by
    apply hdist.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_left hnum N.iO.le
    nlinarith only [h]
  by_contra hout
  have hr : 0 < 3 * Q.epsilon⁻¹ / 4 := by
    have h := inv_pos.mpr Q.epsilon_pos
    positivity
  have hrA : 3 * Q.epsilon⁻¹ / 4 < Q.epsilon⁻¹ := by
    have h := inv_pos.mpr Q.epsilon_pos
    linarith only [h]
  have jG := Q.gyG hr hrA
    Q.aay hout
  have erX : ENNReal.ofReal
      ((Q.scale * Real.sqrt (1 - Q.epsilon)) * (3 * Q.epsilon⁻¹ / 4)) ≤
      g.edist x Q.center := by
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using jG
  have mo : 0 <
      (Q.scale * Real.sqrt (1 - Q.epsilon)) * (3 * Q.epsilon⁻¹ / 4) := by
    exact mul_pos (mul_pos Q.iO
      (Real.sqrt_pos.mpr (by linarith only [c1l]))) hr
  exact (not_lt_of_ge (erX.trans j4))
    ((ENNReal.ofReal_lt_ofReal_iff mo).mpr htarget)
namespace b1s
variable {N P Q : d9 g} {γ : ℝ → M} {tN tP : ℝ}
theorem lpJ (H : b1s N P Q (γ := γ) tN tP)
    (hε : N.epsilon ≤ 1 / 1000) :
    N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      Q.region (-(3 * Q.epsilon⁻¹ / 4)) (3 * Q.epsilon⁻¹ / 4) :=
  vu4 N Q hε H.aaX H.scale.1 H.lpL
omit [Qd M] [Qh M] [T2Space M] [T3Space M] in
theorem vkp (H : b1s N P Q (γ := γ) tN tP) :
    Q.region (-Q.epsilon⁻¹) (-Q.epsilon⁻¹ / 2) ⊆
      N.region (-(3 * N.epsilon⁻¹ / 4)) (3 * N.epsilon⁻¹ / 4) := by
  intro x hx
  have h := H.jDq (by simpa only [H.aaX] using hx)
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  exact ⟨h.1, by linarith only [h.2.1, hA], by linarith only [h.2.2, hA]⟩
end b1s
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
theorem vnX (g : RiemannianMetric 3 M)
    {U : Set M} {x : M} (hx : x ∈ U) : adk g U x x = 0 := by
  apply le_antisymm ?_ (show (0 : ℝ≥0∞) ≤ adk g U x x from zero_le)
  have h := bIS g
    (γ := fun _ : ℝ => x) (a := 0) (b := 0) le_rfl contMDiffOn_const
    (fun _ _ => hx)
  simpa only [RiemannianMetric.pathELength, Manifold.pathELength_self] using h
theorem b1s.vnY
    {g : RiemannianMetric 3 M} {N raw Q P : d9 g}
    {γ : ℝ → M} {a b tN tQ tP : ℝ}
    (H : b1s N raw Q (γ := γ) tN tQ)
    {U : Set M} (haN : a ≤ tN) (hNQ : tN < tQ) (hQP : tQ ≤ tP)
    (hPb : tP ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (hcP : γ tP = P.center) : N.center ≠ P.center := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hNP : tN ≤ tP := hNQ.le.trans hQP
  have fO : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tN tQ := by
    apply H.glO.1.trans
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc haN (hQP.trans hPb))) H.etL H.if6 hNQ.le
  have aB6 : 0 < (0.99 : ℝ) * N.scale * N.epsilon⁻¹ :=
    mul_pos (mul_pos (by norm_num) N.iO) (inv_pos.mpr N.epsilon_pos)
  have mo : 0 < g.pathELength γ tN tP :=
    (ENNReal.ofReal_pos.mpr aB6).trans_le
      (fO.trans (Manifold.pathELength_mono le_rfl hQP))
  intro akf
  have hxU : γ tN ∈ U := hγU ⟨haN, hNP.trans hPb⟩
  have aap : γ tP = γ tN := hcP.trans (akf.symm.trans H.etL.symm)
  have hsub := etC g haN hNP hPb
    hγ hγU hfinite hmin
  rw [aap, vnX g hxU] at hsub
  exact (ne_of_gt mo) hsub
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem vnv
    {N P Q R T V : d9 g} {γ : ℝ → M} {a b tN tQ tR : ℝ}
    (H₀ : b1s N P Q (γ := γ) tN tQ)
    (H₁ : b1s R T V (γ := γ) tQ tR)
    (hR : R = P ∨ R = P.reversed) (hε : N.epsilon ≤ 1 / 1000)
    {U : Set M} (hNU : N.carrier ⊆ U)
    (haN : a ≤ tN) (hNQ : tN < tQ) (hRb : tR ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b)) : Q = R := by
  have hbad (o7 : R.carrier = Q.carrier)
      (mJ : ∀ x, (R.dD x).2 = -(Q.dD x).2) :
      False := by
    obtain ⟨v, hv, oW, _, _⟩ := H₁.transition
    have hvQ : γ v ∈ Q.carrier := by
      rw [← o7]
      exact H₁.edge ⟨hv.1.le, hv.2⟩
    have hRε : R.epsilon = N.epsilon := by
      have hp : P.epsilon = N.epsilon := by
        rcases H₀.choice with h | h
        · simpa only [h] using H₀.aaX
        · simpa only [h, a26] using H₀.aaX
      rcases hR with h | h <;> simpa only [h, a26] using hp
    have hs := vnw N Q hε H₀.aaX
      (N.rO.frontier_eq ▸ H₀.frontier).2 H₀.jDq hNU
      haN hNQ hv.1 (hv.2.le.trans hRb) hγ hγU hfinite hmin H₀.etL
      H₀.if6 hvQ (Or.inr (rfl : (-1 : ℝ) = -1))
      (by simpa only [neg_one_mul, ← mJ, hRε, H₀.aaX] using oW)
    norm_num at hs
  rcases H₀.choice with hQ | hQ <;> rcases hR with hR | hR
  · exact hQ.trans hR.symm
  · exact False.elim (hbad
      (by simp only [hR, hQ, bkQ])
      (by intro x; simp only [hR, hQ, bL8]))
  · exact False.elim (hbad
      (by simp only [hR, hQ, bkQ])
      (by intro x; simp only [hR, hQ, bL8, neg_neg]))
  · exact hQ.trans hR.symm
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem voT :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M]
        [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N P : d9 g), N.epsilon ≤ l8 → P.epsilon = N.epsilon →
      ∀ {U : Set M}, N.carrier ⊆ U → P.carrier ⊆ U →
      ∀ {γ : ℝ → M} {t₁ tN tP : ℝ}, t₁ < tN → tN < tP →
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc t₁ tP) →
        γ tN = N.center → γ tP = P.center →
        (∀ a b, t₁ ≤ a → a ≤ b → b ≤ tP →
          g.pathELength γ a b = adk g U (γ a) (γ b)) →
        g.pathELength γ t₁ tN =
          ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹) →
        (N.dD (γ t₁)).2 ≤ -((0.292 : ℝ) * N.epsilon⁻¹) →
        γ t₁ ∈ N.carrier →
        ENNReal.ofReal ((1.9 : ℝ) * N.scale * N.epsilon⁻¹) ≤
          g.pathELength γ tN tP →
        Disjoint P.carrier (N.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) := by
  obtain ⟨avU, aAO, _, hS⟩ :=
    d9.lqX.{u}
  refine ⟨min avU (1 / 1000), lt_min aAO (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g N P cQ heq U hNU hPU γ t₁ tN tP
    h₁ hNP hγ hcN hcP hmin axB hsign hz₁ acH
  have hε : N.epsilon ≤ 1 / 1000 := cQ.trans (min_le_right _ _)
  have hA : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε (inv_pos.mpr N.epsilon_pos).le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine Set.disjoint_left.mpr fun y hyP hyN => ?_
  have jg := hS N P (cQ.trans (min_le_left _ _))
    (by rw [heq]; exact cQ.trans (min_le_left _ _))
    ⟨y, subset_closure hyN.1, subset_closure hyP⟩
  have hratio : P.scale ≤ (1.1 : ℝ) * N.scale := by
    nlinarith [jg.2, N.iO]
  have j8 := vmU N P hε hA heq hratio hNU hPU
    h₁ hNP hγ hcN hcP hmin (Manifold.pathELength_add h₁.le hNP.le).symm
    axB hsign hz₁ acH
  exact Set.disjoint_left.mp j8 hyP hyN
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem voW
    {N P Q R T : d9 g} {γ : ℝ → M} {tN tQ tR tP : ℝ}
    (H₀ : b1s N P Q (γ := γ) tN tQ)
    (H₁ : b1s Q R T (γ := γ) tQ tR)
    (hNQ : tN < tQ) (hQR : tQ < tR) (hRP : tR ≤ tP)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc tN tP)) :
    ENNReal.ofReal ((1.9 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tN tP := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have fO : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tN tQ := by
    apply H₀.glO.1.trans
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl (hQR.le.trans hRP)))
      H₀.etL H₀.if6 hNQ.le
  have kJ : ENNReal.ofReal ((0.99 : ℝ) * Q.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tQ tR := by
    have hd := H₁.glO.1
    rw [H₀.aaX] at hd
    apply hd.trans
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc hNQ.le hRP)) H₁.etL H₁.if6 hQR.le
  have hsum : ENNReal.ofReal
      ((0.99 : ℝ) * N.scale * N.epsilon⁻¹ + (0.99 : ℝ) * Q.scale * N.epsilon⁻¹) ≤
        g.pathELength γ tN tR := by
    rw [ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (by norm_num) N.iO.le) hA.le)
      (mul_nonneg (mul_nonneg (by norm_num) Q.iO.le) hA.le)]
    exact (add_le_add fO kJ).trans_eq
      (Manifold.pathELength_add hNQ.le hQR.le)
  have hreal : (1.9 : ℝ) * N.scale * N.epsilon⁻¹ ≤
      (0.99 : ℝ) * N.scale * N.epsilon⁻¹ + (0.99 : ℝ) * Q.scale * N.epsilon⁻¹ := by
    have jg := mul_lt_mul_of_pos_right H₀.scale.1 hA
    nlinarith [mul_pos N.iO hA]
  exact ((ENNReal.ofReal_le_ofReal hreal).trans hsum).trans
    (Manifold.pathELength_mono le_rfl hRP)
theorem d8v.voS {N Q : d9 g} {epsilon : ℝ}
    (H : d8v N Q epsilon) :
    Disjoint Q.carrier (N.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
  have h := vmT N Q
    (by simpa only [H.oUX] using H.aGi)
  simpa only [H.oUX] using h
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open PoincareMT.d9
theorem vop :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 10000 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        ∀ N₀ ∈ S.cover.vP, ∀ P ∈ S.cover.vP,
        ∀ tN ∈ Icc S.lower S.upper, ∀ tP ∈ Icc S.lower S.upper, tN < tP →
          S.path tN = N₀.center → S.path tP = P.center →
          MapsTo S.path (Ico tN tP) N₀.carrier → P.center ∈ frontier N₀.carrier →
          ∃ N Q : d9 (E.flow.metric E.time),
            (N = N₀ ∨ N = N₀.reversed) ∧
            b1s N P Q (γ := S.path) tN tP ∧
            d8v N Q epsilon := by
  obtain ⟨bL6, agt, _, hA⟩ := oVo.{u}
  obtain ⟨aLY, aja, _, hR⟩ := etF.{u}
  obtain ⟨jDN, lq1, oVs, hO⟩ :=
    oUP.{u}
  let l8 := min jDN (min bL6 aLY)
  refine ⟨l8, lt_min lq1 (lt_min agt aja),
    (min_le_left _ _).trans oVs, ?_⟩
  intro epsilon C A D₀ D E S hbase cQ N₀ hN₀ P hP tN htN tP htP hNP
    hcN hcP u6 cW
  let g := E.flow.metric E.time
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 3) : (E.flow.slice E.time).carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have jDO : N₀.epsilon = epsilon :=
    (S.cover.aR8 N₀ hN₀).trans S.byi
  have hεP : P.epsilon = epsilon :=
    (S.cover.aR8 P hP).trans S.byi
  have h0N : 0 < tN := S.cRH.trans_le htN.1
  have hP1 : tP < 1 := htP.2.trans_lt S.cRI
  have oVt : epsilon ≤ bL6 :=
    cQ.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨N, Q, atG, H⟩ := hO N₀ P
    (by rw [jDO]; exact cQ.trans (min_le_left _ _))
    (hεP.trans jDO.symm) hNP
    (S.byp.mono (Icc_subset_Icc h0N.le hP1.le)) hcN hcP u6 cW
  have hNε : N.epsilon = epsilon := by
    rcases atG with rfl | rfl <;> simpa only [a26] using jDO
  have bSY : N.scale = N₀.scale := by
    rcases atG with rfl | rfl <;> simp only [jDL]
  have fhF : N.carrier = N₀.carrier := by
    rcases atG with rfl | rfl <;> simp only [bkQ]
  have vo6 : Q.scale = P.scale := by
    rcases H.choice with h | h <;> simp only [h, jDL]
  have gyR : Q.carrier = P.carrier := by
    rcases H.choice with h | h <;> simp only [h, bkQ]
  obtain ⟨t₁, ht₁, _, _, fhz, _⟩ :=
    hA E S hbase oVt N₀ hN₀ tN htN hcN
  obtain ⟨_, _, t₂, ht₂, _, fhA⟩ :=
    hA E S hbase oVt P hP tP htP hcP
  have wD := (hR E S hbase
    (cQ.trans ((min_le_right _ _).trans (min_le_right _ _)))).2.1
  have hNU : N.carrier ⊆ S.aGk.carrier := by
    rw [fhF]
    exact fun _ hx => wD ⟨N₀, hN₀, hx⟩
  have hQU : Q.carrier ⊆ S.aGk.carrier := by
    rw [gyR]
    exact fun _ hx => wD ⟨P, hP, hx⟩
  have hε : N.epsilon ≤ 1 / 1000 := by
    rw [hNε]
    exact (cQ.trans ((min_le_left _ _).trans oVs)).trans (by norm_num)
  have hmin (a b : ℝ) (ha : t₁ ≤ a) (hab : a ≤ b) (hb : b ≤ t₂) :
      g.pathELength S.path a b =
        adk g S.aGk.carrier (S.path a) (S.path b) :=
    etC g (ht₁.1.le.trans ha) hab
      (hb.trans ht₂.2.le) S.byp S.aGk.cmc
      S.aGk.etP S.aGk.minimizing
  have hadd (a b c : ℝ) (_ha : t₁ ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
      (_hc : c ≤ t₂) : g.pathELength S.path a c =
        g.pathELength S.path a b + g.pathELength S.path b c :=
    (Manifold.pathELength_add hab hbc).symm
  have aNA : Q.center ∈ frontier N.carrier →
      ∃ σ : ℝ, σ = 1 ∧ ∃ v ∈ Ioo tN tP,
        σ * (N.dD (S.path v)).2 =
          (509 : ℝ) * N.epsilon⁻¹ / 512 ∧
        (∀ t ∈ Ioo v tP, (509 : ℝ) * N.epsilon⁻¹ / 512 <
          σ * (N.dD (S.path t)).2) ∧
        b1v N σ ((127 : ℝ) * N.epsilon⁻¹ / 128)
          N.epsilon⁻¹ ⊆ Q.carrier := by
    intro _
    obtain ⟨v, hv, oW, aw7, htail⟩ := H.transition
    exact ⟨1, rfl, v, hv, by simpa only [one_mul] using oW,
      by simpa only [one_mul] using aw7,
      by simpa only [if8] using htail⟩
  have ars := vnz N Q hε
    H.aaX H.scale H.lpL
    (N.rO.frontier_eq ▸ H.frontier).2 H.vmL H.jDq
    H.vmM aNA hNU hQU ht₁.2 hNP ht₂.1
    (S.byp.mono (Icc_subset_Icc ht₁.1.le ht₂.2.le))
    (S.aGk.cmc.mono (Icc_subset_Icc ht₁.1.le ht₂.2.le) (Subset.refl _))
    H.etL H.if6 H.edge hmin hadd
    (by simpa only [bSY, hNε, jDO] using fhz)
    (by simpa only [vo6, hNε, hεP] using fhA)
  have bOQ : Q.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) ⊆ N.carrier := by
    have h := H.jDq.trans (N.bW9 _ _)
    simpa only [hNε] using h
  refine ⟨N, Q, atG, H, ?_⟩
  exact ⟨hNε, H.aaX.trans hNε,
    by simpa only [hNε] using H.lqk,
    bOQ, H.overlap,
    ⟨by simpa only [hNε] using H.lqk, bOQ⟩,
    by simpa only [hNε] using ars,
    by simpa only [hNε] using H.glO⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point}
noncomputable def o2B
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) : bFL G T τ x E H := by
  let D := gAC H b hb
  have hbound := fun Z hZ =>
    jGA v8 jo j5 E H D (Z := Z) hZ
  have hi := jGy jo j5 H D hbound
  refine {
    density := bXh H
    gxo := fun _ hq => ijZ H hq
    oOa :=
      (jGz jo j5 H).comp measurable_subtype_coe
    lxT := fun q _ => o2q H q
    bvL := D
    fgm := fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)
    oOq := fun _ => rfl
    oOd := hbound
    fgn := hi.2.1
    oOc := hi.1
    vKt := hi.2.2
    vKu := ?_
    lxU := ?_ }
  · intro W hW Z hZ
    exact vGC v8 jo j5 E H (hW hZ)
  · intro W hW _ _ hm _ σ hσ hle
    exact vK9 v8 jo j5 E H b hb hW hm hσ hle
theorem ltF
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E) :
    Nonempty (bFL G T τ x E H) := by
  obtain ⟨b, hb⟩ := fh7 G x
  exact ⟨o2B v8 jo j5 E H b hb⟩
theorem vwA
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (G : wN n X time I) : ltA G :=
  vLb v8 jo j5
    (fun _ _ _ E H => ltF v8 jo j5 E H)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vLc
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0)
    {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ (τ : ℝ) (_hτ : 0 < τ) (_hδ : τ < δ), alT G T τ x E)
    (hcover : ∀ Z : G.Horizontal x, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ hτ : 0 < τ, ∃ hτδ : τ < δ, Z ∈ (H τ hτ hτδ).carrier) :
    Tendsto (fun τ : ℝ => if hτ : 0 < τ then
      if hτδ : τ < δ then eQu G T x τ (H τ hτ hτδ) else 0 else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (bFY n)) := by
  classical
  let F : ℝ → G.Horizontal x → ℝ := fun τ => if hτ : 0 < τ then
    if hτδ : τ < δ then eQ9 (H τ hτ hτδ) b else fun _ => 0 else fun _ => 0
  have hvalid : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < δ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with τ hτ hτδ
    exact ⟨hτ, hτδ⟩
  have hmeas : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F τ) (eum G b) := by
    filter_upwards [hvalid] with τ hτ
    simpa only [F, dif_pos hτ.1, dif_pos hτ.2] using
      (vKG jo j5 (H τ hτ.1 hτ.2) b hb).aestronglyMeasurable
  have hbound : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ᵐ Z ∂eum G b, ‖F τ Z‖ ≤
        Real.rpow (2 : ℝ) (n : ℝ) * Real.exp (-G.e9.q8.inner x Z Z) := by
    filter_upwards [hvalid] with τ hτ
    apply Eventually.of_forall
    intro Z
    simp only [F, dif_pos hτ.1, dif_pos hτ.2, Real.norm_eq_abs,
      abs_of_nonneg (vKF (H τ hτ.1 hτ.2) b Z)]
    exact vKH v8 jo j5 (H τ hτ.1 hτ.2) b hb Z
  have yT : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.mpr hs
  have hpoint (Z : G.Horizontal x) : Tendsto (fun τ => F τ Z) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.rpow (2 : ℝ) (n : ℝ) *
        Real.exp (-G.e9.q8.inner x Z Z))) := by
    obtain ⟨τ, hτ, hτδ, hZ⟩ := (hcover Z).exists
    have hlim := (o2s jo j5 E b hb
      ((H τ hτ hτδ).awG Z hZ) (Real.sqrt_pos.mpr hτ)).comp yT
    apply hlim.congr'
    filter_upwards [hcover Z] with σ hσ
    obtain ⟨hσ, hσδ, hZσ⟩ := hσ
    simp only [Function.comp_apply, F, dif_pos hσ, dif_pos hσδ,
      eQ9, indicator_of_mem hZσ]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun Z => Real.rpow (2 : ℝ) (n : ℝ) *
      Real.exp (-G.e9.q8.inner x Z Z)) hmeas hbound
      (o2m b hb) (Eventually.of_forall hpoint)
  rw [vKw b hb] at hlim
  apply hlim.congr'
  filter_upwards [hvalid] with τ hτ
  simp only [F, dif_pos hτ.1, dif_pos hτ.2]
  exact vKI v8 jo j5 (H τ hτ.1 hτ.2) b hb
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
theorem wpI
    {n : ℕ} (hn : 2 ≤ n) {M : Type u} [Qa M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [Qe (Qc ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    [Qd M] [Qh M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (aBm : ∃ x : M, 0 < (F.connection 0).aF x)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r)) :
    ∀ t₀ ≤ 0, ∀ p : M, ∀ L A : ℝ, ∃ x : M,
      L < ((F.metric t₀).edist p x).toReal ∧
      A < (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro t₀ ht₀ p
  by_contra hfinite
  have avF := F.wpP hC hcomplete yZ
    hK hbound aBm hκ ark (by omega) t₀ ht₀ p hfinite
  have hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C := by
    intro C hCpos
    obtain ⟨L, _, hL⟩ := avF C hCpos
    exact ⟨L, hL⟩
  have hflat := F.wp0 hC hcomplete yZ
    hK hbound hκ ark t₀ ht₀ p hzero
  have mo := F.jL2 hC hcomplete yZ
    hK hbound aBm t₀ ht₀ p
  rw [(hflat p).1] at mo
  exact lt_irrefl _ mo
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
namespace awI
theorem zi4
    (hP : byO.{u})
    {K : oz 3 M} {S : afq K}
    (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    fSi S L := by
  classical
  by_cases hc : CompactSpace L.convergence.limit.carrier.carrier
  · letI : CompactSpace L.convergence.limit.carrier.carrier := hc
    exact L.zgG hP.curvature
  · exact L.zgw hP hbound
end awI
theorem oz.zi5
    (hP : byO.{u})
    (K : oz 3 M)
    (hbound : ∀ (S : afq K)
      (L : awI S) (t : ℝ), t < 0 →
      ∃ B : ℝ, 0 ≤ B ∧
        ∀ x : L.convergence.limit.carrier.carrier,
          |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    Nonempty (mmz K) := by
  refine ⟨{ classify := ?_ }⟩
  intro S
  obtain ⟨L⟩ := hP.m18.limits M K S
  exact ⟨L, L.zi4 hP (hbound S L)⟩
theorem zi6
    (hP : byO.{u})
    (zi7 : ∀ K : oz 3 M,
      Nonempty (mmz K)) :
    lPt (M := M) := by
  refine { classify := ?_, lPn := zi7 }
  intro S
  exact akq.zi8 (M := M) S hP
theorem pvC
    (P : byO.{u}) :
    lPt (M := M) := by
  apply zi6 P
  intro K
  apply K.zi5 P
  intro S L t ht
  exact L.zgX P t ht
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem pJq
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z
      (Icc (-v * (G.connection v).aF z) 0))
    (cQ : gamma ≤ 1 / 1200) :
    ∃ r : ℝ, 0 < r ∧ ∃ E : d9 (G.metric v),
      E.epsilon = 2 * gamma ∧ E.connection = G.connection v ∧ E.center = z ∧
      E.cO = N.patch.coordinate ∧ E.dD = N.patch.inverse ∧
      E.carrier = N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2)) ∧
      E.carrier ⊆ g0.metric.ball 0 r := by
  have hzero : (0 : ℝ) ∈ Icc (-v * (G.connection v).aF z) 0 :=
    ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr N.agF.1) N.ahx.le, le_rfl⟩
  let K := (N.gHS hzero).tod9
  have kN : 0 < gamma := N.epsilon_pos
  have hge : K.epsilon ≤ 2 * gamma := by change gamma ≤ 2 * gamma; linarith only [kN]
  have kF : 2 * gamma < 1 / 2 := by linarith only [cQ]
  let E := K.restrict hge kF
  have oT : (2 * gamma)⁻¹ < gamma⁻¹ :=
    (inv_lt_inv₀ (by positivity) kN).mpr (by linarith only [kN])
  have hcompact : Qi (K.cO '' (univ ×ˢ Icc (-(2 * gamma)⁻¹) (2 * gamma)⁻¹)) :=
    K.gFn (neg_lt_neg oT) oT
  obtain ⟨a, ha, adr⟩ := hcompact.isBounded.subset_ball_lt 0 (0 : cZ)
  let r := M36.acJ g0 a
  have hr : 0 < r := by
    simpa only [M36.aXq] using (M36.aRr g0) ha
  have yQ : (2 * gamma)⁻¹ = gamma⁻¹ / 2 := by simp only [mul_inv_rev, div_eq_mul_inv]
  refine ⟨r, hr, E, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine ⟨E.dD x, ⟨mem_univ _, ?_⟩,
        (PoincareMT.d9.brh.aif E) hx⟩
      have h := (E.aa3 x hx).2
      change (E.dD x).2 ∈ Ioo (-(2 * gamma)⁻¹) (2 * gamma)⁻¹ at h
      simpa only [yQ, neg_div] using h
    · rintro ⟨p, hp, rfl⟩
      apply E.a4z
      change p.2 ∈ Ioo (-(2 * gamma)⁻¹) (2 * gamma)⁻¹
      simpa only [yQ, neg_div] using hp.2
  · intro x hx
    rw [M36.bf2 g0 hr, M36.dTW]
    apply adr
    refine ⟨E.dD x, ⟨mem_univ _, ?_⟩,
      (PoincareMT.d9.brh.aif E) hx⟩
    exact ⟨(E.aa3 x hx).2.1.le, (E.aa3 x hx).2.2.le⟩
theorem xDa
    {g0 : k5} (standard : agj g0)
    {v gamma : ℝ} {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Icc (-v * (standard.flow.connection v).aF z) 0))
    (cQ : gamma ≤ 1 / 1200)
    (hdisjoint : Disjoint N.patch.carrier
      {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
    (tO : v * (standard.flow.connection v).aF z < 1 + gamma) :
    ∃ adu aeY : ℝ, 0 < adu ∧ 0 < aeY ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (S : anL F.n5), HEq S standard.flow →
      ∀ (T : ℝ) (hT : T ∈ F.lG) (_hn : Nonempty (F.slice T).carrier)
        (i : Fin (F.event T hT).w6) (A eta : ℝ) (J : Set ℝ)
        (e : rJ F (F.slice T) T ((F.parameters.h T)⁻¹ ^ 2) J
          ((F.metric T).ball ((F.event T hT).caps i).tip (A * F.parameters.h T)))
        (initial : asT F T hT i A),
        atT F S A eta e initial.chart →
      ∀ hzero : (0 : ℝ) ∈ J,
        (∀ y ∈ (F.metric T).ball ((F.event T hT).caps i).tip (A * F.parameters.h T),
          HEq (e.forward 0 hzero y) y) →
        0 < eta → eta ≤ adu → ((F.event T hT).vP i).b9.epsilon ≤ aeY →
      let U := N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))
      U ⊆ F.n5.metric.ball 0 A →
      ∀ x ∈ N.patch.carrier, |(N.patch.inverse x).2| ≤ 1 →
      let old := ((F.event T hT).vP i).b9
      let c := (old.dD (a0Y initial x)).2
      x ∈ U ∧ (∀ y ∈ U, initial.chart y ∉ ((F.event T hT).caps i).carrier) ∧
        c + 2 * gamma⁻¹ / 3 < 0 ∧ MapsTo (a0Y initial) U
          (old.region (c - 2 * gamma⁻¹ / 3) (c + 2 * gamma⁻¹ / 3)) := by
  obtain ⟨adu, aeY, aqQ, _hetaSmall, aPB, geometry⟩ :=
    xAb g0 gamma N.epsilon_pos cQ
  refine ⟨adu, aeY, aqQ, aPB, ?_⟩
  intro F z5 S hS T hT hn i A eta J e initial comparison hzero agZ
    jh auU hdelta U hsource x hx ju
  cases z5
  cases hS
  exact geometry F rfl T hT i standard.flow A eta J e initial comparison hzero agZ
    jh auU hdelta standard.atlas v z N hdisjoint tO hsource x hx ju
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem xDb
    (P : alX.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {epsilon r m M : ℝ} (hepsilon : 0 < epsilon) (b50 : epsilon < 1 / 2)
    (hr : 0 < r) (hm : 0 < m) (hM : 0 < M) :
    ∃ omega Q0 : ℝ, 0 < omega ∧ omega ≤ 1 ∧ 0 < Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
      ∀ (F : kW.{u}) (O : adG F),
        O.H ≤ wO (p.i + 1) →
      ∀ _prior : apF p F O,
        ayj F → ai7 F →
        aJk p F O nO cutoff →
        (∀ t ∈ abg O ∩ aOG p,
          F.parameters.delta t ≤ cutoff) →
      ∀ {base Q : ℝ}, base ∈ Ico (wO p.i) O.H → Q0 ≤ Q →
        nO⁻¹ ^ 2 ≤ Q →
        apl F (abg O ∩ Iio base) nO →
      ∀ (T : ℝ) (hT : T ∈ F.lG), ∀ [Nonempty (F.slice T).carrier],
      ∀ (i : Fin (F.event T hT).w6) (old : bPS F T hT i),
        Q * (base - T) ∈ Icc (0 : ℝ) 1 →
        m ≤ Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) →
        Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) ≤ M →
      ∀ {A : ℝ} (initial : asT F T hT i A), r + 2 < A →
      ∀ x ∈ F.n5.metric.ball 0 r,
        initial.chart x ∉ ((F.event T hT).caps i).carrier →
      let N := ((F.event T hT).vP i).b9
      let y := a0Y initial x
      let c := (N.dD y).2
      let q := N.scale⁻¹ ^ 2
      let k := N.connection.aF y / q
      c + epsilon⁻¹ < 0 →
      ∃ E : d9 (F.event T hT).ani,
        E.epsilon = epsilon ∧ E.connection = N.connection ∧ E.center = y ∧
        E.carrier = N.region (c - epsilon⁻¹) (c + epsilon⁻¹) ∧
        E.cO = N.cO ∘ ayO 1 c ∧
        E.dD = btW 1 c ∘ N.dD ∧
        E.carrier ⊆ N.region (-N.epsilon⁻¹) 0 ∧
        E.scale⁻¹ ^ 2 = q * k ∧ k ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
        MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-(1 + omega)) 0) ∧
      ∃ e : rJ F (F.event T hT).terminal T q
          (Icc (-(1 + omega)) 0) E.carrier,
        (∀ s (hs : s ∈ Ioo (-1 : ℝ) 0)
          (hs' : s ∈ Icc (-(1 + omega)) 0), ∀ y ∈ E.carrier,
            e.forward s hs' y = old.cylinder.forward s hs y) ∧
        (∀ hs y, HEq (e.forward 0 hs y)
          ((F.event T hT).abT.map ((F.event T hT).aaA.inverse y))) ∧
        (∀ hz, ∀ y ∈ E.carrier, ∀ v w : TangentSpace (𝓡 3) y,
          e.abL 0 hz y v w = q * (F.event T hT).ani.inner y v w) ∧
        aiP epsilon (Icc (-1 : ℝ) 0)
          (fun u z v w => k * azP e E.cO (u / k) z v w) := by
  let W := epsilon⁻¹
  let R := 4 * r + W + 3
  have hW : 0 < W := inv_pos.mpr hepsilon
  have lZG : 1 ≤ W := (one_le_inv₀ hepsilon).mpr (by linarith only [b50])
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨zeta, K, iwY, axi, dE7, hK, lZH, search⟩ :=
    xCA P.towI S B p hp hm hM hR
  obtain ⟨omega, pKN, a5f, gH7, jUl,
    xE9, _hdeltaE, _hdeltaSmall, tensor⟩ :=
    xFa P hepsilon axi dE7 hK
  let Q0 := max 128 iwY
  have hQ0 : 0 < Q0 := lZH.trans_le (le_max_right _ _)
  refine ⟨omega, Q0, a5f, jUl, hQ0, ?_⟩
  intro nO aqL akr
  obtain ⟨pKO, xFb, cCo, xFc⟩ := search nO aqL akr
  let cutoff := min pKO (min pKN (R + 2)⁻¹)
  have aix : 0 < cutoff := lt_min xFb (lt_min xE9 (by positivity))
  have lZI : cutoff ≤ pKO := min_le_left _ _
  have xFd : cutoff ≤ pKN := (min_le_right _ _).trans (min_le_left _ _)
  have xFe : cutoff ≤ (R + 2)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, aix, lZI.trans cCo, ?_⟩
  intro F O hH prior aGd aLl next overlap base Q hBase aAE aCi
    auz T hT hn i old aoM hmH hHM A initial hA x hx kO N y c q k aby
  have cJ1 : 128 ≤ Q := (le_max_left _ _).trans aAE
  have xFf : iwY ≤ Q := (le_max_right _ _).trans aAE
  have lZJ := lZi p hBase hH cJ1 aoM
  have hdelta : N.epsilon ≤ cutoff := by
    rw [show N.epsilon = F.parameters.delta T from (F.event T hT).bTL i]
    exact overlap T lZJ
  have adr : R + 1 < N.epsilon⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos (hdelta.trans xFe)
    simp only [inv_inv] at h
    linarith only [h]
  have hsize : 4 * r + W + 4 < N.epsilon⁻¹ := by
    dsimp only [R] at adr
    linarith only [adr]
  have hxA : x ∈ F.n5.metric.ball 0 A :=
    hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hA]))
  have hy : y ∈ N.carrier := (eU7 hT i initial hxA kO).2.2.1
  have ju : |c| < 4 * r := pKP hT i initial hr hA hx kO
  have sW : ∀ a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹, a + c ∈ Ioo (-R) R := by
    intro a ha
    have hh := abs_lt.mp ju
    dsimp only [R, W]
    constructor <;> linarith only [ha.1, ha.2, hh.1, hh.2]
  have hdomain : ∀ a ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      a + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro a ha
    have hb := sW a ha
    constructor <;> linarith only [hb.1, hb.2, adr]
  obtain ⟨left, hleft, U, hU, hne, D, hagree, kq⟩ :=
    xFc F O hH prior aGd aLl (next.bwg lZI)
      (fun t ht => (overlap t ht).trans lZI) hBase xFf aCi
      auz T hT i old aoM hmH hHM
  obtain ⟨hk, lB, aQp, acg⟩ := tensor hT i old (hdelta.trans xFd)
    hR adr hleft U hU hne D hagree kq y hy sW
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have hkpos : 0 < k := by linarith only [hk.1]
  have hqk : q * k = N.connection.aF y := by
    dsimp only [k]
    field_simp
  have hscalar : 0 < N.connection.aF y := hqk ▸ mul_pos hq hkpos
  have xFg : MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-1 - W) 0) := by
    intro u hu
    have h : u / k ∈ Icc (-1 - omega) 0 := lB hu
    exact ⟨by linarith only [h.1, jUl, lZG], h.2⟩
  obtain ⟨E, V, hepsilon, aeS, hcenter, o7, hmap, yQ, _hsphere,
    hEV, xFh, _hqscale, _hpositive, _hclockW⟩ :=
    xBT hT i initial
      (U := {x}) (by simpa only [singleton_subset_iff] using hxA)
      (by intro z hz; simpa only [mem_singleton_iff.mp hz] using kO)
      (mem_singleton x) hx hr hW hA aby hsize le_rfl hepsilon b50 hdomain
      hq rfl ⟨hk, xFg⟩ hqk rfl hscalar aQp acg
  have abH : E.carrier ⊆ N.region (-N.epsilon⁻¹) 0 := hEV.trans xFh
  have xFi : E.carrier ⊆ U := by
    have hg := pJR hT i initial hr hW hA hx kO
      aby hsize
    intro z hz
    rw [hU]
    have hzV : z ∈ N.region (c - W) (c + W) := by simpa only [o7, W] using hz
    have hh := hg.2.2.2.2 hzV
    exact ⟨hh.1, by linarith only [hh.2.1], by linarith only [hh.2.2]⟩
  have hEne : E.carrier.Nonempty := ⟨E.center, E.abQ E.aay⟩
  obtain ⟨closed, aya, hold, hzero⟩ := xFj hT i old D
    (by linarith only [hleft, axi]) E.rO hEne xFi abH hagree
  have ahM : Icc (-(1 + omega)) 0 ⊆ Icc left 0 := by
    intro s hs
    exact ⟨by linarith only [hs.1, hleft, gH7, axi], hs.2⟩
  let e := closed.restrict ahM ordConnected_Icc (Subset.refl E.carrier)
  have cui : MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0)
      (Icc (-(1 + omega)) 0) := by
    intro u hu
    have h : u / k ∈ Icc (-1 - omega) 0 := lB hu
    exact ⟨by linarith only [h.1], h.2⟩
  have jg : E.scale⁻¹ ^ 2 = q * k := by
    rw [E.aye, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg E.aiy.le, ← Real.sqrt_eq_rpow, inv_inv,
      Real.sq_sqrt E.aiy.le, aeS, hcenter]
    exact hqk.symm
  refine ⟨E, hepsilon, aeS, hcenter, o7, hmap, yQ, abH,
    jg, hk, cui, e, ?_, ?_, ?_, ?_⟩
  · intro s hs hs' z hz
    exact hold s hs (ahM hs') z hz
  · intro hs z
    exact hzero (ahM hs) z
  · intro hs z hz v w
    exact pJ3 hT i e hs
      (fun z => hzero (ahM hs) z) (abH hz) v w
  · apply acg.congr_cylinder
    intro u hu z hz v w
    have iwZ := cui hu
    have pKQ := ahM iwZ
    have hzE : z.2 ∈ Ioo (-E.epsilon⁻¹) E.epsilon⁻¹ := by
      simpa only [hepsilon] using hz
    have xFk : N.cO (ayO 1 c z) ∈ E.carrier := by
      have h := M36.b6y E z ⟨mem_univ _, hzE⟩
      simpa only [hmap, Function.comp_apply] using h
    have ha : 1 * z.2 + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      simpa only [one_mul] using hdomain z.2 hz
    have bb3 := xCy hT i old D closed
      E.rO abH aya hold hzero (u / k) pKQ
      (ayO 1 c z) xFk
      (bDr 1 v) (bDr 1 w)
    rw [hmap, xCz N e 1 c (u / k) iwZ ha]
    apply congrArg (k * ·)
    change dE9 old D (u / k) (ayO 1 c z)
      (bDr 1 v) (bDr 1 w) = _
    exact bb3.trans (by
      simp only [azP, dif_pos pKQ, dif_pos iwZ]
      rfl)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je Proofs.wI
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private noncomputable def jOi
    {L : ℝ} {z : cZ} (N : ah5 L z) :
    Ql Ic (𝓡 3) e8 cZ ∞ where
  toFun := N.coordinate
  invFun := N.inverse
  source := univ ×ˢ Ioo (-L) L
  target := N.carrier
  map_source' := fun _ hp => N.baW ▸ mem_image_of_mem N.coordinate hp
  map_target' := fun x hx => ⟨mem_univ _, N.inverse_domain x hx⟩
  left_inv' := N.aZ1
  right_inv' := N.aZ2
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.rO
  contMDiffOn_toFun := N.av5
  contMDiffOn_invFun := N.yF
private noncomputable def xCh (c : ℝ) :
    Qj Ic Ic e8 e8 ∞ where
  toFun := ayO 1 c
  invFun := btW 1 c
  left_inv := iv4 one_ne_zero c
  right_inv := lXV one_ne_zero c
  contMDiff_toFun := eUV 1 c
  contMDiff_invFun := gHM 1 c
theorem pJs
    {F : kW.{u}} {T A : ℝ} {hT : T ∈ F.lG}
    [Nonempty (F.slice T).carrier] {i : Fin (F.event T hT).w6}
    (initial : asT F T hT i A)
    {L R l : ℝ} {z : cZ} (N : ah5 L z)
    (hRL : R ≤ L) (hl : 0 < l)
    (x : cZ) (hx : x ∈ N.carrier)
    (hc : |(N.inverse x).2| + l ≤ R)
    (hsource : N.coordinate '' (univ ×ˢ Ioo (-R) R) ⊆
      F.n5.metric.ball 0 A) :
    let Us := N.coordinate '' (univ ×ˢ Ioo (-R) R)
    ∃ hUp : IsOpen (initial.chart '' Us),
    let Up : TopologicalSpace.Opens (F.slice T).carrier := ⟨initial.chart '' Us, hUp⟩
    ∃ fnj : initial.chart x ∈ (Up : Set (F.slice T).carrier),
    ∃ patch : cTq (cJW Up) l ⟨initial.chart x, fnj⟩,
      (∀ p : e8, p.2 ∈ Ioo (-l) l →
        (patch.coordinate p).val =
          initial.chart (N.coordinate (ayO 1 (N.inverse x).2 p))) ∧
      ∀ y : Up, patch.inverse y =
        btW 1 (N.inverse x).2 (N.inverse (initial.inverse y.val)) := by
  let c := (N.inverse x).2
  let Us := N.coordinate '' (univ ×ˢ Ioo (-R) R)
  have hUs : IsOpen Us := N.gGE hRL
  have hUp : IsOpen (initial.chart '' Us) :=
    Poincare.ev4 hUs
      (initial.a4n.mono hsource)
      (initial.yF.mono (image_subset_range _ _))
      (initial.tA.mono hsource)
  let Up : TopologicalSpace.Opens (F.slice T).carrier := ⟨initial.chart '' Us, hUp⟩
  have jUd : x ∈ Us := by
    refine ⟨N.inverse x, ⟨mem_univ _, ?_⟩, N.aZ2 hx⟩
    apply abs_lt.mp
    linarith only [hc, hl]
  have fnj : initial.chart x ∈ (Up : Set (F.slice T).carrier) :=
    mem_image_of_mem initial.chart jUd
  let center : Up := ⟨initial.chart x, fnj⟩
  let inclusion := jTR Up center
  have htarget : inclusion.target = (Up : Set (F.slice T).carrier) :=
    Up.openPartialHomeomorphSubtypeCoe_target ⟨center⟩
  let shift := xCh c
  let native := jOi N
  let birth := aVT initial
  let D := ((shift.toPartialDiffeomorph.trans native).trans birth).trans inclusion.symm
  let W : Set e8 := univ ×ˢ Ioo (-l) l
  have hshift (p : e8) (hp : p ∈ W) :
      (ayO 1 c p).2 ∈ Ioo (-R) R := by
    have hc' : -|c| ≤ c ∧ c ≤ |c| := ⟨neg_abs_le c, le_abs_self c⟩
    change -R < 1 * p.2 + c ∧ 1 * p.2 + c < R
    change |c| + l ≤ R at hc
    constructor <;> nlinarith only [hc, hp.2.1, hp.2.2, hc'.1, hc'.2]
  have aPF (p : e8) (hp : p ∈ W) :
      N.coordinate (ayO 1 c p) ∈ Us :=
    mem_image_of_mem N.coordinate ⟨mem_univ _, hshift p hp⟩
  have hdomain : W ⊆ D.source := by
    intro p hp
    refine ⟨⟨⟨mem_univ _, ?_⟩, hsource (aPF p hp)⟩, ?_⟩
    · exact ⟨mem_univ _, (Ioo_subset_Ioo (neg_le_neg hRL) hRL) (hshift p hp)⟩
    · change initial.chart (N.coordinate (ayO 1 c p)) ∈ inclusion.target
      rw [htarget]
      exact mem_image_of_mem initial.chart (aPF p hp)
  have apV (p : e8) (hp : p ∈ W) :
      (D p).val = initial.chart (N.coordinate (ayO 1 c p)) := by
    change inclusion (inclusion.symm (initial.chart
      (N.coordinate (ayO 1 c p)))) = _
    apply inclusion.right_inv
    rw [htarget]
    exact mem_image_of_mem initial.chart (aPF p hp)
  have hcenter : D ((N.inverse x).1, 0) = center := by
    apply Subtype.ext
    rw [apV _ ⟨mem_univ _, neg_neg_of_pos hl, hl⟩]
    change initial.chart (N.coordinate ((N.inverse x).1, 1 * 0 + c)) = initial.chart x
    rw [mul_zero, zero_add]
    exact congrArg initial.chart (N.aZ2 hx)
  let patch : cTq (cJW Up) l center := {
    length_pos := hl
    carrier := D '' W
    rO := D.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod isOpen_Ioo) hdomain
    coordinate := D
    inverse := D.symm
    baW := rfl
    aZ1 := fun p hp => D.left_inv (hdomain hp)
    aZ2 := by
      rintro y ⟨p, hp, rfl⟩
      exact D.right_inv (D.map_source (hdomain hp))
    inverse_domain := by
      rintro y ⟨p, hp, rfl⟩
      exact (congrArg (fun q : e8 => q.2 ∈ Ioo (-l) l)
        (D.left_inv (hdomain hp))).mpr hp.2
    av5 := D.contMDiffOn.mono hdomain
    yF := D.symm.contMDiffOn.mono (by
      rintro y ⟨p, hp, rfl⟩
      exact D.map_source (hdomain hp))
    brd := ⟨(N.inverse x).1, hcenter⟩ }
  refine ⟨hUp, fnj, patch, ?_, ?_⟩
  · intro p hp
    exact apV p ⟨mem_univ _, hp⟩
  · intro y
    rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afhq :
    Qk (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afhr :
    Qn ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afhs :
    Qk Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afht :
    Qn ℝ Bilin := ContinuousLinearMap.toNormedSpace
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afhu : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afhv : Qe E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afhw : Qg (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance afhx : T3Space G.limit.carrier.carrier :=
  G.limit.carrier.t3Space
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xOM
    (P : alX.{u}) (hfinite : H ≠ ⊤)
    (awX : ∀ k, ai7 (F k))
    (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j) (hK : ∀ j, 0 ≤ K j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
    (A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0))
    (adD :
      let seq := aDa F W history zG ajo
        ajD al4 alf
      ∀ j, ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc (-H.toReal + d j / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
          G.exhaustion.space j ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b < -(H.toReal + d j / 2)),
            ∃ e : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) (seq.scale (G.subsequence k))
                (Icc b 0) (G.exhaustion.space j),
              (∀ s (hs : s ∈ Icc (-H.toReal + d j / 4) 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j,
                  e.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / seq.scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                  s / seq.scale (G.subsequence k))).iQ (e.forward s hs x)| ≤
                    K j * seq.scale (G.subsequence k)) ∧
              (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
                |((A j k).connection s).iQ x| ≤ K j) ∧
              (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = e.abL s
                    ⟨hb.le.trans hs.1, hs.2⟩ x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w)) ∧
              ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
                (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w))
    (j N : ℕ → ℕ) (R ρ : ∀ m, Fin (N m + 1) → ℝ)
    (hρ : ∀ m i, 0 < ρ m i) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (hB : ∀ m i, ContDiffOn ℝ ∞ (B m i)
      (Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i)))
    (qO : ∀ m i r C, IsCompact C →
      C ⊆ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A (j m) (σ k)).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
            (Φ m i) p.2)) (iteratedFDeriv ℝ r (B m i)) atTop C) :
    let Wb := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
    let hWb : ∀ p, IsOpen (Wb p) := fun _ => Metric.isOpen_ball
    letI : ∀ p, Nonempty (Piece Wb p) := fun p => ⟨⟨0, Metric.mem_ball_self (hρ p.1 p.2)⟩⟩
    letI : ∀ p, ChartedSpace E (Piece Wb p) :=
      fun p => (hWb p).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ p, IsManifold (𝓡 3) ∞ (Piece Wb p) :=
      fun p => (hWb p).isOpenEmbedding_subtypeVal.isManifold_singleton
    let q : ∀ m i, Piece Wb ⟨m, i⟩ → G.limit.rS.carrier :=
      fun m i x => (Φ m i x).val
    ∀ Fc : ∀ m i, bY 3 (Piece Wb ⟨m, i⟩)
        (Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)),
      (∀ m t, t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
        ∀ i (x : Piece Wb ⟨m, i⟩) (v w : E),
          ((Fc m i).metric t).inner x v w =
            B m i (t - (-H.toReal + d (j m) / 4), x) v w) →
      ∀ Ag : ∀ m, bY 3 (U m)
          (Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4)),
        (∀ m t, t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          ∀ i (x : Piece Wb ⟨m, i⟩) (hx : q m i x ∈ U m) (v w : E),
            ((Fc m i).metric t).inner x v w = ((Ag m).metric t).inner ⟨q m i x, hx⟩
              (mfderiv (𝓡 3) (𝓡 3) (q m i) x v)
              (mfderiv (𝓡 3) (𝓡 3) (q m i) x w)) →
        (∀ m t, t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          t ∈ acV H → ∀ (x : U m) (v w : E),
            ((Ag m).metric t).inner x v w = (G.limit.flow.metric t).inner x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w)) →
        (∀ m n t,
          t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
          t ∈ Ioo (-H.toReal - d (j n) / 8) (-H.toReal + d (j n) / 4) →
          ∀ (y : G.limit.rS.carrier) (hym : y ∈ U m) (hyn : y ∈ U n) (v w : E),
            ((Ag m).metric t).inner ⟨y, hym⟩ v w =
              ((Ag n).metric t).inner ⟨y, hyn⟩ v w) →
        ∃ gE : RiemannianMetric 3 G.limit.rS.carrier, ∃ DE : aO gE,
          mC gE ∧
          (∀ (x : G.limit.rS.carrier) (v : E),
            (G.limit.flow.metric 0).inner x v v ≤ gE.inner x v v) ∧
          (∀ x, DE.aaO x) ∧
          (∀ m (x : U m) (v w : E), ((Ag m).metric (-H.toReal)).inner x v w =
            gE.inner x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w)) ∧
          (∀ m (x : U m) (v w : E), ((Ag m).metric (-H.toReal)).inner x v w =
            gE.inner x.val v w) ∧
          (∀ m i, EqOn (fun z => B m i (-d (j m) / 4, z))
            (gE.c7 (fun z : E => (Φ m i z).val)) (Metric.ball 0 (ρ m i))) ∧
          (∀ m, ConnectedSpace (U m)) ∧
          (∀ x y z : G.limit.rS.carrier, ∃ m,
            x ∈ U m ∧ y ∈ U m ∧ z ∈ U m) ∧
          ∃ L : ∀ m, bY 3 (U m) (Icc (-(d (j m) / 32)) 0),
            (∀ m, 0 < d (j m) / 32) ∧
            (∀ m s, (L m).metric s = (Ag m).metric (s - H.toReal)) ∧
            (∀ m (x : U m) (v w : E), ((L m).metric 0).inner x v w = gE.inner x.val v w) ∧
            ∀ m s, s ∈ Icc (-(d (j m) / 32)) 0 → ∀ x,
              ((L m).connection s).aaO x := by
  classical
  let seq := aDa F W history zG ajo
    ajD al4 alf
  let Wb := fun p : Σ m, Fin (N m + 1) => Metric.ball (0 : E) (ρ p.1 p.2)
  let hWb : ∀ p, IsOpen (Wb p) := fun _ => Metric.isOpen_ball
  let : ∀ p, Nonempty (Piece Wb p) := fun p => ⟨⟨0, Metric.mem_ball_self (hρ p.1 p.2)⟩⟩
  let : ∀ p, ChartedSpace E (Piece Wb p) :=
    fun p => (hWb p).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ p, IsManifold (𝓡 3) ∞ (Piece Wb p) :=
    fun p => (hWb p).isOpenEmbedding_subtypeVal.isManifold_singleton
  dsimp only
  intro Fc hcoeff Ag yA hold lV
  have hT (m : ℕ) : -H.toReal ∈
      Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) :=
    ⟨by linarith [hd (j m)], by linarith [hd (j m)]⟩
  obtain ⟨_ht, gE, DE, yP⟩ := xON G
    (fun m => d (j m)) (fun m => hd (j m)) Ag
    (fun m n => lV m n (-H.toReal) (hT m) (hT n))
  obtain ⟨hfloor, hcomplete⟩ := xOO G P.m04 hfinite
    (fun m => d (j m)) (fun m => hd (j m)) Ag gE yP hold
  have hop := xOP G (fun m => d (j m)) Ag gE DE
    yP hold hfinite (fun m => hd (j m))
  have l2d : ∀ m (x : U m) (v w : E),
      ((Ag m).metric (-H.toReal)).inner x v w = gE.inner x.val v w := by
    intro m x v w
    simpa only [Poincare.Geometry.Manifold.ahV.bVA]
      using yP m x v w
  have xOQ : ∀ m t,
      t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4) →
      t ∈ acV H → ∀ (x : U m) (v w : E),
        ((Ag m).metric t).inner x v w = (G.limit.flow.metric t).inner x.val v w := by
    intro m t ht cTs x v w
    simpa only [Poincare.Geometry.Manifold.ahV.bVA]
      using hold m t ht cTs x v w
  have xOR (m : ℕ) (t : ℝ)
      (ht : t ∈ Ioo (-H.toReal - d (j m) / 8) (-H.toReal + d (j m) / 4))
      (cTs : t ∈ acV H) :
      ∀ᶠ k : ℕ in atTop,
        ∃ htk : t ∈ Icc (-G.exhaustion.time (σ k)) 0,
          ∀ (x : U (j m)) (v w : E), ((A (j m) (σ k)).metric t).inner x v w =
            (G.embedding (σ k)).abL t htk x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x w) := by
    have htA : t ∈ Icc (-(H.toReal + d (j m) / 2)) 0 :=
      ⟨by linarith [ht.1, hd (j m)], cTs.1⟩
    filter_upwards [hσ.tendsto_atTop.eventually (adD (j m)),
      hσ.tendsto_atTop.eventually (G.exhaustion.bJr {t} isCompact_singleton
        (singleton_subset_iff.mpr cTs))] with k hk htime
    obtain ⟨_hI, _hspace, _b, _hb, _e, _hmap, _hnorm, _hbound, _hread, dFk⟩ := hk
    exact ⟨htime (mem_singleton _), fun x v w => dFk t htA (htime (mem_singleton _)) x v w⟩
  have hinner (m : ℕ) (i : Fin (N m + 1)) :
      EqOn (fun z => B m i (-d (j m) / 4, z))
        (gE.c7 (fun z : E => (Φ m i z).val)) (Metric.ball 0 (ρ m i)) :=
    xOS G hfinite (fun m => d (j m))
      (fun m => hd (j m)) Ag gE l2d xOQ (j m) (hd (j m)) (hρR m i)
      (Φ m i) (hsource m i) (A (j m)) σ hσ (xOR m) (B m i) (hB m i) (qO m i)
  have aar (m : ℕ) : ∀ᶠ k in atTop,
      ∃ b, ∃ hb : b ≤ -(H.toReal + d (j m) / 2),
        ∃ e : rJ (F (G.subsequence k)) G.limit.rS
            (zG (G.subsequence k)) (seq.scale (G.subsequence k))
            (Icc b 0) (U (j m)),
          (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U (j m),
            |((F (G.subsequence k)).connection
              (zG (G.subsequence k) + s / seq.scale (G.subsequence k))).iQ
                (e.forward s hs x)| ≤ K (j m) * seq.scale (G.subsequence k)) ∧
          ∀ s (hs : s ∈ Icc (-(H.toReal + d (j m) / 2)) 0) (x : U (j m)), ∀ v w : E,
            ((A (j m) k).metric s).inner x v w = e.abL s
              ⟨hb.trans hs.1, hs.2⟩ x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U (j m) → G.limit.rS.carrier) x w) := by
    filter_upwards [adD (j m)] with k hk
    obtain ⟨_hI, _hspace, b, hb, e, _hmap, hnorm, _hbound, hm, _hold⟩ := hk
    exact ⟨b, hb.le, e, hnorm, hm⟩
  obtain ⟨hconnected, a4A, L, alq, ifL, dqS, xOT⟩ :=
    xOU G F awX zG seq.scale
      seq.bts σ hσ j N (fun m => d (j m)) (fun m => K (j m))
      (fun m => hd (j m)) (fun m => hK (j m)) (fun m => (hc (j m)).1)
      (fun m => A (j m)) aar R ρ hρ hρR Φ hsource hcover B qO
      Fc hcoeff Ag yA gE l2d
  exact ⟨gE, DE, hcomplete, hfloor, hop, yP, l2d, hinner,
    hconnected, a4A, L, alq, ifL, dqS, xOT⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afi7 :
    Qk (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afi8 :
    Qn ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afi9 :
    Qk Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afja :
    Qn ℝ Bilin := ContinuousLinearMap.toNormedSpace
theorem xPJ
    {M : Type u} [Qa M] [Qe E M] [Qg (𝓡 3) ∞ M]
    {T d R rho : ℝ} (hd : 0 < d) (hc : -T + d / 4 ≤ 0) (atx : rho < R)
    (A : ℕ → bY 3 M (Icc (-(T + d / 2)) 0))
    (dQ : Ql (𝓡 3) (𝓡 3) E M ∞)
    (hsource : dQ.source = Metric.ball 0 R)
    (sigma eta : ℕ → ℕ) (jh : StrictMono eta) (B : ℝ × E → Bilin)
    (hB : ContDiffOn ℝ ∞ B (Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho))
    (qO : ∀ r K, Qi K → K ⊆
      Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho → Qo
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A (sigma k)).metric (p.1 + (-T + d / 4))).c7 dQ p.2))
        (iteratedFDeriv ℝ r B) atTop K) :
    ∀ r K, Qi K → K ⊆ Metric.ball 0 rho → Qo
      (fun k => iteratedFDeriv ℝ r
        (((A (sigma (eta k))).metric (-T)).c7 dQ))
      (iteratedFDeriv ℝ r (fun z => B (-d / 4, z))) atTop K := by
  let Omega := Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) rho
  let f := fun k (p : ℝ × E) =>
    ((A (sigma k)).metric (p.1 + (-T + d / 4))).c7 dQ p.2
  have hopen : IsOpen Omega := isOpen_Ioo.prod Metric.isOpen_ball
  have hsmooth (k : ℕ) : ContDiffOn ℝ ∞ (f k) Omega := by
    have aaV : Qf (𝓡 3) (𝓡 3) ∞ dQ (Metric.ball 0 R) := by
      simpa only [hsource] using dQ.contMDiffOn
    apply (rH.bdY (A (sigma k)) Metric.isOpen_ball aaV).comp
      ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd)
    intro p hp
    refine ⟨⟨?_, ?_⟩, Metric.ball_subset_ball atx.le hp.2⟩
    · linarith [hp.1.1]
    · linarith [hp.1.2]
  intro r K hK hKW
  let L := ({-d / 4} : Set ℝ) ×ˢ K
  have hLO : L ⊆ Omega := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hs' : s = -d / 4 := mem_singleton_iff.mp hs
    subst s
    exact ⟨⟨by linarith, by linarith⟩, hKW hz⟩
  have hL : Qi L := isCompact_singleton.prod hK
  have ag1 := nD.lOX r
    (Filter.Eventually.of_forall fun k p hp =>
      (hsmooth k).contDiffAt (hopen.mem_nhds (hLO hp)))
    (fun p hp => hB.contDiffAt (hopen.mem_nhds (hLO hp))) (qO r L hL hLO)
  have sO := ag1.comp (fun z : E => (-d / 4, z))
  have hpre : (fun z : E => (-d / 4, z)) ⁻¹' L = K := by ext z; simp [L]
  rw [hpre] at sO
  have lB : -d / 4 + (-T + d / 4) = -T := by ring
  have hconv : Qo
      (fun k => iteratedFDeriv ℝ r (((A (sigma k)).metric (-T)).c7 dQ))
      (iteratedFDeriv ℝ r (fun z => B (-d / 4, z))) atTop K := by
    simpa only [Function.comp_def, f, lB] using sO
  intro V hV
  exact jh.tendsto_atTop.eventually (hconv V hV)
theorem xN3
    {C : l5.{u}} (F : ℕ → kW.{u})
    (base Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (U : TopologicalSpace.Opens C.carrier)
    {T d R rho : ℝ} (hd : 0 < d) (hc : -T + d / 4 ≤ 0) (atx : rho < R)
    (A : ℕ → bY 3 U (Icc (-(T + d / 2)) 0))
    (dQ : Ql (𝓡 3) (𝓡 3) E U ∞)
    (hsource : dQ.source = Metric.ball 0 R)
    (sigma eta : ℕ → ℕ) (jh : StrictMono eta)
    (psi : ∀ k, Ql (𝓡 3) (𝓡 3) C.carrier
      ((F k).slice (base k + -T / Q k)).carrier ∞)
    (aar : ∀ᶠ k in atTop, ∃ b, ∃ ht : -T ∈ Icc b 0,
      ∃ e : rJ (F k) C (base k) (Q k) (Icc b 0) U,
        EqOn (psi k) (e.forward (-T) ht) U ∧
        ∀ (x : U) (v w : E), ((A (sigma (eta k))).metric (-T)).inner x v w =
          e.abL (-T) ht x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (B : ℝ × E → Bilin)
    (hB : ContDiffOn ℝ ∞ B (Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho))
    (qO : ∀ r K, Qi K → K ⊆
      Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho → Qo
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A (sigma k)).metric (p.1 + (-T + d / 4))).c7 dQ p.2))
        (iteratedFDeriv ℝ r B) atTop K)
    (gE : RiemannianMetric 3 C.carrier)
    (ao4 : EqOn (fun z => B (-d / 4, z))
      (gE.c7 (fun z : E => (dQ z).val)) (Metric.ball 0 rho)) :
    ∀ r K, Qi K → K ⊆ Metric.ball 0 rho → Qo
      (fun k => iteratedFDeriv ℝ r
        ((ac3 ((F k).metric (base k + -T / Q k)) (Q k) (hQ k)).c7
          (psi k ∘ (fun z : E => (dQ z).val))))
      (iteratedFDeriv ℝ r (gE.c7 (fun z : E => (dQ z).val))) atTop K := by
  have hcoeff : ∀ᶠ k in atTop, EqOn
      ((ac3 ((F k).metric (base k + -T / Q k)) (Q k) (hQ k)).c7
        (psi k ∘ (fun z : E => (dQ z).val)))
      (((A (sigma (eta k))).metric (-T)).c7 dQ) (Metric.ball 0 rho) := by
    filter_upwards [aar] with k hk
    obtain ⟨b, ht, e, hmap, d7⟩ := hk
    intro z hz
    have l2q : z ∈ dQ.source := by
      rw [hsource]
      exact Metric.ball_subset_ball atx.le hz
    let f : U → ((F k).slice (base k + -T / Q k)).carrier :=
      fun x => e.forward (-T) ht x.val
    have hsub := (Poincare.auM (𝓡 3) U).mdifferentiable
      (by simp) (dQ z)
    have yI := (rH.aWD e U.isOpen (-T) ht).mdifferentiableAt
      (by simp) (dQ z).property
    have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (dQ z) := yI.comp (dQ z) hsub
    have acP : (psi k ∘ (fun z : E => (dQ z).val)) =ᶠ[𝓝 z] f ∘ dQ :=
      Filter.Eventually.of_forall fun y => hmap (dQ y).property
    apply rH.fUR
      ((A (sigma (eta k))).metric (-T))
      (ac3 ((F k).metric (base k + -T / Q k)) (Q k) (hQ k))
      hf (dQ.mdifferentiableAt (by simp) l2q) acP
    intro v w
    have jhR := mfderiv_comp (dQ z) yI hsub
    change mfderiv (𝓡 3) (𝓡 3) f (dQ z) =
      (mfderiv (𝓡 3) (𝓡 3) (e.forward (-T) ht) (dQ z).val).comp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (dQ z)) at jhR
    have yA := d7 (dQ z) v w
    dsimp [rJ.abL] at yA
    change Q k * ((F k).metric (base k + -T / Q k)).inner (f (dQ z))
      (mfderiv (𝓡 3) (𝓡 3) f (dQ z) v)
      (mfderiv (𝓡 3) (𝓡 3) f (dQ z) w) = _
    rw [jhR]
    exact yA.symm
  intro r K hK hKW
  have hconv := xPJ hd hc atx A dQ hsource
    sigma eta jh B hB qO r K hK hKW
  apply (hconv.congr_right
    ((Poincare.Analysis.Calculus.baA
      Metric.isOpen_ball ao4 r).mono hKW)).congr
  filter_upwards [hcoeff] with k hk
  exact ((Poincare.Analysis.Calculus.baA
    Metric.isOpen_ball hk r).mono hKW).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xIa
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        cutoff ≤ (Classical.choice (N.induction p hp)).cutoff nO ∧
        ∀ (F : kW.{u}) (O : adG F),
          bMw p O → apF p F O →
          ayj F → ai7 F →
          aIo F (abg O) →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩
            Ico (wO (p.i - 1)) O.H, F.parameters.delta t ≤ cutoff) →
          ∀ T : ℝ, T ∈ Ico (wO p.i) O.H →
            apl F (Ico 0 T) nO →
            cu2 F (Icc (wO p.i) T) k
              (fun _ _ => True) := by
  obtain ⟨fX7, l0c, later⟩ := xIb P S N p hp
  obtain ⟨cnM, dFc, endpoint⟩ := xIc P S p hp
  let k := min fX7 cnM
  refine ⟨k, lt_min l0c dFc, ?_⟩
  intro nO hr akr
  obtain ⟨iw4, eVj, l0d, hQ, l0e⟩ := later nO hr akr
  obtain ⟨dFa, fX8, _hlastOld, l0f⟩ := endpoint nO hr akr
  let cutoff := min iw4 dFa
  have eVk : cutoff ≤ iw4 := min_le_left _ _
  have iw5 : cutoff ≤ dFa := min_le_right _ _
  refine ⟨cutoff, lt_min eVj fX8, eVk.trans l0d, eVk.trans hQ, ?_⟩
  intro F O hnext old admissible amQ policy scales overlap T ht past
  have xIe := scales.bwg eVk
  have xIf := scales.bwg iw5
  rcases lt_or_eq_of_le ht.1 with hstrict | heq
  · have volume := l0e F O hnext old admissible amQ policy xIe
      (fun t h => (overlap t h).trans eVk) T ⟨hstrict, ht.2⟩ past
    intro t htime htF x hx r aao hepsilon test based curvature
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left fX7 cnM) (pow_nonneg aao.le 3))).trans
      (volume t htime htF x hx r aao hepsilon test based curvature)
  · intro t htime _htF x _hx r aao hepsilon test based curvature
    have cTs : t = wO p.i := by linarith only [htime.1, htime.2, heq]
    have b61 : r ≤ p.setup.epsilon := by rwa [old.aaX] at hepsilon
    have hv := l0f F O hnext old admissible amQ policy xIf
      (fun s hs => (overlap s ⟨hs.1, hs.2.1, hs.1.2⟩).trans iw5)
      t cTs x r aao b61 test based curvature
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right fX7 cnM) (pow_nonneg aao.le 3))).trans hv
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pWx :
    ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ (1 / 200) → B.epsilon ≤ (1 / 200) →
        B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier →
        A.carrier ∩ B.carrier ⊆
          A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
            B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2) →
        ∀ b s : ℝ,
        b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
        s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
        b < -A.epsilon⁻¹ / 2 → s < -B.epsilon⁻¹ / 2 →
        ∀ (U : Opens M) (L K S : Set M), A.carrier ⊆ U →
        ∀ (F : Qj CylModel (𝓡 3) e8 U ∞)
          (T₀ : Qj CylModel (𝓡 3) e8 A.aeb ∞),
        (∀ p : e8, 0 < p.2 → (F p : M) = T₀ p) →
        (∀ p : e8, b < (A.dD (T₀ p)).2 ↔ 0 < p.2) →
        Qi K →
        frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)) →
        (U : Set M) = (L ∪ K) ∪ A.region b A.epsilon⁻¹ →
        Disjoint B.carrier S → Disjoint B.carrier L →
        Disjoint (A.region b A.epsilon⁻¹) K →
        ∀ r : ℝ, 0 < r →
        (∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
          b - r < t → t ≤ b → A.cO (q, t) ∈ K) →
        ∃ (D : Qj CylModel (𝓡 3) e8 ↥(U ⊔ B.aeb) ∞)
          (T : Qj CylModel (𝓡 3) e8 B.aeb ∞)
          (K' : Set M) (r' : ℝ)
          (E : Qj CylModel CylModel e8 e8 ∞),
          0 < r' ∧ Qi K' ∧
          (frontier K' ⊆ S ∪ range (fun q : aZ => B.cO (q, s))) ∧
          ((U ⊔ B.aeb : Opens M) : Set M) = (L ∪ K') ∪ B.region s B.epsilon⁻¹ ∧
          Disjoint (B.region s B.epsilon⁻¹) K' ∧
          (∀ q t, t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ →
            s - r' < t → t ≤ s → B.cO (q, t) ∈ K') ∧
          (∀ p : e8, 0 < p.2 → (D p : M) = T p) ∧
          (∀ p : e8, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p : e8, p.2 ≤ 0 → (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          Disjoint (U : Set M) (B.region (B.epsilon⁻¹ / 2) B.epsilon⁻¹) := by
  intro M _ _ _ _ _ _ _ g A B hA hB hneg ars b s hb hs hbq hsq
    U L K S hAU F T₀ cgF cml hK cW hdecomp kO dRV j4 r hr ad6
  have hc (q : aZ) : B.cO (q, s) ∈ A.carrier := by
    have hz : (q, s) ∈ B.acG := ⟨mem_univ _, hs⟩
    apply hneg
    refine ⟨B.acj hz, ?_⟩
    rw [B.aib hz]
    exact ⟨hs.1, hsq⟩
  obtain ⟨f, hf, hdom, hrange, _⟩ := gJT A B hA hB hs hc
  obtain ⟨kH, _, _⟩ := A.jXD B f hf.continuous hdom hs hsq hrange
    hneg ars
  obtain ⟨hbf, hK', arA, dbB, bp0, j8, hsep, r', hr', cgE⟩ :=
    A.pWB B f hf.continuous hdom hb hs hbq hsq hrange hneg ars
      U L K S hAU hK cW hdecomp kO dRV j4 r hr ad6
  obtain ⟨D, T, E, bMb, aX6, alI, _, dn6, _⟩ := yck A B hA hB s hs hc f hf hdom
      hrange.symm kH U F T₀ b hbf cgF cml j8 hsep
  have dbC : Disjoint (U : Set M) (B.region (B.epsilon⁻¹ / 2) B.epsilon⁻¹) := by
    apply disjoint_left.mpr
    intro x hxU hxB
    rw [hdecomp] at hxU
    rcases hxU with (hxL | hxK) | hxA
    · exact disjoint_left.mp dRV hxB.1 hxL
    · apply disjoint_left.mp bp0 (Or.inl hxK)
      refine ⟨hxB.1, ?_, hxB.2.2⟩
      have hi := inv_pos.mpr B.epsilon_pos
      linarith [hxB.2.1]
    · exact (not_lt_of_ge (ars ⟨hxA.1, hxB.1⟩).2.2.2.le) hxB.2.1
  refine ⟨D, T, K ∪ A.b6u (fun _ => b) f, r', E, hr', hK', arA,
    dbB, bp0.symm, ?_, bMb, aX6, alI, dn6, dbC⟩
  intro q t ht nW tW
  have hz : (q, t) ∈ B.acG := ⟨mem_univ _, ht⟩
  apply cgE _ (B.acj hz)
  · simpa only [B.aib hz] using nW
  · simpa only [B.aib hz] using tW
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem xWf
    (P : c2Y.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon C cnS bA4 : ℝ,
        0 < epsilon → epsilon ≤ l8 → 0 < C → 0 < cnS → 0 < bA4 →
      ∀ cnR : aKf.{u},
        anJ * epsilon ≤ cnR.l8 →
      ∀ {M : ℕ → Type u} [∀ k, Qa (M k)]
        [∀ k, Qe (Qc ℝ (Fin 3)) (M k)]
        [∀ k, Qg (𝓡 3) ∞ (M k)] [∀ k, Qd (M k)]
        [∀ k, Qh (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {terminal : ℕ → ℝ}
        (H : ∀ k, zX (F k) (terminal k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (terminal k)).carrier)
        (hpos : ∀ k, 0 < ((Q k).extension.extended.connection
          (terminal k)).aF (x k))
        (hdiv : Tendsto (fun k => ((Q k).extension.extended.connection
          (terminal k)).aF (x k)) atTop atTop),
        (∀ k, (H k).epsilon = epsilon) →
        (∀ k, (H k).constant = C) →
        (∀ k, (H k).awW = cnS) →
        (∀ k, (H k).r₀⁻¹ ^ 2 < bA4) →
        (∀ k, (H k).r₀⁻¹ ^ 2 <
          4 * (a10 H Q x hpos hdiv).scale k) →
      ∀ horn : ∀ k, apt (Q k).extension (anJ * (H k).epsilon),
        (∀ k, x k ∈ (horn k).carrier) →
        (∀ k, ∀ y ∈ (horn k).aa4,
          ((Q k).extension.extended.connection (terminal k)).aF y ≤ bA4) →
        ∃ (phi : ℕ → ℕ) (jw : StrictMono phi)
          (G : ewi
            (dU7 (a10 H Q x hpos hdiv) phi jw)
            bMH 1 ⊤)
          (dQ : e8 ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
            G.convergence.limit.carrier.carrier) (q : aZ),
          dQ (q, 0) = G.convergence.limit.base ∧
            ∀ t ≤ 0, oP (G.convergence.limit.flow.metric t) dQ =
              ada t := by
  classical
  obtain ⟨ddP, xWg, xWh, chL⟩ :=
    xU8 P
  obtain ⟨iyP, xWi, _hAnnuliSmall, csG⟩ :=
    pPP.{u}
  let fnW := Classical.choose P.m29.constants
  let l3L := Classical.choose P.m30.limits
  let l8 := min fnW
    (min l3L (min (ddP / anJ)
      (iyP / anJ)))
  have hPos : 0 < l8 :=
    lt_min (Classical.choose_spec P.m29.constants).1
      (lt_min (Classical.choose_spec P.m30.limits).1
        (lt_min (div_pos xWg cf6)
          (div_pos xWi cf6)))
  have biS : l8 ≤ 1 / 200 :=
    (min_le_left _ _).trans (Classical.choose_spec P.m29.constants).2.1
  refine ⟨l8, hPos, biS, ?_⟩
  intro epsilon C cnS bA4 bm6 jV1 hCpos baZ b64 cnR hTop
    M _ _ _ _ _ _ _ _ F terminal H Q x hpos hdiv
    hepsilon hC aVy aix jg horn hx fq
  let S := a10 H Q x hpos hdiv
  have pQH : epsilon ≤ fnW :=
    jV1.trans (min_le_left _ _)
  have hTail : epsilon ≤ min l3L
      (min (ddP / anJ)
        (iyP / anJ)) :=
    jV1.trans (min_le_right _ _)
  have pQI : epsilon ≤ l3L := hTail.trans (min_le_left _ _)
  have bGm : epsilon ≤ min (ddP / anJ)
      (iyP / anJ) := hTail.trans (min_le_right _ _)
  have pQJ : anJ * epsilon ≤ ddP :=
    (le_div_iff₀' cf6).mp (bGm.trans (min_le_left _ _))
  have xWj : anJ * epsilon ≤ iyP :=
    (le_div_iff₀' cf6).mp (bGm.trans (min_le_right _ _))
  have dBV : anJ * epsilon < 1 / 2 :=
    (pQJ.trans xWh).trans_lt (by norm_num)
  have xWk (k : ℕ) :
      anJ * (H k).epsilon ≤ ddP := by
    simpa only [hepsilon k] using pQJ
  have xWl (k : ℕ) :
      anJ * (H k).epsilon ≤ iyP := by
    simpa only [hepsilon k] using xWj
  have pQK (k : ℕ) :
      anJ * (H k).epsilon ≤ cnR.l8 := by
    simpa only [hepsilon k] using hTop
  let fnX (k : ℕ) : apt (Q k).extension (anJ * epsilon) :=
    (hepsilon k) ▸ horn k
  have xWm (k : ℕ) : (fnX k).carrier = (horn k).carrier := by
    dsimp only [fnX]
    generalize hepsilon k = h
    cases h
    rfl
  have ecY (k : ℕ) : (fnX k).aa4 = (horn k).aa4 := by
    dsimp only [fnX]
    generalize hepsilon k = h
    cases h
    rfl
  have pQL (k : ℕ) : x k ∈ (fnX k).carrier := by
    rw [xWm]
    exact hx k
  have pQM (k : ℕ) (y) (hy : y ∈ (fnX k).aa4) :
      ((Q k).extension.extended.connection (terminal k)).aF y ≤ bA4 := by
    rw [ecY] at hy
    exact fq k y hy
  let common : bf6 S epsilon C bMH 1 (1 / 2) :=
    pQN H Q x hpos hdiv P.m04 P.m29
      bm6 pQH dBV hCpos b64 baZ hepsilon hC aVy
      aix jg fnX pQL pQM
  obtain ⟨short⟩ := xWn H Q x hpos hdiv P.m04 P.m29 P.m30
    bm6 pQH pQI dBV hCpos b64 baZ hepsilon hC aVy
    aix jg fnX pQL pQM
  obtain ⟨G0⟩ := short.convergence
  let phi := G0.subsequence
  have jw : StrictMono phi := G0.ahP
  let S0 := dU7 S phi jw
  obtain ⟨bA5, xWo, c, fY3, _hBstage, hc, _hcEq, agz, ⟨pQO⟩⟩ :=
    chL H Q x hpos hdiv cnR b64 baZ hCpos aix aVy
      (fun k => (hC k).le) xWk pQK horn hx fq G0 common
  obtain ⟨G⟩ := (Classical.choose_spec P.m30.limits).2.2.2
    S0 epsilon C bMH 1 (1 / 2) ⊤ pQI pQO
  have pQP : ∀ n : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      ∃ e : aJN S0 k A ((n : ℝ) * c) xWo 1,
        ∀ s hs y, y ∈ S0.aj2 k A →
          (S0.flow k).scalar (e.embedding.aaF s hs y) ≤ bA5 * S0.scale k := by
    intro n A hA
    filter_upwards [agz n A hA 1 zero_lt_one] with k hk
    obtain ⟨e, hscalar, _hnoncollapse⟩ := hk
    exact ⟨e, hscalar⟩
  have _hFinalScalar : ∀ t ≤ 0, ∀ y,
      (G.convergence.limit.flow.connection t).aF y ≤ bA5 := by
    intro t ht y
    exact pQp G.convergence hc pQP
      t ⟨ht, ENNReal.ofReal_lt_top⟩ y
  have xWp : ∀ t ≤ 0, ∀ y,
      (G.convergence.limit.flow.connection t).iQ y ≤ bA5 := by
    intro t ht y
    exact xVc G.convergence hc pQP
      t ⟨ht, ENNReal.ofReal_lt_top⟩ y
  choose N hcenter using fun k => (horn (phi k)).cKc (x (phi k)) (hx (phi k))
  obtain ⟨a4l, fY2⟩ := csG
    (M := fun k => M (phi k)) (F := fun k => F (phi k))
    (T := fun k => terminal (phi k))
    (fun k => H (phi k)) (fun k => Q (phi k)) (fun k => x (phi k))
    (fun k => hpos (phi k)) (hdiv.comp jw.tendsto_atTop) P.m04 cnR
    b64 baZ (fun k => aix (phi k)) (fun k => aVy (phi k))
    (fun k => xWl (phi k)) (fun k => pQK (phi k))
    (fun k => horn (phi k)) (fun k => hx (phi k)) (fun k => fq (phi k))
    N hcenter pQO.bXL
  let Sigma : ∀ k, Set ((S0.flow k).slice (S0.base k).1).carrier :=
    fun k => (N k).lK
  obtain ⟨_hcompact, gamma, _hcontinuous, ahj, _hanchor, _htails⟩ :=
    pPg G.convergence Sigma
      (D := 2 * Real.pi + 1) (R₀ := 2 * Real.pi + 3)
      (by positivity) (Filter.Eventually.of_forall a4l) (by positivity) fY2
  obtain ⟨dQ, q, hbase, d7⟩ :=
    xWq P
      (M := fun k => M (phi k)) (F := fun k => F (phi k))
      (T := fun k => terminal (phi k))
      (fun k => H (phi k)) (fun k => Q (phi k)) (fun k => x (phi k))
      (fun k => hpos (phi k)) (hdiv.comp jw.tendsto_atTop) G
      b64 baZ (fun k => aix (phi k)) (fun k => aVy (phi k))
      (fun k => horn (phi k)) (fun k => hx (phi k)) (fun k => fq (phi k))
      fY3.le xWp gamma ahj
  exact ⟨phi, jw, G, dQ, q, hbase, d7⟩
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x4a
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qi A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀)
    (L : ℝ) {cnU : ℝ} (aNQ : 1 < cnU) :
    ∃ c : ℝ, 1 < c ∧ c < cnU ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t),
          N.epsilon ≤ nJ.gJi.{u} →
          N.aan ≤ H.constant → N.connection = F.connection t →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ N.core →
          ∀ x : H.aej g9, H.reference.forward t ht x ∈ N.core →
            N.ajj (H.reference.forward t ht x) ≤ L →
          ∀ b : ℝ, -N.epsilon⁻¹ + 40 ≤ b →
            closure ((H.awp g9).ball x
              (c * N.ajj (H.reference.forward t ht x))) ⊆
                H.aWF g9 t ht
                  (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b) := by
  obtain ⟨δ, hδ, ddT⟩ := H.x4b g9 hA x₀ hx₀
  have hcont : ContinuousAt (fun c : ℝ => (c ^ 2 - 1) * L) 1 := by fun_prop
  have cQ : ∀ᶠ c : ℝ in 𝓝 1, (c ^ 2 - 1) * L < δ :=
    hcont.eventually (Iio_mem_nhds (by simpa using hδ))
  have hchoose : ∀ᶠ c : ℝ in 𝓝[>] 1,
      1 < c ∧ c < cnU ∧ (c ^ 2 - 1) * L < δ := by
    have hmax : ∀ᶠ c : ℝ in 𝓝[>] 1, c < cnU :=
      nhdsWithin_le_nhds (Iio_mem_nhds aNQ)
    filter_upwards [self_mem_nhdsWithin, cQ.filter_mono nhdsWithin_le_nhds,
      hmax] with c hc hs cq8
    exact ⟨hc, cq8, hs⟩
  obtain ⟨c, hc, fZj, aby⟩ := hchoose.exists
  have hcpos : 0 < c := zero_lt_one.trans hc
  have xg : 0 ≤ c ^ 2 - 1 := by nlinarith
  refine ⟨c, hc, fZj, ?_⟩
  filter_upwards [ddT, H.izr g9 hA hc]
    with t ddT hnorm
  intro ht N hε hconstant aeS w7 cb8 x aj8 hrL b hb
  let p := H.reference.forward t ht x
  let r := N.ajj p
  have hr : 0 < r := N.aOC p aj8
  obtain ⟨hclosed, _⟩ := ddT ht N hε hconstant aeS w7 cb8 p
    (N.aUF aj8) r hr
    (fun _ hy => N.aZP p aj8 (subset_closure hy)) (N.a28 p aj8) b hb
  have mK : c * (c * r) ≤ r + δ := by
    have hm := (mul_le_mul_of_nonneg_left hrL xg).trans_lt aby
    change (c ^ 2 - 1) * r < δ at hm
    nlinarith
  have hsub : N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b ⊆ N.carrier :=
    union_subset N.a3e
      ((N.j9.bW9 _ _).trans N.aoh)
  exact (H.x4c g9 hA t ht x (add_pos hr hδ)
    hcpos mK _ ((image_mono hsub).trans w7) hclosed
    (fun y hy v => (hnorm y hy v).2)).1
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
open adY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qa M] [Qe E M]
  [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (hε : H.epsilon < 1 / 2)
  (x₀ : H.aej g9)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
  {δ : ℝ} (hεδ : H.epsilon ≤ δ)
  (w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
    N.carrier H.reference.anV)
include w7
theorem x6M
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (hr : T + s / (H.agV g9).aF x₀ ∈ Ioc H.reference.kQ T)
    (z : e8) {p : E}
    (hp : ahr p + z.2 ∈ Ioo (-δ⁻¹) δ⁻¹) :
    amj
        (H.eVX g9 hΩ ht N x₀ hR hεδ s) z.1 z.2 p =
      (H.agV g9).aF x₀ •
        ((H.am8 g9).metric
          (T + s / (H.agV g9).aF x₀)).c7
            (H.cKd g9 ⟨ht.1.le, ht.2⟩ N hε x₀ z) p := by
  rw [pTx
    (H.pTw g9 hΩ ht N x₀ hR hεδ w7 hs hr) _ _ hp,
    fof,
    gJk _
      (H.l5K g9 ⟨ht.1.le, ht.2⟩ N x₀ w7) _ _
      (aEd.bC8 H.epsilon_pos hεδ hp),
    H.x6g g9 ⟨ht.1.le, ht.2⟩ N hε x₀ z]
theorem x6N (z : e8) {p : E}
    (hp : ahr p + z.2 ∈ Ioo (-H.epsilon⁻¹) H.epsilon⁻¹) :
    amj (fun y v w =>
        ((H.agV g9).aF x₀ /
          (F.connection t).aF N.center) *
          avJ N.alC N.cO 0 y v w) z.1 z.2 p =
      (H.agV g9).aF x₀ •
        ((H.am8 g9).metric t).c7
          (H.cKd g9 ⟨ht.1.le, ht.2⟩ N hε x₀ z) p := by
  have heq (y : e8) (hy : y.2 ∈ Ioo (-H.epsilon⁻¹) H.epsilon⁻¹)
      (v w : aiK y) :
      ((H.agV g9).aF x₀ /
        (F.connection t).aF N.center) *
          avJ N.alC N.cO 0 y v w =
      (H.agV g9).aF x₀ *
        oP (F.metric t) N.cO y v w := by
    rw [N.l4o hy, N.izL, ← mul_assoc,
      div_mul_cancel₀ _ N.aiy.ne']
  rw [pTx heq _ _ hp, fof,
    gJk _ N.acz _ _ hp]
  congr 1
  exact (H.l5O g9 ⟨ht.1.le, ht.2⟩ N hε x₀ w7 z hp).symm
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cyl" => S2 × ℝ
local notation "I" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem lE0
    {M : Type*} [Qa M] [T2Space M]
    [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    (U : Opens M) (T : Qj I (𝓡 3) Cyl U ∞)
    {δ : ℝ} (hδ : 0 < δ) (c : Qb Cyl M)
    (hsource : c.source = univ ×ˢ Ioo (-δ) δ) (htarget : c.target ⊆ U)
    (hc : Qf I (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) I ∞ c.symm c.target)
    (A B : Set M) (hA : IsOpen A) (hB : IsOpen B)
    (hcA : IsConnected A) (hcB : IsConnected B) (hdis : Disjoint A B)
    (hcover : A ∪ B = (U : Set M) \ range (fun q : S2 => c (q, 0)))
    (alQ : ∀ L : Set M, Qi L → L ⊆ U → ¬ A ⊆ L ∧ ¬ B ⊆ L) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧ ∃ F : Qj I (𝓡 3) Cyl U ∞,
      ∀ p : Cyl, |p.2| < η → (F p : M) = c p := by
  classical
  have hAU : A ⊆ U := subset_union_left.trans (hcover.le.trans sdiff_subset)
  have hBU : B ⊆ U := subset_union_right.trans (hcover.le.trans sdiff_subset)
  have hUn : Nonempty U := by
    obtain ⟨x, hx⟩ := hcA.nonempty
    exact ⟨⟨x, hAU hx⟩⟩
  let e : Qb Cyl U := (c.symm.subtypeRestr hUn).symm
  have hes : e.source = c.source := by
    change c.source ∩ c ⁻¹' (U.openPartialHomeomorphSubtypeCoe hUn).target = c.source
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact inter_eq_left.mpr fun x hx => htarget (c.map_source hx)
  have hev (p : Cyl) (hp : p ∈ c.source) : (e p : M) = c p := by
    exact (U.openPartialHomeomorphSubtypeCoe hUn).right_inv
      (by simpa using htarget (c.map_source hp))
  have hec : Qf I (𝓡 3) ∞ e e.source := by
    intro p hp
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e e.source p).mp
    apply ((hc p (hes ▸ hp)).mono (hes ▸ Subset.rfl)).congr
    · intro z hz
      exact hev z (hes ▸ hz)
    · exact hev p (hes ▸ hp)
  have hei : Qf (𝓡 3) I ∞ e.symm e.target := by
    have hi : Qf (𝓡 3) I ∞ (fun x : U => c.symm (x : M))
        ((Subtype.val : U → M) ⁻¹' c.target) :=
      hci.comp contMDiff_subtype_val.contMDiffOn (fun _ hx => hx)
    have het : e.target = (Subtype.val : U → M) ⁻¹' c.target :=
      c.symm.subtypeRestr_source hUn
    rw [het]
    apply hi.congr
    intro x _
    change (c.symm.subtypeRestr hUn) x = c.symm (x : M)
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    rfl
  have hz (q : S2) : (q, (0 : ℝ)) ∈ c.source := by
    rw [hsource]
    exact ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have hS : (Subtype.val : U → M) ⁻¹' range (fun q : S2 => c (q, 0)) =
      range (fun q : S2 => e (q, 0)) := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, Subtype.ext ((hev _ (hz q)).trans hq)⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, (hev _ (hz q)).symm⟩
  have hcov : (Subtype.val : U → M) ⁻¹' A ∪ (Subtype.val : U → M) ⁻¹' B =
      (range (fun q : S2 => e (q, 0)))ᶜ := by
    rw [← preimage_union, hcover, ← hS]
    ext x
    exact and_iff_right x.property
  have z1m (L : Set U) (hL : Qi L) :
      ¬ (Subtype.val : U → M) ⁻¹' A ⊆ L ∧ ¬ (Subtype.val : U → M) ⁻¹' B ⊆ L := by
    obtain ⟨hAL, hBL⟩ := alQ ((Subtype.val : U → M) '' L)
      (hL.image continuous_subtype_val) (by rintro x ⟨y, _, rfl⟩; exact y.property)
    constructor
    · intro h
      exact hAL (fun x hx => ⟨⟨x, hAU hx⟩, h hx, rfl⟩)
    · intro h
      exact hBL (fun x hx => ⟨⟨x, hBU hx⟩, h hx, rfl⟩)
  obtain ⟨η, hη, hηδ, F, hF⟩ := z1i T hδ e
    (hes.trans hsource) hec hei ((Subtype.val : U → M) ⁻¹' A)
    ((Subtype.val : U → M) ⁻¹' B) (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val)
    (hcA.preimage_of_isOpenMap Subtype.val_injective U.isOpen.isOpenMap_subtype_val
      (by intro x hx; exact ⟨⟨x, hAU hx⟩, rfl⟩))
    (hcB.preimage_of_isOpenMap Subtype.val_injective U.isOpen.isOpenMap_subtype_val
      (by intro x hx; exact ⟨⟨x, hBU hx⟩, rfl⟩))
    (hdis.preimage _) hcov z1m
  refine ⟨η, hη, hηδ, F, fun p hp => ?_⟩
  rw [hF p hp]
  apply hev
  rw [hsource]
  exact ⟨mem_univ _, abs_lt.mp (hp.trans hηδ)⟩
end Poincare
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adtg :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (T : aaz g C.epsilon) (a : ℤ),
          T.shape = .forward a → T.b9 a = C.j9 →
          ∀ j ∈ T.shape.active, (T.b9 j).IsSeparating := by
  obtain ⟨ε₁, hε₁, cQ, hsep⟩ := lE4.{u}
  obtain ⟨ε₂, hε₂, -, hagree⟩ := d9.nmZ.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T a hshape fO
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have aaD (n : ℕ) : a + (n : ℤ) ∈ T.shape.active := by
    rw [hshape]
    change a ≤ a + (n : ℤ)
    omega
  have adth (n : ℕ) : (T.b9 (a + (n : ℤ))).IsSeparating := by
    induction n with
    | zero =>
      simpa only [Int.natCast_zero, add_zero, fO] using hsep C (hε.trans (min_le_left _ _))
    | succ n ih =>
      have hnext : a + (n : ℤ) + 1 ∈ T.shape.active := by
        simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc] using aaD (n + 1)
      have hNε := T.aaX (a + (n : ℤ)) (aaD n)
      have hQε := T.aaX (a + (n : ℤ) + 1) hnext
      have aiw := (T.aBY _ (aaD n) hnext).2
      have hc : -(3 / 4 : ℝ) * C.epsilon⁻¹ ∈
          Ioo (-(T.b9 (a + (n : ℤ) + 1)).epsilon⁻¹)
            (T.b9 (a + (n : ℤ) + 1)).epsilon⁻¹ := by
        rw [hQε]
        constructor <;> linarith
      have sO (q : aZ) :
          (T.b9 (a + (n : ℤ) + 1)).cO
            (q, -(3 / 4 : ℝ) * C.epsilon⁻¹) ∈ (T.b9 (a + (n : ℤ))).carrier := by
        apply aiw
        refine ⟨(T.b9 (a + (n : ℤ) + 1)).acj ⟨mem_univ _, hc⟩, ?_⟩
        rw [(T.b9 (a + (n : ℤ) + 1)).aib ⟨mem_univ _, hc⟩]
        constructor <;> linarith
      have hs := (hagree (T.b9 (a + (n : ℤ))) (T.b9 (a + (n : ℤ) + 1))
        (hNε.trans_le (hε.trans (min_le_right _ _)))
        (hQε.trans_le (hε.trans (min_le_right _ _))) hc sO).1.mpr ih
      simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc] using hs
  intro j hj
  have haj : a ≤ j := by simpa only [hshape, ae6.active, mem_Ici] using hj
  have hindex : a + ((j - a).toNat : ℤ) = j := by omega
  simpa only [hindex] using adth (j - a).toNat
theorem adti :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (T : aaz g C.epsilon) (a : ℤ),
          T.shape = .forward a → T.b9 a = C.j9 →
          (∀ j ∈ T.shape.active, a < j → (T.b9 j).center ∉ C.carrier) →
          ∃ A : aKh g, A.cap = C ∧
            A.iG.epsilon = C.epsilon ∧ HEq A.iG.chain T ∧
            A.carrier = C.carrier ∪ (T.aeA : Set M) := by
  obtain ⟨ε₁, hε₁, cQ, aph⟩ := rWy.{u}
  obtain ⟨ε₂, hε₂, -, hsep⟩ := adtg.{u}
  obtain ⟨ε₃, hε₃, -, yI⟩ := aaz.adtj.{u}
  obtain ⟨ε₄, hε₄, -, oq⟩ := aaz.rWz.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε T a hshape fO akf
  have h₁ := hε.trans (min_le_left _ _)
  have hrest := hε.trans (min_le_right _ _)
  have h₂ := hrest.trans (min_le_left _ _)
  have hrest := hrest.trans (min_le_right _ _)
  have h₃ := hrest.trans (min_le_left _ _)
  have h₄ := hrest.trans (min_le_right _ _)
  have ha : a ∈ T.shape.active := by
    simpa only [hshape, ae6.active, mem_Ici] using (le_refl a)
  have asM : ∀ j ∈ T.shape.active, a ≤ j := by
    intro j hj
    simpa only [hshape, ae6.active, mem_Ici] using hj
  obtain ⟨D, _, -, -, hzero⟩ := yI T h₃ (hsep C h₂ T a hshape fO) a hshape
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hc : -(3 / 4 : ℝ) * C.epsilon⁻¹ ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by
    constructor <;> linarith
  obtain ⟨model, bvO⟩ := oq T h₄ D a ha _ hc hzero
  let iG : auu g ∅ := T.rWA
    ((h₁.trans cQ).trans (by norm_num)) model bvO ∅ (empty_subset _)
  obtain ⟨side, ⟨aJb⟩⟩ := aph C h₁ T a ha fO asM akf iG rfl
  have j6 : C.j9.carrier ⊆ iG.carrier := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, fO.symm ▸ hx⟩
  have hcenter : C.j9.center ∈ C.j9.carrier :=
    C.j9.abQ C.j9.aay
  let A : aKh g :=
    { carrier := C.carrier ∪ iG.carrier
      cap := C
      iG := iG
      dbn := subset_union_left
      iG_subset := subset_union_right
      aCZ_union := rfl
      connected := C.aNT.union
        ⟨C.j9.center, C.aoh hcenter, j6 hcenter⟩
        iG.cylinder.aNT
      aJb_side := side
      aJb := aJb }
  exact ⟨A, rfl, rfl, HEq.rfl, rfl⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
open aaz
theorem pej :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ H : avV g, H.epsilon ≤ ε₀ →
        ∀ C ∈ H.caps, ∀ T : aaz g C.epsilon,
          C.boW H T →
          ∀ P ∈ H.vP, P.center ∈ H.X \ C.carrier →
          ∀ b ∈ T.shape.active, b + 1 ∉ T.shape.active →
            P.center ∈ closure ((T.b9 b).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) →
            P.center ∉ T.aeA →
            ∃ D : aaz g C.epsilon,
              T.IsExtension D ∧ C.boW H D ∧ b + 1 ∈ D.shape.active := by
  obtain ⟨ε₁, hε₁, -, adq⟩ := d9.peb.{u}
  obtain ⟨ε₂, hε₂, cQ, happend⟩ := pec.{u}
  obtain ⟨ε₃, hε₃, -, w7⟩ :=
    d9.ped.{u}
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃),
    ((min_le_right _ _).trans (min_le_left _ _)).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g H hε C hC T hT P hP hPX b hb hnext cW hout
  have hεC := (H.aPS C hC).trans_le hε
  have hεb := T.aaX b hb
  have hεP : P.epsilon = C.epsilon :=
    (H.aR8 P hP).trans (H.aPS C hC).symm
  have lE3 : P.center ∉ (T.b9 b).carrier := by
    intro hx
    exact hout (mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
  obtain ⟨Q, aap, mo, abH, ars, -, wdZ⟩ :=
    adq (T.b9 b) P (hT.separating b hb)
      (hεb.trans_le (hεC.trans (min_le_left _ _))) (hεP.trans hεb.symm)
      (by simpa only [hεb] using cW) lE3
  have hεQ : Q.epsilon = C.epsilon := aap.aaX.trans hεP
  have bd0 : Q.center ∈ closure ((T.b9 b).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by
    rwa [aap.bfG]
  have cMV : Q.center ∉ T.aeA := by rwa [aap.bfG]
  obtain ⟨D, hshape, hext, hsource, hnew, -⟩ :=
    happend T Q P (hεC.trans ((min_le_right _ _).trans (min_le_left _ _))) hεQ aap
      hT.separating b hb hnext bd0 cMV
      (by simpa only [hεb] using mo) (by simpa only [hεb] using abH)
      (by simpa only [hεb] using ars)
  have aaD : D.shape.active = insert (b + 1) T.shape.active := by
    rw [hshape, ae6.jK4 hb hnext]
  have hD : C.boW H D := by
    refine ⟨hext.1 hT.bJc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [aaD, mem_insert_iff] at hj
      rcases hj with rfl | hj
      · have := hT.nonnegative b hb
        omega
      · exact hT.nonnegative j hj
    · rw [← hext.2.2 0 hT.bJc]
      exact hT.bPP
    · rw [hsource]
      exact insert_subset (mem_insert_of_mem _ hP) hT.axq
    · intro j hj hjpos
      rw [aaD, mem_insert_iff] at hj
      rcases hj with rfl | hj
      · rwa [hnew, aap.bfG]
      · rw [← hext.2.2 j hj]
        exact hT.centers j hj hjpos
    · intro j hj
      rw [aaD, mem_insert_iff] at hj
      rcases hj with rfl | hj
      · rwa [hnew]
      · rw [← hext.2.2 j hj]
        exact hT.separating j hj
    · apply hT.dpc.pee hext hb hnext hshape
      rw [hnew]
      have abC := w7 (T.b9 b) Q
        (hεb.trans_le (hεC.trans ((min_le_right _ _).trans (min_le_right _ _))))
        (hεQ.trans hεb.symm) (by simpa only [hεb] using bd0)
      intro x hx
      exact abC (by simpa only [hεb] using hx)
  exact ⟨D, hext, hD, aaD.symm ▸ mem_insert (b + 1) T.shape.active⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qd M] [Qh M] [T2Space M] [T3Space M] in
private theorem kyt (N : d9 g) {a b : ℝ}
    (hab : a < b) {x : M} (hx : x ∈ N.carrier) :
    x ∈ closure (N.region a b) ↔
      a ≤ (N.dD x).2 ∧ (N.dD x).2 ≤ b := by
  have himage : N.aMz.symm.IsImage
      (N.region a b) ((univ : Set aZ) ×ˢ Ioo a b) := by
    intro y hy
    change (N.dD y).1 ∈ univ ∧
      (N.dD y).2 ∈ Ioo a b ↔
        y ∈ N.carrier ∧ a < (N.dD y).2 ∧
          (N.dD y).2 < b
    simp only [mem_univ, true_and, mem_Ioo, show y ∈ N.carrier from hy]
  have h := himage.closure.apply_mem_iff hx
  change N.dD x ∈ closure ((univ : Set aZ) ×ˢ Ioo a b) ↔
    x ∈ closure (N.region a b) at h
  simpa only [closure_prod_eq, closure_univ, closure_Ioo hab.ne,
    mem_prod, mem_univ, true_and, mem_Icc] using h.symm
omit [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qd M] [Qh M] [T2Space M] [T3Space M] in
private theorem rWE {U V : Set M}
    (hU : IsOpen U) (hUV : Disjoint U V) : Disjoint U (closure V) := by
  rw [disjoint_left]
  intro x hx an3
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp an3 U hU hx
  exact disjoint_left.mp hUV hyU hyV
theorem rWr :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T →
          ∀ b : ℤ, T.shape = .finite 0 b →
          ∀ t : ℝ, t ∈ Ioo (C.epsilon⁻¹ / 2) C.epsilon⁻¹ →
            let A := C.carrier ∪ (T.aeA : Set M)
            let K := A \ (T.b9 b).region t C.epsilon⁻¹
            IsCompact K ∧ K ⊆ A ∧
              interior K = A \ closure ((T.b9 b).region t C.epsilon⁻¹) ∧
              frontier K = range (fun q : aZ => (T.b9 b).cO (q, t)) ∧
              C.vQ ⊆ interior K ∧ IsConnected (interior K) := by
  obtain ⟨ε₁, hε₁, cQ, hcompact⟩ := ntd.{u}
  obtain ⟨ε₂, hε₂, -, mo⟩ :=
    l5C.{u}
  obtain ⟨ε₃, hε₃, -, kO⟩ := rWB.{u}
  obtain ⟨ε₄, hε₄, -, bfI⟩ :=
    aaz.lE6.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)),
    lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε H T hT b hshape t ht
  classical
  have h₁ := hε.trans (min_le_left _ _)
  have hrest := hε.trans (min_le_right _ _)
  have h₂ := hrest.trans (min_le_left _ _)
  have hrest := hrest.trans (min_le_right _ _)
  have h₃ := hrest.trans (min_le_left _ _)
  have h₄ := hrest.trans (min_le_right _ _)
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have cGP : 0 ≤ b := by
    have h := hT.bJc
    simpa only [hshape, ae6.active, mem_Icc, le_refl, true_and] using h
  have hb : b ∈ T.shape.active := by
    simp only [hshape, ae6.active, mem_Icc]
    exact ⟨cGP, le_rfl⟩
  have hbounds {j : ℤ} (hj : j ∈ T.shape.active) : 0 ≤ j ∧ j ≤ b := by
    simpa only [hshape, ae6.active, mem_Icc] using hj
  let N := T.b9 b
  have heN : N.epsilon = C.epsilon := T.aaX b hb
  let A := C.carrier ∪ (T.aeA : Set M)
  let P := N.region t C.epsilon⁻¹
  let K := A \ P
  have hA : IsOpen A := C.rO.union T.aeA.isOpen
  have hNA : N.carrier ⊆ A := fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, hx⟩)
  have j6 : C.j9.carrier ⊆ (T.aeA : Set M) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨0, hT.bJc⟩, hT.bPP.symm ▸ hx⟩
  have hAc : A = C.vQ ∪ (T.aeA : Set M) := by
    apply Subset.antisymm
    · rintro x (hxC | hxT)
      · rcases C.b1R ▸ hxC with aj8 | arW
        · exact Or.inl aj8
        · exact Or.inr (j6 arW)
      · exact Or.inr hxT
    · exact union_subset (C.a3e.trans subset_union_left)
        subset_union_right
  let K₀ := C.vQ ∪ closure
    (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2))
  obtain ⟨hK₀, adtK⟩ := hcompact C h₁ (-C.epsilon⁻¹ / 2) (by linarith)
  let slab (j : ℤ) := (T.b9 j).cO ''
    (Set.prod univ (Icc (-(3 / 4 : ℝ) * C.epsilon⁻¹) ((3 / 4 : ℝ) * C.epsilon⁻¹)))
  have abC (j : ℤ) (hj : j ∈ T.shape.active) :
      IsCompact (slab j) ∧ slab j ⊆ A := by
    have he := T.aaX j hj
    have hlo : -(T.b9 j).epsilon⁻¹ < -(3 / 4 : ℝ) * C.epsilon⁻¹ := by
      rw [he]
      linarith
    have hhi : (3 / 4 : ℝ) * C.epsilon⁻¹ < (T.b9 j).epsilon⁻¹ := by
      rw [he]
      linarith
    refine ⟨(T.b9 j).aOz hlo hhi, ?_⟩
    intro x hx
    have hxj := ((T.b9 j).bPx hlo hhi).mp hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hxj.1⟩)
  have hfinite : T.shape.active.Finite := by
    rw [hshape]
    exact finite_Icc _ _
  let : Fintype {j // j ∈ T.shape.active} := hfinite.fintype
  let B := ⋃ j : {j // j ∈ T.shape.active}, slab j.1
  have hB : IsCompact B := isCompact_iUnion fun j => (abC j.1 j.2).1
  have hBA : B ⊆ A := iUnion_subset fun j => (abC j.1 j.2).2
  let L := N.cO '' (univ ×ˢ Icc (C.epsilon⁻¹ / 2) t)
  have hlo : -N.epsilon⁻¹ < C.epsilon⁻¹ / 2 := by rw [heN]; linarith
  have hhi : t < N.epsilon⁻¹ := by simpa only [heN] using ht.2
  have hL : IsCompact L := N.aOz hlo hhi
  have hLA : L ⊆ A := fun x hx => hNA ((N.bPx hlo hhi).mp hx).1
  let S := (K₀ ∪ B) ∪ L
  have hS : IsCompact S := (hK₀.union hB).union hL
  have hSA : S ⊆ A := union_subset
    (union_subset (adtK.trans subset_union_left) hBA) hLA
  have hKS : K ⊆ S := by
    rintro x ⟨hxA, hxP⟩
    rw [hAc] at hxA
    rcases hxA with aj8 | hxT
    · exact Or.inl (Or.inl (Or.inl aj8))
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
      rcases T.lE7 hT.dpc j.2 hxj with
        ⟨i, hi, hxi⟩ | ⟨aeH, hxneg⟩ | ⟨hnext, hxpos⟩
      · have dac : x ∈ slab i := by simpa only [slab, T.aaX i hi] using hxi
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, dac⟩))
      · have cQ3 : j.1 = 0 := by
          have hj := hbounds j.2
          simp only [hshape, ae6.active, mem_Icc] at aeH
          omega
        rw [cQ3, hT.bPP] at hxneg
        exact Or.inl (Or.inl (Or.inr (subset_closure hxneg)))
      · have bIF : j.1 = b := by
          have hj := hbounds j.2
          simp only [hshape, ae6.active, mem_Icc] at hnext
          omega
        rw [bIF] at hxpos
        have hle : (N.dD x).2 ≤ t := by
          by_contra h
          exact hxP ⟨hxpos.1, lt_of_not_ge h, hxpos.2.2⟩
        exact Or.inr ((N.bPx hlo hhi).mpr ⟨hxpos.1, hxpos.2.1.le, hle⟩)
  have bQc : K = S \ P := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨hKS hx, hx.2⟩
    · exact fun _ hx => ⟨hSA hx.1, hx.2⟩
  have hK : IsCompact K := by
    rw [bQc, Set.sdiff_eq]
    exact hS.inter_right (N.a5F t C.epsilon⁻¹).isClosed_compl
  have rWF : P ⊆ N.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹ :=
    fun _ hx => ⟨hx.1, ht.1.trans hx.2.1, hx.2.2⟩
  have aXo (j : ℤ) (hj : j ∈ T.shape.active) (hjb : j < b) :
      Disjoint (T.b9 j).carrier (closure P) := by
    apply rWE (T.b9 j).rO
    exact (bfI T h₄ j hj b hb hjb).mono_right rWF
  have lP : Disjoint C.vQ (closure P) := by
    by_cases aDA : b = 0
    · have hN : N = C.j9 := by simp only [N, aDA, hT.bPP]
      change Disjoint C.vQ (closure (N.region t C.epsilon⁻¹))
      rw [hN]
      exact mo C h₂ t ⟨by linarith [ht.1], ht.2⟩
    · have hbpos : 0 < b := by omega
      have adtL := kO C h₃ T 0 hT.bJc b hb hT.bPP hbpos
        ((hT.centers b hb hbpos).2)
      have adtM : Disjoint C.carrier (N.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) := by
        rw [disjoint_left]
        intro x hxC hxQ
        rcases C.b1R ▸ hxC with aj8 | arW
        · exact disjoint_left.mp adtL hxQ.1 aj8
        · have h := bfI T h₄ 0 hT.bJc b hb hbpos
          rw [hT.bPP] at h
          exact disjoint_left.mp h arW hxQ
      exact (rWE C.rO
        (adtM.mono_right rWF)).mono_left C.a3e
  have hlocal : A ∩ closure P ⊆ N.carrier := by
    rintro x ⟨hxA, an3⟩
    rw [hAc] at hxA
    rcases hxA with aj8 | hxT
    · exact (disjoint_left.mp lP aj8 an3).elim
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
      by_cases hjb : j.1 = b
      · simpa only [hjb] using hxj
      · exact (disjoint_left.mp (aXo j.1 j.2 (lt_of_le_of_ne (hbounds j.2).2 hjb))
          hxj an3).elim
  have hinterior : interior K = A \ closure P := by
    change interior (A \ P) = _
    rw [Set.sdiff_eq, interior_inter, hA.interior_eq, interior_compl]
    rfl
  have afW : frontier K =
      range (fun q : aZ => N.cO (q, t)) := by
    rw [frontier, hK.isClosed.closure_eq, hinterior]
    ext x
    constructor
    · rintro ⟨hxK, aga⟩
      have an3 : x ∈ closure P := by
        by_contra h
        exact aga ⟨hxK.1, h⟩
      have hxN := hlocal ⟨hxK.1, an3⟩
      have hge := ((kyt N ht.2 hxN).mp an3).1
      have hdom := (N.aa3 x hxN).2
      rw [heN] at hdom
      have hle : (N.dD x).2 ≤ t := by
        by_contra h
        exact hxK.2 ⟨hxN, lt_of_not_ge h, hdom.2⟩
      have heq := le_antisymm hle hge
      refine ⟨(N.dD x).1, ?_⟩
      have hz : ((N.dD x).1, t) = N.dD x :=
        Prod.ext rfl heq.symm
      change N.cO ((N.dD x).1, t) = x
      rw [hz, N.aif hxN]
    · rintro ⟨q, rfl⟩
      have hqt : (q, t) ∈ N.acG := by
        refine ⟨mem_univ _, ?_⟩
        rw [heN]
        exact ⟨by linarith [ht.1], ht.2⟩
      have hxN := N.acj hqt
      have an3 : N.cO (q, t) ∈ closure P := by
        apply (kyt N ht.2 hxN).mpr
        rw [N.aib hqt]
        exact ⟨le_rfl, ht.2.le⟩
      refine ⟨⟨hNA hxN, ?_⟩, fun hx => hx.2 an3⟩
      intro hxP
      have hlt := hxP.2.1
      rw [N.aib hqt] at hlt
      exact lt_irrefl t hlt
  have adtN : C.vQ ⊆ interior K := by
    intro x hx
    rw [hinterior]
    exact ⟨Or.inl (C.a3e hx), fun h => disjoint_left.mp lP hx h⟩
  let F (j : ℤ) := if j = b then N.region (-C.epsilon⁻¹) t else (T.b9 j).carrier
  let V := ⋃ j ∈ T.shape.active, F j
  have hF (j : ℤ) (_ : j ∈ T.shape.active) : IsConnected (F j) := by
    dsimp only [F]
    split_ifs
    · exact N.aXh (by rw [heN]) (by rw [heN]; exact ht.2.le)
        (by linarith [ht.1])
    · exact (T.b9 j).aNT
  have hV : IsConnected V := by
    apply IsConnected.biUnion_of_chain T.aBj T.shape.cIw hF
    intro j hj b53
    change j + 1 ∈ T.shape.active at b53
    change (F j ∩ F (j + 1)).Nonempty
    have cF6 : j ≠ b := by have h := hbounds b53; omega
    dsimp only [F]
    rw [if_neg cF6]
    by_cases hnext : j + 1 = b
    · rw [if_pos hnext]
      let q := (N.dD N.center).1
      let s := -(3 / 4 : ℝ) * C.epsilon⁻¹
      have hs : (q, s) ∈ N.acG := by
        refine ⟨mem_univ _, ?_⟩
        rw [heN]
        dsimp [s]
        constructor <;> linarith
      have hxneg : N.cO (q, s) ∈
          N.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) := by
        refine ⟨N.acj hs, ?_⟩
        rw [N.aib hs]
        dsimp [s]
        constructor <;> linarith
      have ajL := (T.aBY j hj b53).2
        (show N.cO (q, s) ∈ (T.b9 (j + 1)).region
          (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) by simpa only [hnext] using hxneg)
      exact ⟨N.cO (q, s), ajL, hxneg.1, hxneg.2.1,
        hxneg.2.2.trans (by linarith [ht.1])⟩
    · rw [if_neg hnext]
      exact T.aX5 j hj b53
  have hVeq : interior K = C.vQ ∪ V := by
    rw [hinterior]
    apply Subset.antisymm
    · rintro x ⟨hxA, hxP⟩
      rw [hAc] at hxA
      rcases hxA with aj8 | hxT
      · exact Or.inl aj8
      · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
        apply Or.inr
        apply mem_iUnion₂.mpr
        refine ⟨j.1, j.2, ?_⟩
        dsimp only [F]
        by_cases hjb : j.1 = b
        · rw [if_pos hjb]
          have hxN : x ∈ N.carrier := by simpa only [hjb] using hxj
          have hdom := (N.aa3 x hxN).2
          rw [heN] at hdom
          refine ⟨hxN, hdom.1, ?_⟩
          by_contra h
          exact hxP ((kyt N ht.2 hxN).mpr
            ⟨le_of_not_gt h, hdom.2.le⟩)
        · rwa [if_neg hjb]
    · rintro x (aj8 | hxV)
      · exact ⟨Or.inl (C.a3e aj8),
          fun h => disjoint_left.mp lP aj8 h⟩
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxV
        dsimp only [F] at hxj
        by_cases hjb : j = b
        · rw [if_pos hjb] at hxj
          exact ⟨hNA hxj.1, fun h => not_lt_of_ge
            ((kyt N ht.2 hxj.1).mp h).1 hxj.2.2⟩
        · rw [if_neg hjb] at hxj
          exact ⟨Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩), fun h =>
            disjoint_left.mp (aXo j hj (lt_of_le_of_ne (hbounds hj).2 hjb)) hxj h⟩
  have l2h : C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ⊆ V := by
    intro x hx
    apply mem_iUnion₂.mpr
    refine ⟨0, hT.bJc, ?_⟩
    dsimp only [F]
    by_cases aDA : b = 0
    · rw [if_pos aDA.symm]
      have hN : N = C.j9 := by simp only [N, aDA, hT.bPP]
      rw [hN]
      exact ⟨hx.1, hx.2.1, hx.2.2.trans (by linarith [ht.1])⟩
    · rw [if_neg (Ne.symm aDA), hT.bPP]
      exact hx.1
  have hcenter : C.tZ.center ∈ C.aa4 :=
    C.ar5.symm ▸ C.tZ.aay
  have rWG := C.boX hcenter
  have d8z : C.tZ.center ∈ closure V :=
    closure_mono l2h (C.aUy hcenter)
  have adtO : IsConnected (insert C.tZ.center V) :=
    hV.subset_closure (subset_insert _ _) (insert_subset d8z subset_closure)
  have hconn := C.jXF.union
    ⟨C.tZ.center, rWG, mem_insert _ _⟩ adtO
  rw [union_insert, Set.insert_eq_of_mem
    (show C.tZ.center ∈ C.vQ ∪ V from Or.inl rWG)] at hconn
  exact ⟨hK, sdiff_subset, hinterior, afW, adtN, hVeq.symm ▸ hconn⟩
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem adhN :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
        let L := epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (Rh Q : d9 g), Rh.epsilon = epsilon → Q.epsilon = epsilon →
          ∀ (f hN hR : aZ → ℝ),
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hN →
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hR →
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) →
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) →
            range (fun q : aZ => B.cO (q, 3 * L / 4)) =
              range (fun q : aZ => Rh.cO (q, f q)) →
            range (fun q : aZ => N.cO (q, hN q)) =
              range (fun q : aZ => Q.cO (q, 0)) →
            range (fun q : aZ => Rh.cO (q, hR q)) =
              range (fun q : aZ => Q.cO (q, -L / 4)) →
            let Sm : Set M := range (fun q => N.cO (q, hN q))
            let Sp : Set M := range (fun q : aZ =>
              B.cO (q, 3 * L / 4))
            let S2 : Set M := range (fun q : aZ => Q.cO (q, -L / 4))
            let bzy : Set M := N.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < hN z.1}
            let a27 : Set M := connectedComponentIn (U \ Sp)
              (B.cO ((B.dD B.center).1, 7 * L / 8))
            let K : Set M := U \ (bzy ∪ a27)
            ∃ eta : ℝ, 0 < eta ∧ eta < 1 / 8 ∧
              ∃ e : Fin 3 → OpenPartialHomeomorph e8 M,
                (∀ i : Fin 3, (e i).source = univ ×ˢ Ioo (-eta) (1 + eta)) ∧
                (∀ i : Fin 3,
                  ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
                  ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target) ∧
                e 0 '' (univ ×ˢ Icc (0 : ℝ) 1) = K ∧
                e 1 '' (univ ×ˢ Icc (0 : ℝ) 1) = Rh.cO ''
                  {z : e8 | f z.1 ≤ z.2 ∧ z.2 ≤ hR z.1} ∧
                e 2 '' (univ ×ˢ Icc (0 : ℝ) 1) =
                  Q.cO '' (univ ×ˢ Icc (-L / 4) 0) ∧
                range (fun q : aZ => e 0 (q, 0)) = Sm ∧
                range (fun q : aZ => e 1 (q, 0)) = Sp ∧
                range (fun q : aZ => e 2 (q, 0)) = S2 ∧
                (∀ i : Fin 3, range (fun q : aZ => e i (q, 1)) =
                  range (fun q : aZ => e (i + 1) (q, 0))) := by
  obtain ⟨oB, h0, hcap, cut⟩ := rQC.{u}
  refine ⟨oB, h0, hcap, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape hepsilon
  classical
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro Rh Q amY heQ f hN hR hf hhN hhR bf bN bR gSp gSm gS2
  let Sm : Set M := range (fun q => N.cO (q, hN q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, 3 * L / 4))
  let S2 : Set M := range (fun q : aZ => Q.cO (q, -L / 4))
  let bzy : Set M := N.cO '' {z | -L < z.2 ∧ z.2 < hN z.1}
  let a27 : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (bzy ∪ a27)
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have hL : 0 < L := inv_pos.mpr (heN ▸ N.epsilon_pos)
  obtain ⟨P, upper, beta, _, aam, hbounds, hPs, _, i58, noZ,
    no0, i59, _, j8⟩ := cut C hshape hepsilon
  obtain ⟨_, _, _, _, bkJ, _, _, bn3, _⟩ :=
    j8 hN hhN.continuous bN
  have i6a (q : aZ) : hN q < beta q := by
    linarith [(bN q).2, (hbounds q).2.1]
  obtain ⟨aeY, hd0, no1, no2⟩ :=
    OpenPartialHomeomorph.g04
      P.symm hN beta hhN aam i6a bkJ noZ i58
  have no3 (q : aZ) : f q < hR q := by
    linarith [(bf q).2, (bR q).1]
  have f8V : {z : e8 | f z.1 ≤ z.2 ∧ z.2 ≤ hR z.1} ⊆
      Rh.aMz.source := by
    intro z hz
    change z ∈ univ ×ˢ Ioo (-Rh.epsilon⁻¹) Rh.epsilon⁻¹
    rw [amY]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -L < z.2
      linarith [(bf z.1).1, hz.1]
    · change z.2 < L
      linarith [(bR z.1).2, hz.2]
  obtain ⟨awi, hd1, _, no4⟩ :=
    OpenPartialHomeomorph.g04
      Rh.aMz f hR hf hhR no3 f8V
      Rh.acz Rh.afX
  have no5 : {z : e8 | -L / 4 ≤ z.2 ∧ z.2 ≤ 0} ⊆
      Q.aMz.source := by
    intro z hz
    change z ∈ univ ×ˢ Ioo (-Q.epsilon⁻¹) Q.epsilon⁻¹
    rw [heQ]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -L < z.2
      linarith [hz.1]
    · change z.2 < L
      linarith [hz.2]
  obtain ⟨i6b, hd2, _, no6⟩ :=
    OpenPartialHomeomorph.g04
      Q.aMz (fun _ => -L / 4) (fun _ => 0)
      contMDiff_const contMDiff_const (fun _ => by linarith) no5
      Q.acz Q.afX
  let eta : ℝ := min aeY (min awi i6b)
  have jh : 0 < eta := lt_min hd0 (lt_min hd1 hd2)
  have aqQ : eta ≤ aeY := min_le_left _ _
  have a0o : eta ≤ awi := (min_le_right _ _).trans (min_le_left _ _)
  have feG : eta ≤ i6b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c0, hs0, hc0, e0I, _, cJJ, kq6, no7⟩ := no2 eta jh aqQ
  obtain ⟨c1, hs1, hc1, hci1, _, cJK, no8, no9⟩ := no4 eta jh a0o
  obtain ⟨c2, hs2, hc2, hci2, _, npa, npb, npc⟩ := no6 eta jh feG
  have b0T : c0 '' (univ ×ˢ Icc (0 : ℝ) 1) = K := cJJ.trans bn3
  have dKJ : c2 '' (univ ×ˢ Icc (0 : ℝ) 1) =
      Q.cO '' (univ ×ˢ Icc (-L / 4) 0) := by
    rw [npa]
    congr 1
    ext z
    simp
  have dKQ (q : aZ) : (q, hN q) ∈ N.acG := by
    change (q, hN q) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [heN]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -L < hN q
      linarith [(bN q).1]
    · change hN q < L
      linarith [(bN q).2]
  have cAd : range (fun q : aZ => c0 (q, 0)) = Sm := by
    rw [kq6]
    congr 1
    funext q
    exact (no0 (q, hN q) (dKQ q) (by
      change hN q ≤ -(3 * L / 4)
      linarith [(bN q).2])).2
  have i6c : Sp ⊆ P.source := by
    rintro x ⟨q, rfl⟩
    rw [hPs]
    apply mem_iUnion₂.mpr
    refine ⟨b, hb, B.acj ?_⟩
    change (q, 3 * L / 4) ∈ univ ×ˢ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹
    rw [heB]
    exact ⟨mem_univ _, by change -L < 3 * L / 4; linarith,
      by change 3 * L / 4 < L; linarith⟩
  have npd : range (fun q : aZ => c0 (q, 1)) = Sp := by
    rw [no7]
    apply Subset.antisymm
    · rintro x ⟨q, rfl⟩
      have hq : (q, beta q) ∈ P '' Sp := i59.symm ▸ mem_range_self q
      obtain ⟨y, hy, heq⟩ := hq
      change P.symm (q, beta q) ∈ Sp
      rw [← heq, P.left_inv (i6c hy)]
      exact hy
    · intro x hx
      have hq : P x ∈ range (fun q : aZ => (q, beta q)) :=
        i59 ▸ mem_image_of_mem P hx
      obtain ⟨q, hq⟩ := hq
      refine ⟨q, ?_⟩
      change P.symm (q, beta q) = x
      change (q, beta q) = P x at hq
      rw [hq, P.left_inv (i6c hx)]
  have cQR : range (fun q : aZ => c1 (q, 0)) = Sp := no8.trans gSp.symm
  have npe : range (fun q : aZ => c1 (q, 1)) = S2 := no9.trans gS2
  have e58 : range (fun q : aZ => c2 (q, 0)) = S2 := npb
  have npg : range (fun q : aZ => c2 (q, 1)) = Sm := npc.trans gSm.symm
  let e : Fin 3 → OpenPartialHomeomorph e8 M := ![c0, c1, c2]
  refine ⟨eta, jh, aqQ.trans_lt no1, e, ?_, ?_,
    b0T, cJK, dKJ, cAd, cQR, e58, ?_⟩
  · intro i
    fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2
  · intro i
    fin_cases i
    · exact ⟨hc0, e0I⟩
    · exact ⟨hc1, hci1⟩
    · exact ⟨hc2, hci2⟩
  · intro i
    fin_cases i
    · exact npd.trans cQR.symm
    · exact npe.trans e58.symm
    · exact npg.trans cAd.symm
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.adhM :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (Rh Q : d9 g), Rh.epsilon = epsilon →
          Q.epsilon = epsilon →
          Rh.center ∈ closure (B.region 0 L) → Rh.center ∉ U →
          ∀ (f hN hR : aZ → ℝ),
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) →
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) →
            Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4)) =
              Set.range (fun q : aZ =>
                Rh.cO (q, f q)) →
            Set.range (fun q : aZ =>
              N.cO (q, hN q)) =
              Set.range (fun q : aZ => Q.cO (q, 0)) →
            Set.range (fun q : aZ =>
              Rh.cO (q, hR q)) =
              Set.range (fun q : aZ => Q.cO (q, -L / 4)) →
            (∀ q : aZ,
              0 < N.scale * mvfderiv (𝓡 3)
                (fun x => (N.dD x).2) (Q.cO (q, 0))
                (Q.aMA (Q.cO (q, 0)))) →
            (∀ q : aZ,
              0 < Rh.scale * mvfderiv (𝓡 3)
                (fun x => (Rh.dD x).2)
                (Q.cO (q, -L / 4))
                (Q.aMA (Q.cO (q, -L / 4)))) →
            Disjoint
              (Rh.cO ''
                {z : e8 | f z.1 < z.2 ∧ z.2 < hR z.1})
              (Set.range (fun q : aZ => N.cO (q, hN q))) ∧
            Disjoint
              (Q.cO '' (Set.univ ×ˢ Set.Icc (-L / 4) 0))
              (Set.range (fun q : aZ =>
                B.cO (q, 3 * L / 4))) := by
  obtain ⟨ej, hjpos, gfO, hj⟩ :=
    aaz.gfP.{u}
  obtain ⟨el, bsA, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ep, hppos, _, cxx⟩ := d9.gfQ.{u}
  obtain ⟨eo, ggi, _, aAg⟩ :=
    d9.e56.{u} (η := (1 / 1000 : ℝ))
      (by constructor <;> norm_num)
  refine ⟨min ej (min el (min ep eo)),
    lt_min hjpos (lt_min bsA (lt_min hppos ggi)), (min_le_left _ _).trans gfO, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon a b hshape
  classical
  rcases le_min_iff.mp hepsilon with ⟨hej, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hel, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hep, heo⟩
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let height (A : d9 g) (x : M) : ℝ := (A.dD x).2
  let cross (A D : d9 g) (x : M) : ℝ := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (A.aMA x)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  dsimp only
  intro Rh Q amY heQ hy hout f hN hR hf hhN hhR r7 hSm hS2 nph i6d
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have aqp : 0 < epsilon := heN ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have small (A : d9 g) (heA : A.epsilon = epsilon)
      {e : ℝ} (he : epsilon ≤ e) : A.epsilon ≤ e := by rw [heA]; exact he
  have interval (A : d9 g) (heA : A.epsilon = epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [heA] using hs
  have dom (A : d9 g) (heA : A.epsilon = epsilon)
      {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-L) L) :
      (q, s) ∈ A.acG := ⟨mem_univ _, interval A heA hs⟩
  have ekO (A : d9 g) (heA : A.epsilon = epsilon)
      (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-L) L) :
      height A (A.cO (q, s)) = s :=
    congrArg Prod.snd (A.aon (q, s) (interval A heA hs))
  have avs (q : aZ) : f q ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hf q).1], by linarith only [hL, (hf q).2]⟩
  have i6e (q : aZ) : hN q ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hhN q).1], by linarith only [hL, (hhN q).2]⟩
  have e6p (q : aZ) : hR q ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hhR q).1], by linarith only [hL, (hhR q).2]⟩
  have hzero : (0 : ℝ) ∈ Ioo (-L) L := ⟨neg_lt_zero.mpr hL, hL⟩
  have aiw : -L / 4 ∈ Ioo (-L) L :=
    ⟨by linarith only [hL], by linarith only [hL]⟩
  have cNh (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
      ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧ 0 < sigma * cross A D x := by
    obtain ⟨sigma, oO, hc⟩ := aAg A D (small A heA heo) (small D heD heo)
      {A.dD x} isPreconnected_singleton (by
        intro z hz
        rw [mem_singleton_iff.mp hz]
        refine ⟨A.aa3 x hxA, ?_⟩
        change A.cO (A.dD x) ∈ D.carrier
        rw [A.an7 hxA]
        exact hxD)
    have h := hc (A.dD x) (mem_singleton _)
    rw [A.an7 hxA] at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [(abs_lt.mp hh).2]⟩
  have ggj {sigma v : ℝ} (oO : sigma = 1 ∨ sigma = -1)
      (hv : 0 < v) (hsv : 0 < sigma * v) : sigma = 1 := by
    rcases oO with rfl | rfl
    · rfl
    · norm_num at hsv
      linarith only [hv, hsv]
  have i6f (A : d9 g) {x : M} (hx : x ∈ A.carrier) :
      0 < cross A A x := by
    dsimp only [cross]
    rw [A.ePq hx]
    exact zero_lt_one
  let line (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) := cNg A D (small A heA hel) (heD.trans heA.symm)
  have fuo : ∀ q : aZ, 7 * L / 10 < F (B.cO (q, 3 * L / 4)) :=
    (hj C hej a b hshape Rh amY hy hout f hf r7).1
  have e57 (q : aZ) : 7 * L / 10 < F (Rh.cO (q, f q)) := by
    have hm : Rh.cO (q, f q) ∈
        range (fun p : aZ => B.cO (p, 3 * L / 4)) := by
      rw [r7]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hm
    rw [← hp]
    exact fuo p
  have hclosed :
      Disjoint (Q.cO '' (univ ×ˢ Icc (-L / 4) 0))
        (range (fun q : aZ => B.cO (q, 3 * L / 4))) := by
    apply disjoint_left.mpr
    rintro x ⟨⟨q, s⟩, ⟨_, bkN, btx⟩, rfl⟩ cXr
    have hs : s ∈ Ioo (-L) L :=
      ⟨by linarith only [hL, bkN], by linarith only [hL, btx]⟩
    have hxQ : Q.cO (q, s) ∈ Q.carrier := Q.acj (dom Q heQ hs)
    have npi : Q.cO (q, s) ∈
        range (fun p : aZ => Rh.cO (p, f p)) := by
      rw [← r7]
      exact cXr
    obtain ⟨p, hp⟩ := npi
    have b3W : Q.cO (q, s) ∈ Rh.carrier := by
      rw [← hp]
      exact Rh.acj (dom Rh amY (avs p))
    have hv : -(3 * L / 10) < height Rh (Q.cO (q, s)) ∧
        height Rh (Q.cO (q, s)) < -(L / 5) := by
      rw [← hp, ekO Rh amY p (avs p)]
      exact hf p
    obtain ⟨sigma, oO, hsig⟩ := cNh Q Rh heQ amY _ hxQ b3W
    have w8 := line Q Rh heQ amY q s (-L / 4) sigma (-(14 * L / 25)) (3 * L / 50)
      (interval Q heQ hs) (interval Q heQ aiw) oO b3W hsig
      (by rw [amY]; change -L < _; linarith only [hL])
      (by rw [amY]; change _ < L; linarith only [hL]) (by
        intro t ht
        rw [uIcc_of_ge bkN] at ht
        change -(14 * L / 25) ≤ height Rh (Q.cO (q, s)) +
            sigma * (t - s) - (1 / 100 : ℝ) * |t - s| ∧
          height Rh (Q.cO (q, s)) + sigma * (t - s) +
            (1 / 100 : ℝ) * |t - s| ≤ 3 * L / 50
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
        rcases oO with heq | heq <;> rw [heq] <;>
          constructor <;> linarith only [hL, hv.1, hv.2, ht.1, ht.2, bkN, btx])
    have j6 := w8 (-L / 4) right_mem_uIcc
    have npj : sigma = 1 := ggj oO (i6d q) j6.2.2.2
    have zL := j6.2.2.1
    change |height Rh (Q.cO (q, -L / 4)) -
      height Rh (Q.cO (q, s)) - sigma * (-L / 4 - s)| ≤
        (1 / 100 : ℝ) * |-L / 4 - s| at zL
    rw [npj, one_mul, abs_of_nonpos (by linarith only [bkN] : -L / 4 - s ≤ 0)] at zL
    have jDe : Q.cO (q, -L / 4) ∈
        range (fun p : aZ => Rh.cO (p, hR p)) := by
      rw [hS2]
      exact mem_range_self q
    obtain ⟨p', hp'⟩ := jDe
    have gGG : -(L / 5) < height Rh (Q.cO (q, -L / 4)) := by
      rw [← hp', ekO Rh amY p' (e6p p')]
      exact (hhR p').1
    linarith only [gGG, hv.2, bkN, (abs_le.mp zL).2]
  refine ⟨?_, hclosed⟩
  apply disjoint_left.mpr
  rintro x ⟨⟨q, r⟩, hz, rfl⟩ i6g
  change f q < r ∧ r < hR q at hz
  have hr : r ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hf q).1, hz.1],
      by linarith only [hL, (hhR q).2, hz.2]⟩
  have b3W : Rh.cO (q, r) ∈ Rh.carrier :=
    Rh.acj (dom Rh amY hr)
  have npk : Rh.cO (q, r) ∈
      range (fun p : aZ => Q.cO (p, 0)) := by
    rw [← hSm]
    exact i6g
  obtain ⟨p, hp⟩ := i6g
  have hxN : Rh.cO (q, r) ∈ N.carrier := by
    rw [← hp]
    exact N.acj (dom N heN (i6e p))
  have hv : -(9 * L / 10) < height N (Rh.cO (q, r)) ∧
      height N (Rh.cO (q, r)) < -(4 * L / 5) := by
    rw [← hp, ekO N heN p (i6e p)]
    exact hhN p
  obtain ⟨p0, hp0⟩ := npk
  have hxQ : Rh.cO (q, r) ∈ Q.carrier := by
    rw [← hp0]
    exact Q.acj (dom Q heQ hzero)
  have hQx : height Q (Rh.cO (q, r)) = 0 := by
    rw [← hp0]
    exact ekO Q heQ p0 hzero
  have hRN : 0 < cross Rh N (Rh.cO (q, r)) := by
    obtain ⟨sigma, oO, hsig⟩ := cNh Rh N amY heN _ b3W hxN
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hsig
    · have w8 := line Rh N amY heN q r (f q) (-1) (-(9 * L / 10)) (47 * L / 100)
        (interval Rh amY hr) (interval Rh amY (avs q)) (Or.inr rfl) hxN hsig
        (by rw [heN]; change -L < _; linarith only [hL])
        (by rw [heN]; change _ < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_ge hz.1.le] at ht
          change -(9 * L / 10) ≤ height N (Rh.cO (q, r)) +
              (-1) * (t - r) - (1 / 100 : ℝ) * |t - r| ∧
            height N (Rh.cO (q, r)) + (-1) * (t - r) +
              (1 / 100 : ℝ) * |t - r| ≤ 47 * L / 100
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          constructor <;>
            linarith only [hL, hv.1, hv.2, (hf q).1, (hhR q).2, hz.2, ht.1, ht.2])
      have j6 := w8 (f q) right_mem_uIcc
      have tW := e57 q
      simp only [F, if_pos j6.1] at tW
      linarith only [tW, j6.2.1.2, hL]
  have hQN : 0 < cross Q N (Rh.cO (q, r)) := by
    rw [← hp0]
    exact nph p0
  have hNQ := (cxx Q Q N (small Q heQ hep) (small Q heQ hep)
    (small N heN hep) _ hxQ hxQ hxN (i6f Q hxQ) hQN).2
  have hRQ := (cxx Rh N Q (small Rh amY hep) (small N heN hep)
    (small Q heQ hep) _ b3W hxN hxQ hRN hNQ).1
  have c6m : Rh.cO (q, hR q) ∈ Rh.carrier :=
    Rh.acj (dom Rh amY (e6p q))
  have npl : Rh.cO (q, hR q) ∈
      range (fun p : aZ => Q.cO (p, -L / 4)) := by
    rw [← hS2]
    exact mem_range_self q
  obtain ⟨p1, hp1⟩ := npl
  have hyQ : Rh.cO (q, hR q) ∈ Q.carrier := by
    rw [← hp1]
    exact Q.acj (dom Q heQ aiw)
  have hQy : height Q (Rh.cO (q, hR q)) = -L / 4 := by
    rw [← hp1]
    exact ekO Q heQ p1 aiw
  have npn : 0 < cross Q Rh (Rh.cO (q, hR q)) := by
    rw [← hp1]
    exact i6d p1
  have npo := (cxx Q Q Rh (small Q heQ hep) (small Q heQ hep)
    (small Rh amY hep) _ hyQ hyQ c6m (i6f Q hyQ) npn).2
  let m := (r + hR q) / 2
  have hrm : r < m := by dsimp only [m]; linarith only [hz.2]
  have hmh : m < hR q := by dsimp only [m]; linarith only [hz.2]
  have hm : m ∈ Ioo (-L) L := ⟨hr.1.trans hrm, hmh.trans (e6p q).2⟩
  have hup := line Rh Q amY heQ q r m 1 0 (16 * L / 25)
    (interval Rh amY hr) (interval Rh amY hm) (Or.inl rfl) hxQ
    (by simpa only [one_mul] using hRQ)
    (by rw [heQ]; change -L < 0; exact neg_lt_zero.mpr hL)
    (by rw [heQ]; change _ < L; linarith only [hL]) (by
      intro t ht
      rw [uIcc_of_le hrm.le] at ht
      change 0 ≤ height Q (Rh.cO (q, r)) + 1 * (t - r) -
          (1 / 100 : ℝ) * |t - r| ∧
        height Q (Rh.cO (q, r)) + 1 * (t - r) +
          (1 / 100 : ℝ) * |t - r| ≤ 16 * L / 25
      rw [hQx, one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      dsimp only [m] at ht
      constructor <;> linarith only [hL, (hf q).1, hz.1, (hhR q).2, ht.1, ht.2])
  have hdown := line Rh Q amY heQ q (hR q) m 1 (-(9 * L / 10)) (-L / 4)
    (interval Rh amY (e6p q)) (interval Rh amY hm) (Or.inl rfl) hyQ
    (by simpa only [one_mul] using npo)
    (by rw [heQ]; change -L < _; linarith only [hL])
    (by rw [heQ]; change _ < L; linarith only [hL]) (by
      intro t ht
      rw [uIcc_of_ge hmh.le] at ht
      change -(9 * L / 10) ≤ height Q (Rh.cO (q, hR q)) +
          1 * (t - hR q) - (1 / 100 : ℝ) * |t - hR q| ∧
        height Q (Rh.cO (q, hR q)) + 1 * (t - hR q) +
          (1 / 100 : ℝ) * |t - hR q| ≤ -L / 4
      rw [hQy, one_mul, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      dsimp only [m] at ht
      constructor <;> linarith only [hL, (hf q).1, hz.1, (hhR q).2, ht.1, ht.2])
  have ggk := (hup m right_mem_uIcc).2.2.1
  change |height Q (Rh.cO (q, m)) -
    height Q (Rh.cO (q, r)) - 1 * (m - r)| ≤
      (1 / 100 : ℝ) * |m - r| at ggk
  rw [hQx, sub_zero, one_mul, abs_of_nonneg (sub_nonneg.mpr hrm.le)] at ggk
  have ggl := (hdown m right_mem_uIcc).2.2.1
  change |height Q (Rh.cO (q, m)) -
    height Q (Rh.cO (q, hR q)) - 1 * (m - hR q)| ≤
      (1 / 100 : ℝ) * |m - hR q| at ggl
  rw [hQy, one_mul, abs_of_nonpos (sub_nonpos.mpr hmh.le)] at ggl
  linarith only [hL, hrm, hmh, (abs_le.mp ggk).1, (abs_le.mp ggl).2]
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.rOS :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      H.X = Set.univ →
      ∀ (N : d9 g), N ∈ H.vP → N.bAz →
        let L := H.epsilon⁻¹
        let q0 := (N.dD N.center).1
        ∃ (b : ℕ) (C : aaz g H.epsilon)
          (R P Q : d9 g),
          let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
          C.shape = ae6.finite 0 (b : ℤ) ∧
          C.axq = H.vP ∧ C.b9 0 = N ∧
          (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
            closure ((C.b9 i).region (L / 2) L) ⊆
                (C.b9 (i + 1)).carrier ∧
              closure ((C.b9 (i + 1)).region (-L) (-L / 2)) ⊆
                (C.b9 i).carrier) ∧
          (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
            i < j → (C.b9 j).center ∉ (C.b9 i).carrier) ∧
          (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
            (C.b9 (i + 1)).center ∈
              closure ((C.b9 i).region 0 L)) ∧
          R ∈ H.vP ∧ R.epsilon = H.epsilon ∧
          R.center ∈ frontier U ∧ R.center ∉ U ∧
          R.center ∈ closure ((C.b9 (b : ℤ)).region 0 L) ∧
          (∀ c ∈ Set.Ioo (-L) 0,
            ¬ Disjoint R.carrier (N.region (-L) c)) ∧
          P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧
          Q.epsilon = H.epsilon ∧
          Q.center = N.cO (q0, -(17 * L / 20)) ∧
          (U ∪ R.carrier) ∪ Q.carrier = Set.univ ∧
          IsCompact (Set.univ : Set M) := by
  obtain ⟨ep, hppos, edf, adih⟩ :=
    axp.adh7.{u}
  obtain ⟨er, hrpos, _, adii⟩ :=
    axp.adhS.{u}
  refine ⟨min ep er, lt_min hppos hrpos, (min_le_left _ _).trans edf, ?_⟩
  intro M _ _ _ _ _ _ g H cQ oL N hN nqG
  classical
  dsimp only
  let L : ℝ := H.epsilon⁻¹
  let q0 : aZ := (N.dD N.center).1
  have byk : N.epsilon = H.epsilon := H.aR8 N hN
  obtain ⟨γ, _F, _hFfinite, _hFsource, hγ, _hFcover⟩ :=
    H.adgZ oL N hN nqG q0
  let γH : Path (N.cO (q0, -L / 2))
      (N.cO (q0, L / 2)) :=
    γ.cast (by rw [byk]) (by rw [byk])
  have hγH : ∀ t, γH t ∉ N.lK := by
    intro t
    change γ t ∉ N.lK
    exact (hγ t).2
  obtain ⟨b, C, R, hshape, hsource, hstart, aG2, _hcenters,
    ddr, bcq, bAm, ekH, _hRpath, adik,
    cjI, dBO, rTs⟩ :=
    adih H (cQ.trans (min_le_left _ _)) oL N hN q0 γH hγH
  have aqe : ∀ c ∈ Ioo (-L) 0,
      ¬ Disjoint R.carrier ((C.b9 0).region (-L) c) := by
    simpa only [hstart] using rTs
  obtain ⟨P, Q, hP, hQP, i6W, bTi, adil, hcompact⟩ :=
    adii H (cQ.trans (min_le_right _ _)) oL C 0 (b : ℤ)
      hshape R ekH dBO cjI aqe
  refine ⟨b, C, R, P, Q, hshape, hsource, hstart, aG2,
    ddr, bcq, bAm, ekH, adik, cjI,
    dBO, rTs, hP, hQP, i6W, ?_, adil, hcompact⟩
  simpa only [hstart] using bTi
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac89 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g),
      C0.epsilon ≤ oB → C1.epsilon = C0.epsilon →
      (¬ (C0.carrier \ C0.j9.region
        (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core)) →
      ∀ (V : Set M), IsPreconnected V → C0.carrier ⊆ V →
      ∀ y : M, y ∈ C1.core → y ∉ V →
      let W := V ∪ C1.carrier
      (W = C0.carrier ∪ C1.carrier ∧ IsCompact W ∧ IsClopen W ∧
        IsConnected W ∧ ∃ z : M, W = connectedComponent z) ∨
      Disjoint C0.vQ C1.vQ := by
  obtain ⟨oB, hpos, hcap, r7⟩ :=
    nJ.i5h.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 cQ hepsilon hno V hV fzG y hy hyV
  classical
  by_cases hdisjoint : Disjoint C0.vQ C1.vQ
  · exact Or.inr hdisjoint
  apply Or.inl
  obtain ⟨p, hp0, hp1⟩ := Set.not_disjoint_iff.mp hdisjoint
  have hpC : p ∈ C0.carrier := by
    rw [C0.al8] at hp0
    exact hp0.1
  have a4g : p ∈ closure C1.core := C1.g0T.symm ▸ hp1
  obtain ⟨x, hxC, aj8⟩ := mem_closure_iff.mp a4g C0.carrier C0.rO hpC
  have hL : 0 < C0.epsilon⁻¹ := inv_pos.mpr C0.epsilon_pos
  have hL1 : 0 < C1.epsilon⁻¹ := inv_pos.mpr C1.epsilon_pos
  obtain ⟨R, hR, heR, _, _, chT, _⟩ := C1.i5A
  obtain ⟨gfY, _⟩ := C1.fzF R hR chT
    (fun _ => 0) continuous_const (fun _ => ⟨le_rfl, hL1⟩)
  have nnX : R.cO ''
      {z : e8 | -C1.epsilon⁻¹ < z.2 ∧ z.2 < 0} ⊆ C1.core := by
    rintro w ⟨z, hz, rfl⟩
    have hzs : z ∈ R.acG := by
      refine ⟨mem_univ _, ?_⟩
      simpa only [heR] using
        (show z.2 ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹ from
          ⟨hz.1, hz.2.trans hL1⟩)
    have bpT : R.cO z ∈ R.region (-C1.epsilon⁻¹) 0 := by
      refine ⟨R.acj hzs, ?_⟩
      rw [R.aib hzs]
      exact hz
    exact (chT.symm ▸ bpT).2
  have adaZ : IsPreconnected C1.core := by
    rw [union_eq_left.mpr nnX] at gfY
    rw [gfY]
    exact isPreconnected_connectedComponentIn
  have ada0 : (C1.core ∩ frontier C0.carrier).Nonempty := by
    by_contra hempty
    have hsub : C1.core ⊆ C0.carrier := by
      apply adaZ.subset_of_closure_inter_subset C0.rO
        ⟨x, aj8, hxC⟩
      intro z hz
      by_contra byN
      apply hempty
      refine ⟨z, hz.2, ?_⟩
      rw [C0.rO.frontier_eq]
      exact ⟨hz.1, byN⟩
    exact hyV (fzG (hsub hy))
  obtain ⟨y0, hy0, kwP⟩ := ada0
  have kwz : y0 ∉ C0.carrier := by
    rw [C0.rO.frontier_eq] at kwP
    exact kwP.2
  have ada1 : y0 ∈ closure C0.carrier := frontier_subset_closure kwP
  have ada2 : y0 ∈ closure (C0.j9.region 0 C0.epsilon⁻¹) :=
    (C0.bNQ
      (show (0 : ℝ) ∈ Ioo (-C0.epsilon⁻¹) C0.epsilon⁻¹ from
        ⟨neg_lt_zero.mpr hL, hL⟩)).2.2.2.2.2.2 kwP
  have nZ : (C0.carrier ∩ C1.aa4).Nonempty := by
    by_contra hnone
    have kO : Disjoint C0.carrier C1.aa4 := by
      apply disjoint_left.mpr
      intro z hzC hzS
      exact hnone ⟨z, hzC, hzS⟩
    have hsub := C1.kwA
      C0.ekD.isPreconnected kO ⟨y0, ada1, hy0⟩
    exact hno (fun z hz => hsub hz.1)
  have af9 {i : ℤ} (hi : i ∈ (ae6.finite 0 0).active)
      (hi1 : i + 1 ∈ (ae6.finite 0 0).active) : False := by
    change 0 ≤ i ∧ i ≤ 0 at hi
    change 0 ≤ i + 1 ∧ i + 1 ≤ 0 at hi1
    omega
  let D : aaz g C0.epsilon := {
    shape := .finite 0 0
    b9 := fun _ => C0.j9
    axq := {C0.j9}
    selected := by
      intro _ _
      refine ⟨C0.j9, mem_singleton _, rfl, rfl, rfl, rfl, rfl,
        1, Or.inl rfl, ?_⟩
      intro z _
      simp only [one_mul]
    aBj := ⟨0, le_rfl, le_rfl⟩
    aaX := fun _ _ => C0.afa
    boJ := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    aX5 := fun _ hi hi1 => (af9 hi hi1).elim
    aBY := fun _ hi hi1 => (af9 hi hi1).elim
    aGi := fun _ hi hi1 => (af9 hi hi1).elim
    bcp := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    bkI := fun _ hi hi1 => (af9 hi hi1).elim }
  let e6f : TopologicalSpace.Opens M :=
    ⟨C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier),
      C0.rO.union
        (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
  have gfX : (e6f : Set M) = C0.carrier := by
    apply union_eq_left.mpr
    intro z hz
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hz
    exact C0.aoh hi
  have rQc : y0 ∉ (e6f : Set M) := by simpa only [gfX] using kwz
  have nnV : ((e6f : Set M) ∩ C1.aa4).Nonempty := by
    simpa only [gfX] using nZ
  obtain ⟨d, _, _, ada3, R1, f, N, s, hR1, _, _, _, nnW, _,
      hf, avs, hs, oW, hSV, _⟩ :=
    r7 C0 C1 D cQ hepsilon rfl rfl
      (fun _ _ => C0.kwn)
      (by
        intro i hi hi0
        change 0 ≤ i ∧ i ≤ 0 at hi
        omega)
      (fun _ hi hi1 => (af9 hi hi1).elim)
      hno y0 hy0 ada2 rQc nnV
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcompact, hclopen, hconnected, xO⟩ :=
    C0.g0O C1 e6f d.toHomeomorph
      R1 hR1 nnW f hf.continuous avs N s hs oW hSV
      y0 hy0 ada3 rQc
  rw [gfX] at hcompact hclopen hconnected xO
  have asj : V ⊆ C0.carrier ∪ C1.carrier := by
    obtain ⟨z, hz⟩ := C0.aA1
    have hzC := C0.cdJ hz
    exact hV.subset_isClopen hclopen ⟨z, fzG hzC, Or.inl hzC⟩
  have aTi : V ∪ C1.carrier = C0.carrier ∪ C1.carrier := by
    apply Subset.antisymm
    · exact union_subset asj subset_union_right
    · exact union_subset_union_left _ fzG
  change V ∪ C1.carrier = C0.carrier ∪ C1.carrier ∧
    IsCompact (V ∪ C1.carrier) ∧ IsClopen (V ∪ C1.carrier) ∧
    IsConnected (V ∪ C1.carrier) ∧
    ∃ z : M, V ∪ C1.carrier = connectedComponent z
  rw [aTi]
  exact ⟨rfl, hcompact, hclopen, hconnected, _, xO⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac9V :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g) (D : aaz g C0.epsilon)
        {b : ℤ},
      C0.epsilon ≤ oB → C1.epsilon = C0.epsilon →
      D.shape = ae6.finite 0 b → D.b9 0 = C0.j9 →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      (∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C0.carrier) →
      (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
            (D.b9 (i + 1)).carrier ∧
          closure ((D.b9 (i + 1)).region
              (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) →
      (¬ (C0.carrier \ C0.j9.region
        (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core)) →
      ∀ K : aKh g,
      K.cap = C0 →
      K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier) →
      Disjoint C0.vQ C1.vQ →
      ∀ y : M, y ∈ C1.core →
      y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) →
      y ∉ K.carrier → (K.carrier ∩ C1.aa4).Nonempty →
      ∃ (side : Bool) (t a0 a1 : ℝ),
        t ∈ Ioo (-C0.epsilon⁻¹) 0 ∧
        a0 ∈ Ioo (0 : ℝ) 1 ∧ a1 ∈ Ioo (0 : ℝ) 1 ∧
        K.iG.cylinder.tail side a0 ⊆
          C0.j9.region (-C0.epsilon⁻¹) t ∧
        K.iG.cylinder.tail (!side) a1 ⊆ C1.carrier ∧
        Nonempty (baL C0 K.iG side) := by
  obtain ⟨oB, hpos, hcap, r7⟩ :=
    nJ.i5h.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 D b cQ hepsilon hshape hstart hsep
    akf aG2 hno K bVq hKU bgX y aMC a3k aoF nZ
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qc ℝ (Fin 3)) M
  let L := C0.epsilon⁻¹
  let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  let V : Set M := C0.carrier ∪ U
  let T := K.iG.cylinder
  have hL : 0 < L := inv_pos.mpr C0.epsilon_pos
  have hnonneg : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    exact hi.1.trans hi.2
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, hnonneg⟩
  have hb : b ∈ D.shape.active := by
    rw [hshape]
    exact ⟨hnonneg, le_rfl⟩
  have fO : ∀ i ∈ D.shape.active, (0 : ℤ) ≤ i := by
    intro i hi
    rw [hshape] at hi
    exact hi.1
  have hNU : C0.j9.carrier ⊆ U := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨0, hzero, by simpa only [hstart] using hx⟩
  have kVM : (D.b9 b).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have hinter : C0.carrier ∩ U = C0.j9.carrier :=
    C0.i5i D hzero fO hstart akf
  have iXw : C0.vQ ⊆ C0.carrier := by
    rw [C0.al8]
    exact sdiff_subset
  have fWw : Disjoint C0.vQ U := by
    apply disjoint_left.mpr
    intro x egY hxU
    rw [C0.al8] at egY
    apply egY.2
    rw [← hinter]
    exact ⟨egY.1, hxU⟩
  have hVU : V \ U = C0.vQ := by
    ext x
    constructor
    · rintro ⟨hxC | hxU, atQ⟩
      · rw [C0.al8]
        exact ⟨hxC, fun hxN => atQ (hNU hxN)⟩
      · exact False.elim (atQ hxU)
    · intro hx
      exact ⟨Or.inl (iXw hx), fun hxU => disjoint_left.mp fWw hx hxU⟩
  have bXU : K.carrier = V := by
    simpa only [V, U, bVq, hKU] using K.aCZ_union
  have eE9 : y ∉ V := fun hy => aoF (bXU.symm ▸ hy)
  have fq : (V ∩ C1.aa4).Nonempty := by
    simpa only [bXU] using nZ
  obtain ⟨_, _, _, _, R, f, N, s, hR, _, _, hRs, chT, _, hf, avs,
    _, oW, hSV, hcases⟩ :=
    r7 C0 C1 D cQ hepsilon hshape hstart hsep akf aG2 hno
      y aMC a3k eE9 fq
  let S := range (fun q : aZ => R.cO (q, f q))
  let dKL := connectedComponentIn Sᶜ
    (R.cO ((R.dD R.center).1, -C1.epsilon⁻¹ / 2))
  change S ⊆ V at hSV
  obtain ⟨kH, rPM, noe, rPN, _, _, _, _, nog, _⟩ :=
    C1.fzF R hR chT f hf.continuous avs
  change C1.core ∪ R.cO ''
      {z : e8 | -C1.epsilon⁻¹ < z.2 ∧ z.2 < f z.1} = dKL at kH
  change closure dKL = C1.vQ ∪ R.cO ''
      {z : e8 | 0 ≤ z.2 ∧ z.2 ≤ f z.1} at rPM
  change IsCompact (closure dKL) at noe
  change closure dKL ⊆ C1.carrier at rPN
  change frontier dKL = S at nog
  have aNE : IsClosed S := by rw [← nog]; exact isClosed_frontier
  have rPO : IsOpen dKL := aNE.isOpen_compl.connectedComponentIn
  have ac9W : Qi (frontier dKL) :=
    noe.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have rPP : C1.core ⊆ dKL := by
    intro x hx
    rw [← kH]
    exact Or.inl hx
  have ac9X : C1.core ⊆ C1.vQ := by
    rw [C1.ar6]
    exact interior_subset
  have rPQ : C1.aa4 ⊆ C1.vQ := by
    rw [← C1.aFw]
    exact C1.aCB.isClosed.frontier_subset
  have dTV : S ⊆ U ∧ Disjoint C0.vQ (closure dKL) := by
    rcases hcases with kL | aIE
    · obtain ⟨_, _, _, hfzero⟩ := kL
      have fxS : S = C1.aa4 := by
        simpa only [S, hfzero] using R.cRx.trans hRs
      have ac9Y : closure dKL = C1.vQ := by
        rw [rPM]
        apply union_eq_left.mpr
        rintro x ⟨⟨q, r⟩, hz, rfl⟩
        have bxh : r ≤ 0 := by simpa only [hfzero] using hz.2
        have bBO : r = 0 := le_antisymm bxh hz.1
        subst r
        apply rPQ
        rw [← hRs, ← R.cRx]
        exact ⟨q, rfl⟩
      refine ⟨?_, by simpa only [ac9Y] using bgX⟩
      intro x hxS
      by_contra hxU
      have hx0 : x ∈ C0.vQ := hVU ▸ ⟨hSV hxS, hxU⟩
      exact disjoint_left.mp bgX hx0 (rPQ (fxS ▸ hxS))
    · obtain ⟨_, _, _, _, _, _, _, hN, hs, _, _⟩ := aIE
      have ht : 3 * L / 4 ∈ Ioo (L / 2) L := by
        constructor <;> linarith only [hL]
      have e6g : 3 * L / 4 ∈ Ioo (-L) L := by
        constructor <;> linarith only [hL]
      have kwG :
          range (fun q : aZ => (D.b9 b).cO (q, 3 * L / 4)) =
            S := by
        simpa only [hN, hs, L, S] using oW.symm
      have hSU : S ⊆ U := by
        rw [← kwG]
        rintro x ⟨q, rfl⟩
        apply kVM
        apply (D.b9 b).acj
        refine ⟨mem_univ _, ?_⟩
        simpa only [D.aaX b hb] using e6g
      let q := ((D.b9 b).dD (D.b9 b).center).1
      let rPR := connectedComponentIn Sᶜ
        ((D.b9 b).cO (q, (3 * L / 4 - L) / 2))
      let a8B := connectedComponentIn Sᶜ
        ((D.b9 b).cO (q, (3 * L / 4 + L) / 2))
      let K0 := C0.carrier \ C0.j9.region (L / 2) L
      obtain ⟨abH, mo, _, _⟩ :=
        C0.ac9Z C1 D hshape hstart
          hsep ht R hR chT f hf.continuous avs kwG y aMC a3k eE9
      change K0 ⊆ connectedComponentIn
        (range (fun v : aZ => (D.b9 b).cO (v, 3 * L / 4)))ᶜ
          ((D.b9 b).cO (q, (3 * L / 4 - L) / 2)) at abH
      change C1.vQ ⊆ closure (connectedComponentIn
        (range (fun v : aZ => (D.b9 b).cO (v, 3 * L / 4)))ᶜ
          ((D.b9 b).cO (q, (3 * L / 4 + L) / 2))) at mo
      rw [kwG] at abH mo
      have gf0 : K0 ⊆ rPR := abH
      have kwH : C1.vQ ⊆ closure a8B := mo
      obtain ⟨w, noh, hwB⟩ := mem_closure_iff.mp (kwH (ac9X aMC))
        dKL rPO (rPP aMC)
      have hAB : dKL = a8B :=
        (connectedComponentIn_eq noh).trans (connectedComponentIn_eq hwB).symm
      obtain ⟨H, _, hH, _, _, aqt, _⟩ :=
        D.fgI hsep
      obtain ⟨aH8, aUp, _⟩ := aqt b hb (3 * L / 4) e6g
      change connectedComponentIn
        (range (fun v : aZ => (D.b9 b).cO (v, 3 * L / 4)))ᶜ
          ((D.b9 b).cO (q, (3 * L / 4 - L) / 2)) =
            connectedComponent (D.b9 b).center ∩ (H b) ⁻¹' Iio (3 * L / 4) at aH8
      change connectedComponentIn
        (range (fun v : aZ => (D.b9 b).cO (v, 3 * L / 4)))ᶜ
          ((D.b9 b).cO (q, (3 * L / 4 + L) / 2)) =
            connectedComponent (D.b9 b).center ∩ (H b) ⁻¹' Ioi (3 * L / 4) at aUp
      rw [kwG] at aH8 aUp
      change rPR = connectedComponent (D.b9 b).center ∩
        (H b) ⁻¹' Iio (3 * L / 4) at aH8
      change a8B = connectedComponent (D.b9 b).center ∩
        (H b) ⁻¹' Ioi (3 * L / 4) at aUp
      have biK : Continuous (H b) := (hH b hb).1
      have izG : closure a8B ⊆ {x | 3 * L / 4 ≤ H b x} := by
        apply closure_minimal ?_ (isClosed_le continuous_const biK)
        intro x hx
        rw [aUp] at hx
        exact (show 3 * L / 4 < H b x from hx.2).le
      refine ⟨hSU, ?_⟩
      rw [hAB]
      apply disjoint_left.mpr
      intro x hx0 hxB
      have e6h : x ∈ K0 := by
        rw [C0.al8] at hx0
        exact ⟨hx0.1, fun hx => hx0.2 hx.1⟩
      have hxA := gf0 e6h
      rw [aH8] at hxA
      exact (not_le_of_gt (show H b x < 3 * L / 4 from hxA.2)) (izG hxB)
  obtain ⟨hSU, ac90⟩ := dTV
  have eDX (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
      T.tail side a ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    have hdom : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
      cases side
      · exact ⟨hz.1, hz.2.1, hz.2.2.trans ha.2⟩
      · exact ⟨hz.1, ha.1.trans hz.2.1, hz.2.2⟩
    have hm := (T.homeomorph (z.1, ⟨z.2, hdom.2⟩)).property
    rw [T.aLn] at hm
    have hm' : T.coordinate z ∈ K.iG.carrier := by
      simpa only [Prod.fst, Prod.snd] using hm
    simpa only [hKU] using hm'
  let H0 : M → ℝ := fun x =>
    if x ∈ C0.j9.carrier then (C0.j9.dD x).2
    else if x ∈ C0.carrier then -L else L
  have hH0 : Continuous H0 := C0.rPS
  have ckM (x : M) (hx : x ∈ C0.j9.carrier) :
      (C0.j9.dD x).2 ∈ Ioo (-L) L := by
    simpa only [C0.afa] using (C0.j9.aa3 x hx).2
  have rPT {x : M} (hx : x ∈ C0.j9.carrier) :
      H0 x = (C0.j9.dD x).2 := by
    simp only [H0, if_pos hx]
  have ac91 {x : M} (hx : x ∈ C0.vQ) : H0 x = -L := by
    rw [C0.al8] at hx
    simp only [H0, if_neg hx.2, if_pos hx.1]
  have ac92 {x : M} (hx : x ∉ C0.carrier) : H0 x = L := by
    have hxN : x ∉ C0.j9.carrier := fun hxN => hx (C0.aoh hxN)
    simp only [H0, if_neg hxN, if_neg hx]
  have ac93 (x : M) (hx : x ∉ C0.vQ) : -L < H0 x := by
    by_cases hxN : x ∈ C0.j9.carrier
    · rw [rPT hxN]
      exact (ckM x hxN).1
    · have hxC : x ∉ C0.carrier := by
        intro hxC
        apply hx
        rw [C0.al8]
        exact ⟨hxC, hxN⟩
      rw [ac92 hxC]
      linarith only [hL]
  obtain ⟨d, hd, fIM⟩ := noe.exists_forall_le' hH0.continuousOn
    (a := -L) (fun x hx => ac93 x
      (fun hx0 => disjoint_left.mp ac90 hx0 hx))
  obtain ⟨t, noi, rPU⟩ := exists_between (lt_min hd (neg_lt_zero.mpr hL))
  have rPV : t < 0 := rPU.trans_le (min_le_right _ _)
  have htd : t < d := rPU.trans_le (min_le_left _ _)
  have e6g : t ∈ Ioo (-L) L := ⟨noi, rPV.trans hL⟩
  have noj : t ∈ Ioo (-C0.j9.epsilon⁻¹) C0.j9.epsilon⁻¹ := by
    simpa only [C0.afa] using e6g
  let A0 := C0.vQ ∪ C0.j9.region (-L) t
  have j8 := C0.bNQ e6g
  have nok : IsOpen A0 := j8.2.1
  have rPW : frontier A0 =
      C0.j9.cO '' (univ ×ˢ ({t} : Set ℝ)) := j8.2.2.2.2.1
  have ac94 : Qi (frontier A0) := by
    rw [rPW]
    simpa only [Icc_self] using
      C0.j9.aOz noj.1 noj.2
  have ac95 : frontier A0 ⊆ U := by
    rw [rPW]
    rintro x ⟨⟨q, s⟩, ⟨_, hs⟩, rfl⟩
    have hst : s = t := hs
    subst s
    exact hNU (C0.j9.acj ⟨mem_univ _, noj⟩)
  have ac96 (x : M) (hx : x ∈ A0) : H0 x < t := by
    rcases hx with egY | cXp
    · rw [ac91 egY]
      exact noi
    · rw [rPT cXp.1]
      exact cXp.2.2
  have ac97 : Disjoint A0 (closure dKL) := by
    apply disjoint_left.mpr
    intro x hx0 i5B
    exact (not_lt_of_ge (fIM x i5B)) ((ac96 x hx0).trans htd)
  let p := C0.tZ.center
  have kwI : p ∈ C0.aa4 := by
    rw [C0.ar5]
    exact C0.tZ.aay
  have gy9 : p ∈ C0.vQ := by
    apply C0.aCB.isClosed.frontier_subset
    rw [C0.aFw]
    exact kwI
  have ac98 : p ∉ U := fun hpU => disjoint_left.mp fWw gy9 hpU
  have nol : p ∈ closure U :=
    closure_mono (fun _ hx => hNU hx.1)
      (C0.i5t e6g kwI)
  obtain ⟨eFf, a0, ha0, fwt⟩ :=
    T.rOT nok ac94
      (by rw [hKU]; exact ac95) p (Or.inl gy9)
      (by rw [hKU]; exact nol) (by rw [hKU]; exact ac98)
  have rPX : T.tail eFf a0 ⊆ C0.j9.region (-L) t := by
    intro x hx
    rcases fwt hx with egY | cXp
    · exact False.elim (disjoint_left.mp fWw egY (eDX eFf ha0 hx))
    · exact cXp
  have ac99 : y ∈ closure U :=
    closure_mono (fun _ hx => kVM hx.1) a3k
  have adaa : y ∉ U := fun hyU => eE9 (Or.inr hyU)
  obtain ⟨g0V, a1, ha1, gf1⟩ :=
    T.rOT rPO ac9W
      (by rw [hKU, nog]; exact hSU) y (rPP aMC)
      (by rw [hKU]; exact ac99) (by rw [hKU]; exact adaa)
  have adab : T.tail g0V a1 ⊆ C1.carrier :=
    gf1.trans (subset_closure.trans rPN)
  have hne : g0V ≠ eFf := by
    intro ao6
    have agh : (T.tail eFf a0 ∩ T.tail g0V a1).Nonempty := by
      subst g0V
      let q := (C0.j9.dD C0.j9.center).1
      cases eFf
      · let v := min a0 a1 / 2
        have hv0 : 0 < v := half_pos (lt_min ha0.1 ha1.1)
        have rPY : v < min a0 a1 := half_lt_self (lt_min ha0.1 ha1.1)
        refine ⟨T.coordinate (q, v), ?_, ?_⟩
        · exact ⟨(q, v), ⟨mem_univ _, hv0, rPY.trans_le (min_le_left _ _)⟩, rfl⟩
        · exact ⟨(q, v), ⟨mem_univ _, hv0, rPY.trans_le (min_le_right _ _)⟩, rfl⟩
      · let v := (max a0 a1 + 1) / 2
        have hmax : max a0 a1 < 1 := max_lt ha0.2 ha1.2
        have rPZ : max a0 a1 < v := by dsimp only [v]; linarith only [hmax]
        have hv1 : v < 1 := by dsimp only [v]; linarith only [hmax]
        refine ⟨T.coordinate (q, v), ?_, ?_⟩
        · exact ⟨(q, v), ⟨mem_univ _, (le_max_left _ _).trans_lt rPZ, hv1⟩, rfl⟩
        · exact ⟨(q, v), ⟨mem_univ _, (le_max_right _ _).trans_lt rPZ, hv1⟩, rfl⟩
    obtain ⟨x, hx0, hx1⟩ := agh
    exact disjoint_left.mp ac97 (fwt hx0) (subset_closure (gf1 hx1))
  have adac : g0V = !eFf := by
    cases eFf <;> cases g0V
    · exact (hne rfl).elim
    · rfl
    · rfl
    · exact (hne rfl).elim
  have adad : T.tail (!eFf) a1 ⊆ C1.carrier := by
    rw [← adac]
    exact adab
  have fLV : baL C0 K.iG K.aJb_side := by
    simpa only [bVq] using K.aJb
  let adae : baL C0 K.iG eFf := {
    b1q := fLV.b1q
    iG_tail := ⟨a0, ha0,
      fun _ hx => C0.aoh (rPX hx).1⟩
    cl8 := fLV.cl8 }
  exact ⟨eFf, t, a0, a1, ⟨noi, rPV⟩, ha0, ha1,
    rPX, adad, ⟨adae⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem avV.qm7 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      ∀ (x : M), x ∈ H.X → (∃ C ∈ H.caps, x ∈ C.core) →
      Nonempty (cIv g H) ∨
      (∃ C0 ∈ H.caps, x ∈ C0.core ∧
        (∀ C1 ∈ H.caps,
          ¬ (C0.carrier \ C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ ⊆
            C1.core)) ∧
        ∃ (b : ℤ) (D : aaz g C0.epsilon),
          0 ≤ b ∧ D.shape = ae6.finite 0 b ∧
          D.axq = insert C0.j9 H.vP ∧ D.b9 0 = C0.j9 ∧
          (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) ∧
          (∀ i ∈ D.shape.active, 0 < i →
            (D.b9 i).center ∈ H.X \ C0.carrier) ∧
          (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
            closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
                (D.b9 (i + 1)).carrier ∧
              closure ((D.b9 (i + 1)).region
                  (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) ∧
          (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
            (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 C0.epsilon⁻¹) ∧
              (D.b9 (i + 1)).center ∉ (D.b9 i).carrier) ∧
          ∃ K : aKh g,
            K.cap = C0 ∧ K.iG.epsilon = H.epsilon ∧ HEq K.iG.chain D ∧
            K.iG.carrier = (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            K.carrier = C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
            ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
              y ∈ C1.core ∧ y ∉ K.carrier ∧
              y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) ∧
              (K.carrier ∩ C1.aa4).Nonempty) := by
  classical
  obtain ⟨bL6, hA, aZD, atG⟩ :=
    avV.ac7C.{u}
  obtain ⟨avU, hS, _, hstop⟩ :=
    avV.ac7w.{u}
  obtain ⟨byq, hT, _, ajU⟩ :=
    nJ.rO0.{u}
  refine ⟨min bL6 (min avU byq), lt_min hA (lt_min hS hT),
    (min_le_left _ _).trans aZD, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon x hx aqD
  rcases atG H (hepsilon.trans (min_le_left _ _)) x hx aqD with
      ⟨C, _, hXC, gKI⟩ | ⟨C0, hC0, hx0, hno⟩
  · exact Or.inl ⟨{ region := .dCc C hXC, compatible := gKI }⟩
  have hCe : C0.epsilon = H.epsilon := H.aPS C0 hC0
  have nZ : (H.X ∩ C0.carrier).Nonempty :=
    ⟨x, hx, C0.cdJ hx0⟩
  have heS : H.epsilon ≤ avU :=
    hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _))
  rcases hstop H heS C0 hC0 nZ with ⟨K, bVq, hKe, hXK⟩ | hfinite
  · refine Or.inl ⟨{ region := .dRQ K hXK, compatible := ?_ }⟩
    exact ⟨by simpa only [bVq] using hCe, hKe,
      by simpa only [bVq] using H.bFU C0 hC0, ⟨K.aJb⟩⟩
  obtain ⟨b, D, hb, hshape, hsource, hstart, hsep, akf, aG2,
    bcq, C1, hC1, y, hyX, aMC, aoF, auv⟩ := hfinite
  have hzero : (0 : ℤ) ∈ D.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, hb⟩
  have fO : ∀ i ∈ D.shape.active, (0 : ℤ) ≤ i := by
    intro i hi
    rw [hshape] at hi
    exact hi.1
  have jB8 : b ∈ D.shape.active := by
    rw [hshape]
    exact ⟨hb, le_rfl⟩
  have heT : C0.epsilon ≤ byq := by
    rw [hCe]
    exact hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K, bVq, hKe, nnf, diF, bXU⟩ :=
    ajU C0 D heT hzero fO hstart hsep
      (fun i hi hi0 => (akf i hi hi0).2)
  have mo : (D.b9 b).region 0 C0.epsilon⁻¹ ⊆ K.carrier := by
    intro z hz
    rw [bXU]
    exact Or.inr (mem_iUnion₂.mpr ⟨b, jB8, hz.1⟩)
  have kS : (closure K.carrier ∩ C1.core).Nonempty :=
    ⟨y, closure_mono mo auv, aMC⟩
  have e0x : ¬ (K.cap.carrier \
      K.cap.j9.region (K.cap.epsilon⁻¹ / 2) K.cap.epsilon⁻¹ ⊆ C1.core) := by
    simpa only [bVq, hCe] using hno C1 hC1
  have fq : (K.carrier ∩ C1.aa4).Nonempty :=
    K.ac7D C1 kS e0x
  have hyK : y ∉ K.carrier := by simpa only [bXU] using aoF
  exact Or.inr ⟨C0, hC0, hx0, hno, b, D, hb, hshape, hsource, hstart,
    hsep, akf, aG2, bcq, K, bVq, hKe.trans hCe, nnf,
    diF, bXU, C1, hC1, y, hyX, aMC, hyK, auv, fq⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
set_option maxHeartbeats 600000 in
set_option linter.unusedVariables false in
theorem nJ.ac66 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g) (D : aaz g C0.epsilon)
        {b : ℤ},
      C0.epsilon ≤ oB → C1.epsilon = C0.epsilon →
      D.shape = ae6.finite 0 b →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
      let V : TopologicalSpace.Opens M :=
        ⟨C0.carrier ∪ U, C0.rO.union
          (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
      C0.carrier ∩ U = C0.j9.carrier →
      Disjoint C0.vQ C1.carrier →
      C1.aa4 ⊆ (V : Set M) →
      ∀ d : V ≃ₜ (⟨C0.carrier, C0.rO⟩ : TopologicalSpace.Opens M),
      ∀ y : M, y ∈ C1.core → y ∈ closure (V : Set M) →
      y ∉ (V : Set M) →
      Nonempty (ae2 (C1.carrier ∩ U)) := by
  obtain ⟨ec, hcp, dnB, cylinder⟩ :=
    aaz.adbM.{u}
  obtain ⟨eg, hgp, _, graph⟩ := d9.dRi.{u}
  refine ⟨min ec eg, lt_min hcp hgp, (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 D b he he1 hshape hsep
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  have hUopen : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO
  let Uo : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let V : TopologicalSpace.Opens M := ⟨C0.carrier ∪ U, C0.rO.union hUopen⟩
  change C0.carrier ∩ U = C0.j9.carrier →
    Disjoint C0.vQ C1.carrier → C1.aa4 ⊆ (V : Set M) →
    ∀ d : V ≃ₜ (⟨C0.carrier, C0.rO⟩ : TopologicalSpace.Opens M),
    ∀ y : M, y ∈ C1.core → y ∈ closure (V : Set M) → y ∉ (V : Set M) →
      Nonempty (ae2 (C1.carrier ∩ U))
  intro fO hdisjoint fq d y aMC a3k aoF
  obtain ⟨_, gf2, _, _, _, _, _⟩ :=
    C0.adag C1 Uo V rfl fO d
      hdisjoint fq y aMC a3k aoF
  change C1.j9.carrier ⊆ U at gf2
  obtain ⟨R, hR, heR, _, ddB, lP, j6⟩ := C1.i5A
  let L : ℝ := C0.epsilon⁻¹
  let s : ℝ := L / 2
  let E := C1.j9
  have hL : 0 < L := inv_pos.mpr C0.epsilon_pos
  have hs : s ∈ Ioo (-L) L := by dsimp only [s]; constructor <;> linarith
  have agR : 0 < s := half_pos hL
  have hRe : R.epsilon = C0.epsilon := heR.trans he1
  have hEe : E.epsilon = C0.epsilon := C1.afa.trans he1
  let S : Set M := range (fun q : aZ => R.cO (q, s))
  have hSE : S ⊆ E.carrier := by
    rintro x ⟨q, rfl⟩
    have hq : (q, s) ∈ R.acG := by
      rw [d9.acG, hRe]
      exact ⟨mem_univ _, hs⟩
    have hx : R.cO (q, s) ∈ R.region 0 C1.epsilon⁻¹ := by
      refine ⟨R.acj hq, ?_⟩
      rw [R.aib hq, he1]
      exact ⟨agR, hs.2⟩
    exact (show R.cO (q, s) ∈ R.carrier ∩ E.carrier from j6.symm ▸ hx).2
  have hSU : S ⊆ U := hSE.trans gf2
  have hSC : S ⊆ C1.carrier := hSE.trans C1.aoh
  obtain ⟨P, hPs, hPt, hP, hPi, aZv⟩ :=
    cylinder D hshape (le_min_iff.mp he).1 hsep R hRe s hs hSU
  change P.source = U at hPs
  change P '' S = univ ×ˢ ({0} : Set ℝ) at aZv
  have dbq : E.epsilon ≤ eg := by
    rw [hEe]
    exact (le_min_iff.mp he).2
  have a2H : R.epsilon ≤ eg := by
    rw [hRe]
    exact (le_min_iff.mp he).2
  have hsR : s ∈ Ioo (-R.epsilon⁻¹) R.epsilon⁻¹ := by rwa [hRe]
  obtain ⟨⟨h, hh, hdom, r7⟩, _⟩ :=
    graph E R dbq a2H s hsR (fun q => hSE (mem_range_self q))
  have hd (q : aZ) : h q ∈ Ioo (-L) L := by
    simpa only [hEe] using hdom q
  change range (fun q => E.cO (q, h q)) = S at r7
  let q0 := (R.dD R.center).1
  let a := R.cO (q0, -L / 2)
  let c := R.cO (q0, (s + L) / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ c
  let W : Set M := (V : Set M) ∪ C1.carrier
  have hconst : ∀ q : aZ, s ∈ Ico (0 : ℝ) C1.epsilon⁻¹ := by
    intro q
    rw [he1]
    exact ⟨agR.le, hs.2⟩
  obtain ⟨hne, bej, aCk, _, aZD, _, _, hBV, _, _, hcover, _, _, _, _⟩ :=
    C0.g0O C1 V d R hR lP
      (fun _ => s) continuous_const hconst R s hsR rfl
      (fun x hx => Or.inr (hSU hx)) y aMC a3k aoF
  simp only [he1] at hne bej aCk aZD hBV hcover
  change A ≠ B at hne
  change frontier A = S at bej
  change frontier B = S at aCk
  change closure A ⊆ C1.carrier at aZD
  change closure B ⊆ (V : Set M) at hBV
  change W = closure A ∪ closure B at hcover
  have aH8 := (C1.fzF R hR lP
    (fun _ => s) continuous_const hconst).1
  change C1.core ∪ R.cO ''
    {z : e8 | -C1.epsilon⁻¹ < z.2 ∧ z.2 < s} =
      connectedComponentIn Sᶜ (R.cO (q0, -C1.epsilon⁻¹ / 2)) at aH8
  rw [he1] at aH8
  change C1.core ∪ R.cO ''
    {z : e8 | -L < z.2 ∧ z.2 < s} = A at aH8
  have fKi : C1.vQ ⊆ A := by
    intro x hx
    rw [← aH8]
    by_cases hxc : x ∈ C1.core
    · exact Or.inl hxc
    have hxb : x ∈ C1.aa4 := by
      rw [← C1.aFw]
      refine ⟨subset_closure hx, ?_⟩
      simpa only [← C1.ar6] using hxc
    have hxs : x ∈ R.lK := ddB.symm ▸ hxb
    rw [R.amF] at hxs
    obtain ⟨z, hz, hzx⟩ := hxs
    have hz0 : z.2 = 0 := hz.2
    exact Or.inr ⟨z, by
      change -L < z.2 ∧ z.2 < s
      rw [hz0]
      exact ⟨neg_lt_zero.mpr hL, agR⟩, hzx⟩
  have aNE : IsClosed S := by
    rw [← bej]
    exact isClosed_frontier
  have hAopen : IsOpen A := aNE.isOpen_compl.connectedComponentIn
  have hBopen : IsOpen B := aNE.isOpen_compl.connectedComponentIn
  have hAS : A ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hBS : B ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hAB : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact hne ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm)
  have aqU : W = (A ∪ S) ∪ B := by
    rw [hcover, closure_eq_self_union_frontier, closure_eq_self_union_frontier,
      bej, aCk]
    ext x
    simp only [mem_union]
    tauto
  have side {T : Set M} (hT : IsConnected T) (hTW : T ⊆ W)
      (hTS : Disjoint T S) : T ⊆ A ∨ T ⊆ B := by
    apply hT.isPreconnected.subset_or_subset hAopen hBopen hAB
    intro x hx
    rcases aqU ▸ hTW hx with (hxA | hxS) | hxB
    · exact Or.inl hxA
    · exact False.elim (disjoint_left.mp hTS hx hxS)
    · exact Or.inr hxB
  have hzero : range (fun q : aZ => P.symm (q, 0)) = S := by
    apply Subset.antisymm
    · rintro x ⟨q, rfl⟩
      have hq : (q, (0 : ℝ)) ∈ P '' S := aZv.symm ▸ ⟨mem_univ _, rfl⟩
      obtain ⟨x, hx, hpx⟩ := hq
      have hinv : P.symm (q, 0) = x := by
        rw [← hpx]
        exact P.left_inv (hPs.symm ▸ hSU hx)
      change P.symm (q, 0) ∈ S
      rwa [hinv]
    · intro x hx
      have hp : P x ∈ univ ×ˢ ({0} : Set ℝ) := aZv ▸ mem_image_of_mem P hx
      have hp0 : (P x).2 = 0 := hp.2
      refine ⟨(P x).1, ?_⟩
      change P.symm ((P x).1, 0) = x
      rw [← hp0, Prod.mk.eta]
      exact P.left_inv (hPs.symm ▸ hSU hx)
  let Zm : Set e8 := univ ×ˢ Ioo (-1 : ℝ) 0
  let Zp : Set e8 := univ ×ˢ Ioo (0 : ℝ) 1
  let Um := P.symm '' Zm
  let Up := P.symm '' Zp
  have hZm : Zm ⊆ P.target := by
    intro z hz
    rw [hPt]
    exact ⟨mem_univ _, hz.2.1, hz.2.2.trans (by norm_num)⟩
  have hZp : Zp ⊆ P.target := by
    intro z hz
    rw [hPt]
    exact ⟨mem_univ _, (show (-1 : ℝ) < 0 by norm_num).trans hz.2.1, hz.2.2⟩
  have i5q : Um ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact hPs ▸ P.map_target (hZm hz)
  have i5r : Up ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact hPs ▸ P.map_target (hZp hz)
  have hUm : IsConnected Um :=
    (isConnected_univ.prod (isConnected_Ioo (by norm_num : (-1 : ℝ) < 0))).image
      P.symm (P.symm.continuousOn.mono hZm)
  have hUp : IsConnected Up :=
    (isConnected_univ.prod (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))).image
      P.symm (P.symm.continuousOn.mono hZp)
  have a35 {x : M} (hx : x ∈ S) : (P x).2 = 0 :=
    (show P x ∈ univ ×ˢ ({0} : Set ℝ) from aZv ▸ mem_image_of_mem P hx).2
  have nnE : Disjoint Um S := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hxS
    have h := a35 hxS
    rw [P.right_inv (hZm hz)] at h
    exact (ne_of_lt hz.2.2) h
  have nnF : Disjoint Up S := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hxS
    have h := a35 hxS
    rw [P.right_inv (hZp hz)] at h
    exact (ne_of_gt hz.2.1) h
  have e59 : U = (Um ∪ S) ∪ Up := by
    apply Subset.antisymm
    · intro x hx
      have hxs : x ∈ P.source := hPs.symm ▸ hx
      have hp : P x ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := hPt ▸ P.map_source hxs
      rcases lt_trichotomy (P x).2 0 with hm | hz | hp'
      · exact Or.inl (Or.inl ⟨P x, ⟨mem_univ _, hp.2.1, hm⟩, P.left_inv hxs⟩)
      · apply Or.inl
        apply Or.inr
        rw [← hzero]
        refine ⟨(P x).1, ?_⟩
        change P.symm ((P x).1, 0) = x
        rw [← hz, Prod.mk.eta, P.left_inv hxs]
      · exact Or.inr ⟨P x, ⟨mem_univ _, hp', hp.2.2⟩, P.left_inv hxs⟩
    · exact union_subset (union_subset i5q hSU) i5r
  have hAU : (U ∩ A).Nonempty :=
    mem_closure_iff.mp
      ((show R.cO (q0, s) ∈ frontier A from
        bej.symm ▸ mem_range_self q0).1) U hUopen (hSU (mem_range_self q0))
  have hBU : (U ∩ B).Nonempty :=
    mem_closure_iff.mp
      ((show R.cO (q0, s) ∈ frontier B from
        aCk.symm ▸ mem_range_self q0).1) U hUopen (hSU (mem_range_self q0))
  have dmx : (Um ⊆ A ∧ Up ⊆ B) ∨ (Up ⊆ A ∧ Um ⊆ B) := by
    rcases side hUm (fun x hx => Or.inl (Or.inr (i5q hx))) nnE with hm | hm <;>
      rcases side hUp (fun x hx => Or.inl (Or.inr (i5r hx))) nnF with hp | hp
    · obtain ⟨x, hxU, hxB⟩ := hBU
      rcases e59 ▸ hxU with (hxm | hxS) | hxp
      · exact False.elim (disjoint_left.mp hAB (hm hxm) hxB)
      · exact False.elim (hBS hxB hxS)
      · exact False.elim (disjoint_left.mp hAB (hp hxp) hxB)
    · exact Or.inl ⟨hm, hp⟩
    · exact Or.inr ⟨hp, hm⟩
    · obtain ⟨x, hxU, hxA⟩ := hAU
      rcases e59 ▸ hxU with (hxm | hxS) | hxp
      · exact False.elim (disjoint_left.mp hAB hxA (hm hxm))
      · exact False.elim (hAS hxA hxS)
      · exact False.elim (disjoint_left.mp hAB hxA (hp hxp))
  let Dm : Set e8 := {z | -L < z.2 ∧ z.2 < h z.1}
  let Dp : Set e8 := {z | h z.1 < z.2 ∧ z.2 < L}
  let Em := E.cO '' Dm
  let Ep := E.cO '' Dp
  have hDm : Dm ⊆ E.acG := by
    intro z hz
    rw [d9.acG, hEe]
    exact ⟨mem_univ _, hz.1, hz.2.trans (hd z.1).2⟩
  have hDp : Dp ⊆ E.acG := by
    intro z hz
    rw [d9.acG, hEe]
    exact ⟨mem_univ _, (hd z.1).1.trans hz.1, hz.2⟩
  have i5s : Em ⊆ E.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact E.acj (hDm hz)
  have e6a : Ep ⊆ E.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact E.acj (hDp hz)
  have hEm : IsConnected Em :=
    (bW2 continuous_const hh.continuous
      (fun q => (hd q).1)).image E.cO
        (E.acz.continuousOn.mono hDm)
  have hEp : IsConnected Ep :=
    (bW2 hh.continuous continuous_const
      (fun q => (hd q).2)).image E.cO
        (E.acz.continuousOn.mono hDp)
  have fsj {x : M} (hx : x ∈ S) :
      (E.dD x).2 = h (E.dD x).1 := by
    obtain ⟨q, rfl⟩ := r7.symm ▸ hx
    rw [E.aon (q, h q) (hdom q)]
  have g0R : Disjoint Em S := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    have h := fsj hx
    rw [E.aib (hDm hz)] at h
    exact (ne_of_lt hz.2) h
  have g0S : Disjoint Ep S := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    have h := fsj hx
    rw [E.aib (hDp hz)] at h
    exact (ne_of_gt hz.1) h
  have nnG : E.carrier = (Em ∪ S) ∪ Ep := by
    apply Subset.antisymm
    · intro x hx
      have hz : (E.dD x).2 ∈ Ioo (-L) L := by
        simpa only [hEe] using (E.aa3 x hx).2
      rcases lt_trichotomy (E.dD x).2
        (h (E.dD x).1) with hm | heq | hp
      · exact Or.inl (Or.inl ⟨E.dD x, ⟨hz.1, hm⟩,
          E.an7 hx⟩)
      · apply Or.inl
        apply Or.inr
        rw [← r7]
        refine ⟨(E.dD x).1, ?_⟩
        change E.cO
          ((E.dD x).1, h (E.dD x).1) = x
        rw [← heq, Prod.mk.eta, E.an7 hx]
      · exact Or.inr ⟨E.dD x, ⟨hp, hz.2⟩,
          E.an7 hx⟩
    · exact union_subset (union_subset i5s hSE) e6a
  obtain ⟨qm, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty hh.continuous.continuousOn
  let v : ℝ := (-L + h qm) / 2
  have hv : v ∈ Ioo (-L) L := by
    have hq := hd qm
    dsimp only [v]
    constructor <;> linarith only [hq.1, hq.2]
  have hvh (q : aZ) : v < h q := by
    have hq := (hd qm).1
    have hm : h qm ≤ h q := hmin (mem_univ q)
    dsimp only [v]
    linarith only [hq, hm]
  have htail : E.region (-L) v ⊆ Em := by
    intro x hx
    exact ⟨E.dD x, ⟨hx.2.1, hx.2.2.trans (hvh _)⟩,
      E.an7 hx.1⟩
  let p := C1.tZ.center
  have bMe : p ∈ C1.aa4 := by
    rw [C1.ar5]
    exact C1.tZ.aay
  have hpK : p ∈ C1.vQ := by
    rw [← C1.aFw] at bMe
    exact C1.aCB.isClosed.frontier_subset bMe
  have a4g : p ∈ closure Em := by
    apply closure_mono htail
    simpa only [he1] using
      C1.i5t (by simpa only [he1] using hv) bMe
  obtain ⟨xm, nnH, nnI⟩ :=
    mem_closure_iff.mp a4g A hAopen (fKi hpK)
  have eFc : Em ⊆ A := by
    rcases side hEm (fun x hx => Or.inr (C1.aoh (i5s hx))) g0R with hm | hm
    · exact hm
    · exact False.elim (disjoint_left.mp hAB nnH (hm nnI))
  obtain ⟨xp, fNV, i5u⟩ := mem_closure_iff.mp
    ((show R.cO (q0, s) ∈ frontier B from
      aCk.symm ▸ mem_range_self q0).1)
    C1.carrier C1.rO (hSC (mem_range_self q0))
  have i5v : C1.carrier ∩ B ⊆ Ep := by
    intro x hx
    have hxE : x ∈ E.carrier := by
      by_contra hn
      have hxK : x ∈ C1.vQ := by
        rw [C1.al8]
        exact ⟨hx.1, hn⟩
      exact disjoint_left.mp hAB (fKi hxK) hx.2
    rcases nnG ▸ hxE with (hxm | hxS) | hxp
    · exact False.elim (disjoint_left.mp hAB (eFc hxm) hx.2)
    · exact False.elim (hBS hx.2 hxS)
    · exact hxp
  have gfW : Ep ⊆ B := by
    rcases side hEp (fun x hx => Or.inr (C1.aoh (e6a hx))) g0S with hp | hp
    · exact False.elim (disjoint_left.mp hAB (hp (i5v ⟨fNV, i5u⟩)) i5u)
    · exact hp
  have adq : C1.carrier ∩ U = ((U ∩ A) ∪ S) ∪ Ep := by
    apply Subset.antisymm
    · intro x hx
      rcases aqU ▸ (show x ∈ W from Or.inr hx.1) with (hxA | hxS) | hxB
      · exact Or.inl (Or.inl ⟨hx.2, hxA⟩)
      · exact Or.inl (Or.inr hxS)
      · exact Or.inr (i5v ⟨hx.1, hxB⟩)
    · rintro x ((⟨hxU, hxA⟩ | hxS) | hxE)
      · exact ⟨aZD (subset_closure hxA), hxU⟩
      · exact ⟨hSC hxS, hSU hxS⟩
      · exact ⟨C1.aoh (e6a hxE), gf2 (e6a hxE)⟩
  have kF (j : OpenPartialHomeomorph e8 M) :
      j '' (univ ×ˢ Ioc (-1 : ℝ) 0) =
        (j '' (univ ×ˢ Ioo (-1 : ℝ) 0)) ∪ range (fun q => j (q, 0)) := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, t⟩, ⟨_, bya, bPg⟩, rfl⟩
      rcases lt_or_eq_of_le bPg with ht | rfl
      · exact Or.inl ⟨(q, t), ⟨mem_univ _, bya, ht⟩, rfl⟩
      · exact Or.inr ⟨q, rfl⟩
    · rintro x (⟨z, hz, rfl⟩ | ⟨q, rfl⟩)
      · exact ⟨z, ⟨mem_univ _, hz.2.1, hz.2.2.le⟩, rfl⟩
      · exact ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have a8f {T T' : Set M} (hU : U = (T ∪ S) ∪ T')
      (hTA : T ⊆ A) (nnK : T' ⊆ B) : U ∩ A = T := by
    apply Subset.antisymm
    · intro x hx
      rcases hU ▸ hx.1 with (hxT | hxS) | hxT'
      · exact hxT
      · exact False.elim (hAS hx.2 hxS)
      · exact False.elim (disjoint_left.mp hAB hx.2 (nnK hxT'))
    · intro x hx
      exact ⟨hU.symm ▸ Or.inl (Or.inl hx), hTA hx⟩
  have hleft : ∃ e : OpenPartialHomeomorph e8 M,
      univ ×ˢ Ioc (-1 : ℝ) 0 ⊆ e.source ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target ∧
      e '' (univ ×ˢ Ioc (-1 : ℝ) 0) = (U ∩ A) ∪ S ∧
      range (fun q : aZ => e (q, 0)) = S := by
    rcases dmx with ⟨hm, hp⟩ | ⟨hp, hm⟩
    · refine ⟨P.symm, ?_, hPi, hP, ?_, hzero⟩
      · intro z hz
        rw [P.symm_source, hPt]
        exact ⟨mem_univ _, hz.2.1, hz.2.2.trans_lt (by norm_num)⟩
      · rw [kF, hzero, a8f e59 hm hp]
    · let e := dBF.toHomeomorph.transOpenPartialHomeomorph P.symm
      have hemi : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source :=
        hPi.comp dBF.contMDiff.contMDiffOn (fun _ hz => hz)
      have bdi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target :=
        dBF.symm.contMDiff.comp_contMDiffOn hP
      have as4 : range (fun q : aZ => e (q, 0)) = S := by
        change range (fun q : aZ => P.symm (q, -(0 : ℝ))) = S
        simpa only [neg_zero] using hzero
      have caG : e '' (univ ×ˢ Ioo (-1 : ℝ) 0) = Up := by
        apply Subset.antisymm
        · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
          refine ⟨(q, -t), ⟨mem_univ _, ?_⟩, rfl⟩
          constructor <;> linarith only [ht.1, ht.2]
        · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
          refine ⟨(q, -t), ⟨mem_univ _, ?_⟩, ?_⟩
          · constructor <;> linarith only [ht.1, ht.2]
          · change P.symm (q, - -t) = P.symm (q, t)
            rw [neg_neg]
      refine ⟨e, ?_, hemi, bdi, ?_, as4⟩
      · intro z hz
        change dBF z ∈ P.target
        rw [hPt]
        change z.1 ∈ univ ∧ -z.2 ∈ Ioo (-1 : ℝ) 1
        refine ⟨mem_univ _, ?_, ?_⟩ <;> linarith only [hz.2.1, hz.2.2]
      · have nnM : U = (Up ∪ S) ∪ Um := by
          rw [e59]
          ext x
          simp only [mem_union]
          tauto
        rw [kF, caG, as4, a8f nnM hp hm]
  obtain ⟨e, aSk, d71, d72, caG, as4⟩ := hleft
  have hw (q : aZ) : 0 < L - h q := sub_pos.mpr (hd q).2
  let F : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ :=
    { toFun := fun z => (z.1, h z.1 + (L - h z.1) * z.2)
      invFun := fun z => (z.1, (z.2 - h z.1) / (L - h z.1))
      left_inv := by
        intro z
        apply Prod.ext
        · rfl
        · change (h z.1 + (L - h z.1) * z.2 - h z.1) / (L - h z.1) = z.2
          field_simp [(hw z.1).ne']
          ring
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · change h z.1 + (L - h z.1) * ((z.2 - h z.1) / (L - h z.1)) = z.2
          field_simp [(hw z.1).ne']
          ring
      contMDiff_toFun := contMDiff_fst.prodMk
        ((hh.comp contMDiff_fst).add
          ((contMDiff_const.sub (hh.comp contMDiff_fst)).mul contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contMDiff_snd.sub (hh.comp contMDiff_fst)).div₀
          (contMDiff_const.sub (hh.comp contMDiff_fst)) (fun z => (hw z.1).ne')) }
  let f := F.toHomeomorph.transOpenPartialHomeomorph E.aMz
  have fmn : univ ×ˢ Ico (0 : ℝ) 1 ⊆ f.source := by
    intro z hz
    change F z ∈ E.acG
    rw [d9.acG, hEe]
    change z.1 ∈ univ ∧ -L < h z.1 + (L - h z.1) * z.2 ∧
      h z.1 + (L - h z.1) * z.2 < L
    have nW := mul_nonneg (hw z.1).le hz.2.1
    have tW := mul_lt_mul_of_pos_left hz.2.2 (hw z.1)
    exact ⟨mem_univ _, by linarith only [(hd z.1).1, nW],
      by linarith only [tW]⟩
  have lzs : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f f.source :=
    E.acz.comp F.contMDiff.contMDiffOn (fun _ hz => hz)
  have adbO : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target :=
    F.symm.contMDiff.comp_contMDiffOn E.afX
  have hfzero : range (fun q : aZ => f (q, 0)) = S := by
    change range (fun q : aZ => E.cO (q, h q + (L - h q) * 0)) = S
    simpa only [mul_zero, add_zero] using r7
  have aNM : f '' (univ ×ˢ Ico (0 : ℝ) 1) = Ep ∪ S := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · apply Or.inr
        rw [← hfzero]
        have ht0' : (0 : ℝ) = t := ht0
        exact ⟨q, by change f (q, 0) = f (q, t); rw [ht0']⟩
      · apply Or.inl
        refine ⟨F (q, t), ?_, rfl⟩
        change h q < h q + (L - h q) * t ∧ h q + (L - h q) * t < L
        have hp := mul_pos (hw q) ht0
        have hu := mul_lt_mul_of_pos_left ht.2 (hw q)
        constructor <;> linarith only [hp, hu]
    · rintro x (⟨⟨q, t⟩, ht, rfl⟩ | hxS)
      · refine ⟨(q, (t - h q) / (L - h q)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · exact (div_pos (sub_pos.mpr ht.1) (hw q)).le
        · exact (div_lt_one (hw q)).mpr (sub_lt_sub_right ht.2 _)
        · change E.cO (q, h q + (L - h q) * ((t - h q) / (L - h q))) =
            E.cO (q, t)
          apply congrArg E.cO
          apply Prod.ext
          · rfl
          · field_simp [(hw q).ne']
            ring
      · obtain ⟨q, rfl⟩ := hfzero.symm ▸ hxS
        exact ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hinter : (e '' (univ ×ˢ Ioc (-1 : ℝ) 0)) ∩
      (f '' (univ ×ˢ Ico (0 : ℝ) 1)) = range (fun q : aZ => e (q, 0)) := by
    rw [caG, aNM, as4]
    apply Subset.antisymm
    · rintro x ⟨(hxA | hxS), (hxE | ftE)⟩
      · exact False.elim (disjoint_left.mp hAB hxA.2 (gfW hxE))
      · exact ftE
      · exact hxS
      · exact hxS
    · intro x hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have hunion : (e '' (univ ×ˢ Ioc (-1 : ℝ) 0)) ∪
      (f '' (univ ×ˢ Ico (0 : ℝ) 1)) = C1.carrier ∩ U := by
    rw [caG, aNM, adq]
    ext x
    simp only [mem_union]
    tauto
  have oq := M25.abJ.rPk
    e f aSk fmn d71 d72 lzs adbO (as4.trans hfzero.symm) hinter
  simpa only [hunion] using oq
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem ac71 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
        let L := epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (c : ℝ), c ∈ Set.Ioo (-L / 20) (3 * L / 20) →
        ∀ (Rh Q : d9 g), Rh.epsilon = epsilon → Q.epsilon = epsilon →
          ∀ (f hN hR : aZ → ℝ),
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hN →
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hR →
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) →
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) →
            range (fun q : aZ => B.cO (q, 3 * L / 4)) =
              range (fun q : aZ => Rh.cO (q, f q)) →
            range (fun q : aZ => N.cO (q, hN q)) =
              range (fun q : aZ => Q.cO (q, c)) →
            range (fun q : aZ => Rh.cO (q, hR q)) =
              range (fun q : aZ => Q.cO (q, c - L / 4)) →
            let Sm : Set M := range (fun q => N.cO (q, hN q))
            let Sp : Set M := range (fun q : aZ =>
              B.cO (q, 3 * L / 4))
            let S2 : Set M := range (fun q : aZ => Q.cO (q, c - L / 4))
            let bzy : Set M := N.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < hN z.1}
            let a27 : Set M := connectedComponentIn (U \ Sp)
              (B.cO ((B.dD B.center).1, 7 * L / 8))
            let K : Set M := U \ (bzy ∪ a27)
            ∃ eta : ℝ, 0 < eta ∧ eta < 1 / 8 ∧
              ∃ e : Fin 3 → OpenPartialHomeomorph e8 M,
                (∀ i : Fin 3, (e i).source = univ ×ˢ Ioo (-eta) (1 + eta)) ∧
                (∀ i : Fin 3,
                  ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i) (e i).source ∧
                  ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm (e i).target) ∧
                e 0 '' (univ ×ˢ Icc (0 : ℝ) 1) = K ∧
                e 1 '' (univ ×ˢ Icc (0 : ℝ) 1) = Rh.cO ''
                  {z : e8 | f z.1 ≤ z.2 ∧ z.2 ≤ hR z.1} ∧
                e 2 '' (univ ×ˢ Icc (0 : ℝ) 1) =
                  Q.cO '' (univ ×ˢ Icc (c - L / 4) c) ∧
                range (fun q : aZ => e 0 (q, 0)) = Sm ∧
                range (fun q : aZ => e 1 (q, 0)) = Sp ∧
                range (fun q : aZ => e 2 (q, 0)) = S2 ∧
                (∀ i : Fin 3, range (fun q : aZ => e i (q, 1)) =
                  range (fun q : aZ => e (i + 1) (q, 0))) := by
  obtain ⟨oB, h0, hcap, cut⟩ := rQC.{u}
  refine ⟨oB, h0, hcap, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape hepsilon
  classical
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro c hc Rh Q amY heQ f hN hR hf hhN hhR bf bN bR gSp gSm gS2
  let Sm : Set M := range (fun q => N.cO (q, hN q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, 3 * L / 4))
  let S2 : Set M := range (fun q : aZ => Q.cO (q, c - L / 4))
  let bzy : Set M := N.cO '' {z | -L < z.2 ∧ z.2 < hN z.1}
  let a27 : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (bzy ∪ a27)
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have hL : 0 < L := inv_pos.mpr (heN ▸ N.epsilon_pos)
  obtain ⟨P, upper, beta, _, aam, hbounds, hPs, _, i58, noZ,
    no0, i59, _, j8⟩ := cut C hshape hepsilon
  obtain ⟨_, _, _, _, bkJ, _, _, bn3, _⟩ :=
    j8 hN hhN.continuous bN
  have i6a (q : aZ) : hN q < beta q := by
    linarith [(bN q).2, (hbounds q).2.1]
  obtain ⟨aeY, hd0, no1, no2⟩ :=
    OpenPartialHomeomorph.g04
      P.symm hN beta hhN aam i6a bkJ noZ i58
  have no3 (q : aZ) : f q < hR q := by
    linarith [(bf q).2, (bR q).1]
  have f8V : {z : e8 | f z.1 ≤ z.2 ∧ z.2 ≤ hR z.1} ⊆
      Rh.aMz.source := by
    intro z hz
    change z ∈ univ ×ˢ Ioo (-Rh.epsilon⁻¹) Rh.epsilon⁻¹
    rw [amY]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -L < z.2
      linarith [(bf z.1).1, hz.1]
    · change z.2 < L
      linarith [(bR z.1).2, hz.2]
  obtain ⟨awi, hd1, _, no4⟩ :=
    OpenPartialHomeomorph.g04
      Rh.aMz f hR hf hhR no3 f8V
      Rh.acz Rh.afX
  have no5 : {z : e8 | c - L / 4 ≤ z.2 ∧ z.2 ≤ c} ⊆
      Q.aMz.source := by
    intro z hz
    change z ∈ univ ×ˢ Ioo (-Q.epsilon⁻¹) Q.epsilon⁻¹
    rw [heQ]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -L < z.2
      linarith [hc.1, hz.1, hL]
    · change z.2 < L
      linarith [hc.2, hz.2, hL]
  obtain ⟨i6b, hd2, _, no6⟩ :=
    OpenPartialHomeomorph.g04
      Q.aMz (fun _ => c - L / 4) (fun _ => c)
      contMDiff_const contMDiff_const (fun _ => by linarith) no5
      Q.acz Q.afX
  let eta : ℝ := min aeY (min awi i6b)
  have jh : 0 < eta := lt_min hd0 (lt_min hd1 hd2)
  have aqQ : eta ≤ aeY := min_le_left _ _
  have a0o : eta ≤ awi := (min_le_right _ _).trans (min_le_left _ _)
  have feG : eta ≤ i6b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c0, hs0, hc0, e0I, _, cJJ, kq6, no7⟩ := no2 eta jh aqQ
  obtain ⟨c1, hs1, hc1, hci1, _, cJK, no8, no9⟩ := no4 eta jh a0o
  obtain ⟨c2, hs2, hc2, hci2, _, npa, npb, npc⟩ := no6 eta jh feG
  have b0T : c0 '' (univ ×ˢ Icc (0 : ℝ) 1) = K := cJJ.trans bn3
  have dKJ : c2 '' (univ ×ˢ Icc (0 : ℝ) 1) =
      Q.cO '' (univ ×ˢ Icc (c - L / 4) c) := by
    rw [npa]
    congr 1
    ext z
    simp
  have dKQ (q : aZ) : (q, hN q) ∈ N.acG := by
    change (q, hN q) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
    rw [heN]
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -L < hN q
      linarith [(bN q).1]
    · change hN q < L
      linarith [(bN q).2]
  have cAd : range (fun q : aZ => c0 (q, 0)) = Sm := by
    rw [kq6]
    congr 1
    funext q
    exact (no0 (q, hN q) (dKQ q) (by
      change hN q ≤ -(3 * L / 4)
      linarith [(bN q).2])).2
  have i6c : Sp ⊆ P.source := by
    rintro x ⟨q, rfl⟩
    rw [hPs]
    apply mem_iUnion₂.mpr
    refine ⟨b, hb, B.acj ?_⟩
    change (q, 3 * L / 4) ∈ univ ×ˢ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹
    rw [heB]
    exact ⟨mem_univ _, by change -L < 3 * L / 4; linarith,
      by change 3 * L / 4 < L; linarith⟩
  have npd : range (fun q : aZ => c0 (q, 1)) = Sp := by
    rw [no7]
    apply Subset.antisymm
    · rintro x ⟨q, rfl⟩
      have hq : (q, beta q) ∈ P '' Sp := i59.symm ▸ mem_range_self q
      obtain ⟨y, hy, heq⟩ := hq
      change P.symm (q, beta q) ∈ Sp
      rw [← heq, P.left_inv (i6c hy)]
      exact hy
    · intro x hx
      have hq : P x ∈ range (fun q : aZ => (q, beta q)) :=
        i59 ▸ mem_image_of_mem P hx
      obtain ⟨q, hq⟩ := hq
      refine ⟨q, ?_⟩
      change P.symm (q, beta q) = x
      change (q, beta q) = P x at hq
      rw [hq, P.left_inv (i6c hx)]
  have cQR : range (fun q : aZ => c1 (q, 0)) = Sp := no8.trans gSp.symm
  have npe : range (fun q : aZ => c1 (q, 1)) = S2 := no9.trans gS2
  have e58 : range (fun q : aZ => c2 (q, 0)) = S2 := npb
  have npg : range (fun q : aZ => c2 (q, 1)) = Sm := npc.trans gSm.symm
  let e : Fin 3 → OpenPartialHomeomorph e8 M := ![c0, c1, c2]
  refine ⟨eta, jh, aqQ.trans_lt no1, e, ?_, ?_,
    b0T, cJK, dKJ, cAd, cQR, e58, ?_⟩
  · intro i
    fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2
  · intro i
    fin_cases i
    · exact ⟨hc0, e0I⟩
    · exact ⟨hc1, hci1⟩
    · exact ⟨hc2, hci2⟩
  · intro i
    fin_cases i
    · exact npd.trans cQR.symm
    · exact npe.trans e58.symm
    · exact npg.trans cAd.symm
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.adb4 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (c : ℝ), c ∈ Set.Ioo (-L / 20) (3 * L / 20) →
        ∀ (Rh Q : d9 g), Rh.epsilon = epsilon →
          Q.epsilon = epsilon →
          Rh.center ∈ closure (B.region 0 L) → Rh.center ∉ U →
          ∀ (f hN hR : aZ → ℝ),
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) →
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) →
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) →
            Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4)) =
              Set.range (fun q : aZ =>
                Rh.cO (q, f q)) →
            Set.range (fun q : aZ =>
              N.cO (q, hN q)) =
              Set.range (fun q : aZ => Q.cO (q, c)) →
            Set.range (fun q : aZ =>
              Rh.cO (q, hR q)) =
              Set.range (fun q : aZ => Q.cO (q, c - L / 4)) →
            (∀ q : aZ,
              0 < N.scale * mvfderiv (𝓡 3)
                (fun x => (N.dD x).2) (Q.cO (q, c))
                (Q.aMA (Q.cO (q, c)))) →
            (∀ q : aZ,
              0 < Rh.scale * mvfderiv (𝓡 3)
                (fun x => (Rh.dD x).2)
                (Q.cO (q, c - L / 4))
                (Q.aMA (Q.cO (q, c - L / 4)))) →
            Disjoint
              (Rh.cO ''
                {z : e8 | f z.1 < z.2 ∧ z.2 < hR z.1})
              (Set.range (fun q : aZ => N.cO (q, hN q))) ∧
            Disjoint
              (Q.cO '' (Set.univ ×ˢ Set.Icc (c - L / 4) c))
              (Set.range (fun q : aZ =>
                B.cO (q, 3 * L / 4))) := by
  obtain ⟨ej, hjpos, gfO, hj⟩ :=
    aaz.gfP.{u}
  obtain ⟨el, bsA, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ep, hppos, _, cxx⟩ := d9.gfQ.{u}
  obtain ⟨eo, ggi, _, aAg⟩ :=
    d9.e56.{u} (η := (1 / 1000 : ℝ))
      (by constructor <;> norm_num)
  refine ⟨min ej (min el (min ep eo)),
    lt_min hjpos (lt_min bsA (lt_min hppos ggi)), (min_le_left _ _).trans gfO, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon a b hshape
  classical
  rcases le_min_iff.mp hepsilon with ⟨hej, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hel, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hep, heo⟩
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let height (A : d9 g) (x : M) : ℝ := (A.dD x).2
  let cross (A D : d9 g) (x : M) : ℝ := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (A.aMA x)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  dsimp only
  intro c hc Rh Q amY heQ hy hout f hN hR hf hhN hhR r7 hSm hS2 nph i6d
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have heN : N.epsilon = epsilon := C.aaX a ha
  have aqp : 0 < epsilon := heN ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have small (A : d9 g) (heA : A.epsilon = epsilon)
      {e : ℝ} (he : epsilon ≤ e) : A.epsilon ≤ e := by rw [heA]; exact he
  have interval (A : d9 g) (heA : A.epsilon = epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [heA] using hs
  have dom (A : d9 g) (heA : A.epsilon = epsilon)
      {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-L) L) :
      (q, s) ∈ A.acG := ⟨mem_univ _, interval A heA hs⟩
  have ekO (A : d9 g) (heA : A.epsilon = epsilon)
      (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-L) L) :
      height A (A.cO (q, s)) = s :=
    congrArg Prod.snd (A.aon (q, s) (interval A heA hs))
  have avs (q : aZ) : f q ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hf q).1], by linarith only [hL, (hf q).2]⟩
  have i6e (q : aZ) : hN q ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hhN q).1], by linarith only [hL, (hhN q).2]⟩
  have e6p (q : aZ) : hR q ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hhR q).1], by linarith only [hL, (hhR q).2]⟩
  have j8 : c ∈ Ioo (-L) L :=
    ⟨by linarith only [hc.1, hL], by linarith only [hc.2, hL]⟩
  have aiw : c - L / 4 ∈ Ioo (-L) L :=
    ⟨by linarith only [hc.1, hL], by linarith only [hc.2, hL]⟩
  have cNh (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
      ∃ sigma : ℝ, (sigma = 1 ∨ sigma = -1) ∧ 0 < sigma * cross A D x := by
    obtain ⟨sigma, oO, hc⟩ := aAg A D (small A heA heo) (small D heD heo)
      {A.dD x} isPreconnected_singleton (by
        intro z hz
        rw [mem_singleton_iff.mp hz]
        refine ⟨A.aa3 x hxA, ?_⟩
        change A.cO (A.dD x) ∈ D.carrier
        rw [A.an7 hxA]
        exact hxD)
    have h := hc (A.dD x) (mem_singleton _)
    rw [A.an7 hxA] at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [(abs_lt.mp hh).2]⟩
  have ggj {sigma v : ℝ} (oO : sigma = 1 ∨ sigma = -1)
      (hv : 0 < v) (hsv : 0 < sigma * v) : sigma = 1 := by
    rcases oO with rfl | rfl
    · rfl
    · norm_num at hsv
      linarith only [hv, hsv]
  have i6f (A : d9 g) {x : M} (hx : x ∈ A.carrier) :
      0 < cross A A x := by
    dsimp only [cross]
    rw [A.ePq hx]
    exact zero_lt_one
  let line (A D : d9 g) (heA : A.epsilon = epsilon)
      (heD : D.epsilon = epsilon) := cNg A D (small A heA hel) (heD.trans heA.symm)
  have fuo : ∀ q : aZ, 7 * L / 10 < F (B.cO (q, 3 * L / 4)) :=
    (hj C hej a b hshape Rh amY hy hout f hf r7).1
  have e57 (q : aZ) : 7 * L / 10 < F (Rh.cO (q, f q)) := by
    have hm : Rh.cO (q, f q) ∈
        range (fun p : aZ => B.cO (p, 3 * L / 4)) := by
      rw [r7]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hm
    rw [← hp]
    exact fuo p
  have hclosed :
      Disjoint (Q.cO '' (univ ×ˢ Icc (c - L / 4) c))
        (range (fun q : aZ => B.cO (q, 3 * L / 4))) := by
    apply disjoint_left.mpr
    rintro x ⟨⟨q, s⟩, ⟨_, bkN, btx⟩, rfl⟩ cXr
    have hs : s ∈ Ioo (-L) L :=
      ⟨by linarith only [hc.1, hL, bkN], by linarith only [hc.2, hL, btx]⟩
    have hxQ : Q.cO (q, s) ∈ Q.carrier := Q.acj (dom Q heQ hs)
    have npi : Q.cO (q, s) ∈
        range (fun p : aZ => Rh.cO (p, f p)) := by
      rw [← r7]
      exact cXr
    obtain ⟨p, hp⟩ := npi
    have b3W : Q.cO (q, s) ∈ Rh.carrier := by
      rw [← hp]
      exact Rh.acj (dom Rh amY (avs p))
    have hv : -(3 * L / 10) < height Rh (Q.cO (q, s)) ∧
        height Rh (Q.cO (q, s)) < -(L / 5) := by
      rw [← hp, ekO Rh amY p (avs p)]
      exact hf p
    obtain ⟨sigma, oO, hsig⟩ := cNh Q Rh heQ amY _ hxQ b3W
    have w8 := line Q Rh heQ amY q s (c - L / 4) sigma (-(14 * L / 25)) (3 * L / 50)
      (interval Q heQ hs) (interval Q heQ aiw) oO b3W hsig
      (by rw [amY]; change -L < _; linarith only [hL])
      (by rw [amY]; change _ < L; linarith only [hL]) (by
        intro t ht
        rw [uIcc_of_ge bkN] at ht
        change -(14 * L / 25) ≤ height Rh (Q.cO (q, s)) +
            sigma * (t - s) - (1 / 100 : ℝ) * |t - s| ∧
          height Rh (Q.cO (q, s)) + sigma * (t - s) +
            (1 / 100 : ℝ) * |t - s| ≤ 3 * L / 50
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
        rcases oO with heq | heq <;> rw [heq] <;>
          constructor <;> linarith only [hL, hv.1, hv.2, ht.1, ht.2, bkN, btx])
    have j6 := w8 (c - L / 4) right_mem_uIcc
    have npj : sigma = 1 := ggj oO (i6d q) j6.2.2.2
    have zL := j6.2.2.1
    change |height Rh (Q.cO (q, c - L / 4)) -
      height Rh (Q.cO (q, s)) - sigma * (c - L / 4 - s)| ≤
        (1 / 100 : ℝ) * |c - L / 4 - s| at zL
    rw [npj, one_mul, abs_of_nonpos (by linarith only [bkN] : c - L / 4 - s ≤ 0)] at zL
    have jDe : Q.cO (q, c - L / 4) ∈
        range (fun p : aZ => Rh.cO (p, hR p)) := by
      rw [hS2]
      exact mem_range_self q
    obtain ⟨p', hp'⟩ := jDe
    have gGG : -(L / 5) < height Rh (Q.cO (q, c - L / 4)) := by
      rw [← hp', ekO Rh amY p' (e6p p')]
      exact (hhR p').1
    linarith only [gGG, hv.2, bkN, (abs_le.mp zL).2]
  refine ⟨?_, hclosed⟩
  apply disjoint_left.mpr
  rintro x ⟨⟨q, r⟩, hz, rfl⟩ i6g
  change f q < r ∧ r < hR q at hz
  have hr : r ∈ Ioo (-L) L :=
    ⟨by linarith only [hL, (hf q).1, hz.1],
      by linarith only [hL, (hhR q).2, hz.2]⟩
  have b3W : Rh.cO (q, r) ∈ Rh.carrier :=
    Rh.acj (dom Rh amY hr)
  have npk : Rh.cO (q, r) ∈
      range (fun p : aZ => Q.cO (p, c)) := by
    rw [← hSm]
    exact i6g
  obtain ⟨p, hp⟩ := i6g
  have hxN : Rh.cO (q, r) ∈ N.carrier := by
    rw [← hp]
    exact N.acj (dom N heN (i6e p))
  have hv : -(9 * L / 10) < height N (Rh.cO (q, r)) ∧
      height N (Rh.cO (q, r)) < -(4 * L / 5) := by
    rw [← hp, ekO N heN p (i6e p)]
    exact hhN p
  obtain ⟨p0, hp0⟩ := npk
  have hxQ : Rh.cO (q, r) ∈ Q.carrier := by
    rw [← hp0]
    exact Q.acj (dom Q heQ j8)
  have hQx : height Q (Rh.cO (q, r)) = c := by
    rw [← hp0]
    exact ekO Q heQ p0 j8
  have hRN : 0 < cross Rh N (Rh.cO (q, r)) := by
    obtain ⟨sigma, oO, hsig⟩ := cNh Rh N amY heN _ b3W hxN
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hsig
    · have w8 := line Rh N amY heN q r (f q) (-1) (-(9 * L / 10)) (47 * L / 100)
        (interval Rh amY hr) (interval Rh amY (avs q)) (Or.inr rfl) hxN hsig
        (by rw [heN]; change -L < _; linarith only [hL])
        (by rw [heN]; change _ < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_ge hz.1.le] at ht
          change -(9 * L / 10) ≤ height N (Rh.cO (q, r)) +
              (-1) * (t - r) - (1 / 100 : ℝ) * |t - r| ∧
            height N (Rh.cO (q, r)) + (-1) * (t - r) +
              (1 / 100 : ℝ) * |t - r| ≤ 47 * L / 100
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          constructor <;>
            linarith only [hL, hv.1, hv.2, (hf q).1, (hhR q).2, hz.2, ht.1, ht.2])
      have j6 := w8 (f q) right_mem_uIcc
      have tW := e57 q
      simp only [F, if_pos j6.1] at tW
      linarith only [tW, j6.2.1.2, hL]
  have hQN : 0 < cross Q N (Rh.cO (q, r)) := by
    rw [← hp0]
    exact nph p0
  have hNQ := (cxx Q Q N (small Q heQ hep) (small Q heQ hep)
    (small N heN hep) _ hxQ hxQ hxN (i6f Q hxQ) hQN).2
  have hRQ := (cxx Rh N Q (small Rh amY hep) (small N heN hep)
    (small Q heQ hep) _ b3W hxN hxQ hRN hNQ).1
  have c6m : Rh.cO (q, hR q) ∈ Rh.carrier :=
    Rh.acj (dom Rh amY (e6p q))
  have npl : Rh.cO (q, hR q) ∈
      range (fun p : aZ => Q.cO (p, c - L / 4)) := by
    rw [← hS2]
    exact mem_range_self q
  obtain ⟨p1, hp1⟩ := npl
  have hyQ : Rh.cO (q, hR q) ∈ Q.carrier := by
    rw [← hp1]
    exact Q.acj (dom Q heQ aiw)
  have hQy : height Q (Rh.cO (q, hR q)) = c - L / 4 := by
    rw [← hp1]
    exact ekO Q heQ p1 aiw
  have npn : 0 < cross Q Rh (Rh.cO (q, hR q)) := by
    rw [← hp1]
    exact i6d p1
  have npo := (cxx Q Q Rh (small Q heQ hep) (small Q heQ hep)
    (small Rh amY hep) _ hyQ hyQ c6m (i6f Q hyQ) npn).2
  let m := (r + hR q) / 2
  have hrm : r < m := by dsimp only [m]; linarith only [hz.2]
  have hmh : m < hR q := by dsimp only [m]; linarith only [hz.2]
  have hm : m ∈ Ioo (-L) L := ⟨hr.1.trans hrm, hmh.trans (e6p q).2⟩
  have hup := line Rh Q amY heQ q r m 1 c (c + 16 * L / 25)
    (interval Rh amY hr) (interval Rh amY hm) (Or.inl rfl) hxQ
    (by simpa only [one_mul] using hRQ)
    (by rw [heQ]; change -L < c; linarith only [hc.1, hL])
    (by rw [heQ]; change _ < L; linarith only [hc.2, hL]) (by
      intro t ht
      rw [uIcc_of_le hrm.le] at ht
      change c ≤ height Q (Rh.cO (q, r)) + 1 * (t - r) -
          (1 / 100 : ℝ) * |t - r| ∧
        height Q (Rh.cO (q, r)) + 1 * (t - r) +
          (1 / 100 : ℝ) * |t - r| ≤ c + 16 * L / 25
      rw [hQx, one_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      dsimp only [m] at ht
      constructor <;> linarith only [hL, (hf q).1, hz.1, (hhR q).2, ht.1, ht.2])
  have hdown := line Rh Q amY heQ q (hR q) m 1 (c - 9 * L / 10) (c - L / 4)
    (interval Rh amY (e6p q)) (interval Rh amY hm) (Or.inl rfl) hyQ
    (by simpa only [one_mul] using npo)
    (by rw [heQ]; change -L < _; linarith only [hc.1, hL])
    (by rw [heQ]; change _ < L; linarith only [hc.2, hL]) (by
      intro t ht
      rw [uIcc_of_ge hmh.le] at ht
      change c - 9 * L / 10 ≤ height Q (Rh.cO (q, hR q)) +
          1 * (t - hR q) - (1 / 100 : ℝ) * |t - hR q| ∧
        height Q (Rh.cO (q, hR q)) + 1 * (t - hR q) +
          (1 / 100 : ℝ) * |t - hR q| ≤ c - L / 4
      rw [hQy, one_mul, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      dsimp only [m] at ht
      constructor <;> linarith only [hL, (hf q).1, hz.1, (hhR q).2, ht.1, ht.2])
  have ggk := (hup m right_mem_uIcc).2.2.1
  change |height Q (Rh.cO (q, m)) -
    height Q (Rh.cO (q, r)) - 1 * (m - r)| ≤
      (1 / 100 : ℝ) * |m - r| at ggk
  rw [hQx, one_mul, abs_of_nonneg (sub_nonneg.mpr hrm.le)] at ggk
  have ggl := (hdown m right_mem_uIcc).2.2.1
  change |height Q (Rh.cO (q, m)) -
    height Q (Rh.cO (q, hR q)) - 1 * (m - hR q)| ≤
      (1 / 100 : ℝ) * |m - hR q| at ggl
  rw [hQy, one_mul, abs_of_nonpos (sub_nonpos.mpr hmh.le)] at ggl
  linarith only [hL, hrm, hmh, (abs_le.mp ggk).1, (abs_le.mp ggl).2]
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.ac8f :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∀ N ∈ H.vP, N.bAz) →
      ∀ (N : d9 g), N ∈ H.vP → N.center ∈ H.X →
      ∃ (C : aaz g H.epsilon) (a b : ℤ),
        C.shape = ae6.finite a b ∧ C.axq = H.vP ∧
        a ≤ 0 ∧ 0 ≤ b ∧ C.b9 0 = N ∧
        (∀ i ∈ C.shape.active, (C.b9 i).center ∈ H.X) ∧
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          closure ((C.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
              (C.b9 (i + 1)).carrier ∧
            closure ((C.b9 (i + 1)).region
                (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆ (C.b9 i).carrier) ∧
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          ((C.b9 (i + 1)).center ∈
                closure ((C.b9 i).region 0 H.epsilon⁻¹) ∧
              (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
            ((C.b9 i).center ∈
                closure ((C.b9 (i + 1)).region (-H.epsilon⁻¹) 0) ∧
              (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) ∧
        ((H.X ⊆ ⋃ i ∈ C.shape.active, (C.b9 i).carrier) ∨
          ∃ R ∈ H.vP, R.epsilon = H.epsilon ∧ R.center ∈ H.X ∧
            R.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) ∧
            ((R.center ∈ closure ((C.b9 b).region 0 H.epsilon⁻¹) ∧
                ∀ c ∈ Ioo (-H.epsilon⁻¹) 0,
                  ¬ Disjoint R.carrier ((C.b9 a).region (-H.epsilon⁻¹) c)) ∨
              (R.center ∈ closure ((C.b9 a).region (-H.epsilon⁻¹) 0) ∧
                ∀ c ∈ Ioo (0 : ℝ) H.epsilon⁻¹,
                  ¬ Disjoint R.carrier ((C.b9 b).region c H.epsilon⁻¹)))) := by
  obtain ⟨ef, hfp, nm4, nm5⟩ :=
    aaz.kwl.{u}
  obtain ⟨eb, hbp, _, ac8g⟩ :=
    aaz.ac8h.{u}
  obtain ⟨ei, hip, _, nm6⟩ :=
    aaz.rOW.{u}
  obtain ⟨ej, hjp, _, ac8i⟩ :=
    aaz.ac8j.{u}
  refine ⟨min ef (min eb (min ei ej)), by positivity,
    (min_le_left _ _).trans nm4, ?_⟩
  intro M _ _ _ _ _ _ g H he hnon N hN hNX
  classical
  rcases le_min_iff.mp he with ⟨hef, he⟩
  rcases le_min_iff.mp he with ⟨heb, he⟩
  rcases le_min_iff.mp he with ⟨hei, hej⟩
  let L := H.epsilon⁻¹
  let U (C : aaz g H.epsilon) : Set M :=
    ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let fzB (C : aaz g H.epsilon) : Prop :=
    ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      closure ((C.b9 i).region (L / 2) L) ⊆ (C.b9 (i + 1)).carrier ∧
        closure ((C.b9 (i + 1)).region (-L) (-L / 2)) ⊆ (C.b9 i).carrier
  let Incidence (C : aaz g H.epsilon) : Prop :=
    ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      ((C.b9 (i + 1)).center ∈ closure ((C.b9 i).region 0 L) ∧
          (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
        ((C.b9 i).center ∈ closure ((C.b9 (i + 1)).region (-L) 0) ∧
          (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)
  let Good (a b : ℤ) (C : aaz g H.epsilon) : Prop :=
    C.shape = ae6.finite a b ∧ C.axq = H.vP ∧
      a ≤ 0 ∧ 0 ≤ b ∧ C.b9 0 = N ∧
      (∀ i ∈ C.shape.active, (C.b9 i).center ∈ H.X) ∧
      fzB C ∧ Incidence C
  let Stop (a b : ℤ) (C : aaz g H.epsilon) : Prop :=
    (H.X ⊆ U C) ∨
      ∃ R ∈ H.vP, R.epsilon = H.epsilon ∧ R.center ∈ H.X ∧ R.center ∉ U C ∧
        ((R.center ∈ closure ((C.b9 b).region 0 L) ∧
            ∀ c ∈ Ioo (-L) 0, ¬ Disjoint R.carrier ((C.b9 a).region (-L) c)) ∨
          (R.center ∈ closure ((C.b9 a).region (-L) 0) ∧
            ∀ c ∈ Ioo (0 : ℝ) L, ¬ Disjoint R.carrier ((C.b9 b).region c L)))
  by_contra hno
  have nm7 (a b : ℤ) (C : aaz g H.epsilon)
      (hg : Good a b C) : ¬ Stop a b C := by
    intro hs
    rcases hg with ⟨hshape, hsource, ha, hb, hstart, akf, aG2, hinc⟩
    exact hno ⟨C, a, b, hshape, hsource, ha, hb, hstart, akf, aG2, hinc, hs⟩
  have hnext (a b : ℤ) (C : aaz g H.epsilon) (hg : Good a b C) :
      ∃ (a' b' : ℤ) (D : aaz g H.epsilon),
        Good a' b' D ∧ C.shape.active ⊆ D.shape.active ∧
          (∀ i ∈ C.shape.active, D.b9 i = C.b9 i) ∧ b' - a' = b - a + 1 := by
    have hstop := nm7 a b C hg
    rcases hg with ⟨hshape, hsource, ha0, hb0, hstart, akf, aG2, hinc⟩
    have active (i : ℤ) : i ∈ C.shape.active ↔ a ≤ i ∧ i ≤ b := by
      rw [hshape]
      rfl
    have ha := (active a).mpr ⟨le_rfl, ha0.trans hb0⟩
    have hb := (active b).mpr ⟨ha0.trans hb0, le_rfl⟩
    have hzero := (active 0).mpr ⟨ha0, hb0⟩
    have nZ : (H.X ∩ U C).Nonempty := by
      refine ⟨N.center, hNX, mem_iUnion₂.mpr ⟨0, hzero, ?_⟩⟩
      rw [hstart]
      exact N.abQ N.aay
    have hnot : ¬ H.X ⊆ U C := fun h => hstop (Or.inl h)
    obtain ⟨R, hRC, heR, hRX, cjI, cW⟩ :=
      aaz.rOX
        H C hshape aG2 hsource nZ hnot
    have hRH : R ∈ H.vP := hsource ▸ hRC
    rcases cW with hneg | hpos
    · rcases ac8g C hshape heb R hRC heR hneg cjI with hext | hret
      · obtain ⟨Q, D, _hchoice, bOz, fzC, cGA, fzD, hq1, hq2⟩ := hext
        have hQc : Q.center = R.center := bOz.2.2.1
        have hnew : D.b9 (a - 1) = Q := by rw [fzD, Function.update_self]
        have hold (i : ℤ) (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
          have hlo := ((active i).mp hi).1
          rw [fzD, Function.update_of_ne (show i ≠ a - 1 by omega)]
        have dKK (i : ℤ) : i ∈ D.shape.active ↔ a - 1 ≤ i ∧ i ≤ b := by
          rw [fzC]
          rfl
        have i5j : ∀ i ∈ D.shape.active, (D.b9 i).center ∈ H.X := by
          intro i hi
          have hbounds := (dKK i).mp hi
          by_cases dKI : i = a - 1
          · rw [dKI, hnew, hQc]
            exact hRX
          · have hio : i ∈ C.shape.active := (active i).mpr ⟨by omega, hbounds.2⟩
            rw [hold i hio]
            exact akf i hio
        have eFa : fzB D := by
          intro i hi hi1
          have eg2 := (dKK i).mp hi
          have gfV := (dKK (i + 1)).mp hi1
          by_cases hia : i = a - 1
          · have hs : a - 1 + 1 = a := by omega
            rw [hia, hs, hnew, hold a ha]
            exact ⟨hq1, hq2⟩
          · have hio : i ∈ C.shape.active := (active i).mpr ⟨by omega, eg2.2⟩
            have aOy : i + 1 ∈ C.shape.active :=
              (active (i + 1)).mpr ⟨by omega, gfV.2⟩
            rw [hold i hio, hold (i + 1) aOy]
            exact aG2 i hio aOy
        have g0Q : Incidence D := by
          intro i hi hi1
          have eg2 := (dKK i).mp hi
          have gfV := (dKK (i + 1)).mp hi1
          by_cases hia : i = a - 1
          · have hs : a - 1 + 1 = a := by omega
            rw [hia, hs, hnew, hold a ha, hQc]
            exact Or.inr ⟨hneg, fun hx => cjI (mem_iUnion₂.mpr ⟨a, ha, hx⟩)⟩
          · have hio : i ∈ C.shape.active := (active i).mpr ⟨by omega, eg2.2⟩
            have aOy : i + 1 ∈ C.shape.active :=
              (active (i + 1)).mpr ⟨by omega, gfV.2⟩
            rw [hold i hio, hold (i + 1) aOy]
            exact hinc i hio aOy
        refine ⟨a - 1, b, D,
          ⟨fzC, cGA.trans hsource, by omega, hb0,
            (hold 0 hzero).trans hstart, i5j, eFa, g0Q⟩, ?_, hold, by omega⟩
        intro i hi
        have hbounds := (active i).mp hi
        exact (dKK i).mpr ⟨by omega, hbounds.2⟩
      · exact (hstop (Or.inr ⟨R, hRH, heR, hRX, cjI, Or.inr ⟨hneg, hret⟩⟩)).elim
    · rcases nm5 C hshape hef R hRC heR hpos cjI with hext | hret
      · obtain ⟨Q, D, _hchoice, bOz, fzC, cGA, fzD, hq1, hq2⟩ := hext
        have hQc : Q.center = R.center := bOz.2.2.1
        have hnew : D.b9 (b + 1) = Q := by rw [fzD, Function.update_self]
        have hold (i : ℤ) (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
          have hhi := ((active i).mp hi).2
          rw [fzD, Function.update_of_ne (show i ≠ b + 1 by omega)]
        have dKK (i : ℤ) : i ∈ D.shape.active ↔ a ≤ i ∧ i ≤ b + 1 := by
          rw [fzC]
          rfl
        have i5j : ∀ i ∈ D.shape.active, (D.b9 i).center ∈ H.X := by
          intro i hi
          have hbounds := (dKK i).mp hi
          by_cases dKI : i = b + 1
          · rw [dKI, hnew, hQc]
            exact hRX
          · have hio : i ∈ C.shape.active := (active i).mpr ⟨hbounds.1, by omega⟩
            rw [hold i hio]
            exact akf i hio
        have eFa : fzB D := by
          intro i hi hi1
          have eg2 := (dKK i).mp hi
          have gfV := (dKK (i + 1)).mp hi1
          by_cases hib : i = b
          · rw [hib, hnew, hold b hb]
            exact ⟨hq1, hq2⟩
          · have hio : i ∈ C.shape.active := (active i).mpr ⟨eg2.1, by omega⟩
            have aOy : i + 1 ∈ C.shape.active :=
              (active (i + 1)).mpr ⟨gfV.1, by omega⟩
            rw [hold i hio, hold (i + 1) aOy]
            exact aG2 i hio aOy
        have g0Q : Incidence D := by
          intro i hi hi1
          have eg2 := (dKK i).mp hi
          have gfV := (dKK (i + 1)).mp hi1
          by_cases hib : i = b
          · rw [hib, hnew, hold b hb, hQc]
            exact Or.inl ⟨hpos, fun hx => cjI (mem_iUnion₂.mpr ⟨b, hb, hx⟩)⟩
          · have hio : i ∈ C.shape.active := (active i).mpr ⟨eg2.1, by omega⟩
            have aOy : i + 1 ∈ C.shape.active :=
              (active (i + 1)).mpr ⟨gfV.1, by omega⟩
            rw [hold i hio, hold (i + 1) aOy]
            exact hinc i hio aOy
        refine ⟨a, b + 1, D,
          ⟨fzC, cGA.trans hsource, ha0, by omega,
            (hold 0 hzero).trans hstart, i5j, eFa, g0Q⟩, ?_, hold, by omega⟩
        intro i hi
        have hbounds := (active i).mp hi
        exact (dKK i).mpr ⟨hbounds.1, by omega⟩
      · exact (hstop (Or.inr ⟨R, hRH, heR, hRX, cjI, Or.inl ⟨hpos, hret⟩⟩)).elim
  have af9 {i : ℤ} (hi : i ∈ (ae6.finite 0 0).active)
      (hi1 : i + 1 ∈ (ae6.finite 0 0).active) : False := by
    change 0 ≤ i ∧ i ≤ 0 at hi
    change 0 ≤ i + 1 ∧ i + 1 ≤ 0 at hi1
    omega
  let C0 : aaz g H.epsilon := {
    shape := .finite 0 0
    b9 := fun _ => N
    axq := H.vP
    selected := by
      intro _ _
      refine ⟨N, hN, rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp only [one_mul]
    aBj := ⟨0, le_rfl, le_rfl⟩
    aaX := fun _ _ => H.aR8 N hN
    boJ := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    aX5 := fun _ hi hi1 => (af9 hi hi1).elim
    aBY := fun _ hi hi1 => (af9 hi hi1).elim
    aGi := fun _ hi hi1 => (af9 hi hi1).elim
    bcp := by
      intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    bkI := fun _ hi hi1 => (af9 hi hi1).elim }
  have hC0 : Good 0 0 C0 :=
    ⟨rfl, rfl, le_rfl, le_rfl, rfl, fun _ _ => hNX,
      fun _ hi hi1 => (af9 hi hi1).elim,
      fun _ hi hi1 => (af9 hi hi1).elim⟩
  let State := {s : ℤ × ℤ × aaz g H.epsilon // Good s.1 s.2.1 s.2.2}
  let Step (s t : State) : Prop :=
    s.1.2.2.shape.active ⊆ t.1.2.2.shape.active ∧
      (∀ i ∈ s.1.2.2.shape.active, t.1.2.2.b9 i = s.1.2.2.b9 i) ∧
      t.1.2.1 - t.1.1 = s.1.2.1 - s.1.1 + 1
  have aeV (s : State) : ∃ t : State, Step s t := by
    obtain ⟨a, b, D, hg, hsub, alI, oT⟩ := hnext s.1.1 s.1.2.1 s.1.2.2 s.2
    exact ⟨⟨(a, b, D), hg⟩, hsub, alI, oT⟩
  let seed : State := ⟨(0, 0, C0), hC0⟩
  choose step hstep using aeV
  let seq : ℕ → State := fun n => step^[n] seed
  have hsucc (n : ℕ) : seq (n + 1) = step (seq n) :=
    Function.iterate_succ_apply' step n seed
  have hseq (n : ℕ) : Step (seq n) (seq (n + 1)) := by
    rw [hsucc]
    exact hstep (seq n)
  let a : ℕ → ℤ := fun n => (seq n).1.1
  let b : ℕ → ℤ := fun n => (seq n).1.2.1
  let C : ℕ → aaz g H.epsilon := fun n => (seq n).1.2.2
  have good (n : ℕ) : Good (a n) (b n) (C n) := (seq n).2
  have shape (n : ℕ) : (C n).shape = ae6.finite (a n) (b n) := (good n).1
  have source (n : ℕ) : (C n).axq = H.vP := (good n).2.1
  have zero (n : ℕ) : (0 : ℤ) ∈ (C n).shape.active := by
    rw [shape n]
    exact ⟨(good n).2.2.1, (good n).2.2.2.1⟩
  have width (n : ℕ) : b n - a n = (n : ℤ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs : b (n + 1) - a (n + 1) = b n - a n + 1 := (hseq n).2.2
      simpa only [Int.natCast_succ, ih] using hs
  have mono : Monotone (fun n => (C n).shape.active) :=
    monotone_nat_of_le_succ (fun n => (hseq n).1)
  obtain ⟨D, aaD, _hsource, ach⟩ :=
    aaz.jBH C a b shape
      (fun n => (hseq n).1) (fun n => (hseq n).2.1)
      (fun n => (source n).trans (source 0).symm)
  have stage (n : ℕ) : (C n).shape.active ⊆ D.shape.active := by
    rw [aaD]
    exact subset_iUnion (fun k => (C k).shape.active) n
  have hzero : (0 : ℤ) ∈ D.shape.active := stage 0 (zero 0)
  have hstart : D.b9 0 = N := (ach 0 0 (zero 0)).trans (good 0).2.2.2.2.1
  have common {i j : ℤ} (hi : i ∈ D.shape.active) (hj : j ∈ D.shape.active) :
      ∃ n, i ∈ (C n).shape.active ∧ j ∈ (C n).shape.active := by
    rw [aaD] at hi hj
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    obtain ⟨m, hm⟩ := mem_iUnion.mp hj
    exact ⟨max n m, mono (Nat.le_max_left _ _) hn, mono (Nat.le_max_right _ _) hm⟩
  have eFa : fzB D := by
    intro i hi hi1
    obtain ⟨n, hn, hn1⟩ := common hi hi1
    rw [ach n i hn, ach n (i + 1) hn1]
    exact (good n).2.2.2.2.2.2.1 i hn hn1
  have g0Q : Incidence D := by
    intro i hi hi1
    obtain ⟨n, hn, hn1⟩ := common hi hi1
    rw [ach n i hn, ach n (i + 1) hn1]
    exact (good n).2.2.2.2.2.2.2 i hn hn1
  let restrict (s : ae6) (hs : s.active ⊆ D.shape.active)
      (hz : (0 : ℤ) ∈ s.active) : aaz g H.epsilon := {
    shape := s
    b9 := D.b9
    axq := D.axq
    selected := fun i hi => D.selected i (hs hi)
    aBj := ⟨0, hz⟩
    aaX := fun i hi => D.aaX i (hs hi)
    boJ := fun i hi j hj hij => D.boJ (hs hi) (hs hj) hij
    aX5 := fun i hi hi1 => D.aX5 i (hs hi) (hs hi1)
    aBY := fun i hi hi1 =>
      D.aBY i (hs hi) (hs hi1)
    aGi := fun i hi hi1 =>
      D.aGi i (hs hi) (hs hi1)
    bcp := fun i hi j hj hij =>
      D.bcp i (hs hi) j (hs hj) hij
    bkI := fun i hi hi1 =>
      D.bkI i (hs hi) (hs hi1) }
  have rPg (hs : Ici (0 : ℤ) ⊆ D.shape.active) : N.IsSeparating := by
    let E := restrict (ae6.forward 0) hs (show (0 : ℤ) ≤ 0 from le_rfl)
    have quarters := eFa 0 (hs (show (0 : ℤ) ≤ 0 from le_rfl))
      (hs (by norm_num : (1 : ℤ) ∈ Ici 0))
    have incidence : Incidence E := fun i hi hi1 => g0Q i (hs hi) (hs hi1)
    have hsep := nm6 E 0 rfl hei quarters incidence
    change (D.b9 0).IsSeparating at hsep
    rwa [hstart] at hsep
  have ac8k (hs : Iic (0 : ℤ) ⊆ D.shape.active) : N.IsSeparating := by
    let E := restrict (ae6.backward 0) hs (show (0 : ℤ) ≤ 0 from le_rfl)
    have hm : (-1 : ℤ) ∈ D.shape.active := hs (by norm_num)
    have hp : (-1 : ℤ) + 1 ∈ D.shape.active := by
      simpa using hs (show (0 : ℤ) ≤ 0 from le_rfl)
    have quarters := eFa (-1) hm hp
    have incidence : Incidence E := fun i hi hi1 => g0Q i (hs hi) (hs hi1)
    have hsep := ac8i E 0 rfl hej
      (by simpa only [E, restrict, L, zero_sub, neg_add_cancel] using quarters) incidence
    change (D.b9 0).IsSeparating at hsep
    rwa [hstart] at hsep
  cases hd : D.shape with
  | finite p q =>
    have bound (n : ℕ) : (n : ℤ) ≤ q - p := by
      have adX := good n
      have han : a n ∈ (C n).shape.active := by
        rw [shape n]
        exact ⟨le_rfl, adX.2.2.1.trans adX.2.2.2.1⟩
      have hbn : b n ∈ (C n).shape.active := by
        rw [shape n]
        exact ⟨adX.2.2.1.trans adX.2.2.2.1, le_rfl⟩
      have haD : p ≤ a n ∧ a n ≤ q := by
        simpa only [hd, ae6.active, mem_Icc] using stage n han
      have hbD : p ≤ b n ∧ b n ≤ q := by
        simpa only [hd, ae6.active, mem_Icc] using stage n hbn
      rw [← width n]
      omega
    have hnonneg : 0 ≤ q - p := by simpa using bound 0
    have hbad := bound ((q - p).toNat + 1)
    rw [Int.natCast_add, Int.natCast_one, Int.toNat_of_nonneg hnonneg] at hbad
    omega
  | forward p =>
    have hp : p ≤ 0 := by simpa only [hd, ae6.active, mem_Ici] using hzero
    have hs : Ici (0 : ℤ) ⊆ D.shape.active := by
      intro i hi
      rw [hd]
      exact hp.trans hi
    exact (rPg hs).2 (hnon N hN)
  | backward q =>
    have hq : 0 ≤ q := by simpa only [hd, ae6.active, mem_Iic] using hzero
    have hs : Iic (0 : ℤ) ⊆ D.shape.active := by
      intro i hi
      rw [hd]
      exact hi.trans hq
    exact (ac8k hs).2 (hnon N hN)
  | aD7 =>
    have hs : Ici (0 : ℤ) ⊆ D.shape.active := by
      rw [hd]
      exact subset_univ _
    exact (rPg hs).2 (hnon N hN)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.axp
theorem jDV :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ hsep : ∀ N ∈ H.vP, N.IsSeparating,
        lrq g H hsep := by
  classical
  obtain ⟨d8t, hKpos, bVq, hK⟩ :=
    vcg.{u}
  obtain ⟨byq, aIi, _, hT⟩ :=
    aaz.oQ3.{u}
  refine ⟨min d8t byq, lt_min hKpos aIi,
    (min_le_left _ _).trans bVq, ?_⟩
  intro M _ _ _ _ _ _ g H he hsep
  obtain ⟨C, hsource, an4, akf, _hquarters, _hincidence⟩ :=
    hK H (he.trans (min_le_left _ _)) hsep
  have mz9 : ∀ i ∈ C.shape.active, (C.b9 i).IsSeparating := by
    intro i hi
    obtain ⟨N, hN, aap⟩ := C.selected i hi
    have hNH : N ∈ H.vP := by
      rw [← hsource]
      exact hN
    rcases aap with ⟨_, _, hcenter, _, aaW, _⟩
    unfold d9.IsSeparating
    rw [hcenter, aaW]
    exact hsep N hNH
  obtain ⟨T, hepsilon, hchain, _hcarrier⟩ :=
    hT C H.X (he.trans (min_le_right _ _)) mz9 an4
  have aqI :
      (⟨T.epsilon, T.chain⟩ :
        Sigma (fun delta : ℝ => aaz g delta)) =
        ⟨H.epsilon, C⟩ := Sigma.ext hepsilon hchain
  have hshape : T.chain.shape = C.shape :=
    congrArg (fun p : Sigma (fun delta : ℝ => aaz g delta) =>
      p.2.shape) aqI
  have aUu : T.chain.axq = C.axq :=
    congrArg (fun p : Sigma (fun delta : ℝ => aaz g delta) =>
      p.2.axq) aqI
  have ach (i : ℤ) : T.chain.b9 i = C.b9 i :=
    congrArg (fun p : Sigma (fun delta : ℝ => aaz g delta) =>
      p.2.b9 i) aqI
  have ac60 : T.chain.axq ⊆ H.vP := by
    intro N hN
    rw [aUu, hsource] at hN
    exact hN
  have aeG : ∀ i ∈ T.chain.shape.active,
      (T.chain.b9 i).center ∈ H.X := by
    intro i hi
    have hiC : i ∈ C.shape.active := by
      rw [← hshape]
      exact hi
    rw [ach i]
    exact akf i hiC
  exact ⟨{
    iG := T
    aaX := hepsilon
    ayI := ac60
    fhU := aeG
    aCA := T.aCA
    fPF := hsep
  }⟩
theorem ztL :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qe (Qc ℝ (Fin 3)) M]
      [Qg (𝓡 3) ∞ M] [Qd M] [Qh M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∀ N ∈ H.vP, N.IsSeparating) →
      ∀ oL : H.X = Set.univ,
        rOF g H oL := by
  classical
  obtain ⟨oB, hpos, hcap, iGA⟩ :=
    jDV.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H he hsep oL
  obtain ⟨D⟩ := iGA H he hsep
  have o7 : D.iG.carrier = (Set.univ : Set M) := by
    apply Set.eq_univ_of_forall
    intro x
    apply D.aCA
    rw [oL]
    exact Set.mem_univ x
  exact ⟨moF.iG D.iG D.ayI
    D.fhU D.aaX o7 D.fPF⟩
end PoincareMT.axp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem advp :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, C.shape = .finite a b →
        ∃ T : ae2 (C.aeA : Set M),
          ∀ i ∈ C.shape.active, at2 (C.aeA : Set M)
            (C.b9 i).lK T.asu := by
  obtain ⟨ε₁, hε₁, cQ, hfinite⟩ := lE9.{u}
  obtain ⟨ε₂, hε₂, _, oq⟩ := rWz.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape
  obtain ⟨D, j, hj, c, hc, asP⟩ := hfinite C
    (hε.trans (min_le_left _ _)) a b hshape
  exact oq C (hε.trans (min_le_right _ _)) D j hj c hc asP
theorem pd7 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, C.shape = .finite a b →
        ∀ X : Set M, X ⊆ (C.aeA : Set M) →
        ∃ T : auu g X,
          T.epsilon = ε ∧ HEq T.chain C ∧ T.carrier = (C.aeA : Set M) := by
  obtain ⟨ε₀, hε₀, cQ, oq⟩ := advp.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape X hX
  obtain ⟨T, hT⟩ := oq C hε a b hshape
  let certificate : auu g X :=
    C.rWA (hε.trans cQ) T hT X hX
  exact ⟨certificate, rfl, HEq.rfl, rfl⟩
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem adva :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ b : ℤ, C.shape = .backward b →
        ∃ (D : Qj CylModel (𝓡 3) e8 C.aeA ∞)
          (T : Qj CylModel (𝓡 3) e8 (C.b9 b).aeb ∞),
          (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
          (∀ p : e8,
            ((C.b9 b).dD (T p)).2 < (3 / 4 : ℝ) * ε⁻¹ ↔ 0 < p.2) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 b).cO (q, (3 / 4 : ℝ) * ε⁻¹)) ∧
          (∀ p : e8, ((C.b9 b).dD (T p)).1 = p.1) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
            (C.b9 b).dD (T p) =
              (p.1, (3 / 4 : ℝ) * ε⁻¹ - p.2) := by
  obtain ⟨ε₁, hε₁, cQ, iFT⟩ := d9.rW2.{u}
  obtain ⟨ε₂, hε₂, _, mo⟩ := lE6.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε b hshape
  let N : ℕ → d9 g := fun n => (C.b9 (b - (n : ℤ))).reversed
  have hN0 : N 0 = (C.b9 b).reversed := by simp only [N, Int.natCast_zero, sub_zero]
  have aaD (n : ℕ) : b - (n : ℤ) ∈ C.shape.active := by
    rw [hshape]
    change b - (n : ℤ) ≤ b
    omega
  have hb : b ∈ C.shape.active := by simpa only [Int.natCast_zero, sub_zero] using aaD 0
  have heN (n : ℕ) : (N n).epsilon = ε := C.aaX _ (aaD n)
  have aqp : 0 < ε := heN 0 ▸ (N 0).epsilon_pos
  have hi := inv_pos.mpr aqp
  have aY0 (n : ℕ) : (N n).epsilon ≤ ε₁ := by
    rw [heN]
    exact hε.trans (min_le_left _ _)
  have hnext (n : ℕ) : b - ((n + 1 : ℕ) : ℤ) + 1 = b - (n : ℤ) := by omega
  have cIU (n : ℕ) : (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
      (-(N (n + 1)).epsilon⁻¹ / 2) ⊆ (N n).carrier := by
    rw [heN]
    have h := (C.aBY _ (aaD (n + 1))
      ((hnext n).symm ▸ aaD n)).1
    rw [hnext n] at h
    simpa only [N, d9.b1u, d9.bkQ,
      neg_div, neg_neg] using h
  have edh (n : ℕ) : (N n).carrier ∩ (N (n + 1)).carrier ⊆
      (N n).region (-(N n).epsilon⁻¹ / 2) (N n).epsilon⁻¹ ∩
        (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹) ((N (n + 1)).epsilon⁻¹ / 2) := by
    rw [heN n, heN (n + 1)]
    simp only [N, d9.b1u, d9.bkQ, neg_div, neg_neg]
    intro x hx
    have h := C.aGi _ (aaD (n + 1))
      ((hnext n).symm ▸ aaD n)
    rw [hnext n] at h
    simpa only [neg_div, mem_inter_iff] using (h ⟨hx.2, hx.1⟩).symm
  have dFE (n : ℕ) : Disjoint (N (n + 1)).carrier
      ((N 0).region (-(N 0).epsilon⁻¹) (-(7 / 8 : ℝ) * (N 0).epsilon⁻¹)) := by
    have h := mo C (hε.trans (min_le_right _ _))
      (b - ((n + 1 : ℕ) : ℤ)) (aaD (n + 1)) b hb (by omega)
    rw [heN 0, hN0]
    simp only [N, d9.b1u, d9.bkQ, neg_neg, neg_mul]
    apply h.mono_right
    intro x hx
    exact ⟨hx.1, (show ε⁻¹ / 2 < (7 / 8 : ℝ) * ε⁻¹ by linarith).trans hx.2.1, hx.2.2⟩
  obtain ⟨F, T, E, htail, kH, alI, hE, _, hF0, hzero, fZR, r, hr, fZS⟩ :=
    iFT N aY0 cIU edh dFE
  have fZT : (⨆ n, (N n).aeb) = C.aeA := by
    apply SetLike.coe_injective
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hx
      exact mem_iUnion.mpr ⟨⟨b - (n : ℤ), aaD n⟩, hn⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hib : i.1 ≤ b := by simpa only [hshape, ae6.active, mem_Iic] using i.2
      have hieq : b - ((b - i.1).toNat : ℤ) = i.1 := by omega
      apply Opens.mem_iSup.mpr
      refine ⟨(b - i.1).toNat, ?_⟩
      change x ∈ (C.b9 (b - ((b - i.1).toNat : ℤ))).carrier
      rwa [hieq]
  have hUnion : (⨆ n, d9.bpc N n) = C.aeA :=
    (d9.jXz N).trans fZT
  have hconnected : IsConnected (⋃ n, (d9.bpc N n : Set M)) := by
    rw [← Opens.coe_iSup, hUnion]
    exact C.exT
  obtain ⟨D, ca0⟩ := d9.jXA N heN
    (d9.bpc N) (d9.jXB N) hconnected
    F T E htail (fun n p => by simpa only [heN n] using kH n p)
    (fun n => by simpa only [heN n, heN (n + 1)] using edh n) alI hE
  have asP : range (fun q : aZ => (D (q, 0) : M)) =
      range (fun q : aZ => (C.b9 b).cO (q, (3 / 4 : ℝ) * ε⁻¹)) := by
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => (F 0 (q, 0) : M)) from funext (fun q => ca0 (q, 0) le_rfl), hzero]
    rw [heN 0, hN0]
    simp only [d9.eQj, neg_mul, neg_neg]
  have hout : ∃ (D : Qj CylModel (𝓡 3) e8
      ↥(⨆ n, d9.bpc N n) ∞)
      (T : Qj CylModel (𝓡 3) e8 (N 0).aeb ∞),
      (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
      (∀ p : e8,
        ((C.b9 b).dD (T p)).2 < (3 / 4 : ℝ) * ε⁻¹ ↔ 0 < p.2) ∧
      range (fun q : aZ => (D (q, 0) : M)) =
        range (fun q : aZ => (C.b9 b).cO (q, (3 / 4 : ℝ) * ε⁻¹)) ∧
      (∀ p : e8, ((C.b9 b).dD (T p)).1 = p.1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
        (C.b9 b).dD (T p) = (p.1, (3 / 4 : ℝ) * ε⁻¹ - p.2) := by
    refine ⟨D, T 0, fun p hp => (ca0 p hp).trans (hF0 p), ?_, asP, ?_, r, hr, ?_⟩
    · intro p
      have h := kH 0 p
      rw [heN 0] at h
      have yQ (x : M) : ((N 0).dD x).2 =
          -((C.b9 b).dD x).2 := by
        rw [hN0, d9.bL8]
      rw [yQ] at h
      have hequiv : ((C.b9 b).dD (T 0 p)).2 < (3 / 4 : ℝ) * ε⁻¹ ↔
          -(3 / 4 : ℝ) * ε⁻¹ < -((C.b9 b).dD (T 0 p)).2 := by
        constructor <;> intro ht <;> linarith
      exact hequiv.trans h
    · intro p
      have h := fZR p
      simpa only [hN0, d9.bL8] using h
    · intro p hp
      have h := fZS p hp
      rw [heN 0] at h
      simp only [hN0, d9.bL8] at h
      apply Prod.ext
      · simpa only using congrArg Prod.fst h
      · have hs := congrArg Prod.snd h
        change -((C.b9 b).dD (T 0 p)).2 =
          -(3 / 4 : ℝ) * ε⁻¹ + p.2 at hs
        change ((C.b9 b).dD (T 0 p)).2 = (3 / 4 : ℝ) * ε⁻¹ - p.2
        linarith
  have o7 : (N 0).aeb = (C.b9 b).aeb := by rw [hN0]; rfl
  rw [o7] at hout
  exact hUnion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem rWY :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qe (Qc ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
        [Qd M] [Qh M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ a : ℤ, C.shape = .forward a →
        ∃ (D : Qj CylModel (𝓡 3) e8 C.aeA ∞) (r : ℝ),
          0 < r ∧
          (∀ p : e8, |p.2| < r →
            (D p : M) = (C.b9 a).cO p) ∧
          (fun p : e8 => (D p : M)) '' {p | p.2 ≤ 0} =
            {x | x ∈ (C.b9 a).carrier ∧ ((C.b9 a).dD x).2 ≤ 0} := by
  obtain ⟨ε₀, hε₀, cQ, yI⟩ := rW7.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep a hshape
  obtain ⟨D, T, alI, _, _, hfst, r₀, hr₀, axC⟩ :=
    yI C hε hsep a hshape
  have ha : a ∈ C.shape.active := by
    rw [hshape]
    change a ≤ a
    exact le_rfl
  have hepsilon := C.aaX a ha
  have hi : 0 < ε⁻¹ := inv_pos.mpr (hepsilon ▸ (C.b9 a).epsilon_pos)
  have j8 : -(3 / 4 : ℝ) * ε⁻¹ ∈ Ioo (-(C.b9 a).epsilon⁻¹) 0 := by
    rw [hepsilon]
    constructor <;> linarith
  have hNU : (C.b9 a).carrier ⊆ C.aeA := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hx⟩
  exact (C.b9 a).jXC C.aeA hNU
    D T (-(3 / 4 : ℝ) * ε⁻¹) j8 alI hfst r₀ hr₀ axC
end PoincareMT.aaz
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
def e09 {E : Type*} [Qa E]
    {U : Set E} (x : U) : connectedComponent x ≃ₜ connectedComponentIn U (x : E) :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image x.property).symm)
variable {E : Type u} {ι : Type v} [Qk E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [Finite ι] {A B : ι → Set E}
  (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8)
  (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
  (hτ : Function.Involutive τ)
  (W : bUN.Model τ hτ ≃ₜ (⋃ i, B i))
  (hW : ∀ p, W (bUN.aCm τ hτ p) = ciS H p)
include hH hW
theorem aaV2
    (hfree : ∀ p, τ p ≠ p) (p : (⋃ i, as0 (H i) : Set E))
    (hp : τ p ∈ connectedComponent p) (R : ModuleCat.{u} (ZMod 2)) :
    ∃ (i : R ⟶ (TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ i, B i) (p : E)))).homology R 1)
      (r : (TopCat.toSSet.obj
        (TopCat.of (connectedComponentIn (⋃ i, B i) (p : E)))).homology R 1 ⟶ R),
      i ≫ r = 𝟙 R := by
  obtain ⟨K,hK,hKs⟩ := gTa H hH
  let : CompactSpace (⋃ i, as0 (H i) : Set E) :=
    isCompact_iff_compactSpace.mp (hKs ▸ K.adC hK)
  let : Qm (⋃ i, as0 (H i) : Set E) :=
    qYh H hH
  obtain ⟨i,r,hir⟩ := bUN.aaAB
    τ hτ W hfree p hp R
  let V := (Homeomorph.setCongr (congrArg connectedComponent (hW p))).trans
    (e09 (ciS H p))
  let iso := TopCat.toSSet.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of
      (connectedComponent (W (bUN.aCm τ hτ p))))
      (Y := TopCat.of (connectedComponentIn (⋃ i, B i) (p : E))) V)
  let e := (homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) 1).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj R).mapIso iso)
  refine ⟨i ≫ e.hom,e.inv ≫ r,?_⟩
  simp only [Category.assoc,Iso.hom_inv_id_assoc,hir]
theorem aaWR
    (p : (⋃ i, as0 (H i) : Set E)) (hp : τ p ∉ connectedComponent p) :
    ∃ V : (connectedComponent p × unitInterval) ≃ₜ connectedComponentIn (⋃ i, B i) (p : E),
      ∀ z, (V z : E) = W (bUN.projection τ hτ (z.1.val,z.2)) := by
  obtain ⟨K,hK,hKs⟩ := gTa H hH
  let : CompactSpace (⋃ i, as0 (H i) : Set E) :=
    isCompact_iff_compactSpace.mp (hKs ▸ K.adC hK)
  let : Qm (⋃ i, as0 (H i) : Set E) :=
    qYh H hH
  obtain ⟨V,hV⟩ := bUN.aaAE τ hτ W p hp
  let T := (Homeomorph.setCongr (congrArg connectedComponent (hW p))).trans
    (e09 (ciS H p))
  exact ⟨V.trans T,fun z => congrArg Subtype.val (hV z)⟩
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem qYo {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : A) (b : Bool) :
    cc4 H (aEG H x b) =
      {(aEG H x b : E),(aEG H x (!b) : E)} := by
  simp only [cc4,c41,aEG,H.symm_apply_apply]
  cases b
  · rfl
  · exact pair_comm _ _
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qY7
    {E X : Type*} [Qk E] [Qn ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (t : Bool → Finset E) (ht : ∀ i, t i ∈ K.faces) (ht4 : ∀ i, (t i).card = 4)
    (hne : t false ≠ t true) (A B : Bool → Set E) (hB : ∀ i, IsClosed (B i))
    (hsub : ∀ i, B i ⊆ convexHull ℝ (t i : Set E))
    (hcomp : ∀ i x, x ∈ B i \ g ⁻¹' S →
      connectedComponentIn (convexHull ℝ (t i : Set E) \ g ⁻¹' S) x = B i \ g ⁻¹' S)
    (l7 : ∀ i (f : ax2 K (t i))
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ j, (D f.1).arc j : Set E)),
      (x : E) ∈ B i → ConnectedComponents.mk x ∉ (D f.1).exceptional)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (flip : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) → Bool)
    (oA : ∀ i (z : avy (fun f : ax2 K (t i) => D f.1) (B i))
      (u t : I),
      ((H i).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip i z) t),u.property,(afQ (flip i z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip i z) 0),u.property,(afQ (flip i z) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : x ∈ B false ∩ B true) (hxS : g x ∉ S) :
    (beA (H false) ⟨x,hx.1⟩ : E) =
      beA (H true) ⟨x,hx.2⟩ ∧
      (x ∈ akL (H false) ↔ x ∈ akL (H true)) := by
  obtain ⟨z,w,hz,hw,_⟩ := gTd
    K g hgi D t ht ht4 hne B hB hsub hcomp l7 hx hxS
  let zw : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) :=
    fun i => Bool.rec z w i
  have hmem (i : Bool) : x ∈ (D (zw i).1.1.1).carrier (zw i).1.2 := by
    cases i
    · exact hz
    · exact hw
  exact kgz K g hgi D G hW hZ hL axC
    (fun i => ⟨(zw i).1.1.1,(zw i).1.2⟩) A B H (fun i => (zw i).2)
    (fun i => flip i (zw i)) (fun i => oA i (zw i)) hmem hxS
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaWM
    {E X : Type*} [Qk E] [Qn ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (z : Bool → Σ s : K.acf 3, (D s).aP7) (A B : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hMB : ∀ i, (D (z i).1).carrier (z i).2 ⊆ B i) (flip : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G (z i).1 (z i).2
        ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G _ _ _).property⟩ : E × ℝ) =
        ((G (z i).1 (z i).2
          ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : ∀ i, x ∈ (D (z i).1).carrier (z i).2) (hxS : g x ∉ S) :
    eg6 (H false) ⟨x,hMB false (hx false)⟩ =
      eg6 (H true) ⟨x,hMB true (hx true)⟩ := by
  rcases gTf K g hgi D (z false) (z true)
    (hx false) (hx true) hxS with heq | ⟨b,c,hb,hc,kH⟩
  · have cps : (D (z false).1).carrier (z false).2 ⊆ B true := by
      exact (congrArg (fun w : Σ s : K.acf 3, (D s).aP7 =>
        (D w.1).carrier w.2) heq).subset.trans (hMB true)
    have aQ4 (y : Square) : (G (z false).1 (z false).2 y : E) = G (z true).1 (z true).2 y :=
      congrArg (fun w : Σ s : K.acf 3, (D s).aP7 => (G w.1 w.2 y : E)) heq
    have dYy (u t : I) :
        ((H true).symm ⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : E × ℝ) =
          ((G (z false).1 (z false).2
            ⟨(u,afQ (flip true) 0),u.property,(afQ (flip true) 0).property⟩ : E),(t : ℝ)) := by
      have hpoint : (⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : B true) =
        ⟨G (z true).1 (z true).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          hMB true (G _ _ _).property⟩ := Subtype.ext (aQ4 _)
      rw [hpoint,oA true,aQ4]
    let y := (G (z false).1 (z false).2).symm ⟨x,hx false⟩
    let u : I := ⟨(y : ℝ × ℝ).1,y.property.1⟩
    let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
    have hy : (G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩ : E) = x :=
      congrArg Subtype.val ((G _ _).apply_symm_apply ⟨x,hx false⟩)
    have h₀ := kgC (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false) u t
    have h₁ := kgC (H true) (G (z false).1 (z false).2)
      cps (flip true) dYy u t
    simpa only [hy] using h₀.trans h₁.symm
  · let side : Bool → Bool := Bool.rec b c
    have ao6 (i : Bool) : x ∈ (D (z i).1).side (z i).2 (side i) := by
      cases i
      · exact (D (z false).1).cMb _ _ hb
      · exact (D (z true).1).cMb _ _ hc
    choose t ht using fun i => iQf (G (z i).1 (z i).2)
      (side i) (hL _ _ _) (hx i) (ao6 i)
    have hball (i : Bool) := (D (z i).1).mNg (z i).2
      (G (z i).1 (z i).2) (hW _ _) (hZ _ _) (hL _ _) (side i)
    have dUq := hball false
    change c8 ℝ ((D (z false).1).side (z false).2 b) _ at dUq
    rw [kH] at dUq
    have aqI := dUq.fus (hball true)
    have hq := aaWP aqI
    have he (i : Bool) := aaWQ (H i) (G (z i).1 (z i).2)
      (hMB i) (flip i) (side i) (oA i) (axC _ _ _) (t i)
    have he' (i : Bool) :
        eg6 (H i) ⟨x,hMB i (hx i)⟩ =
          {AffineMap.lineMap (G (z i).1 (z i).2 (ag3 (side i) 0) : E)
            (G (z i).1 (z i).2 (ag3 (side i) 1) : E) (1/4 : ℝ),
          AffineMap.lineMap (G (z i).1 (z i).2 (ag3 (side i) 0) : E)
            (G (z i).1 (z i).2 (ag3 (side i) 1) : E) (3/4 : ℝ)} := by
      simpa only [ht] using he i
    exact (he' false).trans (hq.trans (he' true).symm)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaVn
    {E X : Type*} [Qk E] [Qn ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (z : Bool → Σ s : K.acf 3, (D s).aP7) (A B : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hMB : ∀ i, (D (z i).1).carrier (z i).2 ⊆ B i) (flip : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G (z i).1 (z i).2
        ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G _ _ _).property⟩ : E × ℝ) =
        ((G (z i).1 (z i).2
          ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : ∀ i, x ∈ (D (z i).1).carrier (z i).2) (hxS : g x ∉ S) :
    (bYO (H false) ⟨x,hMB false (hx false)⟩ : E) =
      bYO (H true) ⟨x,hMB true (hx true)⟩ := by
  have href := (kgz K g hgi D G hW hZ hL axC
    z A B H hMB flip oA hx hxS).1
  rcases gTf K g hgi D (z false) (z true)
    (hx false) (hx true) hxS with heq | ⟨b,c,hb,hc,_⟩
  · have cps : (D (z false).1).carrier (z false).2 ⊆ B true := by
      exact (congrArg (fun w : Σ s : K.acf 3, (D s).aP7 =>
        (D w.1).carrier w.2) heq).subset.trans (hMB true)
    have aQ4 (y : Square) : (G (z false).1 (z false).2 y : E) = G (z true).1 (z true).2 y :=
      congrArg (fun w : Σ s : K.acf 3, (D s).aP7 => (G w.1 w.2 y : E)) heq
    have dYy (u t : I) :
        ((H true).symm ⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : E × ℝ) =
          ((G (z false).1 (z false).2
            ⟨(u,afQ (flip true) 0),u.property,(afQ (flip true) 0).property⟩ : E),(t : ℝ)) := by
      have hpoint : (⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : B true) =
        ⟨G (z true).1 (z true).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          hMB true (G _ _ _).property⟩ := Subtype.ext (aQ4 _)
      rw [hpoint,oA true,aQ4]
    let y := (G (z false).1 (z false).2).symm ⟨x,hx false⟩
    let u : I := ⟨(y : ℝ × ℝ).1,y.property.1⟩
    let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
    have hy : (G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩ : E) = x :=
      congrArg Subtype.val ((G _ _).apply_symm_apply ⟨x,hx false⟩)
    have h₀ := kgr (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false) u t
    have h₁ := kgr (H true) (G (z false).1 (z false).2)
      cps (flip true) dYy u t
    simpa only [hy] using h₀.trans h₁.symm
  · let side : Bool → Bool := Bool.rec b c
    have ao6 (i : Bool) : x ∈ (D (z i).1).side (z i).2 (side i) := by
      cases i
      · exact (D (z false).1).cMb _ _ hb
      · exact (D (z true).1).cMb _ _ hc
    choose t ht using fun i => iQf (G (z i).1 (z i).2)
      (side i) (hL _ _ _) (hx i) (ao6 i)
    have hm (i : Bool) := aaVj (H i) (G (z i).1 (z i).2)
      (hMB i) (flip i) (side i) (oA i) (axC _ _ _) (t i)
    have hm' (i : Bool) :
        (bYO (H i) ⟨x,hMB i (hx i)⟩ : E) =
          (1/2 : ℝ) • (x + beA (H i) ⟨x,hMB i (hx i)⟩) := by
      simpa only [ht] using hm i
    rw [hm' false,hm' true,href]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
def cwL (s t : I) : I :=
  ⟨(1-(t : ℝ))*(s : ℝ)+(t : ℝ)*(1-(s : ℝ)),by
    obtain ⟨hs0,hs1⟩ := s.property
    obtain ⟨ht0,ht1⟩ := t.property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hs0)
        (mul_nonneg ht0 (sub_nonneg.mpr hs1))
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hs1),mul_nonneg ht0 hs0]⟩
@[simp] theorem aaWq (s : I) : cwL s 0 = s := by
  apply Subtype.ext
  simp [cwL]
@[simp] theorem aaWr (s : I) : cwL s 1 = unitInterval.symm s := by
  apply Subtype.ext
  simp [cwL,unitInterval.symm]
@[simp] theorem afzc (t : I) : cwL 0 t = t := by
  apply Subtype.ext
  simp [cwL]
@[simp] theorem afzd (t : I) : cwL 1 t = unitInterval.symm t := by
  apply Subtype.ext
  simp [cwL,unitInterval.symm]
theorem aaWs (b : Bool) (s t : I) :
    afQ b (cwL (afQ b s) t) = cwL s t := by
  cases b
  · rfl
  · apply Subtype.ext
    change 1-((1-(t : ℝ))*(1-(s : ℝ))+(t : ℝ)*(1-(1-(s : ℝ)))) =
      (1-(t : ℝ))*(s : ℝ)+(t : ℝ)*(1-(s : ℝ))
    ring
theorem aaWt (s t : I) :
    bKb (cwL s t) = cwL (bKb s) t := by
  apply Subtype.ext
  change 1/4+((1-(t : ℝ))*(s : ℝ)+(t : ℝ)*(1-(s : ℝ)))/2 =
    (1-(t : ℝ))*(1/4+(s : ℝ)/2)+(t : ℝ)*(1-(1/4+(s : ℝ)/2))
  ring
def aU0 {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) (t : I) : B :=
  c41 H x (cwL ⟨(H.symm x : E × ℝ).2,(H.symm x).property.2⟩ t)
theorem aaWu {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) :
    Continuous (fun z : B × I => aU0 H z.1 z.2) := by
  unfold aU0 c41 cwL
  fun_prop
@[simp] theorem mIf {E : Type*} [TopologicalSpace E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) :
    aU0 H x 0 = x := by
  simp only [aU0,aaWq,c41]
  exact H.apply_symm_apply x
theorem kgA
    {E : Type*} [Qa E] {A B M : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (u s t : I) :
    (aU0 H ⟨G ⟨(u,s),u.property,s.property⟩,hMB (G _).property⟩ t : E) =
      G ⟨(u,cwL s t),u.property,(cwL s t).property⟩ := by
  have h0 := dYv H G hMB flip oA u s
  have hs : (⟨(H.symm ⟨G ⟨(u,s),u.property,s.property⟩,hMB (G _).property⟩ : E × ℝ).2,
      (H.symm _).property.2⟩ : I) = afQ flip s := Subtype.ext (congrArg Prod.snd h0)
  rw [aU0,hs,mNl H G hMB flip oA,
    aaWs]
theorem aaWp
    {E : Type*} [Qk E] [Qn ℝ E]
    {A B M : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (G : Square ≃ₜ M)
    (hMB : M ⊆ B) (flip b : Bool)
    (oA : ∀ (u t : I),
      (H.symm ⟨G ⟨(u,afQ flip t),u.property,(afQ flip t).property⟩,
        hMB (G _).property⟩ : E × ℝ) =
        ((G ⟨(u,afQ flip 0),u.property,(afQ flip 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ t, (G (ag3 b t) : E) =
      AffineMap.lineMap (G (ag3 b 0) : E) (G (ag3 b 1) : E) (t : ℝ))
    (s t : I) :
    (aU0 H ⟨G (ag3 b s),hMB (G _).property⟩ t : E) =
      AffineMap.lineMap (G (ag3 b s) : E)
        (beA H ⟨G (ag3 b s),hMB (G _).property⟩ : E) (t : ℝ) := by
  have hi : (aU0 H ⟨G (ag3 b s),hMB (G _).property⟩ t : E) =
      G (ag3 b (cwL s t)) := by
    cases b
    · exact kgA H G hMB flip oA 0 s t
    · exact kgA H G hMB flip oA 1 s t
  rw [hi,iQe H G hMB flip b oA kH s,
    kH (cwL s t),kH s]
  simp only [AffineMap.lineMap_apply_module,cwL]
  module
theorem qYK
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hC : ∀ x, (C x : E) = H (a56 A x)) (x : akL H) (t : I) :
    (aU0 C x t : E) =
      aU0 H ⟨x,bul H x.property⟩ t := by
  let y := C.symm x
  have hx : (x : E) = H (a56 A y) := by
    simpa only [y,C.apply_symm_apply] using hC y
  have hsource : H.symm ⟨x,bul H x.property⟩ = a56 A y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  have ju : (⟨(H.symm ⟨x,bul H x.property⟩ : E × ℝ).2,
      (H.symm _).property.2⟩ : I) = bKb ⟨(y : E × ℝ).2,y.property.2⟩ := by
    apply Subtype.ext
    exact congrArg (fun z : (A ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).2) hsource
  rw [aU0,qY4 H C hC,aU0,
    ju,←aaWt]
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab4P
    {E ι κ : Type*} [TopologicalSpace E] [Zero E]
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    {cut alpha beta : ℝ}
    (ha : cut < alpha) (hab : alpha < beta) (hb : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (bex : frontier R ⊆ rG phi ⁻¹' {(alpha : C0), (beta : C0)})
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c (x, t)))).1 = g x) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) ∧
      ∃ (oF : C(H0, H0)) (n : Bool → ℕ) (j : (Σ s : Bool, Fin (n s)) → ℝ × ℝ → X0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 oF) ∧
        Nonempty (phi.HomotopyRel oF B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel oF B0) ∧
        Nonempty ((q5 phi).HomotopyRel
          (q5 oF) (interior R)ᶜ) ∧
        R ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta ∧
        b3M e R oF a b ∧
        (∀ side : Bool, alo e (R ∩ wM oF ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b))) ∧
        (∀ side : Bool,
          let N := R ∩ wM oF ⁻¹'
            AddCircle.nV p (if side then b else a) (if side then a + p else b)
          ∀ x : N, Function.Injective
            (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : N ⊆ R)) x)) ∧
        (∀ theta : C0, (frontier R ∩ wM oF ⁻¹' {theta}).Nonempty) ∧
        (∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Ann) =
          R ∩ wM oF ⁻¹' {((if s then b else a : ℝ) : C0)}) ∧
        Pairwise (fun i k => Disjoint (j i '' Ann) (j k '' Ann)) ∧
        ∀ i, e5 e (j i) Ann ∧
          Topology.IsEmbedding (fun z : Ann => j i z) ∧
          (∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
            j i z ∈ frontier R) ∧
          (∃ aeY ∈ ({alpha, beta} : Set ℝ), ∃ awi ∈ ({alpha, beta} : Set ℝ),
            ∃ f : C(Ann, unitInterval × C0), IsCoveringMap f ∧
              (∀ z : Ann, q5 oF (j i z) =
                bw4 aeY awi
                  ((if i.1 then b else a : ℝ) : C0) (f z)) ∧
              dKk e R (j i) oF f) := by
  obtain ⟨a, ha', b, hb', hreg, psi, A, hA, hAR, nT, hnormal,
      aad, ⟨aXE⟩, ⟨auY⟩, ⟨b3G⟩, fq, geometry, yP, ahw⟩ :=
    ab61 e d hd phi jw F0 hI
      ha hab.le hb hR a2j hK hne hr c hc hi ho hzero kH g hg ad7
  have nbi : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta := by
    rw [hnormal]
    exact hR
  have ab7o : frontier R ⊆ rG psi ⁻¹' {(alpha : C0), (beta : C0)} := by
    rw [hnormal]
    exact bex
  have hcover (theta : ℝ) (_ : theta ∈ ({a, b} : Set ℝ)) :
      IsCoveringMap (bnJ phi (frontier R) theta) :=
    ab7p
      hK phi hr c hi hzero g hg ad7 (theta : C0)
  obtain ⟨oF, n, j, alb, ⟨gYm⟩, ⟨dKi⟩, kJ, e45, acg,
      hdis, inW, G, _, _⟩ :=
    ab7j hd phi psi aad auY hI.1 hA hAR nT
      (by linarith [ha'.1]) (by linarith [ha'.2, hb'.1]) (by linarith [hb'.2])
      hreg geometry hcover yP ha hab hb nbi ab7o
  have ab7q := ab7n
    e phi psi oF hI.1 hA hAR nT
    (by linarith [ha'.1]) (by linarith [ha'.2, hb'.1]) (by linarith [hb'.2])
    hreg geometry kJ
    (nbh hK hne phi c hzero g hg
      (fun x => ad7 x 0 (by constructor <;> linarith)) a)
  refine ⟨a, ha', b, hb', hreg, oF, n, j, alb, ⟨aXE.trans gYm⟩, ⟨dKi⟩,
    ⟨b3G.trans G⟩, e45,
    geometry.ab7i kJ dKi ha hab.le hb e45,
    ?_, ab7q, ?_, acg, hdis, inW⟩
  · intro side
    rw [kJ]
    exact ahw side
  · intro theta
    rw [kJ]
    exact fq theta
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
def kp6 {ι : Type*}
    (e : ι → Qb X0 V3) (R : Set X0)
    (phi : C(H0, H0)) (j : V2 → X0) (theta : C0)
    (alpha beta a b : ℝ) : Prop :=
  ∃ (param : ℝ → V2) (k : C(unitInterval, X0)),
    fF param (Icc (0 : ℝ) 1) ∧
    e5 e (j ∘ param) (Icc (0 : ℝ) 1) ∧
    (∀ t : unitInterval, param t ∈ D ∧ j (param t) = k t) ∧
    Topology.IsEmbedding k ∧ k 0 ≠ k 1 ∧ range k ⊆ j '' D ∧
    (∀ t, k t ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
    (∀ t, k t ∈ interior R ↔ t ≠ 0 ∧ t ≠ 1) ∧
    ∃ F : ((q5 phi).comp k).HomotopyRel
        (ContinuousMap.const unitInterval (q5 phi (k 0)))
        ({0, 1} : Set unitInterval),
      ∀ s t, (Q0 (F (s, t))).1.1 = theta ∧
        (Q0 (F (s, t))).2 ∈ AddCircle.nV p alpha beta ∧
        (Q0 (F (s, t))).1.2 ∈ AddCircle.nV p a b
theorem ab4J
    {ι : Type*} {e : ι → Qb X0 V3}
    (phi : C(H0, H0)) {R : Set X0} (hR : IsClosed R)
    (j : V2 → X0) (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjR : MapsTo j D R)
    (lW : ∀ z : D, (z : V2) ∈ Q ↔ j z ∈ frontier R)
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (ha : aZj < a) (hb : b < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (theta : C0) (apq : ∀ z : D, aau phi (j z) = theta)
    (hnot : ¬ InjOn (fun z => q5 phi (j z)) Q) :
    kp6 e R phi j theta alpha beta a b := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let f : C(D, j '' D) := ⟨fun z => ⟨j z, ⟨z, z.property, rfl⟩⟩,
    hj.continuousOn.domRestrict.subtype_mk _⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      exact hi.injective (congrArg (fun z : j '' D => (z : X0)) h)
    · rintro ⟨y, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let H : D ≃ₜ j '' D := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed
    f.continuous f.continuous.isClosedMap
  have hH (z : D) : (H z : X0) = j z := rfl
  simp only [InjOn] at hnot
  push Not at hnot
  obtain ⟨x, hx, y, hy, heq, hne⟩ := hnot
  obtain ⟨param, k, u7, i0I, aCY, cLy, hk0, _, cIE, hkS, bbt, bFi, F, hF⟩ :=
    ab4l phi hR (image_subset_iff.mpr hjR) H j hj
      (fun z => (hH z).symm) (fun z => by rw [hH]; exact (lW z).symm)
      aal aam ha hb (fun z hz => fO (hjR hz))
      (fun z hz => kJ (hjR hz)) theta (fun z hz => apq ⟨z, hz⟩) x y hx hy hne heq
  refine ⟨param, k, u7, i0I, aCY, cLy, cIE, hkS, bbt, bFi, ?_⟩
  rw [hk0]
  exact ⟨F, hF⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
theorem ab31
    {ι κ : Type*} (e : ι → Qb X0 V3)
    (d : κ → Qb X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (hI : alo e R)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {cut alpha beta aZj u v : ℝ}
    (aal : cut < alpha) (aam : beta < cut + p)
    (hu : aZj < u) (hv : v < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p u v)
    (j : ℝ × ℝ → X0) (hj : j '' Ann ⊆ frontier R)
    (c : C(Ann, unitInterval × C0)) (hc : IsCoveringMap c)
    (aeY awi : ℝ) (theta : C0)
    (hvalue : ∀ z : Ann, q5 phi (j z) =
      bw4 aeY awi theta (c z)) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ t ∈ ({a, b} : Set ℝ), bVg e R phi (t : C0)) ∧
      ∃ (psi : C(H0, H0)) (A : Set X0), Qi A ∧ A ⊆ interior R ∧
        (∀ x ∉ A, q5 psi x = q5 phi x) ∧
        rG psi = rG phi ∧
        wM psi = wM phi ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
        cFe e R psi a b ∧
        (∀ xi : C0, (frontier R ∩ aau psi ⁻¹' {xi}).Nonempty) ∧
        (∀ t ∈ ({a, b} : Set ℝ), ∀ S : Set X0, S.Nonempty →
          S ⊆ R ∩ aau psi ⁻¹' {(t : C0)} →
          (∀ x ∈ S, connectedComponentIn
            (R ∩ aau psi ⁻¹' {(t : C0)}) x = S) →
          (S ∩ frontier R).Nonempty) ∧
        ∀ side : Bool, alo e (R ∩ aau psi ⁻¹'
          AddCircle.nV p (if side then b else a) (if side then a + p else b)) := by
  obtain ⟨a, ha, b, hb, hreg, eta, A, hA, hAR, i0F, rrv, rrw,
      jh, ⟨buz⟩, ⟨bh8⟩, ⟨nac⟩, ahw, hinj, fq⟩ :=
    ab34 e d hd phi jw F0 hI.1
      j hj c hc aeY awi theta hvalue
  have geometry : cFe e R eta a b := by
    refine ⟨ahw, ?_⟩
    intro t ht x
    let incl := ContinuousMap.inclusion
      (inter_subset_left : R ∩ aau eta ⁻¹' {(t : C0)} ⊆ R)
    let ambient : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
    change Function.Injective (FundamentalGroup.map (ambient.comp incl) x)
    rw [FundamentalGroup.map_comp]
    exact (a2j (incl x)).comp ((hinj t ht).2 x)
  have ab35 : R ⊆ rG eta ⁻¹' AddCircle.nV p alpha beta := by
    rw [rrv]
    exact fO
  have ab36 : R ⊆ wM eta ⁻¹' AddCircle.nV p u v := by
    rw [rrw]
    exact kJ
  obtain ⟨psi, B, hB, hBR, kp2, gYi, gYj, aad, ⟨aXE⟩, auY,
      ⟨nad⟩, bt1, aqt⟩ :=
    ab37 e d hd phi eta jh bh8
      hI hA hAR i0F (by linarith [ha.1]) (by linarith [ha.2, hb.1])
      (by linarith [hb.2]) hreg geometry aal aam hu hv ab35 ab36
  have hsupport : A ∪ B ⊆ interior R := union_subset hAR hBR
  have nT (x : X0) (hx : x ∉ A ∪ B) :
      q5 psi x = q5 phi x :=
    (kp2 x (fun h => hx (Or.inr h))).trans
      (i0F x (fun h => hx (Or.inl h)))
  refine ⟨a, ha, b, hb, hreg, psi, A ∪ B, hA.union hB, hsupport, nT,
    gYi.trans rrv, gYj.trans rrw, aad,
    ⟨buz.trans aXE⟩, auY, ⟨nac.trans nad⟩, bt1, ?_, aqt, ?_⟩
  · intro xi
    obtain ⟨x, ag8, bzu⟩ := fq xi
    refine ⟨x, ag8, ?_⟩
    change aau psi x = xi
    rw [bBy,
      kp2 x (fun h => ag8.2 (hBR h)), ← bBy]
    exact bzu
  · apply ab33 psi hI
      (fun side => ⟨(bt1.aHW side).1, (bt1.aHW side).2.1⟩)
    intro t ht x hx
    exact aqt t ht
      (connectedComponentIn (R ∩ aau psi ⁻¹' {(t : C0)}) x)
      ⟨x, mem_connectedComponentIn hx⟩ (connectedComponentIn_subset _ _)
      (fun y hy => (connectedComponentIn_eq hy).symm)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace IsCoveringMap
theorem ab56
    {X Y A : Type*} [Qa X] [Qa Y] [Qa A]
    [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace A]
    [SimplyConnectedSpace A] [Qm A]
    {c : C(X, Y)} (hc : IsCoveringMap c) (base : C(A, Y))
    (hbase : Function.Injective base) (a0 : A) :
    ∃ (n : ℕ) (face : Fin n → C(A, X)),
      (∀ i, Topology.IsEmbedding (face i)) ∧
      Pairwise (fun i k => Disjoint (range (face i)) (range (face k))) ∧
      (⋃ i, range (face i)) = c ⁻¹' range base ∧
      ∀ i t, c (face i t) = base t := by
  classical
  let B : Set X := c ⁻¹' {base a0}
  have hB : Qi B := (isClosed_singleton.preimage c.continuous).isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : DiscreteTopology B := (hc (base a0)).discreteTopology_fiber
  let : Finite B := finite_of_compact_of_discrete
  let : Fintype B := Fintype.ofFinite B
  have hex (x : B) := hc.existsUnique_continuousMap_lifts base a0 x x.property
  choose lift hlift hunique using hex
  have jU (x : B) (t : A) : c (lift x t) = base t := congr_fun (hlift x).2 t
  have hi (x : B) : Topology.IsEmbedding (lift x) := by
    apply (lift x).continuous.isClosedEmbedding ?_ |>.isEmbedding
    intro s t hst
    apply hbase
    exact (jU x s).symm.trans ((congrArg c hst).trans (jU x t))
  have hdis : Pairwise (fun x y : B => Disjoint (range (lift x)) (range (lift y))) := by
    intro x y hxy
    apply disjoint_left.mpr
    rintro z ⟨s, rfl⟩ ⟨t, hts⟩
    have hts' : t = s := hbase ((jU y t).symm.trans
      ((congrArg c hts).trans (jU x s)))
    subst t
    have heq := hc.eq_of_comp_eq (lift y).continuous (lift x).continuous
      ((hlift y).2.trans (hlift x).2.symm) s hts
    apply hxy
    apply Subtype.ext
    exact ((hlift x).1).symm.trans ((congr_fun heq a0).symm.trans (hlift y).1)
  have oL : (⋃ x : B, range (lift x)) = c ⁻¹' range base := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, t, rfl⟩ := mem_iUnion.mp hx
      exact ⟨t, (jU z t).symm⟩
    · rintro ⟨t, ht⟩
      obtain ⟨L, hL, _⟩ := hc.existsUnique_continuousMap_lifts base t x ht.symm
      have hzero : L a0 ∈ B := congr_fun hL.2 a0
      let z : B := ⟨L a0, hzero⟩
      have heq : L = lift z := hunique z L ⟨rfl, hL.2⟩
      exact mem_iUnion.mpr ⟨z, t, by rw [← heq]; exact hL.1⟩
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B, fun i => lift (e.symm i), fun i => hi _,
    fun i k hik => hdis (fun h => hik (e.symm.injective h)), ?_, fun i t => jU _ t⟩
  rw [← oL]
  apply le_antisymm
  · exact iUnion_mono' (fun i => ⟨e.symm i, subset_rfl⟩)
  · intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e z, by simpa only [e.symm_apply_apply] using hz⟩
end IsCoveringMap
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem ab6t
    {alpha beta aeY awi : ℝ} (oT : beta < alpha + p)
    (h0 : aeY ∈ Icc alpha beta) (h1 : awi ∈ Icc alpha beta)
    (hne : aeY ≠ awi) (theta : C0) :
    Function.Injective (bw4 aeY awi theta) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  intro x y hxy
  have aae := congrArg Q0 hxy
  rw [c52,
    c52] at aae
  have hrange (s : unitInterval) :
      (awi - aeY) * (s : ℝ) + aeY ∈ Ico alpha (alpha + p) := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h0.1) (sub_nonneg.mpr s.property.2),
        mul_nonneg (sub_nonneg.mpr h1.1) s.property.1]
    · have hle : (awi - aeY) * (s : ℝ) + aeY ≤ beta := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h0.2) (sub_nonneg.mpr s.property.2),
          mul_nonneg (sub_nonneg.mpr h1.2) s.property.1]
      exact hle.trans_lt oT
  have hnormal := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hrange x.1) (hrange y.1)).mp
    (congrArg Prod.snd aae)
  apply Prod.ext
  · apply Subtype.ext
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) (add_right_cancel hnormal)
  · exact congrArg (fun z : (C0 × C0) × C0 => z.1.1) aae
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr.cp2
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
variable {α β : Type*} {e : α → Qb X V3}
  {d : β → Qb X V3} {phi : C(H, H)}
  {M : eEn e d phi} {uv : ℝ × ℝ} (m : cp2 M uv)
theorem abVV
    (hd : aex (Fin 1) (Fin 2) L d)
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)))
    (l u : ℝ) (hlu : l < u) :
    e5 e m.cWR (Q ×ˢ Icc l u) := by
  have aQt : ({(uv.1 : C), (uv.2 : C)} : Set C) = {(M.a : C), (M.b : C)} := by
    rcases huv with rfl | rfl
    · rfl
    · simp only [AddCircle.coe_add_period]
      exact pair_comm _ _
  let Auv : ∀ theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C),
      Ann ≃ₜ v7 M.eta theta := fun theta lX => M.annuli theta (aQt ▸ lX)
  let quv : ∀ theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C), (ℝ × ℝ) → X :=
    fun theta lX => M.parametrizations theta (aQt ▸ lX)
  let aAh := (uv.1 + uv.2 - p) / 2
  have hca : aAh < uv.1 := by dsimp [aAh]; linarith [m.short]
  have hvc : uv.2 < aAh + p := by dsimp [aAh]; linarith [m.short]
  obtain ⟨K, hK, hKS⟩ := dvh (a := l) (b := u) hlu
  have hv : fF (eEo uv.1 uv.2) K.space :=
    (K.wY (eEo uv.1 uv.2)).afb hK
  have akv : e5 d (cdo uv.1 uv.2) K.space :=
    (hd.cxg hv).congr
      (fun z _ => m8k uv.1 uv.2 z)
  have aCe : MapsTo (cdo uv.1 uv.2) K.space
      (frontier (wQ (ContinuousMap.id H) uv.1 uv.2)) := fun z hz =>
    m8l uv.1 uv.2 m.ordered m.short
      ⟨(hKS.subset hz).1, mem_univ _⟩
  obtain ⟨g, hg, hgv⟩ := rn2 hd M.eta M.ko8
    M.gXI hca m.ordered hvc (M.geometry.frontiers uv huv)
    Auv quv (fun theta lX => M.m8m theta (aQt ▸ lX))
    (fun theta lX => M.m8n theta (aQt ▸ lX))
    m.cE9 m.m8o
    (fun theta lX x hx => m.m8p theta (aQt ▸ lX) ⟨x, hx⟩ x.property)
    K hK (cdo uv.1 uv.2) akv aCe
  have hgq : e5 e m.cWR K.space := hg.congr (by
    intro z hz
    rw [hgv z hz, m.d0d z.1 (hKS.subset hz).1 z.2]
    change (m.cE9.symm ⟨cdo uv.1 uv.2 z, _⟩ : X) =
      (m.cE9.symm (c5V uv.1 uv.2 m.ordered m.short
        (⟨z.1, (hKS.subset hz).1⟩, (z.2 : C))) : X)
    apply congrArg Subtype.val
    apply congrArg m.cE9.symm
    apply Subtype.ext
    exact fx3 uv.1 uv.2 m.ordered m.short
      ⟨z.1, (hKS.subset hz).1⟩ z.2)
  exact hKS ▸ hgq
theorem abVW
    (hd : aex (Fin 1) (Fin 2) L d)
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ))) :
    e5 e m.cWR
      (Q ×ˢ Icc (m.width / 2) (p - m.width / 2)) :=
  m.abVV hd huv _ _ (by
    norm_num
    linarith [m.a7g])
end PoincareMT.aY.acr.cp2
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
theorem acvp
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R : Set X} (F : Bool → Set X)
    (hR : Qi R) (he : j3 e R) (hF : ∀ b, F b ⊆ frontier R)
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
    (nZ : ∀ x : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2), ∃ y : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : P2) ∈ frontier Ann)
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      ∃ B : aes e (g '' Ann) (f '' Ann) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    (∀ x : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2), ∃ y : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ depth 8 (y : P2) = -1) ∨
    ∃ k : P2 → X, e5 e k Ann ∧ IsEmbedding (fun x : Ann ↦ k x) ∧
      MapsTo k Ann R ∧ EqOn k f (Ann ∩ First) ∧ MapsTo k (Ann ∩ Last) (F true) ∧
      (∀ x ∈ Ann, k x ∈ frontier R ↔ x ∈ frontier Ann) ∧
      (∀ x ∈ Ann, k x ∈ F false ↔ depth 8 x = -1) ∧
      ((k '' Ann) ∩ (g '' Ann)) ∩ F false = {p} ∧
      Ann ∩ k ⁻¹' (g '' Ann) ⊆ Ann ∩ f ⁻¹' (g '' Ann) ∧
      EqOn k f (Ann ∩ k ⁻¹' (g '' Ann)) ∧
      Nat.card (ConnectedComponents (Ann ∩ k ⁻¹' (g '' Ann) : Set P2)) <
        Nat.card (ConnectedComponents (Ann ∩ f ⁻¹' (g '' Ann) : Set P2)) ∧
      (∀ x ∈ Ann ∩ frontier Ann, k x ∈ g '' Ann →
        ∃ B : aes e (g '' Ann) (k '' Ann) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      ∀ x ∈ Ann \ frontier Ann, k x ∈ g '' Ann →
        Nonempty (aes e (g '' Ann) (k '' Ann) (k x) false) := by
  classical
  obtain ⟨H, r, hr, hrS, hri, hrv, hinv, hd, cW⟩ := acvx
  let f' := f ∘ r
  let g' := g ∘ r
  have hvf (x : Ann) : f' x = f (H x) := congrArg f (hrv x)
  have hvg (x : Ann) : g' x = g (H x) := congrArg g (hrv x)
  have i2K : f' '' Ann = f '' Ann := nfG H hvf
  have himg : g' '' Ann = g '' Ann := nfG H hvg
  have hff : e5 e f' Ann := nfH hf hr hrS
  have hgf : e5 e g' Ann := nfH hg hr hrS
  have hffi : InjOn f' Ann := fun x hx y hy hxy ↦ hri hx hy (hfi (hrS hx) (hrS hy) hxy)
  have mNr : InjOn g' Ann := fun x hx y hy hxy ↦ hri hx hy (hgi (hrS hx) (hrS hy) hxy)
  have bgg : frontier Ann = frontier br9 ∪ frontier bw7 := by
    ext x
    simp only [bzm, mem_union, b8g, bY9]
  have hpf' (x : P2) (hx : x ∈ Ann) : f' x ∈ frontier R ↔
      x ∈ frontier br9 ∪ frontier bw7 := by
    rw [← bgg]
    exact (hfp (r x) (hrS hx)).trans (cW x hx)
  have hpg' (x : P2) (hx : x ∈ Ann) : g' x ∈ frontier R ↔
      x ∈ frontier br9 ∪ frontier bw7 := by
    rw [← bgg]
    exact (hgp (r x) (hrS hx)).trans (cW x hx)
  have hmf' (x : P2) (hx : x ∈ Ann) : f' x ∈ F false ↔ x ∈ frontier bw7 := by
    rw [bY9]
    change f (r x) ∈ F false ↔ _
    rw [aZ8 _ (hrS hx), hd x hx]
    constructor <;> intro h <;> linarith
  have hmg' (x : P2) (hx : x ∈ Ann) : g' x ∈ F false ↔ x ∈ frontier bw7 := by
    rw [bY9]
    change g (r x) ∈ F false ↔ _
    rw [a5U _ (hrS hx), hd x hx]
    constructor <;> intro h <;> linarith
  have hlf' : MapsTo f' (Ann ∩ frontier br9) (F true) := by
    intro x hx
    apply bRR
    refine ⟨hrS hx.1, ?_⟩
    change depth 8 (r x) = 1
    rw [hd x hx.1, (b8g x).mp hx.2]
    norm_num
  have hlg' : MapsTo g' (Ann ∩ frontier br9) (F true) := by
    intro x hx
    apply cFj
    refine ⟨hrS hx.1, ?_⟩
    change depth 8 (r x) = 1
    rw [hd x hx.1, (b8g x).mp hx.2]
    norm_num
  have ckH : ((f' '' Ann) ∩ (g' '' Ann)) ∩ F false = {p} := by rw [i2K, himg]; exact hpoint
  have ddL : ∀ x : (Ann ∩ g' ⁻¹' (f' '' Ann) : Set P2),
      ∃ y : (Ann ∩ g' ⁻¹' (f' '' Ann) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧
          (y : P2) ∈ frontier br9 ∪ frontier bw7 := by
    rw [i2K, ← bgg]
    apply rA2 H hvg _ nZ
    intro x
    rw [← hrv x]
    exact cW x x.property
  have hbf : ∀ x ∈ Ann, f' x ∈ g' '' Ann → f' x ∈ frontier R →
      ∃ B : aes e (f' '' Ann) (g' '' Ann) (f' x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0 := by
    intro x hx hfg hb
    obtain ⟨B, hBR, hBF⟩ := fq (r x) ⟨hrS hx, (hfp _ (hrS hx)).mp hb⟩ (himg ▸ hfg)
    rw [i2K, himg]
    exact B.ftG hBR hBF
  have hif : ∀ x ∈ Ann, f' x ∈ g' '' Ann → f' x ∈ interior R →
      Nonempty (aes e (f' '' Ann) (g' '' Ann) (f' x) false) := by
    intro x hx hfg hi
    obtain ⟨B⟩ := hinterior (r x) ⟨hrS hx, fun hb ↦ ((hfp _ (hrS hx)).mpr hb).2 hi⟩ (himg ▸ hfg)
    rw [i2K, himg]
    exact ⟨B.swap⟩
  obtain ⟨J, hJ, hJa⟩ := duB
  have hJs := hJa.trans dvD.symm
  have hh := acvE F hR he hF aRc bt9
    dic gd1 gY3 J hJ hJs
    (hJa.symm ▸ hff) (hJa.symm ▸ hgf) (hJa.symm ▸ hffi) (hJa.symm ▸ mNr)
    (hJa.symm ▸ (show MapsTo f' Ann R from fun x hx ↦ hfR (hrS hx)))
    (hJa.symm ▸ (show MapsTo g' Ann R from fun x hx ↦ hgR (hrS hx)))
    (hJa.symm ▸ hpf') (hJa.symm ▸ hpg') (hJa.symm ▸ hmf') (hJa.symm ▸ hmg')
    (hJa.symm ▸ hlf') (hJa.symm ▸ hlg') p (hJa.symm ▸ ckH)
    (hJa.symm ▸ ddL) (hJa.symm ▸ hbf) (hJa.symm ▸ hif)
  rw [hJa] at hh
  rcases hh with yP | hstep
  · apply Or.inl
    rw [i2K] at yP
    have wL (x : Ann) : g x = g' (H x) := by
      change g x = g (r (H x))
      rw [← hrv x, hinv x x.property]
    apply rA2 (Q := First) H wL _ yP
    intro x
    rw [← hrv x, bY9, hd x x.property]
    change -depth 8 (x : P2) = 1 ↔ depth 8 (x : P2) = -1
    constructor <;> intro h <;> linarith
  · obtain ⟨k', hk', hki', fyI, hkH', hkF', i2J, hkm', nfE, hsub', dI4,
      eCf, dgm, acvH⟩ := hstep
    let k := k' ∘ r
    have hk : e5 e k Ann := nfH hk' hr hrS
    have hkv (x : Ann) : k x = k' (H x) := congrArg k' (hrv x)
    have hki : IsEmbedding (fun x : Ann ↦ k x) := by
      have hv : (fun x : Ann ↦ k x) = (fun x : Ann ↦ k' x) ∘ H := funext hkv
      rw [hv]
      exact hki'.comp H.isEmbedding
    have aMM : k '' Ann = k' '' Ann := nfG H hkv
    have aRx (x : P2) (hx : x ∈ Ann) : k x ∈ frontier R ↔ x ∈ frontier Ann := by
      exact (i2J (r x) (hrS hx)).trans ((congrArg (fun Z : Set P2 ↦ r x ∈ Z) bgg).symm ▸ cW x hx)
    have dij (x : P2) (hx : x ∈ Ann) : k x ∈ F false ↔ depth 8 x = -1 := by
      change k' (r x) ∈ F false ↔ _
      rw [hkm' _ (hrS hx), bY9, hd x hx]
      constructor <;> intro h <;> linarith
    have acvI : EqOn k f (Ann ∩ First) := by
      intro x hx
      have hrH : r x ∈ frontier bw7 := by
        rw [bY9, hd x hx.1, show depth 8 x = -1 from hx.2]
        norm_num
      change k' (r x) = f x
      rw [hkH' ⟨hrS hx.1, hrH⟩]
      change f (r (r x)) = f x
      rw [hinv x hx.1]
    have nfI : MapsTo k (Ann ∩ Last) (F true) := by
      intro x hx
      apply hkF'
      refine ⟨hrS hx.1, ?_⟩
      rw [b8g, hd x hx.1, show depth 8 x = 1 from hx.2]
    have cpk : EqOn k f (Ann ∩ k ⁻¹' (g '' Ann)) := by
      intro x hx
      have hh := dI4 ⟨hrS hx.1, show k' (r x) ∈ g' '' Ann from himg.symm ▸ hx.2⟩
      change k' (r x) = f x
      exact hh.trans (congrArg f (hinv x hx.1))
    refine Or.inr ⟨k, hk, hki, (fun x hx ↦ fyI (hrS hx)), acvI, nfI, aRx,
      dij, ?_, ?_, cpk, ?_, ?_, ?_⟩
    · rw [aMM, ← himg]
      exact nfE
    · intro x hx
      exact ⟨hx.1, show f x ∈ g '' Ann from cpk hx ▸ hx.2⟩
    · rw [himg] at eCf
      rw [rA3 H (g '' Ann) hkv]
      exact eCf.trans_eq (rA3 H (g '' Ann) hvf)
    · intro x hx hxg
      obtain ⟨B, hBR, hBF⟩ := dgm (r x) (hrS hx.1) (himg.symm ▸ hxg)
        ((aRx x hx.1).mpr hx.2)
      rw [aMM, ← himg]
      exact B.ftG hBR hBF
    · intro x hx hxg
      have hi : k x ∈ interior R := by
        by_contra hn
        exact hx.2 ((aRx x hx.1).mp ⟨subset_closure (fyI (hrS hx.1)), hn⟩)
      obtain ⟨B⟩ := acvH (r x) (hrS hx.1) (himg.symm ▸ hxg) hi
      rw [aMM, ← himg]
      exact ⟨B.swap⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli.aht
open aef aAr
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {C D : Set P2} {f₀ f₁ : P2 → X}
theorem af0.acjb
    (U V : af0 e R W Ann Ann C D f₀ f₁)
    {r : ℝ} (hmap : V.map = U.map ∘ bus r)
    (hR : Qi R) (he : j3 e R)
    (hf : e5 e f₀ Ann) (hfi : InjOn f₀ Ann)
    (hfR : MapsTo f₀ Ann R)
    (aBq : ∀ x ∈ Ann, f₀ x ∈ frontier R ↔ x ∈ frontier Ann)
    (o9 : (C ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (C ∩ {p : P2 | depth 8 p = 1}).Nonempty) :
    ∃ M : dKp V.first f₀ (R \ V.map '' akT 1) C,
    ∃ k : P2 → X, e5 e k Rect ∧
      IsEmbedding (fun p : Rect => k p) ∧ MapsTo k Rect (R \ V.map '' akT 1) ∧
      (∀ p ∈ Rect, k p ∈ frontier (R \ V.map '' akT 1) ↔ p ∈ frontier Rect) ∧
      k '' Rect = f₀ '' M.carrier ∧ k '' frontier Rect = f₀ '' frontier M.carrier ∧
      k '' Rect = (f₀ '' Ann) ∩ (R \ V.map '' akT 1) ∧
      (∀ p ∈ Rect, k p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ t ∈ I, k (0,t) = a2n U r (true,true) (0,t)) ∧
      (∀ t ∈ I, k (1,t) = a2n U r (false,false) (0,t)) := by
  obtain ⟨M⟩ := af0.acjc
    V hR he hfR aBq o9 hinner
  have hci : InjOn V.first source := fun _ hx _ hy h =>
    congrArg Subtype.val (V.dgz.injective
      (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hy⟩) h)
  have hvi : InjOn V.map iG := fun _ hx _ hy h =>
    congrArg Subtype.val (V.embedding.injective (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hy⟩) h)
  obtain ⟨k,hk,hki,hkQ,hkp,himage,fq,aqU,hleft,hright⟩ :=
    M.rw9 V.cVp hci hf hfi aBq false
      hvi V.d0w V.cwD
  have hex := rxc false hfR hvi V.d0w
    V.cwD M.ejW M.cover M.contact
  refine ⟨M,k,hk,hki,hkQ,hkp,himage,fq,himage.trans hex.symm,
    fun p hp => (aqU p hp).1,?_,?_⟩
  · intro t ht
    refine (hleft t ht).trans ((congrFun hmap _).trans ?_)
    simpa only [sign,if_true,Bool.false_eq_true,if_false] using
      kre U r false true t
  · intro t ht
    refine (hright t ht).trans ((congrFun hmap _).trans ?_)
    simpa only [sign,if_true,Bool.false_eq_true,if_false] using
      kre U r false false t
theorem af0.acjd
    (U V : af0 e R W Ann Ann C D f₀ f₁)
    {r : ℝ} (hmap : V.map = U.map ∘ bus r)
    (hR : Qi R) (he : j3 e R)
    (hf : e5 e f₁ Ann) (hfi : InjOn f₁ Ann)
    (hfR : MapsTo f₁ Ann R)
    (aBq : ∀ x ∈ Ann, f₁ x ∈ frontier R ↔ x ∈ frontier Ann)
    (o9 : (D ∩ {p : P2 | depth 8 p = -1}).Nonempty)
    (hinner : (D ∩ {p : P2 | depth 8 p = 1}).Nonempty) :
    ∃ M : dKp V.second f₁ (R \ V.map '' akT 1) D,
    ∃ k : P2 → X, e5 e k Rect ∧
      IsEmbedding (fun p : Rect => k p) ∧ MapsTo k Rect (R \ V.map '' akT 1) ∧
      (∀ p ∈ Rect, k p ∈ frontier (R \ V.map '' akT 1) ↔ p ∈ frontier Rect) ∧
      k '' Rect = f₁ '' M.carrier ∧ k '' frontier Rect = f₁ '' frontier M.carrier ∧
      k '' Rect = (f₁ '' Ann) ∩ (R \ V.map '' akT 1) ∧
      (∀ p ∈ Rect, k p ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ t ∈ I, k (0,t) = a2n U r (true,false) (0,t)) ∧
      (∀ t ∈ I, k (1,t) = a2n U r (false,true) (0,t)) := by
  obtain ⟨M⟩ := af0.acje
    V hR he hfR aBq o9 hinner
  have hci : InjOn V.second source := fun _ hx _ hy h =>
    congrArg Subtype.val (V.dgA.injective
      (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hy⟩) h)
  have hvi : InjOn V.map iG := fun _ hx _ hy h =>
    congrArg Subtype.val (V.embedding.injective (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hy⟩) h)
  obtain ⟨k,hk,hki,hkQ,hkp,himage,fq,aqU,hleft,hright⟩ :=
    M.rw9 V.cVq hci hf hfi aBq true
      hvi V.d0x V.cEj
  have hex := rxc true hfR hvi V.d0x
    V.cEj M.ejW M.cover M.contact
  refine ⟨M,k,hk,hki,hkQ,hkp,himage,fq,himage.trans hex.symm,
    fun p hp => (aqU p hp).1,?_,?_⟩
  · intro t ht
    refine (hleft t ht).trans ((congrFun hmap _).trans ?_)
    simpa only [sign,if_true,Bool.not_true] using kre U r true true t
  · intro t ht
    refine (hright t ht).trans ((congrFun hmap _).trans ?_)
    simpa only [sign,Bool.false_eq_true,if_false,if_true,Bool.not_false] using
      kre U r true false t
end PoincareMT.aY.dO.Annuli.aht
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def dvw (δ t₀ t₁ : ℝ) (b : Bool) : P2 →ᴬ[ℝ] P2 :=
  ((δ * sign b) • (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousAffineMap.const ℝ P2 t₀ +
      (t₁-t₀) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
theorem cM5 (δ t₀ t₁ : ℝ) (b : Bool) (p : P2) :
    dvw δ t₀ t₁ b p = (δ * (sign b * p.1),(1-p.2)*t₀+p.2*t₁) := by
  change (δ * sign b * p.1,t₀+(t₁-t₀)*p.2) = _
  apply Prod.ext <;> dsimp <;> ring
theorem kri {δ t₀ t₁ : ℝ} (hδ : 0 < δ)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (b : Bool) :
    BijOn (dvw δ t₀ t₁ b) (parameter 1) (parameter δ) := by
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1-t)*t₀+t*t₁ ∈ Icc (0 : ℝ) 1 := by
    rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [mul_zero,mul_one,zero_add,add_zero]
    · exact ht
    · exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rw [cM5]
    refine ⟨?_,hin p.2 hp.2⟩
    have hs : sign b * p.1 ∈ Icc (-1 : ℝ) 1 := by
      cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
      · exact hp.1
      · exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
    exact ⟨by nlinarith [hs.1],by nlinarith [hs.2]⟩
  · intro p hp q hq heq
    rw [cM5,cM5] at heq
    have h0 := congrArg Prod.fst heq
    have h1 := congrArg Prod.snd heq
    apply Prod.ext
    · have hsg : sign b * p.1 = sign b * q.1 := mul_left_cancel₀ hδ.ne' h0
      have i1X := congrArg (fun s => sign b * s) hsg
      simpa only [ejX] using i1X
    · rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp at h1 <;> nlinarith
  · intro p hp
    have hx : sign b * p.1 / δ ∈ Icc (-1 : ℝ) 1 := by
      have hs : sign b * p.1 ∈ Icc (-δ) δ := by
        cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
        · exact hp.1
        · exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
      exact ⟨(le_div_iff₀ hδ).mpr (by linarith [hs.1]),
        (div_le_iff₀ hδ).mpr (by linarith [hs.2])⟩
    have hxval : δ * (sign b * (sign b * p.1 / δ)) = p.1 := by
      rw [← mul_div_assoc,ejX,mul_div_cancel₀ _ hδ.ne']
    rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨(sign b * p.1 / δ,p.2),⟨hx,hp.2⟩,?_⟩
      rw [cM5]
      simp only [mul_zero,mul_one,zero_add,hxval]
    · refine ⟨(sign b * p.1 / δ,1-p.2),⟨hx,by
        exact ⟨by linarith [hp.2.2],by linarith [hp.2.1]⟩⟩,?_⟩
      rw [cM5,hxval]
      apply Prod.ext
      · rfl
      · dsimp; ring
theorem acjq (δ t₀ t₁ : ℝ) (b : Bool) :
    fF (dvw δ t₀ t₁ b) (parameter 1) := by
  have h := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := h
  exact ⟨K,hK,hKs,K.wY (dvw δ t₀ t₁ b)⟩
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
def aIW (U : af0 e R W S T C D f₀ f₁)
    (r δ t₀ t₁ : ℝ) (j b : Bool) : P2 → X :=
  a2n U r (b,if j then !b else b) ∘ dvw δ t₀ t₁ b
theorem krj
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qi R) (he : j3 e R) {r δ t₀ t₁ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (j b : Bool) :
    e5 e (aIW U r δ t₀ t₁ j b) (parameter 1) ∧
      IsEmbedding (fun p : parameter 1 => aIW U r δ t₀ t₁ j b p) ∧
      MapsTo (aIW U r δ t₀ t₁ j b) (parameter 1)
        (frontier (R \ U.map '' akT r)) ∧
      aIW U r δ t₀ t₁ j b '' parameter 1 =
        U.map '' rE r δ (b,if j then !b else b) ∧
      (∀ t : ℝ, aIW U r δ t₀ t₁ j b (0,t) =
        a2n U r (b,if j then !b else b) (0,(1-t)*t₀+t*t₁)) ∧
      (∀ p ∈ parameter 1, aIW U r δ t₀ t₁ j b p ∈ frontier R ↔
        p.2=0 ∨ p.2=1) := by
  have hbij := kri hδ horder b
  obtain ⟨hB,hBi,hBQ,_,_,hBp,a8c⟩ :=
    rxm U hR he hδ hδr hr1 (b,if j then !b else b)
  have hA := acjq δ t₀ t₁ b
  have hA' := hA
  obtain ⟨K,hK,hKs,_⟩ := hA'
  have hPL : e5 e (aIW U r δ t₀ t₁ j b)
      (parameter 1) := hKs ▸ hB.afH K hK (hKs.symm ▸ hA)
        (fun p hp => hbij.1 (hKs.subset hp))
  let : CompactSpace (parameter 1) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hPL,?_,hBQ.comp hbij.1,?_,?_,?_⟩
  · apply (hPL.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro p q hpq
    have hab := congrArg Subtype.val (hBi.injective
      (a₁ := ⟨_,hbij.1 p.property⟩) (a₂ := ⟨_,hbij.1 q.property⟩) hpq)
    exact Subtype.ext (hbij.2.1 p.property q.property hab)
  · change (_ ∘ _) '' _ = _
    rw [Set.image_comp,hbij.image_eq,a8c]
  · intro t
    simp only [aIW,Function.comp_apply,cM5,mul_zero]
  · intro p hp
    change a2n U r (b,if j then !b else b) (dvw δ t₀ t₁ b p) ∈
      frontier R ↔ _
    rw [hBp _ (hbij.1 hp),cM5]
    rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp
    · simp only [mul_zero,mul_one,add_zero]
      constructor <;> rintro (h|h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
end PoincareMT.aY.dO.Annuli.aqN
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] dfE dHm
theorem z7G
    (Q : l5.{u})
    (T : Qj CylModel (𝓡 3) e8 Q.carrier ∞)
    (c : Qb e8 Q.carrier)
    (hc : Qf CylModel (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : c.source = univ ×ˢ Ioo (-δ) δ) :
    (∃ B : ahm Q,
      frontier B.closedBall = range (fun z : aZ => c (z, 0))) ∨
    (∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∃ D : Qj CylModel (𝓡 3) e8 Q.carrier ∞,
        ∀ p : e8, |p.2| < η → D p = c p) := by
  classical
  let J := T.symm.trans Poincare.bBi
  let C : Ql CylModel (𝓡 3) e8 Q.carrier ∞ := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := hc
    contMDiffOn_invFun := hci }
  let j₀ := T.symm.toPartialDiffeomorph.trans Poincare.bDJ
  have mzB : j₀.source = univ := by
    simp [j₀, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
  have z7K : j₀.target = {0}ᶜ := by
    simp [j₀, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
  let d := C.trans j₀
  have hds : d.source = c.source := by
    change c.source ∩ c ⁻¹' j₀.source = c.source
    rw [mzB]
    simp
  obtain ⟨F, hF⟩ := Poincare.mx0
    d.toOpenPartialHomeomorph d.contMDiffOn_toFun d.contMDiffOn_invFun hδ
    (hds.trans hsource)
  have hF0 (z : aZ) : F z.val ≠ 0 := by
    rw [hF z]
    exact (J (c (z, 0))).property
  by_cases hin : ‖F.symm 0‖ < 1
  · right
    obtain ⟨G, hG0, fZf⟩ := Poincare.qBN F
      ⟨F.symm 0, by simpa only [Metric.mem_ball, dist_zero_right] using hin,
        F.apply_symm_apply 0⟩
    let H := (Poincare.bBi.trans
      (Poincare.mx1 G hG0)).trans J.symm
    have hH (z : aZ) : H (z, 0) = c (z, 0) := by
      apply J.injective
      apply Subtype.ext
      change (J (J.symm _)).val = (J (c (z, 0))).val
      rw [J.apply_symm_apply]
      change G (Poincare.bBi (z, 0)).val = _
      rw [Poincare.iJU, fZf z.val z.property]
      exact hF z
    exact Poincare.qBO
      hδ c hsource.symm.subset hc hci H hH
  · left
    have hout : 1 < ‖F.symm 0‖ := by
      apply lt_of_le_of_ne (le_of_not_gt hin)
      intro h
      let z : aZ := ⟨F.symm 0,
        by simpa only [Metric.mem_sphere, dist_zero_right] using h.symm⟩
      exact hF0 z (F.apply_symm_apply 0)
    let l : Qj (𝓡 3) (𝓡 3) cZ aQM.{u}.carrier ∞ := {
      toEquiv := (Homeomorph.ulift : aQM.{u}.carrier ≃ₜ cZ).symm.toEquiv
      contMDiff_toFun := dfF cZ
      contMDiff_invFun := dfG cZ }
    let a := F.trans l
    let B : ahm aQM.{u} := {
      map := a
      inverse := a.symm
      agA := a.contMDiff.contMDiffOn
      yF := a.symm.contMDiff.contMDiffOn
      tA := fun _ _ => a.symm_apply_apply _
      z7 := fun _ _ => a.apply_symm_apply _
      open_embedding := a.toHomeomorph.isOpenEmbedding.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal }
    let j := j₀.trans l.toPartialDiffeomorph
    have hBs : B.closedBall ⊆ j.target := by
      rintro y ⟨z, hz, rfl⟩
      change l (F z) ∈ univ ∩ l.symm ⁻¹' j₀.target
      refine ⟨mem_univ _, ?_⟩
      rw [mem_preimage, l.symm_apply_apply, z7K]
      change F z ≠ 0
      intro hz0
      have hz' : z = F.symm 0 := by
        simpa only [F.symm_apply_apply] using congrArg F.symm hz0
      have hz1 : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      rw [hz'] at hz1
      exact hout.not_ge hz1
    obtain ⟨B', hB', _, eAZ⟩ := kab B j.open_target hBs
    let E := bYu (mzC j.toOpenPartialHomeomorph
      j.contMDiffOn_toFun j.contMDiffOn_invFun)
    let D := f4K B' E j.open_target j.open_source eAZ
    refine ⟨D, ?_⟩
    have cW : frontier D.closedBall = j.symm '' frontier B'.closedBall := by
      rw [eZA, eZA]
      change (j.symm ∘ B'.map) '' Metric.sphere 0 1 =
        j.symm '' (B'.map '' Metric.sphere 0 1)
      exact image_comp _ _ _
    rw [cW, hB', eZA]
    apply subset_antisymm
    · rintro y ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨⟨z, hz⟩, ?_⟩
      have heq : B.map z = j (c (⟨z, hz⟩, 0)) := congrArg l (hF ⟨z, hz⟩)
      change c (⟨z, hz⟩, 0) = j.symm (B.map z)
      rw [heq]
      exact (j.toPartialEquiv.left_inv (by
        change c (⟨z, hz⟩, 0) ∈ j₀.source ∩ j₀ ⁻¹' univ
        simp only [mzB, preimage_univ, inter_self, mem_univ])).symm
    · rintro y ⟨z, rfl⟩
      refine ⟨B.map z.val, ⟨z.val, z.property, rfl⟩, ?_⟩
      have heq : B.map z.val = j (c (z, 0)) := congrArg l (hF z)
      change j.symm (B.map z.val) = c (z, 0)
      rw [heq]
      exact j.toPartialEquiv.left_inv (by
        change c (z, 0) ∈ j₀.source ∩ j₀ ⁻¹' univ
        simp only [mzB, preimage_univ, inter_self, mem_univ])
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem mBi
    (A : l5.{u}) (C : bhy A.carrier) :
    ∃ (r : ℝ) (D : ahm aTR.{u})
      (E : ak4 aTR.{u} A
        D.closedBallᶜ C.ayh),
      0 < r ∧ r < 1 / 2 ∧
      ∀ (z : aZ) (s : ℝ), s ∈ Ioo (-r) 0 →
        C.collar (z, s) = E.map (D.map ((1 - s) • z.val)) := by
  let p : aTR.{u}.carrier := ULift.up C.cI9
  let e := chartAt cZ p
  obtain ⟨H, K, δ, c, hK, hKs, gQf, hKcomp, hHU, hδ, hcs, hct,
      hc, hci, cW, kH, oA⟩ :=
    aaeD A C e.open_source (mem_chart_source _ p)
  obtain ⟨r, D, hr, a9N, hD, _, hmatch⟩ :=
    z9m e
      contMDiffOn_chart contMDiffOn_chart_symm hK hKs gQf c hc hci
      hδ hcs.symm.subset hct cW kH
  have dlG : D.closedBallᶜ =
      (dXf A C.cJa).inverse ''
        (H '' C.ayh) := by rw [hD]; exact hKcomp
  let E := qIE
    (dXf A C.cJa) H
    ((image_mono subset_closure).trans hHU) dlG
  refine ⟨r, D, E, hr, a9N, ?_⟩
  apply aaew A C H hHU D dlG (by linarith)
  intro z s hs
  rw [hmatch z s hs, oA]
theorem qIF
    (A : l5.{u}) (C : bhy A.carrier) :
    ∃ (r : ℝ) (D : ahm aTR.{u})
      (E : ak4 aTR.{u} A
        D.closedBallᶜ C.aGn),
      0 < r ∧ r < 1 / 2 ∧
      ∀ (z : aZ) (s : ℝ), s ∈ Ioo (0 : ℝ) r →
        C.collar (z, s) = E.map (D.map ((1 + s) • z.val)) := by
  obtain ⟨r, D, E, hr, a9N, hmatch⟩ :=
    mBi A (aaeO C)
  refine ⟨r, D, E, hr, a9N, ?_⟩
  intro z s hs
  have h := hmatch z (-s) (by constructor <;> linarith [hs.1, hs.2])
  change C.collar (z, - -s) = E.map (D.map ((1 - -s) • z.val)) at h
  simpa only [neg_neg, sub_neg_eq_add] using h
theorem aadF
    (A : l5.{u}) (C : bhy A.carrier) :
    Nonempty (a66 aTR.{u} aTR.{u} A) := by
  obtain ⟨r, D₀, E₀, hr, a9N, abH⟩ :=
    mBi A C
  obtain ⟨s, D₁, E₁, hs, _, mo⟩ :=
    qIF A C
  let ε := min r s
  have hε : 0 < ε := lt_min hr hs
  have a1J : ε ≤ 1 := (min_le_left _ _).trans (by linarith)
  let original := gQd C
  let b := original.toOpenPartialHomeomorph.restrOpen
    (univ ×ˢ Ioo (-ε) ε) (isOpen_univ.prod isOpen_Ioo)
  let c : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 A.carrier ∞ := {
    toPartialEquiv := b.toPartialEquiv
    open_source := b.open_source
    open_target := b.open_target
    contMDiffOn_toFun := original.contMDiffOn_toFun.mono inter_subset_left
    contMDiffOn_invFun := original.contMDiffOn_invFun.mono inter_subset_left }
  have hc : c.source = univ ×ˢ Ioo (-ε) ε := by
    apply inter_eq_right.mpr
    intro z hz
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have agO : c '' (univ ×ˢ ({0} : Set ℝ)) = C.sphere := C.c1S
  apply qFS D₀ D₁ C.bC6 C.bAM
    E₀ E₁ C.disjoint (Diffeomorph.refl (𝓡 2) aZ ∞) c hc
    (fun z t ht => abH z t
      ⟨by have := min_le_left r s; linarith [ht.1], ht.2⟩)
    (fun z t ht => mo z t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    (agO.symm ▸ C.bTw) (agO.symm ▸ C.cover) hε
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set IsManifold
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem qGs
    (p : vG) {A B : Set vG}
    (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (hpA : p ∈ A)
    (c : Qb e8 vG)
    {δ : ℝ} (hδ : 0 < δ) (hcs : c.source = univ ×ˢ Ioo (-δ) δ)
    (hct : c.target ⊆ {p}ᶜ)
    (hc : Qf CylModel (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) CylModel ∞ c.symm c.target)
    (hfB : frontier B = range (fun z : aZ => c (z, 0)))
    (hn : c '' (univ ×ˢ Ioo (-δ) 0) ⊆ A)
    (hp : c '' (univ ×ˢ Ioo 0 δ) ⊆ B) :
    ∃ b : Qb cZ vG,
      Metric.closedBall 0 1 ⊆ b.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.sphere 0 1 = range (fun z : aZ => c (z, 0)) ∧
      p ∉ b '' Metric.closedBall 0 1 := by
  obtain ⟨hi, hf, kH⟩ := aaaD hA hB hd c hδ hcs hfB hn hp
  have hcl : closure B ⊆ Aᶜ := closure_minimal (disjoint_right.mp hd) hA.isClosed_compl
  let e := PoincareMT.bUE.aK0 p
  have hes : e.source = {p}ᶜ := PoincareMT.bUE.cUG p
  have hKs : closure B ⊆ e.source := by
    intro y hy
    rw [hes]
    intro heq
    exact hcl hy (mem_singleton_iff.mp heq ▸ hpA)
  obtain ⟨b, hbs, _, hb, hbi, hbK⟩ := qFI e
    (contMDiffOn_of_mem_maximalAtlas
      (PoincareMT.bUE.c37 p))
    (contMDiffOn_symm_of_mem_maximalAtlas
      (PoincareMT.bUE.c37 p))
    isClosed_closure.isCompact hKs (by rw [hi]) c hc hci hδ hcs.superset
    (hct.trans hes.symm.subset) hf kH
  exact ⟨b, hbs, hb, hbi, (b.bF5 hbs hbK).trans hf,
    by rw [hbK]; exact fun hp => hcl hp hpA⟩
theorem aaaE
    (f : aZ → vG)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (p : vG) (hpf : p ∉ range f) :
    ∃ b : Qb cZ vG,
      Metric.closedBall 0 1 ⊆ b.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ b b.source ∧
      Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.sphere 0 1 = range f ∧ p ∉ b '' Metric.closedBall 0 1 := by
  let : SimplyConnectedSpace vG := Poincare.Topology.dbA 1
  let : Qm vG :=
    ChartedSpace.locallyPathConnectedSpace cZ vG
  obtain ⟨δ, hδ, c, hcs, hct, hc, hci, hcf⟩ :=
    PoincareMT.bUE.qCj f hf p hpf
  obtain ⟨A, B, hA, hB, _, _, hd, hcover, hfA, hfB, hn, hp⟩ :=
    aaaF c hδ hcs
  have hS : range (fun z : aZ => c (z, 0)) = range f := by simp only [hcf]
  have f44 : p ∈ A ∪ B := by rw [hcover, hS]; exact hpf
  rcases f44 with hpA | hpB
  · obtain ⟨b, hbs, hb, hbi, hbS, hbp⟩ :=
      qGs p hA hB hd hpA c hδ hcs hct hc hci hfB hn hp
    exact ⟨b, hbs, hb, hbi, hbS.trans hS, hbp⟩
  · let J := kal
    let d := J.toHomeomorph.toOpenPartialHomeomorph.trans c
    have hds : d.source = univ ×ˢ Ioo (-δ) δ := by
      ext z
      change (z ∈ univ ∧ (z.1, -z.2) ∈ c.source) ↔ _
      rw [hcs]
      change (True ∧ (True ∧ (-δ < -z.2 ∧ -z.2 < δ))) ↔
        (True ∧ (-δ < z.2 ∧ z.2 < δ))
      simp only [true_and]
      constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
    have hdt : d.target = c.target := by simp [d]
    have hd0 (z : aZ) : d (z, 0) = c (z, 0) := by
      change c (z, -(0 : ℝ)) = c (z, 0)
      rw [neg_zero]
    have hdS : range (fun z : aZ => d (z, 0)) = range f := by
      simp only [hd0, hcf]
    obtain ⟨b, hbs, hb, hbi, hbS, hbp⟩ :=
      qGs p hB hA hd.symm hpB d hδ hds (hdt ▸ hct)
        (hc.comp J.contMDiff.contMDiffOn inter_subset_right)
        (J.symm.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left))
        (by simpa only [hd0] using hfA)
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact hp ⟨(z.1, -z.2),
            ⟨mem_univ _, by linarith [hz.2.2], by linarith [hz.2.1]⟩, rfl⟩)
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact hn ⟨(z.1, -z.2),
            ⟨mem_univ _, by linarith [hz.2.2], by linarith [hz.2.1]⟩, rfl⟩)
    exact ⟨b, hbs, hb, hbi, hbS.trans hdS, hbp⟩
theorem qGq
    (f : aZ → aqG.{u}.carrier)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (p : aqG.{u}.carrier) (hpf : p ∉ range f) :
    ∃ B : ahm aqG.{u},
      frontier B.closedBall = range f ∧ p ∉ B.closedBall := by
  let d : Qj (𝓡 3) (𝓡 3) vG aqG.{u}.carrier ∞ := {
    toEquiv := (Homeomorph.ulift : aqG.{u}.carrier ≃ₜ vG).symm.toEquiv
    contMDiff_toFun := dfF vG
    contMDiff_invFun := dfG vG }
  let F := d.symm ∘ f
  have hF : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F :=
    hf.emA d.symm.isLocalDiffeomorph
      (d.symm.injective.comp hf.isEmbedding.injective)
  have hpF : d.symm p ∉ range F := by
    rintro ⟨z, hz⟩
    exact hpf ⟨z, d.symm.injective hz⟩
  obtain ⟨b, hbs, hb, hbi, hbf, hbp⟩ :=
    aaaE F hF (d.symm p) hpF
  let c := b.trans d.toHomeomorph.toOpenPartialHomeomorph
  have hcs : Metric.closedBall (0 : cZ) 1 ⊆ c.source :=
    fun x hx => ⟨hbs hx, mem_univ _⟩
  have hc : Qf (𝓡 3) (𝓡 3) ∞ c c.source :=
    d.contMDiff.comp_contMDiffOn (hb.mono inter_subset_left)
  have hci : Qf (𝓡 3) (𝓡 3) ∞ c.symm c.target :=
    hbi.comp d.symm.contMDiff.contMDiffOn inter_subset_right
  obtain ⟨_, B, _, _, hBc, _, _⟩ := qGt c hc hci hcs
  refine ⟨B, ?_, ?_⟩
  · rw [← c.bF5 hcs hBc.symm]
    change (d ∘ b) '' Metric.sphere 0 1 = range f
    rw [image_comp, hbf, ← range_comp]
    have hcomp : d ∘ F = f := by
      funext z
      exact d.apply_symm_apply (f z)
    rw [hcomp]
  · rw [hBc]
    rintro ⟨x, hx, hxp⟩
    apply hbp
    refine ⟨x, hx, ?_⟩
    have h := congrArg d.symm hxp
    change d.symm (d (b x)) = d.symm p at h
    simpa only [Diffeomorph.symm_apply_apply] using h
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT
theorem z43 :
    j9w.{u} :=
  M74.z44
    M25.abJ.qna
    M25.abJ.qnb
end PoincareMT
end
