/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.List.ChainOfFn
import Mathlib.Topology.Connected.Clopen
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Data.Int.Init
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import PoincareCore.Part439
import PoincareCore.Part440
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => BorelSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => OpenPartialHomeomorph
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => IsCompact
local notation:max "Qn" => PartialDiffeomorph
local notation:max "Qo" => MDifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT
open avb
private theorem k4Z {N : ℕ} {R beta Lambda : ℝ} (hR : 0 < R)
    (X : atO (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
      (ball (0 : aW) R))
    (Y : atO (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
      (ball (0 : aW) (R / 4)))
    (hY : ∀ i z, Y.derivative i z = if 0 ≤ z 1 then X.derivative i z else
      (if i = 0 then (-1 : ℝ) else 1) • X.derivative i (akb z))
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Lambda * r ^ (2 * beta)) :
    ∀ x ∈ ball (0 : aW) (R / 16), ∀ r : ℝ, 0 < r → r ≤ R / 32 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤
        (2 * Lambda) * r ^ (2 * beta) := by
  classical
  let f := fun z => ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2
  let K := closedBall (0 : aW) (R / 2)
  have hKX : K ⊆ ball (0 : aW) R := closedBall_subset_ball (by linarith)
  have hf : IntegrableOn f K := integrable_finsetSum _ fun i _ =>
    (X.a0B i K (isCompact_closedBall _ _) hKX).norm.integrable_sq
  have hpre : akb ⁻¹' K = K := by
    ext z
    simp only [K, mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  have hfr : IntegrableOn (fun z => f (akb z)) K := by
    have hh := (akb.measurePreserving.restrict_preimage_emb
      akb.toHomeomorph.measurableEmbedding K).integrable_comp_of_integrable hf
    change Integrable (fun z => f (akb z)) (volume.restrict K)
    simpa only [hpre, Function.comp_def] using hh
  intro x hx r hr hrr
  have hxn : ‖x‖ < R / 16 := mem_ball_zero_iff.mp hx
  have hball : closedBall x r ⊆ ball (0 : aW) (R / 4) := by
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    linarith
  have bSx : closedBall x r ⊆ K := hball.trans
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have hYI : IntegrableOn (fun z => ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2)
      (closedBall x r) := integrable_finsetSum _ fun i _ =>
    (Y.a0B i _ (isCompact_closedBall _ _) hball).norm.integrable_sq
  have hpoint (z : aW) :
      (∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤ f z + f (akb z) := by
    have hf0 (w : aW) : 0 ≤ f w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hz : 0 ≤ z 1
    · simpa only [hY, if_pos hz] using le_add_of_nonneg_right (hf0 (akb z))
    · have he : (∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) = f (akb z) := by
        simp only [hY, if_neg hz, Fin.sum_univ_two, f]
        norm_num
      rw [he]
      exact le_add_of_nonneg_left (hf0 z)
  have k40 : akb ⁻¹' closedBall (akb x) r =
      closedBall x r := by
    ext z
    simp only [mem_preimage, mem_closedBall, LinearIsometryEquiv.dist_map]
  have apo : (∫ z in closedBall x r, f (akb z)) =
      ∫ z in closedBall (akb x) r, f z := by
    have hh := akb.measurePreserving.setIntegral_preimage_emb
      akb.toHomeomorph.measurableEmbedding f
        (closedBall (akb x) r)
    simpa only [k40] using hh
  have hxc : x ∈ closedBall (0 : aW) (R / 4) :=
    mem_closedBall_zero_iff.mpr (by linarith)
  have hxr : akb x ∈ closedBall (0 : aW) (R / 4) := by
    simpa only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] using hxc
  calc
    _ ≤ ∫ z in closedBall x r, f z + f (akb z) :=
      setIntegral_mono_on hYI ((hf.mono_set bSx).add (hfr.mono_set bSx))
        measurableSet_closedBall (fun z _ => hpoint z)
    _ = (∫ z in closedBall x r, f z) +
        ∫ z in closedBall (akb x) r, f z := by
      rw [integral_add (hf.mono_set bSx) (hfr.mono_set bSx), apo]
    _ ≤ Lambda * r ^ (2 * beta) + Lambda * r ^ (2 * beta) :=
      add_le_add (avF x hxc r hr (by linarith))
        (avF _ hxr r hr (by linarith))
    _ = _ := by ring
theorem ueS {N : ℕ} {R C H beta Lambda : ℝ} (hR : 0 < R)
    (X : atO (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
      (ball (0 : aW) R))
    (hX : ContDiffOn ℝ 2 X.value (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hXc : Qi X.value (closedBall (0 : aW) (R / 2)))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hb : 0 < beta) (aA9 : 0 ≤ Lambda)
    (aru : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2),
      ‖X.value z - X.value x‖ ≤ H * dist z x ^ beta)
    (hzero : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 → X.value z = 0)
    (hgrowth : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ X.value z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2)
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4), ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖X.derivative i z‖ ^ 2) ≤
        Lambda * r ^ (2 * beta)) :
    ContDiffOn ℝ 1 X.value (closedBall (0 : aW) (R / 64) ∩ {z | 0 ≤ z 1}) := by
  classical
  let U := ball (0 : aW) (R / 4) ∩ {z | 0 < z 1}
  let K := closedBall (0 : aW) (R / 4) ∩ {z | 0 ≤ z 1}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hKU : K ⊆ ball (0 : aW) R := fun z hz =>
    closedBall_subset_ball (by linarith) hz.1
  have hK : Qm K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hUK : U ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have csC : K ⊆ closedBall (0 : aW) (R / 2) := fun z hz =>
    closedBall_subset_closedBall (by linarith) hz.1
  have eMo : U ⊆ ball (0 : aW) R ∩ {z | 0 < z 1} := fun z hz =>
    ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
  let A := aLT.restrict_map X (hUK.trans hKU)
  have hD (i : Fin 2) : MemLp (A.derivative i) 2 (volume.restrict U) :=
    (X.a0B i K hK hKU).mono_measure (Measure.restrict_mono_set volume hUK)
  obtain ⟨Y, hYv, hYD, hYc, fJJ⟩ := oqo
    (show 0 < R / 4 by positivity) A X.value (ae_of_all _ fun _ => rfl)
    (X.bmw K hK hKU) (fun i => X.a0B i K hK hKU) hb hH
    (hXc.mono csC) (fun x hx z hz => aru x (csC hx) z (csC hz))
    (fun z hz he => hzero z (csC hz) he)
  let f := fun k z => (∑ i : Fin 2, fderiv ℝ (fderiv ℝ X.value) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) k
  obtain ⟨hf, hfg, hfeq⟩ := ueR hU A (hX.mono eMo) hD
    (fun z hz => hgrowth z (eMo hz))
  have hDI (i : Fin 2) : IntegrableOn (A.derivative i) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
    exact (hD i).integrable (by norm_num)
  obtain ⟨hgI, hgeq⟩ := opS A.derivative Y hYD hDI f hf hfeq
  have hnorm (V : Fin 2 → Qa ℝ (Fin N)) :
      (∑ k : Fin N, ∑ i : Fin 2, V i k ^ 2) = ∑ i : Fin 2, ‖V i‖ ^ 2 := by
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq]
  have hgrowth' := opT A.derivative Y hYD f (fun k => by
    simpa only [hnorm, f, U, A, aLT.restrict_map] using hfg k)
  have fJK := k4Z hR X Y hYD avF
  have aao : 8 * (R / 32) = R / 4 := by ring
  let Z : atO
      (id : Qa ℝ (Fin N) → Qa ℝ (Fin N))
      (ball (0 : aW) (8 * (R / 32))) := {
    value := Y.value
    derivative := Y.derivative
    bmw := by simpa only [aao] using Y.bmw
    a0B := by simpa only [aao] using Y.a0B
    aUg := by simpa only [aao] using Y.aUg }
  have l7 : ContDiffOn ℝ 1 Y.value (ball (0 : aW) (R / 32)) := by
    apply opI 0 (show 0 < R / 32 by positivity) Z
      (f := fun k z => if 0 ≤ z 1 then f k z else -f k (akb z))
      (C := C) (H := 2 * H) (beta := beta) (Λ := 2 * Lambda)
    · simpa only [Z, aao] using hYc.mono ball_subset_closedBall
    · simpa only [aao] using hgI
    · simpa only [Z, aao] using hgeq
    · exact hC
    · positivity
    · exact hb
    · positivity
    · simpa only [Z, aao, hnorm] using hgrowth'
    · simpa only [Z, aao] using
        (fun x hx z hz => fJJ x (ball_subset_closedBall hx) z (ball_subset_closedBall hz))
    · simpa only [Z, show 2 * (R / 32) = R / 16 by ring] using fJK
  apply l7.congr_mono
  · intro z hz
    exact (hYv z).trans (if_pos hz.2) |>.symm
  · intro z hz
    exact closedBall_subset_ball (by linarith) hz.1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff Manifold
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  {e : M → Qa ℝ (Fin m)}
  {R : Qa ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "a" => c9 / 2
local notation "T" => a6B
theorem upF
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (bO1 : Function.Periodic c0 c9)
    (bLF : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (hD : lO (k * D) = lO 0)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (hQ : Continuous Q)
    (hei : IsEmbedding e) {K : ℝ} (hb : ∀ q, ‖Q q‖ ≤ K) (r : ℝ)
    (hmin : ∀ B : ah9 (n := n) e R c0 c1 H0 H1 k D,
      A.annulus.anI Q r ≤ B.annulus.anI Q r)
    {eta rho : ℝ → ℝ} (jh : ContDiff ℝ ∞ eta)
    (p8 : Function.Periodic eta c9)
    (jD : ContDiff ℝ ∞ rho) (hcompact : HasCompactSupport rho) :
    (∫ p in S, deriv eta (p 0) * rho (p 1) *
      (r * Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p) -
        r⁻¹ * Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) +
      r⁻¹ * eta (p 0) * deriv rho (p 1) *
        (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p) +
          Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))) = 0 := by
  let U := fun (B : ah9 (n := n) e R c0 c1 H0 H1 k D)
      (p : aW) =>
    r * Q (B.annulus.map p) (B.annulus.column 0 p) (B.annulus.column 0 p) -
      r⁻¹ * Q (B.annulus.map p) (B.annulus.column 1 p) (B.annulus.column 1 p)
  let V := fun (B : ah9 (n := n) e R c0 c1 H0 H1 k D)
      (p : aW) => r⁻¹ *
    (Q (B.annulus.map p) (B.annulus.column 0 p) (B.annulus.column 1 p) +
      Q (B.annulus.map p) (B.annulus.column 1 p) (B.annulus.column 0 p))
  have hi (i j : Fin 2) : Integrable (fun p =>
      Q (A.annulus.map p) (A.annulus.column i p) (A.annulus.column j p)) mu :=
    A.annulus.fKq Q hQ hei hb i j
  have hU : Integrable (U A) mu := ((hi 0 0).const_mul r).sub ((hi 1 1).const_mul r⁻¹)
  have hV : Integrable (V A) mu := ((hi 0 1).add (hi 1 0)).const_mul r⁻¹
  have hbase (B : ah9 (n := n) e R c0 c1 H0 H1 k D)
      (hB : ∀ C : ah9 (n := n) e R c0 c1 H0 H1 k D,
        B.annulus.anI Q r ≤ C.annulus.anI Q r)
      (xi : ℝ → ℝ) (hxi : ContDiff ℝ ∞ xi)
      (hxp : Function.Periodic xi c9) (hx0 : xi 0 = 0) :
      (∫ p in S, deriv xi (p 0) * rho (p 1) * U B p +
        xi (p 0) * deriv rho (p 1) * V B p) = 0 := by
    have h := B.upG hc0 hc1 hH0 hH1 Q hQ hei hb r hB
      hxi hxp hx0 jD hcompact
    convert h using 1
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp only [U, V]
    ring
  have kL : (∫ p in S, deriv eta (p 0) * rho (p 1) * U A p +
      eta (p 0) * deriv rho (p 1) * V A p) = 0 := by
    apply oy5 hU hV jD (hbase A hmin) ?_ jh p8
    intro xi hxi hxp hxa
    obtain ⟨B, hmap, hcol, -, hB⟩ := A.oy4
      hc0 hc1 bO1 bLF hH0 hH1 hD Q hQ hei hb r hmin
    let theta : ℝ → ℝ := fun x => xi (x + a)
    have ht : ContDiff ℝ ∞ theta := hxi.comp (contDiff_id.add contDiff_const)
    have htp : Function.Periodic theta c9 := by
      intro x
      dsimp only [theta]
      rw [show x + c9 + a = (x + a) + c9 by ring, hxp]
    have ht0 : theta 0 = 0 := by simpa only [theta, zero_add] using hxa
    have h := hbase B hB theta ht htp ht0
    have heq : (∫ p in S, deriv theta (p 0) * rho (p 1) * U B p +
        theta (p 0) * deriv rho (p 1) * V B p) =
        ∫ p in S, deriv theta (p 0) * rho (p 1) * U A (T p) +
          theta (p 0) * deriv rho (p 1) * V A (T p) := by
      apply integral_congr_ae
      filter_upwards [hcol 0, hcol 1] with p h0 h1
      dsimp only [U, V]
      rw [hmap, h0, h1]
      rfl
    rw [heq, oy6 hU hV hxi hxp jD] at h
    exact h
  convert kL using 1
  apply integral_congr_ae
  filter_upwards [] with p
  dsimp only [U, V]
  ring
end PoincareMT.ah9
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem ulP
    (g : RiemannianMetric 2 Plane) (J : Plane → Plane →L[ℝ] ℝ)
    (hB : Qi (clA g J) (closure ajY)) :
    ∃ K : ℝ≥0, ∀ z ∈ closure ajY,
      ‖clA g J z‖₊ ≤ K := by
  let S : Set Cover := Icc (1, 0) (2, 1)
  have hS : S ⊆ closure ajY := by
    intro z hz
    rw [erb]
    exact ⟨hz.1.1, hz.2.1⟩
  obtain ⟨C, hC⟩ := (show IsCompact S from isCompact_Icc).exists_bound_of_continuousOn
    (hB.mono hS)
  refine ⟨⟨max 0 C, le_max_left _ _⟩, ?_⟩
  intro z hz
  have dPW : z.1 ∈ Icc (1 : ℝ) 2 := by
    rw [erb] at hz
    exact hz
  have hper : Function.Periodic (fun t : ℝ => clA g J (z.1, t)) 1 := by
    intro t
    simpa only [Prod.mk_add_mk, add_zero] using
      ukS g J (z.1, t)
  have hfrac : clA g J (z.1, Int.fract z.2) =
      clA g J z := by
    simpa only [Int.fract, mul_one, Prod.eta] using hper.sub_int_mul_eq (Int.floor z.2)
  have hmem : (z.1, Int.fract z.2) ∈ S :=
    ⟨⟨dPW.1, Int.fract_nonneg _⟩, ⟨dPW.2, (Int.fract_lt_one _).le⟩⟩
  change ‖clA g J z‖ ≤ max 0 C
  rw [← hfrac]
  exact (hC _ hmem).trans (le_max_right _ _)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ulQ
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Continuous H)
    (hHs : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    (P : ℝ) (av3 : ∀ z ∈ ajY, V (z + (0, 1)) = V z + P) :
    ∃ (J : Plane → Plane →L[ℝ] ℝ) (K : ℝ≥0) (W : Cover → ℝ),
      Qi J (closure aaP) ∧ EqOn J (fderiv ℝ H) aaP ∧
      (∀ x ∈ closure aaP, x ∉ aaP → J x ≠ 0) ∧
      LipschitzWith K W ∧ EqOn W V ajY ∧
      Qi (clA g J) (closure ajY) ∧
      (∀ z ∈ closure ajY, W (z + (0, 1)) = W z + P) ∧
      ∀ z ∈ closure ajY,
        HasFDerivWithinAt W (clA g J z) (closure ajY) z := by
  obtain ⟨J, hJc, bi1, hJn, hBc, aUp⟩ :=
    ukU D hHc hHs ab7 hinner o9
  obtain ⟨K, hK⟩ := ulP g J hBc
  have hVL : LipschitzOnWith K V ajY := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hdV z hz).differentiableAt) _ h7w
    intro z hz
    rw [(hdV z hz).fderiv, ← aUp hz]
    exact hK z (subset_closure hz)
  obtain ⟨W, hW, hWV⟩ := hVL.extend_real
  have hdW (z : Cover) (hz : z ∈ ajY) :
      HasFDerivAt W (clA g J z) z := by
    rw [aUp hz]
    apply (hdV z hz).congr_of_eventuallyEq
    filter_upwards [bO2.mem_nhds hz] with y hy
    exact (hWV hy).symm
  have p8 : ∀ z ∈ closure ajY, W (z + (0, 1)) = W z + P := by
    apply closure_minimal _ (isClosed_eq
      (hW.continuous.comp (continuous_id.add continuous_const))
      (hW.continuous.add continuous_const))
    intro z hz
    change W (z + (0, 1)) = W z + P
    have hz' : z + (0, 1) ∈ ajY := by simpa [ajY] using hz
    rw [← hWV hz', ← hWV hz]
    exact av3 z hz
  refine ⟨J, K, W, hJc, bi1, hJn, hW, hWV.symm, hBc, p8, ?_⟩
  intro z hz
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hdW y hy).differentiableAt.differentiableWithinAt)
    h7w bO2
    (fun _ _ => hW.continuous.continuousWithinAt)
  apply ((hBc z hz).mono subset_closure).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hdW y hy).fderiv.symm
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uH8
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T p : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0) (hp : p ∈ Ioo (0 : ℝ) T)
    {D U V : Set d6} (hD : Qm D) (hpD : gamma p ∉ D)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ D)
    (hfV : frontier V = gamma '' Icc 0 T ∪ D)
    (face : auq d6)
    (C : Qj d6 d6)
    (basis : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range basis) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range basis))
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (basis (k.succAbove 0)) (basis (k.succAbove 1)))
    (ahd : ∀ t : ℝ, (face.boundary 0).map t =
      (1 - t) • (face.boundary 0).map 0 + t • (face.boundary 0).map 1)
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      lo a b ua wa ub wb ra rb)
    (right terminal : Bool)
    (hbase : (B.ajE right).map 0 = (face.boundary 0).map (if terminal then 1 else 0))
    (aVK : (B.ajE right).map 0 = gamma p)
    (leh : face.carrier ⊆ closure U) (lei : B.carrier ⊆ closure U)
    (jG : B.akz ⊆ gamma '' Icc 0 T)
    (hinter : face.carrier ∩ B.carrier ⊆ frontier face.carrier)
    {N : Set d6} (hN : IsOpen N) (hpN : gamma p ∈ N)
    (cW : N ∩ frontier face.carrier ⊆ gamma '' Icc 0 T ∪
      (face.boundary 0).map '' Icc (0 : ℝ) 1)
    (acH : (face.boundary 0).map (if terminal then 0 else 1) ∉ N)
    (dap : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆ N)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (face.boundary 0).map '' Icc (0 : ℝ) 1) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
      W ∩ closure U ⊆ face.carrier ∪ B.carrier := by
  have h9Y : (B.ajE right).map 1 ∈ N := dap ⟨1, by norm_num, rfl⟩
  have lej : (B.ajE right).map 1 ≠
      (face.boundary 0).map (if terminal then 0 else 1) := by
    intro heq
    exact acH (heq ▸ h9Y)
  obtain ⟨O, hO, hpO, htail, htip⟩ := oFz
    (face.boundary 0).map (B.ajE right).map ahd
    (gvN face C basis hsource fq 0)
    (B.jxt right) (oFA L B right)
    aLO terminal hbase lej
  obtain ⟨J, hJ, hpJ, lek⟩ := gvO B right
  have hcancel := oFB B face C basis hsource
    o7 fq right terminal hbase acH dap aLO hinter
  let K := face.carrier ∪ B.carrier
  have aB9 : IsClosed K := face.aoL.union B.aoL
  have lel : closure (interior face.carrier) = face.carrier := by
    rw [o7]
    exact ckN C basis hsource
  have bSL : closure (interior K) = K := by
    apply subset_antisymm (closure_minimal interior_subset aB9)
    rintro z (hz | hz)
    · rw [← lel] at hz
      exact closure_mono (interior_mono (subset_union_left : face.carrier ⊆ K)) hz
    · rw [← B.cPj] at hz
      exact closure_mono (interior_mono (subset_union_right : B.carrier ⊆ K)) hz
  have hpK : gamma p ∈ K := by
    rw [← aVK]
    right
    exact B.aoL.frontier_subset
      (B.cPt right ⟨0, by norm_num, rfl⟩)
  have leo : N ∩ J ∩ O ∈ 𝓝 (gamma p) :=
    ((hN.inter hJ).inter hO).mem_nhds ⟨⟨hpN, aVK ▸ hpJ⟩, aVK ▸ hpO⟩
  apply h9T hg hinj l7 hp
    hD hpD hU hV hdisj hfU hfV aB9 bSL (union_subset leh lei) hpK leo
  intro z hz
  have j8 (lep : z ∈ (B.ajE right).map '' Icc (0 : ℝ) 1) :
      z ∈ gamma '' Icc 0 T := by
    obtain ⟨u, hu, rfl⟩ := lep
    by_cases hu0 : u = 0
    · exact ⟨p, Ioo_subset_Icc_self hp, by rw [hu0, aVK]⟩
    have hu1 : u ≠ 1 := by
      intro hu1
      exact htip (hu1 ▸ hz.1.2)
    exact False.elim (hz.2.2 (hcancel
      ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩, rfl⟩))
  rcases frontier_union_subset face.carrier B.carrier hz.2 with ler | leu
  · rcases cW ⟨hz.1.1.1, ler.1⟩ with lev | lew
    · exact Or.inl lev
    · exact Or.inl (j8 (htail ⟨hz.1.2, lew⟩))
  · rcases lek ⟨hz.1.1.2, leu.2⟩ with jxu | lez
    · exact Or.inl (jG jxu)
    · exact Or.inl (j8 lez)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uHX
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {A B p : ℝ}
    (hinj : InjOn gamma (Icc A B))
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0) (hp : p ∈ Ioo A B)
    {K U V : Set d6} (hK : Qm K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc A B ∪ K) (hfV : frontier V = frontier U)
    {F F' : Qj d6 d6}
    {f g : ℝ → ℝ} {a b ua wa ub wb ra rb a' b' ua' wa' ub' wb' ra' rb' : ℝ}
    (C : ajc F f a b ua wa ub wb ra rb)
    (D : ajc F' g a' b' ua' wa' ub' wb' ra' rb')
    (right right' : Bool)
    (hbase : (C.ajE right).map 0 = gamma p)
    (aYT : (D.ajE right').map 0 = gamma p)
    (j8 : (C.ajE right).map '' Icc (0 : ℝ) 1 =
      (D.ajE right').map '' Icc (0 : ℝ) 1)
    (hinter : C.carrier ∩ D.carrier ⊆ frontier C.carrier)
    (h9F : C.akz ⊆ gamma '' Icc A B)
    (h9G : D.akz ⊆ gamma '' Icc A B)
    (ldv : C.carrier ⊆ closure U) (h9H : D.carrier ⊆ closure U) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
      W ∩ closure U ⊆ C.carrier ∪ D.carrier := by
  obtain ⟨N, hN, hpN, aXc⟩ :=
    uHY C D right right'
      hbase aYT j8 hinter
  have hclosed : IsClosed (C.carrier ∪ D.carrier) :=
    C.aoL.union D.aoL
  have hreg : closure (interior (C.carrier ∪ D.carrier)) = C.carrier ∪ D.carrier := by
    apply subset_antisymm (closure_minimal interior_subset hclosed)
    rintro z (hz | hz)
    · rw [← C.cPj] at hz
      exact closure_mono (interior_mono subset_union_left) hz
    · rw [← D.cPj] at hz
      exact closure_mono (interior_mono subset_union_right) hz
  have hpoint : gamma p ∈ C.carrier ∪ D.carrier := by
    left
    apply C.aoL.frontier_subset
    exact C.cPt right ⟨0, by norm_num, hbase⟩
  apply h9T hg hinj l7 hp
    hK hpK hU hV hUV cW (hfV.trans cW) hclosed hreg
    (union_subset ldv h9H) hpoint (hN.mem_nhds hpN)
  exact fun z hz => Or.inl ((union_subset h9F h9G) (aXc hz))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uFl
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0) (hp : p ∈ Ioo (0 : ℝ) T)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (face : auq d6)
    (C : Qj d6 d6)
    (basis : AffineBasis (Fin 3) ℝ d6)
    (hsource : convexHull ℝ (range basis) ⊆ C.source)
    (o7 : face.carrier = C '' convexHull ℝ (range basis))
    (fq : ∀ k : Fin 3, (face.boundary k).map = C ∘
      adz (basis (k.succAbove 0)) (basis (k.succAbove 1)))
    (ahd : ∀ t : ℝ, (face.boundary 0).map t =
      (1 - t) • (face.boundary 0).map 0 + t • (face.boundary 0).map 1)
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      lo a b ua wa ub wb ra rb)
    (right terminal : Bool)
    (hbase : (B.ajE right).map 0 = (face.boundary 0).map (if terminal then 1 else 0))
    (aVK : (B.ajE right).map 0 = gamma p)
    (leh : face.carrier ⊆ closure U) (lei : B.carrier ⊆ closure U)
    (jG : B.akz ⊆ gamma '' Icc 0 T)
    (hinter : face.carrier ∩ B.carrier ⊆ frontier face.carrier)
    {N : Set d6} (hN : IsOpen N) (hpN : gamma p ∈ N)
    (cW : N ∩ frontier face.carrier ⊆ gamma '' Icc 0 T ∪
      (face.boundary 0).map '' Icc (0 : ℝ) 1)
    (acH : (face.boundary 0).map (if terminal then 0 else 1) ∉ N)
    (dap : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆ N)
    (aLO : (B.ajE right).map '' Icc (0 : ℝ) 1 ⊆
      (face.boundary 0).map '' Icc (0 : ℝ) 1) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
      W ∩ closure U ⊆ face.carrier ∪ B.carrier := by
  have h9Y : (B.ajE right).map 1 ∈ N := dap ⟨1, by norm_num, rfl⟩
  have lej : (B.ajE right).map 1 ≠
      (face.boundary 0).map (if terminal then 0 else 1) := by
    intro heq
    exact acH (heq ▸ h9Y)
  obtain ⟨O, hO, hpO, htail, htip⟩ := oFz
    (face.boundary 0).map (B.ajE right).map ahd
    (gvN face C basis hsource fq 0)
    (B.jxt right) (oFA L B right)
    aLO terminal hbase lej
  obtain ⟨J, hJ, hpJ, lek⟩ := gvO B right
  have hcancel := oFB B face C basis hsource
    o7 fq right terminal hbase acH dap aLO hinter
  let K := face.carrier ∪ B.carrier
  have aB9 : IsClosed K := face.aoL.union B.aoL
  have lel : closure (interior face.carrier) = face.carrier := by
    rw [o7]
    exact ckN C basis hsource
  have bSL : closure (interior K) = K := by
    apply subset_antisymm (closure_minimal interior_subset aB9)
    rintro z (hz | hz)
    · rw [← lel] at hz
      exact closure_mono (interior_mono (subset_union_left : face.carrier ⊆ K)) hz
    · rw [← B.cPj] at hz
      exact closure_mono (interior_mono (subset_union_right : B.carrier ⊆ K)) hz
  have hpK : gamma p ∈ K := by
    rw [← aVK]
    right
    exact B.aoL.frontier_subset
      (B.cPt right ⟨0, by norm_num, rfl⟩)
  have leo : N ∩ J ∩ O ∈ 𝓝 (gamma p) :=
    ((hN.inter hJ).inter hO).mem_nhds ⟨⟨hpN, aVK ▸ hpJ⟩, aVK ▸ hpO⟩
  apply lgg hg j6 hinj l7 hp
    hU hV hdisj hfU hfV aB9 bSL (union_subset leh lei) hpK leo
  intro z hz
  have j8 (lep : z ∈ (B.ajE right).map '' Icc (0 : ℝ) 1) :
      z ∈ gamma '' Icc 0 T := by
    obtain ⟨u, hu, rfl⟩ := lep
    by_cases hu0 : u = 0
    · exact ⟨p, Ioo_subset_Icc_self hp, by rw [hu0, aVK]⟩
    have hu1 : u ≠ 1 := by
      intro hu1
      exact htip (hu1 ▸ hz.1.2)
    exact False.elim (hz.2.2 (hcancel
      ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩, rfl⟩))
  rcases frontier_union_subset face.carrier B.carrier hz.2 with ler | leu
  · rcases cW ⟨hz.1.1.1, ler.1⟩ with lev | lew
    · exact lev
    · exact j8 (htail ⟨hz.1.2, lew⟩)
  · rcases lek ⟨hz.1.1.2, leu.2⟩ with jxu | lez
    · exact jG jxu
    · exact j8 lez
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
theorem lcE
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6) {r : ℝ} (hr : 0 < r)
    (face : Bool × Bool → auq d6) (positive : Bool)
    (hsource : (r, 0) ∈ H.source ∧ (0, r) ∈ H.source)
    (hsub : ∀ i, (face i).carrier ⊆ H '' (H.source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (kJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 1).map t =
      H (aey 0 i (0, t * r)))
    (fO : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((face i).boundary 2).map t =
      H (aey 0 i (t * r, 0)))
    (ahd : ∀ i t, ((face i).boundary 0).map t =
      (1 - t) • H (aey 0 i (r, 0)) +
        t • H (aey 0 i (0, r)))
    (aM4 : ∀ i, ∃ (C : OpenPartialHomeomorph d6 d6)
      (b : AffineBasis (Fin 3) ℝ d6),
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
      convexHull ℝ (range b) ⊆ C.source ∧
      (face i).carrier = C '' convexHull ℝ (range b) ∧
      ∀ k, ((face i).boundary k).map = C ∘
        adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    {G : OpenPartialHomeomorph d6 d6}
    {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
    (B : ajc G lo a b ua wa ub wb ra rb)
    {U K : Set d6} (hdisj : Disjoint U K)
    (wD : B.carrier \ B.akz ⊆ U) :
    let axes := (fun t : ℝ => H (0, t * r)) '' Icc 0 1 ∪
      (fun t : ℝ => H (t * r, 0)) '' Icc 0 1
    let occupied (i : Bool × Bool) := if positive then i = (true, true) else i ≠ (true, true)
    let A := ⋃ i, ⋃ (_ : occupied i), (face i).carrier
    axes ⊆ K → axes ∩ B.akz ⊆ {H (r, 0), H (0, r)} →
    A ∩ B.carrier ⊆ B.akV ∪ B.ajW →
    ∀ i, occupied i → (face i).carrier ∩ B.carrier ⊆
      ((face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  classical
  intro axes occupied A aQm htip hinter i hi x hx
  have hxA : x ∈ A := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hx.1⟩⟩
  have ag8 : x ∈ frontier A :=
    h9k B (Subset.refl A) hinter ⟨hxA, hx.2⟩
  rcases lcB H r face positive
      hsub kJ fO ahd aM4 i hi ⟨ag8, hx.1⟩ with mJ | ahd
  · have lcF : x ∈ B.akz := by
      by_contra hn
      exact disjoint_left.mp hdisj (wD ⟨hx.2, hn⟩) (aQm mJ)
    exact oD2 H hr (face i) i (hsub i)
      (ahd i) hsource ⟨htip ⟨mJ, lcF⟩, hx.1⟩
  · exact ahd
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
section Faces
variable {I : Type*} [Finite I] (face : I → auq d6)
  (F : I → Qj d6 d6)
  (b : I → AffineBasis (Fin 3) ℝ d6)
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
include hsource fq in
omit [Finite I] in
theorem jw2 (i : I) (k : Fin 3) :
    InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have aUu (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)) r ∈ (F i).source :=
    hsource i (Euler.fe1 (b i) k
      (Euler.b9v _ _ ▸ mem_image_of_mem _ hr))
  rw [fq] at hst
  have h := (F i).injOn (aUu s hs) (aUu t ht) hst
  simp only [Euler.gvm] at h
  apply AffineMap.lineMap_injective ℝ ?_ h
  intro heq
  have h01 : (0 : Fin 2) = 1 := Fin.succAbove_right_injective ((b i).ind.injective heq)
  norm_num at h01
include hsource o7 fq hinter in
theorem uD2
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier) :
    frontier (⋃ i, (face i).carrier) =
      ⋃ e : {e : aSA face // Nat.card {p : I × Fin 3 //
        au9 face p.1 p.2 = e} = 1},
        (btd face e.1).map '' Icc (0 : ℝ) 1 := by
  rw [uD3 face F b hsource o7
    fq hinter cW]
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    let e := au9 face p.1.1 p.1.2
    have he : Nat.card {q : I × Fin 3 // au9 face q.1 q.2 = e} = 1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨?_⟩, ⟨⟨p.1, rfl⟩⟩⟩
      intro q r
      exact Subtype.ext ((p.2 q.1 q.2).trans (p.2 r.1 r.2).symm)
    apply mem_iUnion.mpr
    refine ⟨⟨e, he⟩, ?_⟩
    simpa only [e, jw3] using hp
  · rintro x hx
    obtain ⟨e, he⟩ := mem_iUnion.mp hx
    have hsub := (Nat.card_eq_one_iff_unique.mp e.2).1
    have hrep : au9 face e.1.out.1 e.1.out.2 = e.1 := Quotient.out_eq e.1
    have dak : ∀ q : I × Fin 3,
        au9 face q.1 q.2 = au9 face e.1.out.1 e.1.out.2 →
          q = e.1.out := by
      intro q hq
      exact congrArg Subtype.val (hsub.elim
        (⟨q, hq.trans hrep⟩ : {q : I × Fin 3 // au9 face q.1 q.2 = e.1})
        ⟨e.1.out, hrep⟩)
    exact mem_iUnion.mpr ⟨⟨e.1.out, dak⟩, he⟩
include hsource o7 fq hinter in
omit [Finite I] in
theorem oDZ
    (e : aSA face)
    (he : Nat.card {p : I × Fin 3 // au9 face p.1 p.2 = e} = 1)
    (v : Euler.ali F b) :
    v.1 ∈ (btd face e).map '' Icc (0 : ℝ) 1 ↔
      v.1 = (btd face e).map 0 ∨ v.1 = (btd face e).map 1 := by
  constructor
  · rintro ⟨t, ht, htv⟩
    obtain ⟨⟨i, k⟩, hik⟩ := v.2
    have hsub := (Nat.card_eq_one_iff_unique.mp he).1
    have hrep : au9 face e.out.1 e.out.2 = e := Quotient.out_eq e
    have hpoint (w : Fin 3) (hw : v.1 = F e.out.1 (b e.out.1 w)) : t = 0 ∨ t = 1 := by
      apply Euler.fFX (F e.out.1) (b e.out.1)
        (hsource e.out.1) e.out.2 w ht
      change ((F e.out.1) ∘ adz
        (b e.out.1 (e.out.2.succAbove 0)) (b e.out.1 (e.out.2.succAbove 1))) t = _
      rw [← fq]
      exact htv.trans hw
    have j6 : t = 0 ∨ t = 1 := by
      by_cases hi : e.out.1 = i
      · exact hpoint k (by simpa only [hi] using hik.symm)
      have hvi : v.1 ∈ (face i).carrier := by
        rw [o7]
        exact ⟨b i k, subset_convexHull ℝ _ (mem_range_self k), hik⟩
      have hve : v.1 ∈ (face e.out.1).carrier :=
        (face e.out.1).aoL.frontier_subset
          ((face e.out.1).aPE e.out.2 ⟨t, ht, htv⟩)
      rcases hinter e.out.1 i hi with ⟨l, j, hl, hj⟩ | ⟨w, hw⟩
      · by_cases hl' : l = e.out.2
        · subst l
          have hij : au9 face i j = e :=
            ((dkW face _ _ _ _).mpr hj.symm).trans hrep
          have heq := congrArg Subtype.val (hsub.elim
            (⟨(i, j), hij⟩ : {p : I × Fin 3 // au9 face p.1 p.2 = e})
            ⟨e.out, hrep⟩)
          exact False.elim (hi (congrArg Prod.fst heq).symm)
        · have oD0 : v.1 ∈ ((face e.out.1).boundary l).map '' Icc (0 : ℝ) 1 :=
            hl ▸ ⟨hve, hvi⟩
          have oD1 : v.1 ∈ ((face e.out.1).boundary e.out.2).map '' Icc (0 : ℝ) 1 :=
            ⟨t, ht, htv⟩
          rw [fq] at oD1 oD0
          rcases Euler.h9j (F e.out.1) (b e.out.1)
            (hsource e.out.1) e.out.2 l (Ne.symm hl') ⟨oD1, oD0⟩ with h | h
          · exact hpoint _ h
          · exact hpoint _ h
      · exact hpoint w (hw ⟨hve, hvi⟩)
    rcases j6 with rfl | rfl
    · exact Or.inl htv.symm
    · exact Or.inr htv.symm
  · rintro (h | h)
    · exact ⟨0, by simp, h.symm⟩
    · exact ⟨1, by simp, h.symm⟩
end Faces
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem oEZ
    {alpha beta : ℝ → d6}
    (ha : ContDiff ℝ ∞ alpha) (hb : ContDiff ℝ ∞ beta)
    {s A B t c : ℝ} (hsA : s < A) (hBt : B < t) (hc : 0 < c)
    (hai : InjOn alpha (Icc s A)) (hbi : InjOn beta (Icc B t))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    {D U V : Set d6} (hD : Qm D) (hpD : alpha A ∉ D)
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hfU : frontier U = (alpha '' Icc s A ∪ beta '' Icc B t) ∪ D)
    (hfV : frontier V = frontier U)
    (L L' : (ℝ × ℝ) ≃L[ℝ] d6)
    {lo lo' : ℝ → ℝ} {a b ua wa ub wb ra r a' b' ua' wa' ub' wb' rb' : ℝ}
    (C : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      lo a b ua wa ub wb ra r)
    (C' : ajc
      (m8.trans L').toHomeomorph.toOpenPartialHomeomorph
      lo' a' b' ua' wa' ub' wb' r rb')
    {d : d6}
    (hbase : L (b, lo b) = alpha A) (aYT : L' (a', lo' a') = alpha A)
    (hdir : L (ub, wb) = d) (ffq : L' (ua', wa') = d)
    (hinter : C.carrier ∩ C'.carrier = segment ℝ (alpha A) (alpha A + r • d))
    (jG : C.akz ⊆ alpha '' Icc s A) (erX : C'.akz ⊆ beta '' Icc B t)
    (hsub : C.carrier ⊆ closure U) (hsub' : C'.carrier ⊆ closure U) :
    ∃ W : Set d6, IsOpen W ∧ alpha A ∈ W ∧
      W ∩ closure U ⊆ C.carrier ∪ C'.carrier := by
  obtain ⟨N, hN, hpN, cW⟩ :=
    uMD L L' C C'
      hbase aYT hdir ffq hinter
  let K := C.carrier ∪ C'.carrier
  have hK : IsClosed K := C.aoL.union C'.aoL
  have l7 : closure (interior K) = K := by
    apply subset_antisymm (closure_minimal interior_subset hK)
    rintro z (hz | hz)
    · rw [← C.cPj] at hz
      exact closure_mono (interior_mono (subset_union_left : C.carrier ⊆ K)) hz
    · rw [← C'.cPj] at hz
      exact closure_mono (interior_mono (subset_union_right : C'.carrier ⊆ K)) hz
  have hpK : alpha A ∈ K := by
    left
    apply C.aoL.frontier_subset
    apply C.cPt true
    refine ⟨0, by norm_num, ?_⟩
    rw [d65]
    exact hbase
  apply uN0 ha hb hsA hBt hc hai hbi
    j6 hreg aks hD hpD hU hV hd hfU hfV hK l7
    (union_subset hsub hsub') hpK (hN.mem_nhds hpN)
  intro z hz
  rw [hfU]
  exact Or.inl ((union_subset_union jG erX) (cW hz))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT
open agK
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uxW
    (D : aO g) (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r)
    (ai4 : A.area = aMt g c0 c1)
    (abP : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hAc : Qg (𝓡 2) (𝓡 n) 1 A.map {p : aW | p 1 ∈ Icc (0 : ℝ) 1})
    (hAi : Qg (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {eps : ℝ} (hpos : 0 < eps) (cQ : eps < 1 / 2)
    (N : ajz) {F : aW → M}
    (hdesc : ∀ z : ℝ × ℝ, 0 < z.1 →
      F (afM z) = A.map (bO6 eps z))
    (d7 : ∀ p ∈ ap4, ∀ᶠ q in 𝓝 p, ∀ u v,
      N.metric.inner q u v = g.inner (F q) (mfderiv (𝓡 2) (𝓡 n) F q u)
        (mfderiv (𝓡 2) (𝓡 n) F q v))
    {K : ℝ} (hsec : ∀ p u v, D.oH p u v ≤ K) :
    N.aW9 K := by
  have aa9 : ∀ p ∈ aHP,
      Function.Injective (mfderiv (𝓡 2) (𝓡 n) A.map p) := by
    intro p hp
    have hsub : aHP ⊆ {q : aW | q 1 ∈ Icc (0 : ℝ) 1} :=
      fun _ hq => ⟨hq.1.le, hq.2.le⟩
    have hi := M64.h8p A hAc hinj p (hsub hp)
    rw [mfderivWithin_of_mem_nhds
      (mem_of_superset (bWt.mem_nhds hp) hsub)] at hi
    exact hi
  intro p hp
  have hpU := la3 hpos cQ hp
  obtain ⟨z, hz, rfl⟩ := gur (norm_pos_iff.mp hpU.1)
  have dP9 : bO6 eps z ∈ aHP := by
    change eps + (1 - 2 * eps) * (z.1 - 1) ∈ Ioo (0 : ℝ) 1
    simpa only [afM, csN, abs_of_pos hz] using hpU.2
  obtain ⟨q, hq, hqz, hcomp⟩ := h7q hdesc hz
  let k : aW → aW := bO6 eps ∘ q
  have hk : ContDiffAt ℝ ∞ k (afM z) :=
    (la1 eps).contDiffAt.comp _ hq
  have hkp : k (afM z) ∈ aHP := by
    simpa only [k, Function.comp_apply, hqz] using dP9
  obtain ⟨H, DH, hH⟩ := oBU g isClosed_singleton
    bWt (singleton_subset_iff.mpr hkp) hAi aa9
  have oB5 := hH _ (mem_singleton (k (afM z)))
  have hAf : ∀ᶠ x in 𝓝 (k (afM z)),
      Qo (𝓡 2) (𝓡 n) A.map x := by
    filter_upwards [bWt.mem_nhds hkp] with x hx
    exact (hAi.contMDiffAt (bWt.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have ux7 := ux8 g N.metric H
    (hk.of_le (by simp)) hAf hcomp (d7 _ hp) oB5
  change N.connection.aF (afM z) / 2 ≤ K
  rw [uxG N.connection DH hk ux7]
  exact ux9 D DH A hr ai4 abP hAc hAi hinj hkp
    oB5 (hsec _)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
open aLT
set_option maxHeartbeats 1800000 in
theorem t3c
    {M : Type*} [Qb M] [Qc lQ M]
    [Qe (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (connection : aO g)
    {e : M → Qa ℝ (Fin N)}
    (he : Qk (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qm (univ : Set M))
    {gamma : q9 → M} (kN : Continuous gamma)
    (hsmooth : Qk (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ t, jV (n := 3) (gamma ∘ al7) t ≠ 0)
    (F : awE e gamma) (hmin : F.cQj g) (abP : F.Conformal g)
    {f : aW → M} (hf : dzS connection F f)
    {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ (r : ℝ) (q : aW → M), 0 < r ∧
      Qg (𝓡 2) (𝓡 3) 1 q (closedBall 0 r ∩ {z | 0 ≤ z 1}) ∧
      EqOn q (f ∘ aoX p) (ball 0 r ∩ {z | 0 < z 1}) ∧
      ∀ t ∈ Icc (-r) r, q (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        gamma (F.parameter (aNK hp t)) := by
  classical
  obtain ⟨Q, R, alpha, B, hR, hRQ, ha, _ha1, hB, Y, hYv, _hYd, avF⟩ :=
    op3 g he hinj hemb compact kN hsmooth l7
      F hmin hp
  obtain ⟨r0, jtG, H0, q, hr0, hb0, _hb01, hH0, hqc, gtn, aru, htrace, hqf, hqs⟩ :=
    t4g g connection he hinj hemb compact
      kN hsmooth l7 F hmin hf hp
  obtain ⟨C, b, T, hC, jtH, hb, aDA, hT, hlift⟩ :=
    t2y gamma hsmooth l7 F.parameter hp
  let a := min (r0 / 2) (min (Q / 2) (T / 2))
  have hQ : 0 < Q := hR.trans hRQ
  have hapos : 0 < a := lt_min (half_pos hr0) (lt_min (half_pos hQ) (half_pos hT))
  have eqG : a ≤ r0 := (min_le_left _ _).trans (by linarith)
  have haQ : a < Q := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have haT : a ≤ T := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  let Ya := restrict_map Y (ball_subset_ball haQ.le)
  have t5V : q =ᵐ[volume.restrict (ball (0 : aW) a)] Ya.value := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans (closedBall_subset_closedBall eqG)) gtn] with z hz
    exact hz.trans (hYv z).symm
  have oqV : ∀ t ∈ Icc (-a) a,
      q (t • EuclideanSpace.basisFun (Fin 2) ℝ 0) = C (b t) := by
    intro t ht
    exact (htrace t (Icc_subset_Icc (neg_le_neg eqG) eqG ht)).trans
      (hlift t (Icc_subset_Icc (neg_le_neg haT) haT ht)).symm
  have hq0 : q 0 = C 0 := by
    simpa only [zero_smul, aDA] using oqV 0 ⟨by linarith, hapos.le⟩
  obtain ⟨j, E, r1, A, L, hr1, oqW, hE, hEs, _hA, hAL, hAD, k5t, jtI,
      X, hXv, hXd, hXe, hXc, hXs, mJ⟩ :=
    t17 e he hinj hapos Ya
      (hqc.mono (closedBall_subset_closedBall eqG)) t5V
      (hqs.mono (inter_subset_inter_left _ (ball_subset_ball eqG)))
      C hC 0 jtH b hb aDA oqV
  rw [← hq0] at k5t jtI hXe
  obtain ⟨gE, DE, r2, hr2, _hr2r0, _hsrc2, hHc, hHs, aYL, oqX⟩ :=
    t2z connection hr0 hf.smooth hf.harmonic
      (k2z F he hinj hf abP) hqc hp hqf
  let c := chartAt lQ (q 0)
  let H := c ∘ q
  let s := min (1 / 2 : ℝ) (min (r1 / 2) (min (r2 / 2) (R / 2)))
  have hs : 0 < s := lt_min (by norm_num)
    (lt_min (half_pos hr1) (lt_min (half_pos hr2) (half_pos hR)))
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have gtw : s < r1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have h6g : s < r2 := ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hsR : s ≤ R / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have h6h : s ≤ r0 := gtw.le.trans (oqW.le.trans eqG)
  let U := ball (0 : aW) s ∩ {z | 0 < z 1}
  let K := closedBall (0 : aW) s
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hUK : U ⊆ K := inter_subset_left.trans ball_subset_closedBall
  have hK : Qm K := isCompact_closedBall _ _
  have oqY : Qi H K := hHc.mono (closedBall_subset_closedBall h6g.le)
  have oqZ : ContDiffOn ℝ ∞ H U :=
    hHs.mono (inter_subset_inter_left _ (ball_subset_ball h6g.le))
  have hsource : MapsTo H K E.source :=
    jtI.mono_left (closedBall_subset_closedBall gtw.le)
  have hdiag := fun z hz => (oqX z
    (inter_subset_inter_left _ (ball_subset_ball h6g.le) hz)).1
  have aIE := fun z hz => (oqX z
    (inter_subset_inter_left _ (ball_subset_ball h6g.le) hz)).2
  obtain ⟨hGc, bK2, bbN, t5W, t5X⟩ :=
    t3X gE hU hUK hK oqY oqZ E hE hEs hsource hdiag aIE
  obtain ⟨Cg, hCg, hgrowth⟩ := t3V DE hU oqZ
    (hK.image_of_continuousOn oqY) (fun z hz => mem_image_of_mem H (hUK hz))
    E hE hEs (by rintro _ ⟨z, hz, rfl⟩; exact hsource hz) j
    (fun z hz => aYL z (inter_subset_inter_left _ (ball_subset_ball h6g.le) hz))
    hdiag aIE
  let Xs := restrict_map X (ball_subset_ball gtw.le)
  have iJ (z : aW) (hz : z ∈ U) : Xs.value =ᶠ[𝓝 z] E ∘ H := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hXe (closedBall_subset_closedBall gtw.le (hUK hy))
  have hD (z : aW) (hz : z ∈ U) : fderiv ℝ Xs.value z = fderiv ℝ (E ∘ H) z :=
    (iJ z hz).fderiv_eq
  have hD2 (z : aW) (hz : z ∈ U) :
      fderiv ℝ (fderiv ℝ Xs.value) z = fderiv ℝ (fderiv ℝ (E ∘ H)) z :=
    (iJ z hz).fderiv.fderiv_eq
  let beta := min jtG (alpha / 2)
  have aam : 0 < beta := lt_min hb0 (half_pos ha)
  have hbb : beta ≤ jtG := min_le_left _ _
  have hba : 2 * beta ≤ alpha := by have := min_le_right jtG (alpha / 2); linarith
  have kNq : ∀ x ∈ closedBall (0 : aW) (s / 2),
      ∀ z ∈ closedBall (0 : aW) (s / 2),
      ‖Xs.value z - Xs.value x‖ ≤ (L : ℝ) * H0 * dist z x ^ beta := by
    intro x hx z hz
    have hx0 := closedBall_subset_closedBall (show s / 2 ≤ r0 by linarith) hx
    have hz0 := closedBall_subset_closedBall (show s / 2 ≤ r0 by linarith) hz
    have hdist : dist z x ≤ 1 := by
      have hh := dist_triangle z (0 : aW) x
      rw [dist_zero_right, dist_zero_left] at hh
      have hxn := mem_closedBall_zero_iff.mp hx
      have hzn := mem_closedBall_zero_iff.mp hz
      linarith
    change ‖X.value z - X.value x‖ ≤ _
    rw [hXv, hXv]
    calc
      _ ≤ (L : ℝ) * ‖e (q z) - e (q x)‖ := hAL.norm_sub_le _ _
      _ ≤ (L : ℝ) * (H0 * dist z x ^ jtG) :=
        mul_le_mul_of_nonneg_left (aru x hx0 z hz0) L.coe_nonneg
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg) hdist aam.le hbb) (by positivity)
  obtain ⟨ell, upper, hell, _hupper, d7⟩ :=
    eqk g e he hinj compact
  let Lambda := (L : ℝ) ^ 2 * (2 / ell) * B
  have aA9 : 0 ≤ Lambda := by dsimp only [Lambda]; positivity
  have zQ : ∀ x ∈ closedBall (0 : aW) (s / 4),
      ∀ r : ℝ, 0 < r → r ≤ s / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖Xs.derivative i z‖ ^ 2) ≤
        Lambda * r ^ (2 * beta) := by
    intro x hx r hr hrr
    have hsub : closedBall x r ⊆ ball (0 : aW) s := by
      apply closedBall_subset_ball'
      rw [dist_zero_right]
      have hxn := mem_closedBall_zero_iff.mp hx
      linarith
    have gtx : closedBall x r ⊆ ball (0 : aW) Q :=
      hsub.trans (ball_subset_ball (gtw.le.trans (oqW.le.trans haQ.le)))
    have hXI := integrable_finsetSum Finset.univ (fun i _ =>
      (Xs.a0B i _ (isCompact_closedBall _ _) hsub).norm.integrable_sq)
    have hYI := Y.boa g he hinj hemb compact _ (isCompact_closedBall _ _) gtx
    have hpoint (z : aW) : (∑ i : Fin 2, ‖Xs.derivative i z‖ ^ 2) ≤
        ((L : ℝ) ^ 2 * (2 / ell)) * axJ g e Y.value Y.derivative z := by
      have hsum : (∑ i : Fin 2, ‖Xs.derivative i z‖ ^ 2) ≤
          (L : ℝ) ^ 2 * ∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        change ‖X.derivative i z‖ ^ 2 ≤ _
        rw [hXd]
        have hh := (ContinuousLinearMap.le_opNorm (fderiv ℝ A (e (q z)))
          (Y.derivative i z)).trans
            (mul_le_mul_of_nonneg_right (hAD _) (norm_nonneg _))
        simpa only [Ya, restrict_map, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh 2
      have hbound := (fJl g e d7 Y.value Y.derivative z).1
      have hequiv : (∑ i : Fin 2, ‖Y.derivative i z‖ ^ 2) ≤
          (2 / ell) * axJ g e Y.value Y.derivative z := by
        apply (mul_le_mul_iff_right₀ (show 0 < ell / 2 by positivity)).mp
        calc
          _ ≤ axJ g e Y.value Y.derivative z := hbound
          _ = _ := by field_simp
      exact hsum.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hequiv (sq_nonneg (L : ℝ)))
    calc
      _ ≤ ∫ z in closedBall x r,
          ((L : ℝ) ^ 2 * (2 / ell)) * axJ g e Y.value Y.derivative z :=
        setIntegral_mono_on hXI (hYI.const_mul _) measurableSet_closedBall (fun z _ => hpoint z)
      _ = ((L : ℝ) ^ 2 * (2 / ell)) *
          ∫ z in closedBall x r, axJ g e Y.value Y.derivative z :=
        integral_const_mul _ _
      _ ≤ ((L : ℝ) ^ 2 * (2 / ell)) * (B * r ^ alpha) :=
        mul_le_mul_of_nonneg_left
          (avF x (closedBall_subset_closedBall (by linarith) hx) r hr (by linarith))
          (by positivity)
      _ ≤ Lambda * r ^ (2 * beta) := by
        dsimp only [Lambda]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge' hr.le (by linarith) (by positivity) hba)
          (by positivity)
  have hzero : ∀ z ∈ closedBall (0 : aW) (s / 2), z 1 = 0 →
      ∀ k : Fin 3, k ≠ j → Xs.value z k = 0 := by
    intro z hz hz1 k hkj
    have hzn := mem_closedBall_zero_iff.mp hz
    have hz0 : |z 0| ≤ s / 2 := by
      have hh : |z 0| ≤ ‖z‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
      exact hh.trans hzn
    have heq : z = z 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply, hz1]
    change X.value z k = 0
    rw [heq, mJ (z 0) ⟨by linarith [(abs_le.mp hz0).1], by linarith [(abs_le.mp hz0).2]⟩]
    simp [EuclideanSpace.basisFun_apply, hkj]
  let G := fun z => gE.c7 E.symm (E (H z))
  have k5u : closedBall (0 : aW) (s / 2) ∩ {z | 0 ≤ z 1} ⊆ K :=
    inter_subset_left.trans (closedBall_subset_closedBall (by linarith))
  have fJO : ball (0 : aW) (s / 2) ∩ {z | 0 < z 1} ⊆ U :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hC1 : ContDiffOn ℝ 1 Xs.value
      (closedBall (0 : aW) (s / 256) ∩ {z | 0 ≤ z 1}) :=
    t4J hs Xs
      (hXs.mono (inter_subset_inter_left _ (ball_subset_ball gtw.le)))
      (hXc.mono (closedBall_subset_closedBall (by linarith)))
      hCg (by positivity) aam aA9 kNq zQ j hzero G
      (hGc.mono k5u) (fun z hz => bK2 z (k5u hz))
      (fun z hz => bbN z (k5u hz))
      (fun z hz => by rw [hD z (fJO hz)]; exact t5W z (fJO hz))
      (fun z hz => by rw [hD z (fJO hz)]; exact t5X z (fJO hz))
      (fun z hz => by rw [hD z hz, hD2 z hz]; exact hgrowth z hz)
  let S := closedBall (0 : aW) (s / 256) ∩ {z | 0 ≤ z 1}
  have gtz : S ⊆ closedBall (0 : aW) r1 :=
    inter_subset_left.trans (closedBall_subset_closedBall (by linarith))
  have fd4 : MapsTo Xs.value S E.target := by
    intro z hz
    change X.value z ∈ E.target
    rw [hXe (gtz hz)]
    exact E.map_source (jtI (gtz hz))
  have oq0 : EqOn (E.symm ∘ Xs.value) H S := by
    intro z hz
    change E.symm (X.value z) = H z
    rw [hXe (gtz hz)]
    exact E.left_inv (jtI (gtz hz))
  have t5Y : MapsTo (E.symm ∘ Xs.value) S c.target := by
    intro z hz
    rw [oq0 hz]
    exact c.map_source (k5t (gtz hz))
  have wL : EqOn (c.symm ∘ E.symm ∘ Xs.value) q S := by
    intro z hz
    change c.symm ((E.symm ∘ Xs.value) z) = q z
    rw [oq0 hz]
    exact c.left_inv (k5t (gtz hz))
  have cQk : Qg (𝓡 2) (𝓡 3) 1 q S :=
    (contMDiffOn_chart_symm.comp
      ((hEs.of_le (by simp)).contMDiffOn.comp hC1.contMDiffOn fd4) t5Y).congr
        (fun z hz => (wL hz).symm)
  refine ⟨s / 256, q, by positivity, cQk,
    hqf.mono (inter_subset_inter_left _ (ball_subset_ball (by linarith))), ?_⟩
  intro t ht
  exact htrace t (Icc_subset_Icc (by linarith) (by linarith) ht)
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped ENNReal
universe u
namespace PoincareMT.M30
theorem yQG
    (P : b6R.{u}) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 400 ∧
      ∀ (S : aew.{u})
        (epsilon C kappa r0 mu : ℝ) (T0 : ℝ≥0∞),
        epsilon ≤ oB →
        cS5 S epsilon C kappa r0 mu T0 →
        bDu S →
        Nonempty (ab9 S (acV T0)) := by
  obtain ⟨yQH, yQI, yQJ, hfinite⟩ :=
    yPb P
  obtain ⟨fpC, mfh, tO⟩ := p7A P.m04
  refine ⟨min yQH fpC, lt_min yQI mfh,
    (min_le_left _ _).trans yQJ, ?_⟩
  intro S epsilon C kappa r0 mu T0 hepsilon H hbound
  obtain ⟨phi, jw, ⟨bww⟩⟩ := tO S epsilon C kappa r0 mu
    (hepsilon.trans (min_le_right _ _)) H.tobf6 hbound
  let S' := bGt S phi jw
  let H' := p79 H phi jw
  have aWT := j0Q hbound phi jw
  obtain ⟨G⟩ := yOp P H' bww aWT
    (by
      intro T hT b9P G
      exact yNH P H' aWT G hT b9P
        (hfinite S' epsilon C kappa r0 mu
          (hepsilon.trans (min_le_left _ _)) T0 H' T hT b9P G))
  exact ⟨iDe G⟩
theorem yLo (P : b6R.{u}) :
    mfg.{u} := by
  obtain ⟨oB, aQs, _hsmall, dqV⟩ :=
    yQG P
  refine {
    slab := ⟨oB, aQs, ?_⟩
    certificates := ?_ }
  · intro S epsilon C kappa r0 mu T0 hepsilon H hbound
    obtain ⟨G⟩ := dqV S epsilon C kappa r0 mu T0 hepsilon H hbound
    exact ⟨G.subsequence, G.ahP,
      yQD P.m04 H G⟩
  · intro S kappa r0 T0 hr0 _hbound H
    exact yQF S hr0 H
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace PoincareMT.nF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {N : Type*} [Qb N]
  [Qc E N] [Qe (𝓡 3) ∞ N]
private theorem u8q
    (h : RiemannianMetric 3 N)
    (e : Qn (𝓡 3) (𝓡 3) E N ∞)
    (V : TopologicalSpace.Opens E) (W : TopologicalSpace.Opens N)
    (hsource : (V : Set E) ⊆ e.source) (hconv : Convex ℝ (V : Set E))
    (hmap : MapsTo e (V : Set E) (W : Set N))
    {b : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ z ∈ (V : Set E), ∀ v : E,
      h.inner (e z) (mfderiv (𝓡 3) (𝓡 3) e z v)
        (mfderiv (𝓡 3) (𝓡 3) e z v) ≤ b * ‖v‖ ^ 2)
    {x y : E} (hx : x ∈ (V : Set E)) (hy : y ∈ (V : Set E))
    (p q : W) (hp : (p : N) = e x) (hq : (q : N) = e y) :
    (ag0 h W).edist p q ≤
      ENNReal.ofReal (Real.sqrt b) * edist x y := by
  let j := W.openPartialHomeomorphSubtypeCoe ⟨p⟩
  let F : E → W := j.symm ∘ e
  let g := ag0 h W
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : W → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hF : Qg (𝓡 3) (𝓡 3) ∞ F (V : Set E) :=
    (idS W ⟨p⟩).comp
      (e.contMDiffOn.mono hsource) hmap
  have yA (z : E) (hz : z ∈ (V : Set E)) : (F z : N) = e z := by
    change j (j.symm (e z)) = e z
    exact j.right_inv (by
      simpa only [j, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
        using hmap hz)
  have aek (z : E) (hz : z ∈ (V : Set E)) (v : E) :
      g.inner (F z) (mfderiv (𝓡 3) (𝓡 3) F z v)
        (mfderiv (𝓡 3) (𝓡 3) F z v) ≤ b * ‖v‖ ^ 2 := by
    have iJ : ((Subtype.val : W → N) ∘ F) =ᶠ[𝓝 z] e := by
      filter_upwards [V.isOpen.mem_nhds hz] with w hw
      exact yA w hw
    have hde : mfderiv (𝓡 3) (𝓡 3) ((Subtype.val : W → N) ∘ F) z =
        mfderiv (𝓡 3) (𝓡 3) e z := iJ.mfderiv_eq
    have hi : Qo (𝓡 3) (𝓡 3) (Subtype.val : W → N) (F z) :=
      (contMDiff_subtype_val (I := 𝓡 3) (U := W) (n := 1)).mdifferentiable
        one_ne_zero (F z)
    have hdF : Qo (𝓡 3) (𝓡 3) F z :=
      (hF.contMDiffAt (V.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
    have hpush : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → N) (F z)
        (mfderiv (𝓡 3) (𝓡 3) F z v) = mfderiv (𝓡 3) (𝓡 3) e z v :=
      congrArg (fun L => L v) ((mfderiv_comp z hi hdF).symm.trans hde)
    change h.inner (F z : N)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → N) (F z)
        (mfderiv (𝓡 3) (𝓡 3) F z v))
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → N) (F z)
        (mfderiv (𝓡 3) (𝓡 3) F z v)) ≤ b * ‖v‖ ^ 2
    rw [hpush, yA z hz]
    exact j4 z hz v
  let K : ℝ≥0 := ⟨Real.sqrt b, Real.sqrt_nonneg b⟩
  have hnorm (z : E) (hz : z ∈ (V : Set E)) :
      ‖mfderiv (𝓡 3) (𝓡 3) F z‖ₑ ≤ (K : ℝ≥0∞) := by
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg b)
    intro v
    change g.cV (F z) (mfderiv (𝓡 3) (𝓡 3) F z v) ≤
      Real.sqrt b * ‖v‖
    have hh := Real.sqrt_le_sqrt (aek z hz v)
    simpa only [RiemannianMetric.cV, Real.sqrt_mul hb,
      Real.sqrt_sq (norm_nonneg v)] using hh
  have hd := Poincare.dNp hconv
    (fun z hz => (hF.contMDiffAt (V.isOpen.mem_nhds hz)).of_le (by simp))
    hnorm hx hy
  have hFx : F x = p := Subtype.ext ((yA x hx).trans hp.symm)
  have hFy : F y = q := Subtype.ext ((yA y hy).trans hq.symm)
  change g.edist (F x) (F y) ≤ (K : ℝ≥0∞) * edist x y at hd
  rw [hFx, hFy, ← ENNReal.ofReal_coe_nnreal] at hd
  exact hd
variable [T2Space N]
  {X : Type*} [Qb X] [Qc E X] [Qe (𝓡 3) ∞ X]
theorem u7P
    (h : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E N ∞)
    (U W : TopologicalSpace.Opens N) {a : ℝ} (ha : 0 < a)
    (hsource : ball (0 : E) a ⊆ e.source)
    (hW : (W : Set N) = e '' ball (0 : E) a)
    (hWU : (W : Set N) ⊆ (U : Set N))
    (jG : ∀ z ∈ ball (0 : E) a, ∀ v : E,
      (1 / 8 : ℝ) * ‖v‖ ^ 2 ≤ h.inner (e z)
        (mfderiv (𝓡 3) (𝓡 3) e z v) (mfderiv (𝓡 3) (𝓡 3) e z v))
    (j4 : ∀ z ∈ ball (0 : E) a, ∀ v : E,
      h.inner (e z) (mfderiv (𝓡 3) (𝓡 3) e z v)
        (mfderiv (𝓡 3) (𝓡 3) e z v) ≤ (9 / 2 : ℝ) * ‖v‖ ^ 2)
    (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ W) (p q : X)
    {x y : E} (hx : x ∈ closedBall (0 : E) (a / 64))
    (hy : y ∈ closedBall (0 : E) (a / 64))
    (hp : (D p : N) = e x) (hq : (D q : N) = e y) :
    let g := h.atF ((Subtype.val : W → N) ∘ D)
      (llt W D)
    (ag0 h U).edist ⟨D p, hWU (D p).property⟩
        ⟨D q, hWU (D q).property⟩ = g.edist p q ∧
      g.edist p q ≤ ENNReal.ofReal (Real.sqrt (9 / 2 : ℝ)) * edist x y ∧
      g.edist p q < ENNReal.ofReal (a / 8) := by
  let V : TopologicalSpace.Opens E := ⟨ball 0 a, isOpen_ball⟩
  let W0 : TopologicalSpace.Opens N :=
    ⟨e '' (V : Set E), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      V.isOpen hsource⟩
  have eO8 : W = W0 := by
    ext z
    change z ∈ (W : Set N) ↔ z ∈ e '' ball (0 : E) a
    rw [hW]
  subst W
  have hxV : x ∈ (V : Set E) := closedBall_subset_ball (by linarith) hx
  have hyV : y ∈ (V : Set E) := closedBall_subset_ball (by linarith) hy
  have hmap : MapsTo e (V : Set E) (W0 : Set N) := fun z hz => ⟨z, hz, rfl⟩
  have hbound := u8q h e V W0 hsource
    (convex_ball (0 : E) a) hmap (by norm_num : (0 : ℝ) ≤ 9 / 2)
    j4 hxV hyV (D p) (D q) hp hq
  have hxy : dist x y ≤ a / 32 := by
    have hx0 : dist x 0 ≤ a / 64 := hx
    have hy0 : dist y 0 ≤ a / 64 := hy
    have ht := dist_triangle x (0 : E) y
    rw [dist_comm (0 : E) y] at ht
    linarith
  have yT : Real.sqrt (9 / 2 : ℝ) < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 2),
      Real.sqrt_nonneg (9 / 2 : ℝ)]
  have cQ : ENNReal.ofReal (Real.sqrt (9 / 2 : ℝ)) * edist x y <
      ENNReal.ofReal (a / 8) := by
    rw [edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    calc
      Real.sqrt (9 / 2 : ℝ) * dist x y ≤ Real.sqrt (9 / 2 : ℝ) * (a / 32) :=
        mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)
      _ < 3 * (a / 32) := mul_lt_mul_of_pos_right yT (by positivity)
      _ < a / 8 := by linarith
  have tO := hbound.trans_lt cQ
  have l7 : D p ∈ baB (ag0 h W0) (a / 8) :=
    u8r h e ha hsource jG
      hx (D p) hp
  have hlocal := u8s h U W0 hWU
    (D p) (D q) l7 tO
  have d7 := u7S h W0 D p q
  exact ⟨hlocal.trans d7.symm, d7.le.trans hbound,
    d7.le.trans_lt tO⟩
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.axp
theorem vcg :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      (∀ N ∈ H.vP, N.IsSeparating) →
      ∃ C : aaz g H.epsilon,
        C.axq = H.vP ∧
        H.X ⊆ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) ∧
        (∀ i ∈ C.shape.active, (C.b9 i).center ∈ H.X) ∧
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          closure ((C.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
              (C.b9 (i + 1)).carrier ∧
            closure ((C.b9 (i + 1)).region
                (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆
              (C.b9 i).carrier) ∧
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          ((C.b9 (i + 1)).center ∈
                closure ((C.b9 i).region 0 H.epsilon⁻¹) ∧
              (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
            ((C.b9 i).center ∈
                closure ((C.b9 (i + 1)).region (-H.epsilon⁻¹) 0) ∧
              (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) := by
  classical
  obtain ⟨cIl, hE, vch, vci⟩ := vbo.{u}
  obtain ⟨bFO, hF, _, afW⟩ :=
    aaz.jBT.{u}
  refine ⟨min cIl bFO, lt_min hE hF, (min_le_left _ _).trans vch, ?_⟩
  intro M _ _ _ _ _ _ g H he hsep
  obtain ⟨a, b, C, _, _, hshape, hsource, ha, hb, alI, akf,
    aG2, bcq, abH, mo⟩ :=
    vci H (he.trans (min_le_left _ _)) hsep
  have aaD (n : ℕ) (i : ℤ) : i ∈ (C n).shape.active ↔ a n ≤ i ∧ i ≤ b n := by
    rw [hshape n]
    rfl
  have hab (n : ℕ) : a n ≤ b n := by
    obtain ⟨i, hi⟩ := (C n).aBj
    exact ((aaD n i).mp hi).1.trans ((aaD n i).mp hi).2
  have hmono : Monotone (fun n => (C n).shape.active) := by
    intro n m hnm i hi
    have hii := (aaD n i).mp hi
    exact (aaD m i).mpr ⟨(ha hnm).trans hii.1, hii.2.trans (hb hnm)⟩
  obtain ⟨D, dBN, bkJ, bS5⟩ :=
    aaz.jBH C a b hshape
      (fun n => hmono (Nat.le_succ n)) alI
      (fun n => (hsource n).trans (hsource 0).symm)
  have ieZ (n : ℕ) : (C n).shape.active ⊆ D.shape.active := by
    intro i hi
    rw [dBN]
    exact mem_iUnion.mpr ⟨n, hi⟩
  have agz {i : ℤ} (hi : i ∈ D.shape.active) : ∃ n, i ∈ (C n).shape.active := by
    rw [dBN] at hi
    exact mem_iUnion.mp hi
  have agh {i j : ℤ} (hi : i ∈ D.shape.active) (hj : j ∈ D.shape.active) :
      ∃ n, i ∈ (C n).shape.active ∧ j ∈ (C n).shape.active := by
    obtain ⟨n, hn⟩ := agz hi
    obtain ⟨m, hm⟩ := agz hj
    exact ⟨max n m, hmono (Nat.le_max_left _ _) hn, hmono (Nat.le_max_right _ _) hm⟩
  have gx2 : ∀ i ∈ D.shape.active, (D.b9 i).center ∈ H.X := by
    intro i hi
    obtain ⟨n, hn⟩ := agz hi
    rw [bS5 n i hn]
    exact akf n i hn
  have fN7 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
      closure ((D.b9 i).region (H.epsilon⁻¹ / 2) H.epsilon⁻¹) ⊆
          (D.b9 (i + 1)).carrier ∧
        closure ((D.b9 (i + 1)).region (-H.epsilon⁻¹) (-H.epsilon⁻¹ / 2)) ⊆
          (D.b9 i).carrier := by
    intro i hi hi1
    obtain ⟨n, hni, eLd⟩ := agh hi hi1
    rw [bS5 n i hni, bS5 n (i + 1) eLd]
    exact aG2 n i hni eLd
  have gx3 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
      ((D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 H.epsilon⁻¹) ∧
          (D.b9 (i + 1)).center ∉ (D.b9 i).carrier) ∨
        ((D.b9 i).center ∈ closure ((D.b9 (i + 1)).region (-H.epsilon⁻¹) 0) ∧
          (D.b9 i).center ∉ (D.b9 (i + 1)).carrier) := by
    intro i hi hi1
    obtain ⟨n, hni, eLd⟩ := agh hi hi1
    rw [bS5 n i hni, bS5 n (i + 1) eLd]
    exact bcq n i hni eLd
  let U := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  have oQ7 (n : ℕ) : (⋃ i ∈ (C n).shape.active, ((C n).b9 i).carrier) ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, ieZ n hi, by simpa only [bS5 n i hi] using hxi⟩
  have hleft (p : ℤ) (hp : p ∈ D.shape.active)
      (hbound : ∀ i ∈ D.shape.active, p ≤ i) :
      H.X ∩ closure ((D.b9 p).region (-H.epsilon⁻¹) 0) ⊆ U := by
    obtain ⟨n, hn⟩ := agz hp
    have oQ8 (k : ℕ) : a k ∈ (C k).shape.active :=
      (aaD k _).mpr ⟨le_rfl, hab k⟩
    have hane : a n = p := le_antisymm ((aaD n p).mp hn).1
      (hbound _ (ieZ n (oQ8 n)))
    have hnext : a (n + 1) = a n := by
      apply le_antisymm (ha (Nat.le_succ n))
      rw [hane]
      exact hbound _ (ieZ (n + 1) (oQ8 (n + 1)))
    have ach : D.b9 p = (C n).b9 (a n) := by
      rw [hane]
      exact bS5 n p hn
    intro x hx
    exact oQ7 (n + 1) (abH n hnext (by simpa only [← ach] using hx))
  have hright (p : ℤ) (hp : p ∈ D.shape.active)
      (hbound : ∀ i ∈ D.shape.active, i ≤ p) :
      H.X ∩ closure ((D.b9 p).region 0 H.epsilon⁻¹) ⊆ U := by
    obtain ⟨n, hn⟩ := agz hp
    have jB8 (k : ℕ) : b k ∈ (C k).shape.active :=
      (aaD k _).mpr ⟨hab k, le_rfl⟩
    have hbne : b n = p := le_antisymm (hbound _ (ieZ n (jB8 n)))
      ((aaD n p).mp hn).2
    have hnext : b (n + 1) = b n := by
      apply le_antisymm ?_ (hb (Nat.le_succ n))
      rw [hbne]
      exact hbound _ (ieZ (n + 1) (jB8 (n + 1)))
    have ach : D.b9 p = (C n).b9 (b n) := by
      rw [hbne]
      exact bS5 n p hn
    intro x hx
    exact oQ7 (n + 1) (mo n hnext (by simpa only [← ach] using hx))
  have hcover : H.X ⊆ U := by
    by_contra hnot
    have hopen : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO
    have nZ : (H.X ∩ U).Nonempty := by
      obtain ⟨i, hi⟩ := D.aBj
      exact ⟨(D.b9 i).center, gx2 i hi,
        mem_iUnion₂.mpr ⟨i, hi, (D.b9 i).abQ
          (D.b9 i).aay⟩⟩
    have alQ : ¬ closure U ∩ H.X ⊆ U := by
      intro hsub
      exact hnot (H.bho.2.subset_of_closure_inter_subset hopen nZ hsub)
    obtain ⟨y, hy, aoF⟩ := Set.not_subset.mp alQ
    have auv : y ∈ frontier U := by
      rw [hopen.frontier_eq]
      exact ⟨hy.1, aoF⟩
    have cRA := afW D (he.trans (min_le_right _ _)) gx3 auv
    cases hs : D.shape with
    | finite p q =>
        have hpq : p ≤ q := by
          obtain ⟨i, hi⟩ := D.aBj
          simp only [hs, ae6.active, mem_Icc] at hi
          exact hi.1.trans hi.2
        have hp : p ∈ D.shape.active := by
          simpa only [hs, ae6.active, mem_Icc] using And.intro le_rfl hpq
        have hq : q ∈ D.shape.active := by
          simpa only [hs, ae6.active, mem_Icc] using And.intro hpq le_rfl
        simp only [hs] at cRA
        rcases cRA with bTc | hypos
        · exact aoF (hleft p hp (by
            intro i hi
            exact (show i ∈ Icc p q by simpa only [hs, ae6.active] using hi).1)
              ⟨hy.2, bTc⟩)
        · exact aoF (hright q hq (by
            intro i hi
            exact (show i ∈ Icc p q by simpa only [hs, ae6.active] using hi).2)
              ⟨hy.2, hypos⟩)
    | forward p =>
        have hp : p ∈ D.shape.active := by
          simpa only [hs, ae6.active, mem_Ici] using (le_refl p)
        exact aoF (hleft p hp (by
          intro i hi
          simpa only [hs, ae6.active, mem_Ici] using hi)
            ⟨hy.2, by simpa only [hs] using cRA⟩)
    | backward q =>
        have hq : q ∈ D.shape.active := by
          simpa only [hs, ae6.active, mem_Iic] using (le_refl q)
        exact aoF (hright q hq (by
          intro i hi
          simpa only [hs, ae6.active, mem_Iic] using hi)
            ⟨hy.2, by simpa only [hs] using cRA⟩)
    | aD7 => simp only [hs, mem_empty_iff_false] at cRA
  exact ⟨D, bkJ.trans (hsource 0), hcover, gx2, fN7, gx3⟩
end PoincareMT.axp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem vsg :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ a b : ℤ, C.shape = .finite a b →
        ∃ D : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          e8 C.aeA ∞,
          ∃ i ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
            range (fun q : aZ => (D (q, 0) : M)) =
              range (fun q : aZ => (C.b9 i).cO (q, c)) := by
  obtain ⟨ε₀, hε₀, bvP, hfinite⟩ :=
    d9.vsh.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape
  classical
  have aaD : C.shape.active = Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    rw [aaD] at hi
    exact hi.1.trans hi.2
  have ha : a ∈ C.shape.active := aaD.symm ▸ ⟨le_rfl, hab⟩
  have hea := C.aaX a ha
  have aqp : 0 < ε := hea ▸ (C.b9 a).epsilon_pos
  have hinv := inv_pos.mpr aqp
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  let xs : List (d9 g) :=
    List.ofFn fun i : Fin n => C.b9 (a + (i.val : ℤ) + 1)
  have hindex (i : Fin (n + 1)) : a + (i.val : ℤ) ∈ C.shape.active := by
    rw [aaD]
    have hi := i.isLt
    constructor <;> omega
  have d8N (i : Fin n) : a + (i.val : ℤ) + 1 ∈ C.shape.active := by
    rw [aaD]
    have hi := i.isLt
    constructor <;> omega
  have hlist : C.b9 a :: xs = List.ofFn (fun i : Fin (n + 1) =>
      C.b9 (a + (i.val : ℤ))) := by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Int.natCast_zero, add_zero, Fin.val_succ,
      Int.natCast_add, Int.natCast_one, ← add_assoc]
    rfl
  have cQ : ∀ N ∈ C.b9 a :: xs, N.epsilon ≤ ε₀ := by
    intro N hN
    rw [hlist] at hN
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
    rw [C.aaX _ (hindex i)]
    exact hε
  have hchain : List.IsChain (fun A B : d9 g =>
      (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
      A.carrier ∩ B.carrier ⊆ A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (C.b9 a :: xs) := by
    rw [hlist, List.isChain_ofFn]
    intro i hi
    have hj : a + (i : ℤ) ∈ C.shape.active := hindex ⟨i, by omega⟩
    have hj' : a + (i : ℤ) + 1 ∈ C.shape.active := by
      rw [aaD]
      constructor <;> omega
    have he := C.aaX _ hj
    have he' := C.aaX _ hj'
    simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc, he, he'] using
      And.intro (C.aBY _ hj hj').2
        (C.aGi _ hj hj')
  let J := (Finset.univ : Finset (Fin n)).image fun i => a + (i.val : ℤ) + 1
  have hJ : ∀ j ∈ J, j ∈ C.shape.active ∧ a < j := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨d8N i, by omega⟩
  let cut := -(3 / 4 : ℝ) * ε⁻¹
  have j8 : cut ∈ Ioo (-ε⁻¹) ε⁻¹ := by dsimp [cut]; constructor <;> linarith
  have eQl : cut < -ε⁻¹ / 2 := by dsimp [cut]; linarith
  obtain ⟨c, hc, kO⟩ := C.fhQ ha J hJ j8.1
  have d8O : c ∈ Ioo (-(C.b9 a).epsilon⁻¹) (C.b9 a).epsilon⁻¹ := by
    rw [hea]
    exact ⟨hc.1, hc.2.trans j8.2⟩
  have bqC : ∀ B ∈ xs,
      Disjoint B.carrier ((C.b9 a).region (-(C.b9 a).epsilon⁻¹) c) := by
    intro B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    rw [hea]
    exact kO _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨D, N, s, hN, hs, asP, _, _⟩ := hfinite (C.b9 a) xs cQ c cut d8O
    (by simpa only [hea] using j8) hc.2 (by simpa only [hea] using eQl) hchain bqC
  have hUnion : d9.etW (C.b9 a :: xs) = C.aeA := by
    apply SetLike.coe_injective
    rw [d9.vsi]
    ext x
    constructor
    · intro hx
      obtain ⟨N, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hN, hx⟩ := mem_iUnion.mp hx
      rw [hlist] at hN
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
      exact mem_iUnion.mpr ⟨⟨a + (i.val : ℤ), hindex i⟩, hx⟩
    · intro hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      have hj : a ≤ j.1 ∧ j.1 ≤ b := by simpa only [aaD, mem_Icc] using j.2
      let i : Fin (n + 1) := ⟨(j.1 - a).toNat, by omega⟩
      have heq : a + (i.val : ℤ) = j.1 := by dsimp [i]; omega
      refine mem_iUnion.mpr ⟨C.b9 j.1, mem_iUnion.mpr ⟨?_, hx⟩⟩
      rw [hlist]
      exact List.mem_ofFn.mpr ⟨i, congrArg C.b9 heq⟩
  rw [hlist] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  have hout : ∃ D : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 (d9.etW (C.b9 a :: xs)) ∞,
      ∃ i ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
        range (fun q : aZ => (D (q, 0) : M)) =
          range (fun q : aZ => (C.b9 i).cO (q, c)) := by
    refine ⟨D, a + (i.val : ℤ), hindex i, s, ?_, asP⟩
    simpa only [C.aaX _ (hindex i)] using hs
  exact hUnion ▸ hout
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem vsk :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ D : Ql CylModel (𝓡 3) e8 C.aeA ∞,
        ∀ j ∈ C.shape.active, ∀ c ∈ Ioo (-ε⁻¹) ε⁻¹,
        range (fun q : aZ => (D (q, 0) : M)) =
          range (fun q : aZ => (C.b9 j).cO (q, c)) →
        ∃ T : ae2 (C.aeA : Set M),
          ∀ i ∈ C.shape.active, at2 (C.aeA : Set M)
            (C.b9 i).lK T.asu := by
  obtain ⟨ε₀, hε₀, cQ, bvO⟩ := vrE.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε D j hj c hc asP
  obtain ⟨E, bqq⟩ := (C.b9 j).etU
  let q₀ := ((C.b9 j).dD (C.b9 j).center).1
  let T : ae2 (C.aeA : Set M) :=
    ae2.dCe C.aeA (E.trans D) q₀
  have agG : T.asu =
      range (fun q : aZ => (C.b9 j).cO (q, c)) := by
    dsimp only [T]
    rw [ae2.fPw, ← asP]
    congr 1
    funext q
    change (D (E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩) : M) = _
    rw [bqq q]
  have hc' : c ∈ Ioo (-(C.b9 j).epsilon⁻¹) (C.b9 j).epsilon⁻¹ := by
    simpa only [C.aaX j hj] using hc
  have hpos : 0 < (C.b9 j).epsilon⁻¹ := inv_pos.mpr (C.b9 j).epsilon_pos
  have lsn : at2 (C.aeA : Set M)
      (C.b9 j).lK
      (range (fun q : aZ => (C.b9 j).cO (q, c))) := by
    have h := (C.b9 j).fhK
      (fun _ => 0) (fun _ => c) contMDiff_const contMDiff_const
      (fun _ => ⟨neg_neg_of_pos hpos, hpos⟩) (fun _ => hc')
    rw [(C.b9 j).bkT] at h
    exact h.ePZ fun x hx => mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  refine ⟨T, ?_⟩
  intro i hi
  rw [agG]
  exact (bvO C hε i hi j hj).trans lsn
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
def vsl (C : aaz g ε) (hε : ε ≤ 1 / 200)
    (T : ae2 (C.aeA : Set M))
    (hT : ∀ i ∈ C.shape.active, at2 (C.aeA : Set M)
      (C.b9 i).lK T.asu)
    (X : Set M) (hX : X ⊆ (C.aeA : Set M)) : auu g X where
  epsilon := ε
  epsilon_pos := by
    obtain ⟨i, hi⟩ := C.aBj
    exact C.aaX i hi ▸ (C.b9 i).epsilon_pos
  aBZ := hε
  carrier := C.aeA
  rO := C.aeA.isOpen
  aCA := hX
  chain := C
  aCZ_chain_union := rfl
  cylinder := T
  bTb := hT
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem vu5 (W : d9 g)
    {r : ℝ} (hr : 0 < r) (hrA : r < W.epsilon⁻¹)
    {γ : ℝ → M} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : Qi γ (Icc a b)) (hcenter : γ t = W.center)
    (dbx : γ a ∉ W.carrier) (bLM : γ b ∉ W.carrier) :
    ∃ c ∈ Ioo a t, ∃ d ∈ Ioo t b, MapsTo γ (Icc c d) W.carrier ∧
      |(W.dD (γ c)).2| = r ∧
      |(W.dD (γ d)).2| = r := by
  have dod : γ t ∈ W.lK := by
    rw [hcenter]
    exact W.aay
  have aBR : (W.dD (γ t)).2 = 0 :=
    (W.bqW
      (W.abQ dod)).mp dod
  obtain ⟨d, htd, hdb, hdW, fPJ⟩ := W.gzs hr hrA
    htb.le (hγ.mono (Icc_subset_Icc hat.le le_rfl)) dod
    (fun h => bLM h.1)
  have d8S : d < b := lt_of_le_of_ne hdb (by
    intro heq
    subst d
    exact bLM (hdW (right_mem_Icc.mpr htd.le)))
  let η : ℝ → M := fun s => γ (-s)
  have hneg : MapsTo (fun s : ℝ => -s) (Icc (-t) (-a)) (Icc a b) := by
    intro s hs
    constructor <;> linarith only [hs.1, hs.2, htb]
  have hη : Qi η (Icc (-t) (-a)) :=
    hγ.comp (show Continuous (fun s : ℝ => -s) from continuous_neg).continuousOn hneg
  have ihK : η (-t) ∈ W.lK := by
    simpa only [η, neg_neg] using dod
  have ls9 : η (-a) ∉ W.region (-r) r := by
    intro h
    apply dbx
    simpa only [η, neg_neg] using h.1
  obtain ⟨e, hte, hea, heW, dLY⟩ := W.gzs hr hrA
    (neg_le_neg hat.le) hη ihK ls9
  have hac : a ≤ -e := by linarith only [hea]
  have hct : -e < t := by linarith only [hte]
  have hleft : MapsTo γ (Icc (-e) t) W.carrier := by
    intro s hs
    have hs' : -s ∈ Icc (-t) e := ⟨neg_le_neg hs.2, by linarith only [hs.1]⟩
    simpa only [η, neg_neg] using heW hs'
  have cAX : a < -e := lt_of_le_of_ne hac (by
    intro heq
    apply dbx
    rw [heq]
    exact hleft (left_mem_Icc.mpr hct.le))
  refine ⟨-e, ⟨cAX, hct⟩, d, ⟨htd, d8S⟩, ?_, ?_, ?_⟩
  · intro s hs
    by_cases hst : s ≤ t
    · exact hleft ⟨hs.1, hst⟩
    · exact hdW ⟨(lt_of_not_ge hst).le, hs.2⟩
  · simpa only [η, neg_neg, aBR, sub_zero] using dLY
  · simpa only [aBR, sub_zero] using fPJ
variable [Qd M] [Qf M] [T3Space M]
theorem vps (W : d9 g)
    (hε : W.epsilon ≤ (1 / 1000 : ℝ)) {U : Set M} (hWU : W.carrier ⊆ U)
    {γ : ℝ → M} {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (hcenter : γ t = W.center)
    (dbx : γ a ∉ W.carrier) (bLM : γ b ∉ W.carrier)
    {x : M} (hx : x ∈ W.carrier) :
    ∃ c ∈ Ioo a t, ∃ d ∈ Ioo t b, ∃ v ∈ Icc c d,
      MapsTo γ (Icc c d) W.carrier ∧
      MapsTo γ (Icc (min v t) (max v t)) W.carrier ∧
      (W.dD (γ v)).2 = (W.dD x).2 ∧
      adk g W.carrier x (γ v) ≤
        ENNReal.ofReal
          (W.scale * Real.sqrt (1 + W.epsilon) * Real.sqrt 2 *
            (Real.pi + 1)) := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A : ℝ := W.epsilon⁻¹
  have agt : 0 < A := by
    dsimp [A]
    exact inv_pos.mpr W.epsilon_pos
  have hA : (1000 : ℝ) ≤ A := by
    have h := mul_le_mul_of_nonneg_right hε agt.le
    dsimp [A] at h ⊢
    rw [mul_inv_cancel₀ W.epsilon_pos.ne'] at h
    linarith only [h]
  have a7N : |(W.dD x).2| < A := by
    dsimp [A]
    exact abs_lt.mpr (W.aa3 x hx).2
  have kF : A / 2 < A := by linarith only [agt]
  have hmax : max (A / 2) |(W.dD x).2| < A :=
    max_lt kF a7N
  obtain ⟨r, cIB, cIC⟩ := exists_between hmax
  have hrpos : 0 < r := by
    exact (lt_of_lt_of_le (by positivity : 0 < A / 2) (le_max_left _ _)).trans cIB
  obtain ⟨c, hc, d, hd, cRQ, cxY, cID⟩ :=
    vu5 W hrpos (by simpa [A] using cIC)
      hat htb hγ.continuousOn hcenter dbx bLM
  have hfinite : g.pathELength γ a b ≠ ⊤ := by
    rw [jCr g hγ le_rfl
      (hat.trans htb).le le_rfl]
    exact ENNReal.ofReal_ne_top
  have hcd : c < d := hc.2.trans hd.1
  have ai4 := etC g hc.1.le hcd.le hd.2.le
    hγ hγU hfinite hmin
  have hneq : (W.dD (γ c)).2 ≠
      (W.dD (γ d)).2 := by
    intro ayt
    have hcW : γ c ∈ W.carrier := cRQ (left_mem_Icc.mpr hcd.le)
    have hdW : γ d ∈ W.carrier := cRQ (right_mem_Icc.mpr hcd.le)
    have j4 := (dnx (g := g) hWU).trans
      (W.cma hcW hdW)
    rw [← ayt, sub_self, abs_zero, zero_add] at j4
    have hroot : Real.sqrt (1 + W.epsilon) ≤ (2 : ℝ) := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · norm_num
      · linarith only [W.aiJ]
    have c09 : Real.sqrt 2 ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have aaW : Real.sqrt 2 * (Real.pi + 1) ≤ (10 : ℝ) := by
      calc
        _ ≤ 2 * (Real.pi + 1) :=
          mul_le_mul_of_nonneg_right c09 (by positivity)
        _ ≤ 10 := by linarith only [Real.pi_le_four]
    have aB6 : Real.sqrt (1 + W.epsilon) *
        (Real.sqrt 2 * (Real.pi + 1)) ≤ (20 : ℝ) := by
      have h := mul_le_mul hroot aaW
        (by positivity : 0 ≤ Real.sqrt 2 * (Real.pi + 1)) (by norm_num)
      norm_num at h
      exact h
    have abK : W.scale * Real.sqrt (1 + W.epsilon) *
        (Real.sqrt 2 * (Real.pi + 1)) ≤ 20 * W.scale := by
      have h := mul_le_mul_of_nonneg_left aB6 W.iO.le
      nlinarith only [h]
    have tO : adk g U (γ c) (γ d) ≤
        ENNReal.ofReal (20 * W.scale) :=
      j4.trans (ENNReal.ofReal_le_ofReal abK)
    have aBR : (W.dD (γ t)).2 = 0 := by
      rw [hcenter]
      exact (W.bqW
        (W.abQ W.aay)).mp
        W.aay
    have aUe := fhi W hc.2.le
      (hγ.mono (Icc_subset_Icc hc.1.le htb.le))
      (fun s hs => cRQ ⟨hs.1, hs.2.trans hd.1.le⟩)
    rw [aBR, zero_sub, abs_neg, cxY] at aUe
    have atN : ENNReal.ofReal ((W.scale / 2) * r) ≤
        g.pathELength γ c d :=
      aUe.trans (Manifold.pathELength_mono le_rfl hd.1.le)
    rw [ai4] at atN
    have a9N : A / 2 < r := (le_max_left _ _).trans_lt cIB
    have o8 : 20 * W.scale < (W.scale / 2) * r := by
      have hbase : (20 : ℝ) < (1 / 2 : ℝ) * r := by
        nlinarith only [hA, a9N]
      have hs := mul_lt_mul_of_pos_left hbase W.iO
      nlinarith only [hs]
    have mo : 0 < (W.scale / 2) * r :=
      mul_pos (div_pos W.iO (by norm_num)) hrpos
    exact (not_lt_of_ge (atN.trans tO))
      ((ENNReal.ofReal_lt_ofReal_iff mo).mpr o8)
  have ju : Qi
      (fun s : ℝ => (W.dD (γ s)).2) (Icc c d) :=
    (continuous_snd.comp_continuousOn W.afX.continuousOn).comp
      (hγ.continuousOn.mono (Icc_subset_Icc hc.1.le hd.2.le)) cRQ
  have hxr : |(W.dD x).2| < r :=
    (le_max_right (A / 2) |(W.dD x).2|).trans_lt cIB
  rcases (abs_eq hrpos.le).mp cxY with hcpos | a9Y
  · rcases (abs_eq hrpos.le).mp cID with akF | cmm
    · exact False.elim (hneq (hcpos.trans akF.symm))
    · have htarget : (W.dD x).2 ∈ Icc
          ((W.dD (γ d)).2)
          ((W.dD (γ c)).2) := by
        rw [cmm, hcpos]
        exact ⟨(abs_lt.mp hxr).1.le, (abs_lt.mp hxr).2.le⟩
      obtain ⟨v, hv, biB⟩ := intermediate_value_Icc' hcd.le ju htarget
      have hvW : γ v ∈ W.carrier := cRQ hv
      have hdist := W.cma hx hvW
      have ltd : (W.dD (γ v)).2 =
          (W.dD x).2 := biB
      have hzero : (W.dD (γ v)).2 -
          (W.dD x).2 = 0 := by rw [ltd]; ring
      rw [hzero, abs_zero, zero_add] at hdist
      have hsub' : Icc (min v t) (max v t) ⊆ Icc c d := by
        intro z hz
        exact ⟨(le_min hv.1 hc.2.le).trans hz.1,
          hz.2.trans (max_le hv.2 hd.1.le)⟩
      refine ⟨c, hc, d, hd, v, hv, cRQ,
        (fun z hz => cRQ (hsub' hz)), biB, ?_⟩
      convert hdist using 1
      all_goals ring_nf
  · rcases (abs_eq hrpos.le).mp cID with akF | cmm
    · have htarget : (W.dD x).2 ∈ Icc
          ((W.dD (γ c)).2)
          ((W.dD (γ d)).2) := by
        rw [a9Y, akF]
        exact ⟨(abs_lt.mp hxr).1.le, (abs_lt.mp hxr).2.le⟩
      obtain ⟨v, hv, biB⟩ := intermediate_value_Icc hcd.le ju htarget
      have hvW : γ v ∈ W.carrier := cRQ hv
      have hdist := W.cma hx hvW
      have ltd : (W.dD (γ v)).2 =
          (W.dD x).2 := biB
      have hzero : (W.dD (γ v)).2 -
          (W.dD x).2 = 0 := by rw [ltd]; ring
      rw [hzero, abs_zero, zero_add] at hdist
      have hsub' : Icc (min v t) (max v t) ⊆ Icc c d := by
        intro z hz
        exact ⟨(le_min hv.1 hc.2.le).trans hz.1,
          hz.2.trans (max_le hv.2 hd.1.le)⟩
      refine ⟨c, hc, d, hd, v, hv, cRQ,
        (fun z hz => cRQ (hsub' hz)), biB, ?_⟩
      convert hdist using 1
      all_goals ring_nf
    · exact False.elim (hneq (a9Y.trans cmm.symm))
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.nF
variable {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vlD (N : d9 g)
    {P : Set M} (hPo : IsOpen P) (hPS : P ⊆ N.lKᶜ)
    (c1b : closure P = P ∪ N.lK)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (V : TopologicalSpace.Opens M) (hV : (V : Set M) = P ∪ N.region a b)
    (base : M) {D : ℝ} (hD : 0 < D)
    (hbound : ∀ x ∈ (V : Set M), g.edist base x ≤ ENNReal.ofReal D) :
    ∃ B : ℝ, 0 < B ∧ aog g (V : Set M) ≤ ENNReal.ofReal B := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let h := ag0 g V
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : V → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hPV : P ⊆ (V : Set M) := by rw [hV]; exact subset_union_left
  have hRV : N.region a b ⊆ (V : Set M) := by rw [hV]; exact subset_union_right
  have hSV : N.lK ⊆ (V : Set M) :=
    (N.etg ha hb).trans hRV
  let z : V := ⟨N.center, hSV N.aay⟩
  have xO : ∀ q ∈ P, connectedComponentIn N.lKᶜ q ⊆ P := by
    intro q hq
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hPo
      ⟨q, mem_connectedComponentIn (hPS hq), hq⟩
    rintro x ⟨an3, cIG⟩
    rcases c1b ▸ an3 with hxP | hxS
    · exact hxP
    · exact False.elim (connectedComponentIn_subset _ q cIG hxS)
  let ltr := (4 * aJe) * N.scale + (2 * D + 1)
  let ltu := (2 * N.epsilon⁻¹ + 4 * aJe) * N.scale
  let R := ltr + ltu
  have ae3M : 0 < aJe := cgh
  have jg : 0 < N.scale := N.iO
  have oQ : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have oXi : 0 < ltr := by dsimp [ltr]; positivity
  have oXj : 0 < ltu := by dsimp [ltu]; positivity
  have hR : 0 < R := add_pos oXi oXj
  have igb : g.edist N.center base ≤ ENNReal.ofReal D := by
    rw [show g.edist N.center base = g.edist base N.center from
      Manifold.riemannianEDist_comm]
    exact hbound N.center z.property
  have ads (q : V) : h.edist z q ≤ ENNReal.ofReal R := by
    have hq : (q : M) ∈ P ∪ N.region a b := by
      rw [← hV]
      exact q.property
    rcases hq with hqP | vv8
    · have aEL : g.edist N.center (q : M) < ENNReal.ofReal (2 * D + 1) := by
        apply (Manifold.riemannianEDist_triangle.trans
          (add_le_add igb (hbound q q.property))).trans_lt
        rw [← ENNReal.ofReal_add hD.le hD.le]
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        linarith
      have hh := vv9 N V hSV hPV xO hqP
        (by positivity : 0 < 2 * D + 1) aEL
      rw [← a2Z g V z q] at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right oXj.le))
    · obtain ⟨gamma, h0, h1, kN, wD, uj⟩ :=
        oWD N ha hb vv8
      have hh := bIS g zero_le_one kN
        (fun t ht => hRV (wD ht))
      rw [h0, h1, ← a2Z g V q z] at hh
      have hcomm : h.edist z q = h.edist q z := Manifold.riemannianEDist_comm
      rw [hcomm]
      exact (hh.trans uj.le).trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left oXi.le))
  refine ⟨2 * R, by positivity, ?_⟩
  unfold aog
  apply sSup_le
  rintro _ ⟨⟨x, y⟩, rfl⟩
  change adk g (V : Set M) x y ≤ ENNReal.ofReal (2 * R)
  rw [← a2Z g V x y]
  have hleft : h.edist x z ≤ ENNReal.ofReal R := by
    rw [show h.edist x z = h.edist z x from Manifold.riemannianEDist_comm]
    exact ads x
  calc
    h.edist x y ≤ h.edist x z + h.edist z y := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal R + ENNReal.ofReal R := add_le_add hleft (ads y)
    _ = ENNReal.ofReal (2 * R) := by
      rw [← ENNReal.ofReal_add hR.le hR.le]
      congr 1
      ring
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vjQ :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 1000 : ℝ) ∧
      ∀ (M : Type u) [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
        [T2Space M] [T3Space M]
        (g : RiemannianMetric 3 M) (_D : aO g)
        (K : nJ g) (W : d9 g),
        K.epsilon ≤ l8 → W.epsilon ≤ l8 →
        ∀ U : Set M, W.carrier ⊆ U →
        ∀ {γ : ℝ → M} {a b t : ℝ}, a < t → t < b →
          Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b) →
          MapsTo γ (Icc a b) U →
          g.pathELength γ a b = adk g U (γ a) (γ b) →
          γ t = W.center → γ a ∉ W.carrier → γ b ∉ W.carrier →
          ∀ z ∈ K.aa4, z ∈ W.carrier →
            |(W.dD z).2| ≤ 3 * W.epsilon⁻¹ / 4 →
            ∃ v ∈ Ioo a b, γ v ∈ K.aa4 := by
  obtain ⟨baE, bbN, _, r7⟩ := jDR.{u}
  refine ⟨min baE (1 / 1000), lt_min bbN (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g D K W hK hW U hWU γ a b t hat htb
    hγ hγU hmin hcenter dbx bLM z d8F hzW mJ
  have fq : K.aa4 =
      range (fun p : aZ => K.tZ.cO (p, 0)) := by
    rw [K.ar5, K.tZ.amF]
    ext y
    constructor
    · rintro ⟨⟨p, s⟩, ⟨_, hs⟩, hpoint⟩
      have hs0 : s = 0 := mem_singleton_iff.mp hs
      subst s
      exact ⟨p, hpoint⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p, 0), ⟨mem_univ _, mem_singleton _⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : aZ,
      K.tZ.cO (q, 0) = z := by
    rw [fq] at d8F
    exact d8F
  have vpg : K.tZ.epsilon ≤ baE := by
    rw [K.aA0]
    exact hK.trans (min_le_left _ _)
  have hzero : (0 : ℝ) ∈ Ioo (-K.tZ.epsilon⁻¹)
      K.tZ.epsilon⁻¹ := by
    have hpos := inv_pos.mpr K.tZ.epsilon_pos
    exact ⟨neg_lt_zero.mpr hpos, hpos⟩
  have hqW : K.tZ.cO (q, 0) ∈ W.carrier := by
    simpa only [hq] using hzW
  have lq4 : |(W.dD (K.tZ.cO (q, 0))).2| ≤
      3 * W.epsilon⁻¹ / 4 := by
    simpa only [hq] using mJ
  obtain ⟨_, _, f, hf, hfb, _, hrange⟩ := r7 M g D W K.tZ
    (hW.trans (min_le_left _ _)) vpg 0 hzero q hqW lq4
  obtain ⟨v, hv, lq5⟩ := vph W
    (hW.trans (min_le_right _ _)) hWU hat htb hγ hγU hmin
    hcenter dbx bLM hf hfb
  refine ⟨v, hv, ?_⟩
  rw [fq, hrange]
  exact lq5
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe v
namespace PoincareMT.nF
open PoincareMT.d9
variable {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
structure b1s
    (N P Q : d9 g) {γ : ℝ → M} (tN tP : ℝ) : Prop where
  choice : Q = P ∨ Q = P.reversed
  aaX : Q.epsilon = N.epsilon
  etL : γ tN = N.center
  if6 : γ tP = Q.center
  edge : MapsTo γ (Ico tN tP) N.carrier
  frontier : Q.center ∈ frontier N.carrier
  lpL : Q.center ∈ closure
    (N.region ((255 : ℝ) * N.epsilon⁻¹ / 256) N.epsilon⁻¹)
  lqk : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ Q.carrier
  vmL : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
    Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2)
  jDq : Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
    N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹)
  vmM : Q.region (-(0.31 : ℝ) * N.epsilon⁻¹)
      (-(0.29 : ℝ) * N.epsilon⁻¹) ⊆
    N.region ((0.59 : ℝ) * N.epsilon⁻¹) ((0.76 : ℝ) * N.epsilon⁻¹)
  transition : ∃ w ∈ Ioo tN tP,
    (N.dD (γ w)).2 = (509 : ℝ) * N.epsilon⁻¹ / 512 ∧
    (∀ t ∈ Ioo w tP, (509 : ℝ) * N.epsilon⁻¹ / 512 <
      (N.dD (γ t)).2) ∧
    N.region ((127 : ℝ) * N.epsilon⁻¹ / 128) N.epsilon⁻¹ ⊆ Q.carrier
  scale : (0.999 : ℝ) * N.scale < Q.scale ∧ Q.scale < (1.001 : ℝ) * N.scale
  overlap : (N.carrier ∩ Q.carrier).Nonempty
  glO : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.edist N.center Q.center ∧
    g.edist N.center Q.center ≤
      ENNReal.ofReal ((1.01 : ℝ) * N.scale * N.epsilon⁻¹)
theorem oUP :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ (1 / 10000 : ℝ) ∧
      ∀ {M : Type v} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
        [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N₀ P : d9 g), N₀.epsilon ≤ ε₀ → P.epsilon = N₀.epsilon →
      ∀ {γ : ℝ → M} {tN tP : ℝ}, tN < tP →
        Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc tN tP) →
        γ tN = N₀.center → γ tP = P.center →
        MapsTo γ (Ico tN tP) N₀.carrier → P.center ∈ frontier N₀.carrier →
        ∃ N Q : d9 g, (N = N₀ ∨ N = N₀.reversed) ∧
          b1s N P Q (γ := γ) tN tP := by
  obtain ⟨εT, aIi, dL7, hT⟩ :=
    vmN.{v}
  obtain ⟨εF, bxp, _, hF⟩ := vmO.{v}
  obtain ⟨εS, aAO, _, hS⟩ := vmP.{v}
  obtain ⟨εD, aNG, _, hD⟩ := vmQ.{v}
  let ε₀ := min εT (min εF (min εS εD))
  refine ⟨ε₀, lt_min aIi (lt_min bxp (lt_min aAO aNG)),
    (min_le_left _ _).trans dL7, ?_⟩
  intro M _ _ _ _ _ _ _ g N₀ P hε heq γ tN tP htp hγ hcN hcP u6 cW
  have hεT : N₀.epsilon ≤ εT := hε.trans (min_le_left _ _)
  have hεF : N₀.epsilon ≤ εF :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεS : N₀.epsilon ≤ εS :=
    hε.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hεD : N₀.epsilon ≤ εD :=
    hε.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨σ, hσ, w, hw, jDs, aw7, _, lZ, htail, _⟩ :=
    hF M g N₀.connection N₀ P heq.symm hεF γ tN tP htp
      hγ.continuousOn hcN hcP u6 cW
  have build (N : d9 g) (atG : N = N₀ ∨ N = N₀.reversed)
      (hNε : N.epsilon = N₀.epsilon) (hc : γ tN = N.center)
      (vmR : MapsTo γ (Ico tN tP) N.carrier)
      (aXc : P.center ∈ frontier N.carrier)
      (jDt : P.center ∈ closure
        (N.region ((255 : ℝ) * N.epsilon⁻¹ / 256) N.epsilon⁻¹))
      (aNA : ∃ w ∈ Ioo tN tP,
        (N.dD (γ w)).2 = (509 : ℝ) * N.epsilon⁻¹ / 512 ∧
        (∀ t ∈ Ioo w tP, (509 : ℝ) * N.epsilon⁻¹ / 512 <
          (N.dD (γ t)).2) ∧
        N.region ((127 : ℝ) * N.epsilon⁻¹ / 128) N.epsilon⁻¹ ⊆ P.carrier) :
      ∃ N Q : d9 g, (N = N₀ ∨ N = N₀.reversed) ∧
        b1s N P Q (γ := γ) tN tP := by
    have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
    have hout : P.center ∉ N.carrier :=
      (N.rO.frontier_eq ▸ aXc).2
    have aiw : P.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) := by
      apply closure_mono (s := N.region ((255 : ℝ) * N.epsilon⁻¹ / 256) N.epsilon⁻¹)
        (t := N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) ?_ jDt
      intro y hy
      exact ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
    obtain ⟨Q, hQ, oUR, vmS, bOQ, sW⟩ :=
      hT N P (by simpa only [hNε] using hεT) (heq.trans hNε.symm) aiw hout
    have bTi : Q.center = P.center := by
      rcases hQ with rfl | rfl <;> simp
    have gyR : Q.carrier = P.carrier := by
      rcases hQ with rfl | rfl <;> simp
    have hQε : Q.epsilon = N.epsilon := by
      rcases hQ with rfl | rfl <;> simpa using heq.trans hNε.symm
    have nZ : (N.carrier ∩ Q.carrier).Nonempty := by
      let q : aZ := Classical.choice (inferInstance : Nonempty aZ)
      let z : e8 := (q, (3 : ℝ) * N.epsilon⁻¹ / 4)
      have hz : z ∈ N.acG :=
        ⟨mem_univ _, by dsimp [z]; constructor <;> linarith⟩
      have hy : N.cO z ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
        refine ⟨N.acj hz, ?_⟩
        rw [N.aib hz]
        dsimp [z]
        constructor <;> linarith
      exact ⟨N.cO z, hy.1, oUR hy⟩
    have jg := hS M g N.connection Q N
      (by simpa only [hQε, hNε] using hεS)
      (by simpa only [hNε] using hεS)
      (by simpa only [inter_comm] using nZ)
    have hdist := hD M g N (by simpa only [hNε] using hεD) P.center aXc
    refine ⟨N, Q, atG, ?_⟩
    refine ⟨hQ, hQε, hc, by simpa only [bTi] using hcP,
      vmR, by simpa only [bTi] using aXc,
      by simpa only [bTi] using jDt, oUR, vmS, bOQ,
      ?_, ?_, ?_, nZ, by simpa only [bTi] using hdist⟩
    · intro y hy
      have hh := sW y hy.1 (Q.dD y).2 rfl
        (by linarith [hy.2.1]) (by linarith [hy.2.2])
      exact ⟨hh.1, by linarith [hh.2.1, hy.2.1],
        by linarith [hh.2.2, hy.2.2]⟩
    · simpa only [gyR] using aNA
    · simpa only [show (999 / 1000 : ℝ) = 0.999 by norm_num,
        show (1001 / 1000 : ℝ) = 1.001 by norm_num] using jg
  rcases hσ with rfl | rfl
  · refine build N₀ (Or.inl rfl) rfl hcN u6 cW ?_ ?_
    · simpa only [if8] using lZ
    · refine ⟨w, hw, by simpa only [one_mul] using jDs, ?_, ?_⟩
      · simpa only [one_mul] using aw7
      · have ht := htail.trans (P.bW9 _ _)
        simpa only [if8] using ht
  · refine build N₀.reversed (Or.inr rfl) (by simp only [a26])
      (by simpa only [gyD] using hcN)
      (by simpa only [bkQ] using u6)
      (by simpa only [bkQ] using cW) ?_ ?_
    · simpa only [a26, b1u, jDu]
        using lZ
    · refine ⟨w, hw, ?_, ?_, ?_⟩
      · simpa only [a26, bL8,
          neg_one_mul] using jDs
      · simpa only [a26, bL8,
          neg_one_mul] using aw7
      · have ht := htail.trans (P.bW9 _ _)
        simpa only [a26, b1u, jDu] using ht
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe v
namespace PoincareMT.nF
variable {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [Qd M] [Qf M] [T2Space M] [T3Space M] in
theorem vmT (N Q : d9 g)
    (ars : N.carrier ∩ Q.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2)) :
    Disjoint Q.carrier (N.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) := by
  refine Set.disjoint_left.mpr fun y hyQ hyN => ?_
  have h := (ars ⟨hyN.1, hyQ⟩).1.2.1
  exact absurd hyN.2.2 (not_lt.mpr h.le)
set_option maxHeartbeats 800000 in
theorem vmU
    (N P : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (hA : 1000 ≤ N.epsilon⁻¹) (heq : P.epsilon = N.epsilon)
    (hratio : P.scale ≤ (1.1 : ℝ) * N.scale)
    {U : Set M} (hNU : N.carrier ⊆ U) (hPU : P.carrier ⊆ U)
    {γ : ℝ → M} {t₁ tN tP : ℝ} (h₁ : t₁ < tN) (hNP : tN < tP)
    (_hγ : Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc t₁ tP))
    (_hcN : γ tN = N.center) (hcP : γ tP = P.center)
    (hmin : ∀ a b, t₁ ≤ a → a ≤ b → b ≤ tP →
      g.pathELength γ a b = adk g U (γ a) (γ b))
    (hadd : g.pathELength γ t₁ tP =
      g.pathELength γ t₁ tN + g.pathELength γ tN tP)
    (axB : g.pathELength γ t₁ tN =
      ENNReal.ofReal ((0.3 : ℝ) * N.scale * N.epsilon⁻¹))
    (hsign : (N.dD (γ t₁)).2 ≤
      -((0.292 : ℝ) * N.epsilon⁻¹))
    (hz₁ : γ t₁ ∈ N.carrier)
    (acH : ENNReal.ofReal ((1.9 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ tN tP) :
    Disjoint P.carrier (N.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2)) := by
  let A : ℝ := N.epsilon⁻¹
  have agt : 0 < A := inv_pos.mpr N.epsilon_pos
  have oUS : Real.sqrt (1 + N.epsilon) ≤ (1.0005 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have vmV : Real.sqrt (1 + P.epsilon) ≤ (1.0005 : ℝ) := by
    simpa only [heq] using oUS
  have hconst : Real.sqrt 2 * (Real.pi + 1) ≤ (7.1 : ℝ) := by
    have hs2 : Real.sqrt 2 ≤ (1.415 : ℝ) := by
      have jDv : (Real.sqrt 2) ^ 2 = 2 := by norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hmul := mul_le_mul hs2
      (show Real.pi + 1 ≤ (5 : ℝ) by nlinarith [Real.pi_le_four])
      (add_nonneg Real.pi_pos.le (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1.415)
    nlinarith [hmul]
  have fO8 (R : d9 g) (hRU : R.carrier ⊆ U)
      (hroot : Real.sqrt (1 + R.epsilon) ≤ (1.0005 : ℝ))
      {x y : M} (hx : x ∈ R.carrier) (hy : y ∈ R.carrier)
      {C : ℝ} (jU : |(R.dD y).2 -
        (R.dD x).2| ≤ C * A) :
      adk g U x y ≤
        ENNReal.ofReal (R.scale * (1.0005 : ℝ) * (C * A + 7.1)) := by
    have hsum : |(R.dD y).2 -
          (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1) ≤
        C * A + 7.1 := by
      linarith [jU, hconst]
    have ckR : 0 ≤ |(R.dD y).2 -
        (R.dD x).2| + Real.sqrt 2 * (Real.pi + 1) := by
      exact add_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg Real.pi_pos.le (by norm_num)))
    have hreal : R.scale * Real.sqrt (1 + R.epsilon) *
          (|(R.dD y).2 - (R.dD x).2| +
            Real.sqrt 2 * (Real.pi + 1)) ≤
        R.scale * (1.0005 : ℝ) * (C * A + 7.1) := by
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hroot ckR) R.iO.le
      have eM7 : R.scale * Real.sqrt (1 + R.epsilon) *
            (|(R.dD y).2 - (R.dD x).2| +
              Real.sqrt 2 * (Real.pi + 1)) ≤
          R.scale * (1.0005 : ℝ) *
            (|(R.dD y).2 - (R.dD x).2| +
              Real.sqrt 2 * (Real.pi + 1)) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hstep
      have fO9 := mul_le_mul_of_nonneg_left hsum
        (mul_nonneg R.iO.le (by norm_num : (0 : ℝ) ≤ 1.0005))
      have fPa : R.scale * (1.0005 : ℝ) *
            (|(R.dD y).2 - (R.dD x).2| +
              Real.sqrt 2 * (Real.pi + 1)) ≤
          R.scale * (1.0005 : ℝ) * (C * A + 7.1) := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using fO9
      exact eM7.trans fPa
    apply (dnx (g := g) hRU).trans
    apply (R.cma hx hy).trans
    exact ENNReal.ofReal_le_ofReal hreal
  have cP5 : P.center ∈ P.carrier :=
    P.abQ P.aay
  have vmW : (P.dD P.center).2 = 0 :=
    (P.bqW cP5).mp
      P.aay
  have if9 : ENNReal.ofReal ((2.2 : ℝ) * N.scale * A) ≤
      g.pathELength γ t₁ tP := by
    have ha : 0 ≤ (0.3 : ℝ) * N.scale * A :=
      mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
    have hb : 0 ≤ (1.9 : ℝ) * N.scale * A :=
      mul_nonneg (mul_nonneg (by norm_num) N.iO.le) agt.le
    have hsum : ENNReal.ofReal ((0.3 : ℝ) * N.scale * A +
          (1.9 : ℝ) * N.scale * A) ≤ g.pathELength γ t₁ tP := by
      rw [ENNReal.ofReal_add ha hb]
      calc
        ENNReal.ofReal ((0.3 : ℝ) * N.scale * A) +
            ENNReal.ofReal ((1.9 : ℝ) * N.scale * A) ≤
          g.pathELength γ t₁ tN + g.pathELength γ tN tP := by
          exact add_le_add (by simpa [A] using axB.symm.le) acH
        _ = g.pathELength γ t₁ tP := hadd.symm
    have hcoef : (2.2 : ℝ) * N.scale * A =
        (0.3 : ℝ) * N.scale * A + (1.9 : ℝ) * N.scale * A := by ring
    rw [hcoef]
    exact hsum
  refine Set.disjoint_left.mpr fun y hyP hyN => ?_
  have hyNc := N.aa3 y hyN.1
  have oUT := P.aa3 y hyP
  have vmX := N.aa3 (γ t₁) hz₁
  have iga : |(N.dD y).2 -
      (N.dD (γ t₁)).2| ≤ (0.708 : ℝ) * A := by
    rw [abs_le]
    constructor
    · nlinarith only [hyN.2.1, hsign, agt]
    · nlinarith only [hyN.2.2, vmX.2.1, agt]
  have vmY : |(P.dD P.center).2 -
      (P.dD y).2| ≤ A := by
    rw [vmW, zero_sub, abs_le]
    constructor
    · have h : (P.dD y).2 ≤ A := by
        simpa [A, heq] using oUT.2.2.le
      nlinarith
    · have h : -A < (P.dD y).2 := by
        simpa [A, heq] using oUT.2.1
      nlinarith
  have vmZ := fO8 N hNU oUS hz₁ hyN.1 iga
  have vm0 : |(P.dD y).2 -
      (P.dD P.center).2| ≤ A := by
    simpa only [abs_sub_comm] using vmY
  have vm1 : |(P.dD y).2 -
      (P.dD P.center).2| ≤ (1 : ℝ) * A := by
    simpa using vm0
  have vm2 := fO8 P hPU vmV cP5 hyP (C := 1) vm1
  have vm3 : adk g U y P.center ≤
      ENNReal.ofReal (P.scale * (1.0005 : ℝ) * (A + 7.1)) := by
    rw [lpA]
    simpa using vm2
  have htri := jDw (g := g) (U := U)
    (p := γ t₁) (q := y) (r := P.center)
  have hcomp := htri.trans (add_le_add vmZ vm3)
  have eP4 : g.pathELength γ t₁ tP ≤
      ENNReal.ofReal (N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1)) +
        ENNReal.ofReal (P.scale * (1.0005 : ℝ) * (A + 7.1)) := by
    rw [hmin t₁ tP le_rfl (h₁.le.trans hNP.le) le_rfl]
    simpa [hcP] using hcomp
  have j4 := eP4
  have hbad := if9.trans j4
  have gyS : 0 ≤ N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) := by
    exact mul_nonneg (mul_nonneg N.iO.le (by norm_num)) (by nlinarith [agt])
  have oUU : 0 ≤ P.scale * (1.0005 : ℝ) * (A + 7.1) := by
    exact mul_nonneg (mul_nonneg P.iO.le (by norm_num)) (by nlinarith [agt])
  have ctZ : (2.2 : ℝ) * N.scale * A ≤
      N.scale * (1.0005 : ℝ) * ((0.708 : ℝ) * A + 7.1) +
        P.scale * (1.0005 : ℝ) * (A + 7.1) := by
    rw [← ENNReal.ofReal_add gyS oUU] at hbad
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg gyS oUU)).mp hbad
  nlinarith only [ctZ, hratio, hA, N.iO, P.iO, agt]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
noncomputable def eQ9 (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x)) : G.Horizontal x → ℝ :=
  H.carrier.indicator (fun Z => dCH E b Z (Real.sqrt τ))
theorem vKF (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x)) (Z : G.Horizontal x) :
    0 ≤ eQ9 H b Z :=
  indicator_nonneg (fun Z _ => vKy E b Z (Real.sqrt_nonneg τ)) Z
theorem vKG
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) : Measurable (eQ9 H b) := by
  classical
  let D := gAC H b hb
  have hw : Qi (fun Z => dCH E b Z (Real.sqrt τ))
      H.carrier := (o2p jo j5 H D).congr
        (fun _ hZ => (ijY E H D hZ).symm)
  exact hw.measurable_piecewise continuousOn_const H.rO.measurableSet
theorem vKH
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) (Z : G.Horizontal x) :
    eQ9 H b Z ≤
      Real.rpow (2 : ℝ) (n : ℝ) * Real.exp (-G.e9.q8.inner x Z Z) := by
  classical
  by_cases hZ : Z ∈ H.carrier
  · rw [eQ9, indicator_of_mem hZ]
    exact o2r v8 jo j5 E b hb H hZ
  · rw [eQ9, indicator_of_notMem hZ]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le
theorem vKI
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0) :
    (∫ Z, eQ9 H b Z ∂eum G b) =
      eQu G T x τ H := by
  let D := gAC H b hb
  have hi := jGy jo j5 H D
    (fun _ hZ => jGA v8 jo j5 E H D hZ)
  rw [eQ9, integral_indicator H.rO.measurableSet]
  calc
    _ = ∫ Z in H.carrier, bXh H (H.ahe Z) * D.jacobian Z
        ∂D.btp := by
      apply setIntegral_congr_fun H.rO.measurableSet
      exact fun _ hZ => (ijY E H D hZ).symm
    _ = ∫ q in H.ahe '' H.carrier, bXh H q
        ∂m7 (G.slices (T - τ)).abN := hi.2.2
    _ = eQu G T x τ H := by
      apply setIntegral_congr_fun D.idd
      exact fun _ hq => ijZ H hq
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point}
theorem vK9
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (H : alT G T τ x E)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (hb : ∀ i j, G.e9.q8.inner x (b i) (b j) =
      if i = j then 1 else 0)
    {W : Set (G.Horizontal x)} (hW : W ⊆ H.carrier) (hm : MeasurableSet W)
    {σ : ℝ} (hσ : 0 < σ) (hle : σ ≤ τ) :
    ∃ Hσ : alT G T σ x E, W ⊆ Hσ.carrier ∧
      (∫ q in H.ahe '' W, bXh H q
        ∂m7 (G.slices (T - τ)).abN) ≤
      (∫ q in Hσ.ahe '' W, Real.rpow σ (-(n : ℝ) / 2) *
        Real.exp (-aQx G T 0 σ x q.val)
        ∂m7 (G.slices (T - σ)).abN) := by
  obtain ⟨Hσ, hsub⟩ := lwR v8 jo j5 E H hσ hle
  let D := gAC H b hb
  let Dσ := gAC Hσ b hb
  have hi := jGy jo j5 H D
    (fun _ hZ => jGA v8 jo j5 E H D hZ)
  have hiσ := jGy jo j5 Hσ Dσ
    (fun _ hZ => jGA v8 jo j5 E Hσ Dσ hZ)
  have hWσ : W ⊆ Hσ.carrier := hW.trans hsub
  have hpoint (Z : G.Horizontal x) (hZ : Z ∈ W) :
      bXh H (H.ahe Z) * D.jacobian Z ≤
        bXh Hσ (Hσ.ahe Z) * Dσ.jacobian Z := by
    rw [ijY E H D (hW hZ),
      ijY E Hσ Dσ (hWσ hZ)]
    change dCH E b Z (Real.sqrt τ) ≤
      dCH E b Z (Real.sqrt σ)
    have yT := Real.sqrt_le_sqrt hle
    exact o2t v8 jo j5 E b H (hW hZ)
      ⟨Real.sqrt_pos.mpr hσ, yT⟩ ⟨Real.sqrt_pos.mpr H.ai5, le_rfl⟩ yT
  have acM := vLa jo j5 H Hσ D Dσ rfl hW hWσ hm
    (hi.1.mono_set hW) (hiσ.1.mono_set hWσ) hpoint
  refine ⟨Hσ, hWσ, acM.trans_eq ?_⟩
  apply setIntegral_congr_fun (fiJ Hσ hWσ hm)
  exact fun q hq => ijZ Hσ (image_mono hWσ hq)
end PoincareMT.k6
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Poincare.air.alU
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
theorem wp0
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [Qc (Qa ℝ (Fin (n + 2))) M] [Qe (𝓡 (n + 2)) ∞ M]
    [Qd M] [Qf M]
    (hC : ai0.{u}) (F : bY (n + 2) M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ (n + 2)) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    ∀ x : M, (F.connection t₀).aF x = 0 ∧
      (F.connection t₀).iQ x = 0 := by
  let := (F.metric t₀).toMetricSpace
  let hsec : (F.connection t₀).ahW := fun x v w =>
    (F.connection t₀).aLF
      x (yZ t₀ ht₀ x) v w
  let hc := (F.metric t₀).a4u
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p
  let hcover := F.jMj hC hcomplete yZ
    hK hbound hκ ark t₀ ht₀ p hzero
  let := aZX hc (n + 1) hcover
  let := a4t hc (n + 1) hcover
  obtain ⟨f, N, hf, hN, ajq, hunit, hderiv, hsep, d7⟩ :=
    F.wu1 hC hcomplete yZ
      hK hbound hκ ark t₀ ht₀ p hzero
  obtain ⟨e⟩ := (F.metric t₀).wu2
    (F.connection t₀) (hcomplete t₀ ht₀) hsec p (by omega : 1 ≤ n + 1)
    hcover f N hf hN ajq hunit hderiv hsep d7
  have z9 := wtu hc
    (by omega : 1 ≤ n + 2) e
  have hflat := (F.metric t₀).wty
    (F.connection t₀) (by omega : 2 ≤ n + 2) (hcomplete t₀ ht₀)
    (yZ t₀ ht₀) p z9.symm.le
  intro x
  constructor
  · simp only [aO.aF, aO.e4, hflat,
      Finset.sum_const_zero]
  · simp only [aO.iQ, hflat, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, Real.sqrt_zero]
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aMS bY.aTa
  cbE ezf
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 3 M} {S : afq K}
theorem zgw
    (hP : byO.{u})
    (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    fSi S L := by
  letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  let G := L.qiR hP.curvature hbound
  let H := L.qiS hP.curvature hbound
  let d : (ULift.{u} L.convergence.limit.carrier.carrier) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      L.convergence.limit.carrier.carrier :=
    Poincare.Manifold.bdh (𝓡 3) L.convergence.limit.carrier.carrier
  have d7 (t : ℝ) (_ht : t < 0)
      (x : L.convergence.limit.carrier.carrier) (v w : Qh (𝓡 3) x) :
      (G.flow.metric t).inner x v w =
        (H.flow.metric t).inner (d.symm x)
          (mfderiv (𝓡 3) (𝓡 3) d.symm x v)
          (mfderiv (𝓡 3) (𝓡 3) d.symm x w) := by
    have hd (v : Qh (𝓡 3) x) :
        mfderiv (𝓡 3) (𝓡 3) d (d.symm x)
          (mfderiv (𝓡 3) (𝓡 3) d.symm x v) = v := by
      have h := mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
        (d.symm.contMDiff.mdifferentiable (by simp) x)
      have hcomp : d ∘ d.symm = id := funext d.apply_symm_apply
      rw [hcomp, mfderiv_id] at h
      exact congrArg (fun A => A v) h.symm
    change (L.convergence.limit.flow.metric t).inner x v w =
      (L.convergence.limit.flow.metric t).inner (d (d.symm x))
        (mfderiv (𝓡 3) (𝓡 3) d (d.symm x)
          (mfderiv (𝓡 3) (𝓡 3) d.symm x v))
        (mfderiv (𝓡 3) (𝓡 3) d (d.symm x)
          (mfderiv (𝓡 3) (𝓡 3) d.symm x w))
    rw [hd v, hd w, d.apply_symm_apply]
  obtain ⟨model⟩ := H.qiT hP
  refine ⟨hbound, ?_⟩
  exact ⟨_, G, rfl, rfl, ⟨model.toSmallCarrier G H d.symm d7⟩⟩
end PoincareMT.awI
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem xAu
    {C X : l5.{u}}
    (U : TopologicalSpace.Opens C.carrier) (V : TopologicalSpace.Opens X.carrier)
    (D : Qn (𝓡 3) (𝓡 3) C.carrier X.carrier ∞)
    (hsource : D.source = (U : Set C.carrier))
    (htarget : (V : Set X.carrier) ⊆ D.target)
    (g : RiemannianMetric 3 C.carrier) (h : RiemannianMetric 3 X.carrier)
    (iwr : ∀ x ∈ D.source, ∀ v w : Qh (𝓡 3) x,
      h.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x v)
        (mfderiv (𝓡 3) (𝓡 3) D x w) = g.inner x v w)
    (gU : RiemannianMetric 3 U) (hV : RiemannianMetric 3 V) (Q : ℝ)
    (xCZ : ∀ x : U, ∀ v w : Qh (𝓡 3) x,
      gU.inner x v w = Q * g.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (xC0 : ∀ x : V, ∀ v w : Qh (𝓡 3) x,
      hV.inner x v w = Q * h.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → X.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → X.carrier) x w))
    (iwO : U) (jUe : V) (hcenter : D iwO.val = jUe.val) :
    ∃ identify : V → U,
      (∀ x : V, (identify x).val = D.symm x.val) ∧
      Qk (𝓡 3) (𝓡 3) ∞ identify ∧ Function.Injective identify ∧
      identify jUe = iwO ∧
      ∀ x : V, ∀ v w : Qh (𝓡 3) x,
        gU.inner (identify x) (mfderiv (𝓡 3) (𝓡 3) identify x v)
          (mfderiv (𝓡 3) (𝓡 3) identify x w) = hV.inner x v w := by
  let identify : V → U := fun x => ⟨D.symm x.val, by
    exact (congrArg (fun W : Set C.carrier => D.symm x.val ∈ W) hsource).mp
      (D.map_target (htarget x.property))⟩
  have hmap : Qk (𝓡 3) (𝓡 3) ∞ (fun x : V => D.symm x.val) := by
    intro x
    exact (D.symm.contMDiffOn.contMDiffAt
      (D.open_target.mem_nhds (htarget x.property))).comp x (contMDiff_subtype_val x)
  have hsmooth : Qk (𝓡 3) (𝓡 3) ∞ identify := by
    intro x
    apply (ContMDiffAt.subtypeVal_comp_iff U identify x).mp
    exact hmap x
  have hinj : Function.Injective identify := by
    intro x y hxy
    apply Subtype.ext
    exact D.symm.injOn (htarget x.property) (htarget y.property)
      (congrArg Subtype.val hxy)
  have bdS : identify jUe = iwO := by
    apply Subtype.ext
    change D.symm jUe.val = iwO.val
    rw [← hcenter]
    exact D.left_inv (hsource.symm ▸ iwO.property)
  refine ⟨identify, fun _ => rfl, hsmooth, hinj, bdS, ?_⟩
  intro x v w
  have ecB : Qo (𝓡 3) (𝓡 3)
      (Subtype.val : U → C.carrier) (identify x) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have fXW : Qo (𝓡 3) (𝓡 3)
      (Subtype.val : V → X.carrier) x :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hDd := (D.symm.contMDiffOn.contMDiffAt
    (D.open_target.mem_nhds (htarget x.property))).mdifferentiableAt (by simp)
  have hId := hsmooth.mdifferentiableAt (by simp) (x := x)
  have hderiv : (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (identify x)).comp
      (mfderiv (𝓡 3) (𝓡 3) identify x) =
      (mfderiv (𝓡 3) (𝓡 3) D.symm x.val).comp
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → X.carrier) x) := by
    rw [← mfderiv_comp x ecB hId, ← mfderiv_comp x hDd fXW]
    rfl
  have hv := congrArg (fun L => L v) hderiv
  have hw := congrArg (fun L => L w) hderiv
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  rw [xCZ, hv, hw, xC0]
  apply congrArg (Q * ·)
  exact (pIb D
    (fun y hy a b => (iwr y hy a b).symm) x.val (htarget x.property)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → X.carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → X.carrier) x w)).symm
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
open Proofs.je
theorem xyQ
    {F : kW.{u}} {C : l5.{u}}
    {T q Q tau s base : ℝ} (hQ : 0 < Q) (kB : 0 < tau) (hs : 0 ≤ s)
    (pIG : base = T + s / q)
    {U : Set C.carrier} {V Up : Set (F.slice T).carrier} {J : Set ℝ}
    (old : rJ F C T q (Icc (-tau) 0) U)
    (recent : rJ F (F.slice T) T q J V)
    (hJ : Icc (0 : ℝ) s ⊆ J)
    (D : PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier (F.slice T).carrier ∞)
    (bkJ : D.source = U)
    (gHQ : ∀ x, HEq (D x) (old.forward 0 ⟨by linarith only [kB], le_rfl⟩ x))
    (agZ : ∀ hz x, x ∈ V → HEq (recent.forward 0 hz x) x)
    (hUp : IsOpen Up) (hne : Up.Nonempty) (fnc : Up ⊆ D.target) (dE4 : Up ⊆ V) :
    let H := Q / q
    let dr := H * s
    let cnG := dr + H * tau
    ∃ ecw : MapsTo (fun u : ℝ => (u + dr) / H)
        (Icc (-cnG) (-dr)) (Icc (-tau) 0),
    ∃ cJY : MapsTo (fun u : ℝ => s + u / H) (Icc (-dr) 0) J,
    ∃ e : rJ F (F.slice T) base Q (Icc (-cnG) 0) Up,
      (∀ u (hu : u ∈ Icc (-cnG) (-dr)) (hu' : u ∈ Icc (-cnG) 0),
        ∀ x ∈ Up,
          (⟨base + u / Q, e.forward u hu' x⟩ : Σ t, (F.slice t).carrier) =
            ⟨T + ((u + dr) / H) / q,
              old.forward ((u + dr) / H) (ecw hu) (D.symm x)⟩) ∧
      ∀ u (hu : u ∈ Icc (-dr) 0) (hu' : u ∈ Icc (-cnG) 0) x,
        (⟨base + u / Q, e.forward u hu' x⟩ : Σ t, (F.slice t).carrier) =
          ⟨T + (s + u / H) / q, recent.forward (s + u / H) (cJY hu) x⟩ := by
  let H := Q / q
  let dr := H * s
  let cnG := dr + H * tau
  let eU3 := fun u : ℝ => (u + dr) / H
  let ecx := fun u : ℝ => s + u / H
  have hq : 0 < q := old.iO
  have hH : 0 < H := div_pos hQ hq
  have hdr : 0 ≤ dr := mul_nonneg hH.le hs
  have horder : -cnG ≤ -dr := by
    dsimp only [cnG]
    nlinarith only [mul_pos hH kB]
  have ecw : MapsTo eU3 (Icc (-cnG) (-dr)) (Icc (-tau) 0) := by
    intro u hu
    constructor
    · apply (le_div_iff₀ hH).mpr
      dsimp only [cnG] at hu
      nlinarith only [hu.1]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hu.2]) hH.le
  have xyR : MapsTo ecx (Icc (-dr) 0) (Icc (0 : ℝ) s) := by
    intro u hu
    have hlo : -s ≤ u / H := (le_div_iff₀ hH).mpr (by
      dsimp only [dr] at hu
      nlinarith only [hu.1])
    have hhi : u / H ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu.2 hH.le
    constructor <;> dsimp only [ecx] <;> linarith only [hlo, hhi]
  have cJY : MapsTo ecx (Icc (-dr) 0) J := fun _ hu => hJ (xyR hu)
  have lYf : StrictMonoOn eU3 (Icc (-cnG) (-dr)) := by
    intro u _ v _ huv
    exact (div_lt_div_iff_of_pos_right hH).mpr (by linarith only [huv])
  have lYg : StrictMonoOn ecx (Icc (-dr) 0) := by
    intro u _ v _ huv
    have h := (div_lt_div_iff_of_pos_right hH).mpr huv
    change s + u / H < s + v / H
    linarith only [h]
  have jTW : ∀ u ∈ Icc (-cnG) (-dr), base + u / Q = T + eU3 u / q := by
    intro u _
    rw [pIG]
    dsimp only [eU3, dr, H]
    field_simp
    ring
  have ew8 : ∀ u ∈ Icc (-dr) 0, base + u / Q = T + ecx u / q := by
    intro u _
    rw [pIG]
    dsimp only [ecx, H]
    field_simp
    ring
  let xyS := bm9 old hQ ordConnected_Icc eU3 ecw lYf jTW
  have hmaps : MapsTo D.symm Up U := by
    intro x hx
    rw [← bkJ]
    exact D.map_target (fnc hx)
  let past := eU0 xyS D.symm Up fnc hmaps
  let xyT := bm9 recent hQ ordConnected_Icc
    ecx cJY lYg ew8
  let future := xyT.restrict Subset.rfl ordConnected_Icc dE4
  have lYh : eU3 (-dr) = 0 := by simp only [eU3, neg_add_cancel, zero_div]
  have xyU : ecx (-dr) = 0 := by
    dsimp only [ecx, dr]
    field_simp
    ring
  have fXK : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith only [kB], le_rfl⟩
  have pIH : (0 : ℝ) ∈ J := hJ ⟨le_rfl, hs⟩
  have xyV (r : ℝ) (hr : r ∈ Icc (-tau) 0) (hr0 : r = 0) (x : C.carrier) :
      HEq (old.forward r hr x) (old.forward 0 fXK x) := by
    subst r
    rfl
  have xyW (r : ℝ) (hr : r ∈ J) (hr0 : r = 0) (x : (F.slice T).carrier) :
      HEq (recent.forward r hr x) (recent.forward 0 pIH x) := by
    subst r
    rfl
  have hjoin : ∀ x ∈ Up, past.forward (-dr) ⟨horder, le_rfl⟩ x =
      future.forward (-dr) ⟨le_rfl, neg_nonpos.mpr hdr⟩ x := by
    intro x hx
    have hp := bo7 old hQ ordConnected_Icc eU3
      ecw lYf jTW (-dr) ⟨horder, le_rfl⟩ (D.symm x)
    have xyX : HEq (past.forward (-dr) ⟨horder, le_rfl⟩ x) x :=
      (hp.trans (xyV _ _ lYh _)).trans
        ((gHQ (D.symm x)).symm.trans (heq_of_eq (D.right_inv (fnc hx))))
    have hf := bo7 recent hQ ordConnected_Icc ecx
      cJY lYg ew8 (-dr) ⟨le_rfl, neg_nonpos.mpr hdr⟩ x
    have xyY : HEq (future.forward (-dr) ⟨le_rfl, neg_nonpos.mpr hdr⟩ x) x :=
      (hf.trans (xyW _ _ xyU _)).trans (agZ pIH x (dE4 hx))
    exact eq_of_heq (xyX.trans xyY.symm)
  obtain ⟨e, aMu, aya⟩ := pII
    past future horder (neg_nonpos.mpr hdr) hUp hne hjoin
  refine ⟨ecw, cJY, e, ?_, ?_⟩
  · intro u hu hu' x hx
    apply Sigma.ext (jTW u hu)
    exact (heq_of_eq (aya u hu hu' x hx)).trans
      (bo7 old hQ ordConnected_Icc eU3
        ecw lYf jTW u hu (D.symm x))
  · intro u hu hu' x
    apply Sigma.ext (ew8 u hu)
    exact (heq_of_eq (aMu u hu hu' x)).trans
      (bo7 recent hQ ordConnected_Icc ecx
        cJY lYg ew8 u hu x)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
section xz8
variable {g0 : k5} {G : anL g0}
  {atlas : a4w} {v gamma : ℝ} {z : cZ}
  (N : a6W atlas G v gamma z
    (Icc (-v * (G.connection v).aF z) 0))
  (cQ : gamma ≤ 1 / 1200)
  (hdisjoint : Disjoint N.patch.carrier
    {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
  (tO : v * (G.connection v).aF z < 1 + gamma)
include cQ hdisjoint tO
theorem pI7
    {x y : cZ} (hx : x ∈ N.patch.carrier)
    (ju : |(N.patch.inverse x).2| ≤ 1)
    (hy : y ∈ N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))) :
    ∃ p₁ p₂ : ℝ → cZ,
      p₁ 0 = x ∧ p₁ 1 = p₂ 0 ∧ p₂ 1 = y ∧
      Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 p₁ (Icc 0 1) ∧
      Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 p₂ (Icc 0 1) ∧
      MapsTo p₁ (Icc (0 : ℝ) 1)
        (N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))) ∧
      MapsTo p₂ (Icc (0 : ℝ) 1)
        (N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))) ∧
      g0.metric.pathELength p₁ 0 1 + g0.metric.pathELength p₂ 0 1 <
        ENNReal.ofReal ((51 / 50 : ℝ) * (7 + gamma⁻¹ / 2)) := by
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos cQ
    norm_num at h
    exact h
  rcases hy with ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩
  have clC : (N.patch.inverse x).2 ∈ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2) := by
    apply abs_lt.mp
    linarith only [ju, hL]
  have ha' : a ∈ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2) := by
    simpa only [neg_div] using ha
  obtain ⟨p₁, p₂, bwh, bGo, iwq, eU6, hp₁, hp₂, dx5, eJi, hlen⟩ :=
    xz9 N cQ hdisjoint tO
      (R := gamma⁻¹ / 2) (by linarith only [hL])
      (N.patch.inverse x).1 q clC ha'
  have hpx : N.patch.coordinate ((N.patch.inverse x).1, (N.patch.inverse x).2) = x :=
    N.patch.aZ2 hx
  refine ⟨p₁, p₂, bwh.trans hpx, bGo.trans iwq.symm, eU6, hp₁, hp₂,
    ?_, ?_, ?_⟩
  · simpa only [neg_div] using dx5
  · simpa only [neg_div] using eJi
  apply hlen.trans_le
  apply ENNReal.ofReal_le_ofReal
  have fSA : |a| < gamma⁻¹ / 2 := abs_lt.mpr ha'
  have hdiff : |a - (N.patch.inverse x).2| ≤ gamma⁻¹ / 2 + 1 :=
    (abs_sub _ _).trans (add_le_add fSA.le ju)
  linarith only [hdiff]
theorem xAa
    {x : cZ} (hx : x ∈ N.patch.carrier)
    (ju : |(N.patch.inverse x).2| ≤ 1)
    {y : cZ}
    (hy : y ∈ N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))) :
    ENNReal.ofReal (g0.s9.radius + 104) ≤ g0.metric.edist 0 y := by
  obtain ⟨p₁, p₂, bwh, lYy, eU6, hp₁, hp₂, _hmem₁, _hmem₂, hlen⟩ :=
    pI7 N cQ hdisjoint tO hx ju hy
  let : Bundle.RiemannianBundle
      (Qh (𝓡 3) : cZ → Type _) :=
    ⟨g0.metric.toRiemannianMetric⟩
  have hdist : g0.metric.edist x y <
      ENNReal.ofReal ((51 / 50 : ℝ) * (7 + gamma⁻¹ / 2)) := by
    calc
      _ ≤ g0.metric.edist x (p₁ 1) + g0.metric.edist (p₁ 1) y :=
        Manifold.riemannianEDist_triangle
      _ ≤ g0.metric.pathELength p₁ 0 1 + g0.metric.pathELength p₂ 0 1 :=
        add_le_add (M13.dNB _ hp₁ bwh rfl zero_le_one)
          (M13.dNB _ hp₂ lYy.symm eU6 zero_le_one)
      _ < _ := hlen
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ N.epsilon_pos cQ
    norm_num at h
    exact h
  have acH := pI8 N cQ hdisjoint tO hx ju
  have fXP := (ENNReal.ofReal_le_iff_le_toReal (g0.metric.edist_ne_top 0 x)).mp acH
  have pI9 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist.le
  rw [ENNReal.toReal_ofReal (by linarith only [hL])] at pI9
  have adp : g0.metric.edist 0 x ≤ g0.metric.edist 0 y + g0.metric.edist x y := by
    have ht : g0.metric.edist 0 x ≤ g0.metric.edist 0 y + g0.metric.edist y x :=
      Manifold.riemannianEDist_triangle
    have hc : g0.metric.edist y x = g0.metric.edist x y := Manifold.riemannianEDist_comm
    rwa [hc] at ht
  have pJa := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨g0.metric.edist_ne_top 0 y, g0.metric.edist_ne_top x y⟩) adp
  rw [ENNReal.toReal_add (g0.metric.edist_ne_top 0 y) (g0.metric.edist_ne_top x y)] at pJa
  apply (ENNReal.ofReal_le_iff_le_toReal (g0.metric.edist_ne_top 0 y)).mpr
  linarith only [fXP, pI9, pJa, hL]
end xz8
theorem xAb
    (g0 : k5) (gamma : ℝ)
    (kN : 0 < gamma) (cQ : gamma ≤ 1 / 1200) :
    ∃ adu aeY : ℝ, 0 < adu ∧ adu ≤ 1 / 1000 ∧ 0 < aeY ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (t : ℝ) (hT : t ∈ F.lG), ∀ [Nonempty (F.slice t).carrier],
      ∀ (i : Fin (F.event t hT).w6)
        (S : anL F.n5) (A eta : ℝ) (J : Set ℝ)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
          ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
        (initial : asT F t hT i A),
        atT F S A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < eta → eta ≤ adu → ((F.event t hT).vP i).b9.epsilon ≤ aeY →
        ∀ (atlas : a4w) (v : ℝ) (z : cZ)
          (N : a6W atlas S v gamma z
            (Icc (-v * (S.connection v).aF z) 0)),
          Disjoint N.patch.carrier
            {y | F.n5.metric.edist 0 y ≤
              ENNReal.ofReal (F.n5.s9.radius + 4)} →
          v * (S.connection v).aF z < 1 + gamma →
        let U := N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2))
        U ⊆ F.n5.metric.ball 0 A →
        ∀ x ∈ N.patch.carrier, |(N.patch.inverse x).2| ≤ 1 →
        let old := ((F.event t hT).vP i).b9
        let c := (old.dD (a0Y initial x)).2
        x ∈ U ∧ (∀ y ∈ U, initial.chart y ∉ ((F.event t hT).caps i).carrier) ∧
          c + 2 * gamma⁻¹ / 3 < 0 ∧
          MapsTo (a0Y initial) U
            (old.region (c - 2 * gamma⁻¹ / 3) (c + 2 * gamma⁻¹ / 3)) := by
  obtain ⟨Lambda, xAc, aeY, aA9, gHT, xAd, aPB,
    hdelta, _hetaCenterBudget, xAe⟩ :=
    xAf g0 gamma kN cQ
  obtain ⟨lYz, lYA, avoid⟩ := pJb g0
  let adu := min xAc (min lYz (1 / 1000))
  have aqQ : 0 < adu := lt_min xAd (lt_min lYA (by norm_num))
  have lYB : adu ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_right _ _)
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ kN cQ
    norm_num at h
    exact h
  refine ⟨adu, aeY, aqQ, lYB, aPB, ?_⟩
  intro F z5 t hT hn i S A eta J e initial comparison hzero hbase
    jh auU aGb atlas v z N hdisjoint tO U hsource x hx ju
  let old := ((F.event t hT).vP i).b9
  let c := (old.dD (a0Y initial x)).2
  have hU : IsOpen U := by
    simpa only [U, neg_div] using
      N.patch.gGE (show gamma⁻¹ / 2 ≤ gamma⁻¹ by linarith only [hL])
  have hxU : x ∈ U := by
    refine ⟨N.patch.inverse x, ⟨mem_univ _, ?_⟩, N.patch.aZ2 hx⟩
    have h := abs_lt.mp (show |(N.patch.inverse x).2| < gamma⁻¹ / 2 by
      linarith only [ju, hL])
    simpa only [neg_div, mem_Ioo] using h
  have hh : 0 < F.parameters.h t := (F.event t hT).chg i ▸ old.iO
  have kO : ∀ y ∈ U, initial.chart y ∉ ((F.event t hT).caps i).carrier := by
    intro y hy
    exact avoid F z5 t hT i S A eta J e initial comparison hzero hbase hh jh
      (auU.trans ((min_le_right _ _).trans (min_le_left _ _))) y (hsource hy)
      (xAa N cQ hdisjoint tO hx ju hy)
  have hcenter := xAe F z5 t hT i S A eta J e initial comparison
    hzero hbase jh (auU.trans (min_le_left _ _)) aGb
    atlas v z N hdisjoint tO x (hsource hxU) hx ju
  refine ⟨hxU, kO, hcenter.2, ?_⟩
  intro y hy
  obtain ⟨p₁, p₂, bwh, lYy, eU6, hp₁, hp₂, dx5, eJi, hlen⟩ :=
    pI7 N cQ hdisjoint tO hx ju hy
  have exa : 0 < Lambda := zero_lt_one.trans aA9
  have aed := (hdelta old.epsilon old.epsilon_pos.le aGb).2
  have hlen₁ := pJc e initial comparison hzero hbase
    jh (auU.trans lYB) exa aed hU hsource kO hp₁ dx5
  have hlen₂ := pJc e initial comparison hzero hbase
    jh (auU.trans lYB) exa aed hU hsource kO hp₂ eJi
  let f := fun w : cZ => (old.dD (a0Y initial w)).2
  change edist (f (p₁ 0)) (f (p₁ 1)) ≤ _ at hlen₁
  change edist (f (p₂ 0)) (f (p₂ 1)) ≤ _ at hlen₂
  rw [bwh] at hlen₁
  rw [← lYy, eU6] at hlen₂
  have pJd : edist (f x) (f y) < ENNReal.ofReal (2 * gamma⁻¹ / 3) := by
    calc
      _ ≤ edist (f x) (f (p₁ 1)) + edist (f (p₁ 1)) (f y) := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal ((101 / 100 : ℝ) * Lambda) *
          (F.n5.metric.pathELength p₁ 0 1 +
            F.n5.metric.pathELength p₂ 0 1) := by
        simpa only [mul_add] using add_le_add hlen₁ hlen₂
      _ < ENNReal.ofReal ((101 / 100 : ℝ) * Lambda) *
          ENNReal.ofReal ((51 / 50 : ℝ) * (7 + gamma⁻¹ / 2)) :=
        ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
          ENNReal.ofReal_ne_top hlen
      _ ≤ ENNReal.ofReal (2 * gamma⁻¹ / 3) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (101 / 100 : ℝ) * Lambda)]
        apply ENNReal.ofReal_le_ofReal
        have hmul := mul_le_mul_of_nonneg_right gHT.le
          (show 0 ≤ (101 / 100 : ℝ) * ((51 / 50 : ℝ) * (7 + gamma⁻¹ / 2)) by
            linarith only [hL])
        nlinarith only [hmul, hL]
  rw [edist_dist, Real.dist_eq] at pJd
  have habs : |f y - c| < 2 * gamma⁻¹ / 3 := by
    have h : |f x - f y| < 2 * gamma⁻¹ / 3 :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hL])).mp pJd
    simpa only [c, f, abs_sub_comm] using h
  have hret := eU7 hT i initial (hsource hy) (kO y hy)
  refine ⟨hret.2.2.1, ?_, ?_⟩
  · have h := (abs_lt.mp habs).1
    change c - 2 * gamma⁻¹ / 3 < f y
    linarith only [h]
  · have h := (abs_lt.mp habs).2
    change f y < c + 2 * gamma⁻¹ / 3
    linarith only [h]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.je
theorem xBT
    {F : kW.{u}} {t : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {A : ℝ} (initial : asT F t hT i A)
    {U : Set cZ}
    (hsource : U ⊆ F.n5.metric.ball 0 A)
    (kO : ∀ x ∈ U, initial.chart x ∉ ((F.event t hT).caps i).carrier)
    {x : cZ} (hx : x ∈ U)
    {r W epsilon : ℝ} (hxR : x ∈ F.n5.metric.ball 0 r)
    (hr : 0 < r) (hW : 0 < W) (hA : r + 2 < A)
    (aby : (((F.event t hT).vP i).b9.dD
      (a0Y initial x)).2 + W < 0)
    (hdelta : 4 * r + W + 4 < ((F.event t hT).vP i).b9.epsilon⁻¹)
    (oT : epsilon⁻¹ ≤ W) (hepsilon : 0 < epsilon)
    (dqH : epsilon < 1 / 2)
    (hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      s + (((F.event t hT).vP i).b9.dD
        (a0Y initial x)).2 ∈
        Ioo (-((F.event t hT).vP i).b9.epsilon⁻¹)
          (((F.event t hT).vP i).b9.epsilon⁻¹))
    {q k pJQ : ℝ} (hq : 0 < q)
    (lTl : q = ((F.event t hT).vP i).b9.scale⁻¹ ^ 2)
    (bO9 : k ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧
      MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0)
        (Icc (-1 - W) 0))
    (hjoin : q * k = pJQ)
    (hR : pJQ = ((F.event t hT).vP i).b9.connection.aF
      (a0Y initial x))
    (hscalar : 0 < ((F.event t hT).vP i).b9.connection.aF
      (a0Y initial x))
    {B : ℝ → abl}
    (aQp : B 0 = fun z v w => q * oP
      (F.event t hT).ani
      ((F.event t hT).vP i).b9.cO z v w)
    (acg : aiP epsilon (Icc (-1 : ℝ) 0)
      (fun u z v w => k * awJ 1
        (((F.event t hT).vP i).b9.dD
          (a0Y initial x)).2
        (B (u / k)) z v w)) :
    ∃ E : d9 (F.event t hT).ani,
      ∃ V : Set ((F.event t hT).terminal.carrier),
      E.epsilon = epsilon ∧
      E.connection = ((F.event t hT).vP i).b9.connection ∧
      E.center = a0Y initial x ∧
      E.carrier = ((F.event t hT).vP i).b9.region
        ((((F.event t hT).vP i).b9.dD
          (a0Y initial x)).2 - epsilon⁻¹)
        ((((F.event t hT).vP i).b9.dD
          (a0Y initial x)).2 + epsilon⁻¹) ∧
      E.cO = ((F.event t hT).vP i).b9.cO ∘
        ayO 1 (((F.event t hT).vP i).b9.dD
          (a0Y initial x)).2 ∧
      E.dD = btW 1
          (((F.event t hT).vP i).b9.dD
            (a0Y initial x)).2 ∘
        ((F.event t hT).vP i).b9.dD ∧
      E.lK = ((F.event t hT).vP i).b9.cO ''
        (univ ×ˢ ({(((F.event t hT).vP i).b9.dD
          (a0Y initial x)).2} : Set ℝ)) ∧
      E.carrier ⊆ V ∧
      V ⊆ ((F.event t hT).vP i).b9.region
        (-((F.event t hT).vP i).b9.epsilon⁻¹) 0 ∧
      q = ((F.event t hT).vP i).b9.scale⁻¹ ^ 2 ∧
      0 < q * k ∧
      MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0)
        (Icc (-1 - W) 0) := by
  let N := ((F.event t hT).vP i).b9
  let y := a0Y initial x
  let c := (N.dD y).2
  let V := N.region (c - W) (c + W)
  have jUc : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      1 * s + c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro s hs
    simpa only [N, y, c, one_mul] using hdomain s hs
  have ad5 : IsOpen V ∧ y ∈ V ∧ V.Nonempty ∧
      V ⊆ N.region (-N.epsilon⁻¹) 0 ∧
      V ⊆ N.region (-(4 * r + W + 3)) (4 * r + W + 3) := by
    simpa only [N, y, c, V] using
      (pJR hT i initial hr hW hA hxR
        (kO x hx)
        aby hdelta)
  have aDX := lYa initial hsource kO
  have hy : y ∈ N.carrier := (aDX.2.2 hx).1
  let fno : aZ := (N.dD y).1
  have hcenter : N.cO (fno, c) = y := by
    simpa only [fno, c] using M36.bk7 N hy
  have lY6 : 0 < N.connection.aF
      (N.cO (fno, c)) := by
    simpa only [hcenter] using hscalar
  have hkpos : 0 < k := by linarith only [bO9.1.1]
  have xBU : 0 < q * k := mul_pos hq hkpos
  have xBV : q * k = N.connection.aF y := by
    rw [hjoin, hR]
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by constructor <;> norm_num
  have eLH : acF epsilon 0
      (fun z v w => k * awJ 1 c
        (B (0 / k)) z v w) := by
    refine ⟨acg.1 0 hzero, ?_⟩
    rcases acg.2 with ⟨bound, hbound, nQ⟩
    refine ⟨bound, hbound, ?_⟩
    intro z hz
    simpa only [zero_div] using nQ 0 hzero z hz
  have lZ : acF epsilon 0
      (fun z v w => N.connection.aF (N.cO (fno, c)) *
        oP (F.event t hT).ani
          (N.cO ∘ ayO 1 c) z v w) := by
    apply eLH.congr_cylinder
    intro z hz v w
    rw [zero_div, aQp]
    have ha := lY7 N 1 c
      (jUc z.2 hz) v w
    calc
      _ = (q * k) * awJ 1 c
          (oP (F.event t hT).ani N.cO)
          z v w := by
        simp only [awJ]
        ring
      _ = N.connection.aF (N.cO (fno, c)) *
          awJ 1 c
            (oP (F.event t hT).ani N.cO)
            z v w := by rw [xBV, hcenter]
      _ = _ := by rw [ha]
  let E := fXM N hepsilon dqH zero_lt_one jUc fno
    lY6 lZ
  have aKL := lYq N hepsilon dqH zero_lt_one
    jUc fno lY6 lZ
  have xBW := xBX N hepsilon dqH zero_lt_one
    jUc fno lY6 lZ
  have o7 : E.carrier = N.region (c - epsilon⁻¹) (c + epsilon⁻¹) := by
    simpa only [E, one_mul] using aKL.2.2.1
  have hmap : E.cO = N.cO ∘ ayO 1 c := by
    simpa only [E] using aKL.2.2.2.1
  have yQ : E.dD =
      btW 1 c ∘ N.dD := by
    simpa only [E] using aKL.2.2.2.2.1
  have aaW : E.lK = N.cO ''
      (univ ×ˢ ({c} : Set ℝ)) := by
    simpa only [E, one_mul] using aKL.2.2.2.2.2
  have xBY : E.center = y := by
    exact xBW.trans hcenter
  have xBZ : E.carrier ⊆ V := by
    rw [o7]
    intro p hp
    refine ⟨hp.1, ?_, ?_⟩
    · have hlo : c - W ≤ c - epsilon⁻¹ := by linarith only [oT]
      exact hlo.trans_lt hp.2.1
    · have hhi : c + epsilon⁻¹ ≤ c + W := by linarith only [oT]
      exact hp.2.2.trans_le hhi
  refine ⟨E, V, ?_⟩
  refine ⟨rfl, rfl, xBY, o7, hmap, yQ, aaW,
    xBZ, ad5.2.2.2.1, lTl, xBU, bO9.2⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afjn :
    NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afjo :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afjp :
    NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afjq :
    NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
theorem xN2
    {ι : Type v} {X : Type u} [Qb X] [Qc E X]
    [Qe (𝓡 3) ∞ X]
    (U : ι → TopologicalSpace.Opens X) (W : ι → Set E) (hW : ∀ i, IsOpen (W i))
    (dQ : ∀ i, Qn (𝓡 3) (𝓡 3) E (U i) ∞)
    (hsub : ∀ i, W i ⊆ (dQ i).source)
    (hcover : ∀ x : X, ∃ i, x ∈ (fun z : E => (dQ i z).val) '' W i) :
    ∃ c : ι → Qn (𝓡 3) (𝓡 3) X E ∞,
      (∀ i, ((c i).symm : E → X) = fun z => (dQ i z).val) ∧
      (∀ i, (c i).source = (fun z : E => (dQ i z).val) '' W i ∧
        (c i).target = W i) ∧ (∀ x : X, ∃ i, x ∈ (c i).source) := by
  have aQ8 (i : ι) :
      Topology.IsOpenEmbedding (fun z : W i => (dQ i z).val) := by
    have hincl := Topology.IsOpenEmbedding.inclusion (hsub i)
      ((hW i).preimage continuous_subtype_val)
    exact (U i).isOpen.isOpenEmbedding_subtypeVal.comp
      ((dQ i).toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp hincl)
  have hlocal (i : ι) : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞
      (fun z : E => (dQ i z).val) (W i) := by
    intro z
    exact ((dQ i).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hsub i z.property)).comp
      (𝓡 3) X (Poincare.auM (𝓡 3) (U i) (dQ i z))
  obtain ⟨c, hc⟩ := xps W hW
    (fun i z => (dQ i z).val) aQ8 hlocal
  refine ⟨c, fun i => (hc i).1, fun i => (hc i).2, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact ⟨i, (hc i).2.1.symm ▸ hi⟩
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afjr :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afjs :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjt :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
local notation "U" => (fun m : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space m) (G.exhaustion.ak0 m))
theorem xOS
    (hfinite : H ≠ ⊤) (fYG : ℕ → ℝ) (pOu : ∀ m, 0 < fYG m)
    (gIJ : ∀ m, bY 3 (U m)
      (Ioo (-H.toReal - fYG m / 8) (-H.toReal + fYG m / 4)))
    (gE : RiemannianMetric 3 G.limit.rS.carrier)
    (ao4 : ∀ m (x : U m) (v w : E),
      ((gIJ m).metric (-H.toReal)).inner x v w = gE.inner x.val v w)
    (hold : ∀ m t, t ∈ Ioo (-H.toReal - fYG m / 8) (-H.toReal + fYG m / 4) →
      t ∈ acV H → ∀ (x : U m) (v w : E),
        ((gIJ m).metric t).inner x v w = (G.limit.flow.metric t).inner x.val v w)
    (j : ℕ) {d R rho : ℝ} (hd : 0 < d) (atx : rho < R)
    (dQ : Qn (𝓡 3) (𝓡 3) E (U j) ∞)
    (hsource : dQ.source = Metric.ball 0 R)
    (A : ℕ → bY 3 (U j) (Icc (-(H.toReal + d / 2)) 0))
    (sigma : ℕ → ℕ) (oO : StrictMono sigma)
    (yA : ∀ t, t ∈ Ioo (-H.toReal - d / 8) (-H.toReal + d / 4) →
      t ∈ acV H → ∀ᶠ k in atTop,
        ∃ htk : t ∈ Icc (-G.exhaustion.time (sigma k)) 0,
          ∀ (x : U j) (v w : E), ((A (sigma k)).metric t).inner x v w =
            (G.embedding (sigma k)).abL t htk x.val
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w))
    (B : ℝ × E → Bilin)
    (hB : ContDiffOn ℝ ∞ B (Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho))
    (qO : ∀ r K, Qm K →
      K ⊆ Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ r (fun p : ℝ × E =>
          ((A (sigma k)).metric (p.1 + (-H.toReal + d / 4))).c7 dQ p.2))
        (iteratedFDeriv ℝ r B) atTop K) :
    EqOn (fun z => B (-d / 4, z))
      (gE.c7 (fun z : E => (dQ z).val)) (Metric.ball 0 rho) := by
  classical
  have hH : 0 < H := by simpa using G.limit.zero_mem.2
  have hT := ecM hH hfinite
  let c := -H.toReal + d / 4
  have hpoint (p : ℝ × E)
      (hp : p ∈ Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho) :
      Tendsto (fun k => ((A (sigma k)).metric (p.1 + c)).c7 dQ p.2)
        atTop (𝓝 (B p)) := by
    have h := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × E)).comp_tendstoUniformlyOn
        (qO 0 {p} isCompact_singleton (singleton_subset_iff.mpr hp))
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      h.tendsto_at (mem_singleton p)
  intro z hz
  have l2q : z ∈ dQ.source := by
    rw [hsource]
    exact Metric.ball_subset_ball atx.le hz
  have hx : (dQ z).val ∈ ⋃ m, G.exhaustion.space m := by
    rw [G.exhaustion.bDj]
    exact mem_univ _
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  let y : U m := ⟨(dQ z).val, hm⟩
  have hcomp := mfderiv_comp z
    ((Poincare.auM (𝓡 3) (U j)).mdifferentiable
      (by simp) (dQ z)) (dQ.mdifferentiableAt (by simp) l2q)
  have ht0 : -H.toReal ∈ Ioo (-H.toReal - fYG m / 8) (-H.toReal + fYG m / 4) :=
    ⟨by linarith [pOu m], by linarith [pOu m]⟩
  have iyg : -H.toReal ∈ Ioo (-H.toReal - d / 8) (-H.toReal + d / 4) :=
    ⟨by linarith, by linarith⟩
  have hp0 : (-H.toReal - c, z) ∈
      Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho := by
    refine ⟨⟨?_, ?_⟩, hz⟩ <;> dsimp [c] <;> linarith
  ext v w
  let a : E := mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier)
    (dQ z) (mfderiv (𝓡 3) (𝓡 3) dQ z v)
  let b : E := mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier)
    (dQ z) (mfderiv (𝓡 3) (𝓡 3) dQ z w)
  have xPS : Tendsto (fun t => ((gIJ m).metric t).inner y a b)
      (𝓝[>] (-H.toReal)) (𝓝 (((gIJ m).metric (-H.toReal)).inner y a b)) :=
    (((gIJ m).equation (-H.toReal) ht0 y a b).hasDerivAt
      (isOpen_Ioo.mem_nhds ht0)).continuousAt.mono_left nhdsWithin_le_nhds
  have eOZ : ContinuousAt (fun t : ℝ => (t - c, z)) (-H.toReal) := by fun_prop
  have fYl : ContinuousAt (fun t : ℝ => B (t - c, z)) (-H.toReal) :=
    (hB.continuousOn.continuousAt
      ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hp0)).comp
        (f := fun t : ℝ => (t - c, z)) eOZ
  have xPT : Tendsto (fun t : ℝ => B (t - c, z) v w) (𝓝[>] (-H.toReal))
      (𝓝 (B (-H.toReal - c, z) v w)) :=
    (((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _).comp
        fYl.tendsto)).mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ => B (t - c, z) v w) =ᶠ[𝓝[>] (-H.toReal)]
      (fun t => ((gIJ m).metric t).inner y a b) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht0),
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds iyg),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_lt_zero.mpr hT)),
      self_mem_nhdsWithin] with t xPU iyg aOw dUZ
    have cTs : t ∈ acV H := by
      rw [chS hfinite]
      exact ⟨dUZ, aOw.le⟩
    have hp : (t - c, z) ∈
        Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 rho := by
      refine ⟨⟨?_, ?_⟩, hz⟩ <;> dsimp [c] <;> linarith [iyg.1, iyg.2]
    have hcv (v w : E) : Tendsto
        (fun k => ((A (sigma k)).metric t).c7 dQ z v w)
        atTop (𝓝 (B (t - c, z) v w)) := by
      have h := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _).comp (hpoint _ hp))
      simpa only [sub_add_cancel, Function.comp_def, ContinuousLinearMap.apply_apply] using h
    have aFd := pOd G j sigma oO cTs
      (fun k => (A (sigma k)).metric t) (yA t iyg cTs) dQ z (B (t - c, z)) hcv
    rw [aFd, hold m t xPU cTs y a b]
    change (G.limit.flow.metric t).inner (dQ z).val _ _ = _
    rfl
  have h := tendsto_nhds_unique xPT (xPS.congr' heq.symm)
  rw [ao4 m y a b] at h
  have lB : -H.toReal - c = -d / 4 := by dsimp [c]; ring
  rw [lB] at h
  have hv : mfderiv (𝓡 3) (𝓡 3) (fun z : E => (dQ z).val) z v = a :=
    congrArg (fun L => L v) hcomp
  have hw : mfderiv (𝓡 3) (𝓡 3) (fun z : E => (dQ z).val) z w = b :=
    congrArg (fun L => L w) hcomp
  change B (-d / 4, z) v w = gE.inner (dQ z).val _ _
  exact h.trans (congrArg₂ (fun (a b : E) => gE.inner (dQ z).val a b) hv.symm hw.symm)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Filter Set
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem pOt
    {M : Type*} [Qb M] [Qc E M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (U : TopologicalSpace.Opens M)
    {h : RiemannianMetric 3 U} (D' : aO h)
    (d7 : ∀ (x : U) (v w : E), h.inner x v w = g.inner x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x w)) (x : U) :
    D'.aF x = D.aF x.val ∧
      (∀ v w z a : E, D'.jW x v w z a = D.jW x.val v w z a) ∧
      D'.iQ x = D.iQ x.val := by
  have aQu : ∀ (y : U) (v w : E), h.inner y v w = g.inner y.val v w := by
    intro y v w
    simpa only [Poincare.Geometry.Manifold.ahV.bVA]
      using d7 y v w
  have yA := lV9 D U D' aQu x
  exact ⟨yA.1, yA.2.1, D'.bj7 D
    isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun y _ v w => d7 y v w) (mem_univ x)⟩
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afjb :
    Qb G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afjc :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afjd :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
local notation "U" => (fun m : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space m) (G.exhaustion.ak0 m))
include G in
private theorem xPL (hfinite : H ≠ ⊤) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (-H.toReal),
      t ∈ Ioo (-H.toReal - d / 8) (-H.toReal + d / 4) ∧
        t ∈ acV H := by
  have hH : 0 < H := by simpa using G.limit.zero_mem.2
  have hT := ecM hH hfinite
  have ht0 : -H.toReal ∈ Ioo (-H.toReal - d / 8) (-H.toReal + d / 4) :=
    ⟨by linarith, by linarith⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_lt_zero.mpr hT)),
    self_mem_nhdsWithin] with t htJ aOw dUZ
  refine ⟨htJ, ?_⟩
  rw [chS hfinite]
  exact ⟨dUZ, aOw.le⟩
theorem xPM (d : ℕ → ℝ)
    (A : ∀ m, bY 3 (U m) (Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)))
    (gE : RiemannianMetric 3 G.limit.rS.carrier) (DE : aO gE)
    (ao4 : ∀ m (x : U m) (v w : E),
      ((A m).metric (-H.toReal)).inner x v w = gE.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w))
    (m : ℕ) (x : U m) :
    ((A m).connection (-H.toReal)).aF x = DE.aF x.val ∧
      (∀ v w z a : E, ((A m).connection (-H.toReal)).jW x v w z a =
        DE.jW x.val v w z a) ∧
      ((A m).connection (-H.toReal)).iQ x = DE.iQ x.val :=
  pOt DE (U m) ((A m).connection (-H.toReal)) (ao4 m) x
theorem xOP (d : ℕ → ℝ)
    (A : ∀ m, bY 3 (U m) (Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4)))
    (gE : RiemannianMetric 3 G.limit.rS.carrier) (DE : aO gE)
    (ao4 : ∀ m (x : U m) (v w : E),
      ((A m).metric (-H.toReal)).inner x v w = gE.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w))
    (hold : ∀ m t, t ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) →
      t ∈ acV H → ∀ (x : U m) (v w : E),
        ((A m).metric t).inner x v w = (G.limit.flow.metric t).inner x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x v)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U m → G.limit.rS.carrier) x w))
    (hfinite : H ≠ ⊤) (hd : ∀ m, 0 < d m) :
    ∀ x, DE.aaO x := by
  intro x
  have hx : x ∈ ⋃ m, G.exhaustion.space m := by
    rw [G.exhaustion.bDj]
    exact mem_univ x
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  let y : U m := ⟨x, hm⟩
  have ht0 : -H.toReal ∈ Ioo (-H.toReal - d m / 8) (-H.toReal + d m / 4) :=
    ⟨by linarith [hd m], by linarith [hd m]⟩
  apply DE.jQW
    DE.bRZ x
  intro v w
  have hcont := ((M04.gwt (A m) y v w v w).continuousOn
    (-H.toReal) ht0).continuousAt (isOpen_Ioo.mem_nhds ht0)
  have hlim : Tendsto (fun t => ((A m).connection t).jW y v w v w)
      (𝓝[>] (-H.toReal))
      (𝓝 (((A m).connection (-H.toReal)).jW y v w v w)) :=
    hcont.mono_left nhdsWithin_le_nhds
  have hnonneg : ∀ᶠ t in 𝓝[>] (-H.toReal),
      0 ≤ ((A m).connection t).jW y v w v w := by
    filter_upwards [xPL G hfinite (hd m)] with t ht
    have yA := pOt (G.limit.flow.connection t) (U m)
      ((A m).connection t) (hold m t ht.1 ht.2) y
    rw [yA.2.1]
    exact (G.limit.flow.connection t).aLF
      x (G.limit.au2 t ht.2 x) v w
  have hzero := ge_of_tendsto hlim hnonneg
  exact hzero.trans_eq
    ((xPM G d A gE DE ao4 m y).2.1 v w v w)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
theorem xIb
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
          ∀ T : ℝ, T ∈ Ioo (wO p.i) O.H →
            apl F (Ico 0 T) nO →
            cu2 F (Icc (wO p.i) T) k
              (fun _ _ => True) := by
  obtain ⟨k, hk, produce⟩ := xJO P S N p hp
  refine ⟨k, hk, ?_⟩
  intro nO hr akr
  obtain ⟨cutoff, aix, hlast, hQ, volume⟩ := produce nO hr akr
  refine ⟨cutoff, aix, hlast, hQ, ?_⟩
  intro F O hnext old admissible amQ policy scales overlap T ht past
  have hT : 0 < T := (by
    unfold wO
    positivity : 0 < wO p.i).trans ht.1
  have inputs := xJi hT ht.2.le ht.1 hnext old
    admissible amQ policy scales overlap past
  apply xlh P ht.1
  intro t htime _htF x _hcenter r mo hepsilon test agZ kq
  have aao : r ≤ p.setup.epsilon := by rwa [old.aaX] at hepsilon
  exact volume F (O.ecp T hT ht.2.le) inputs t htime x r mo aao
    test agZ kq
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
private theorem yc1 (C D : nJ g)
    (hC : C.epsilon ≤ 1 / 200) (hDC : D.epsilon = C.epsilon)
    (nZ : (D.aa4 ∩ C.carrier).Nonempty)
    (aso : ¬ D.aa4 ⊆ C.carrier)
    {a : ℝ} (ha : a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹)
    (tW : range (fun q : aZ => D.tZ.cO (q, a)) ⊆
      C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) :
    C.carrier ⊆ D.carrier ∨
      (C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
        Qm (C.carrier ∪ D.carrier)) := by
  obtain ⟨e, f, heC, hfD, heB, hfB, alI⟩ :=
    C.yct D hC (hDC.trans_le hC) ha
      (fun q => (tW (mem_range_self q)).1)
  rcases C.pWI D e f
      heC hfD (heB.trans hfB.symm) with ayt | hclosed
  · left
    have jG := C.ycU
      e alI (heB ▸ tW)
    obtain ⟨x, _, _, cRz, hxD⟩ := C.pV8 D nZ aso
    have j4 := C.j9.l70
      D.tZ (C.afa.trans_le hC)
      (D.aA0.trans (hDC.trans C.afa.symm))
      ⟨x, by simpa only [C.afa] using cRz, hxD⟩
    intro y hy
    by_cases eKw : y ∈ C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹
    · apply D.aEz
      apply j4
      simpa only [C.afa] using subset_closure eKw
    · have aMC := image_mono C.aUF (jG ⟨hy, eKw⟩)
      rw [ayt] at aMC
      rw [← hfD]
      exact image_mono D.a3e aMC
  · exact Or.inr hclosed
theorem ycC (C D : nJ g)
    (hC : C.epsilon ≤ 1 / 200) (hDC : D.epsilon = C.epsilon)
    (nZ : (D.aa4 ∩ C.carrier).Nonempty)
    (aso : ¬ D.aa4 ⊆ C.carrier) :
    C.carrier ⊆ D.carrier ∨
      (C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
        Qm (C.carrier ∪ D.carrier)) := by
  obtain ⟨x, _, ag8, cRz, hxD⟩ :=
    C.pV8 D nZ aso
  obtain ⟨a, _, ha, tW⟩ :=
    C.j9.yc2
      D.tZ (C.afa.trans_le hC)
      (D.aA0.trans (hDC.trans C.afa.symm))
      ag8 (by simpa only [C.afa] using cRz) hxD
  apply C.yc1 D hC hDC nZ aso ha
  simpa only [C.afa] using tW
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem yck :
    ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ 1 / 200 → B.epsilon ≤ 1 / 200 →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∀ (U : Opens M)
          (F : Ql CylModel (𝓡 3) e8 U ∞)
          (T₀ : Ql CylModel (𝓡 3) e8 A.aeb ∞)
          (b : ℝ),
        (∀ q, b < f q) →
        (∀ p : e8, 0 < p.2 → (F p : M) = T₀ p) →
        (∀ p : e8, b < (A.dD (T₀ p)).2 ↔ 0 < p.2) →
        (U : Set M) ∪ B.carrier =
          ((U : Set M) \ A.a9l f) ∪ B.region s B.epsilon⁻¹ →
        Disjoint ((U : Set M) \ A.a9l f) (B.region s B.epsilon⁻¹) →
        ∃ (D : Ql CylModel (𝓡 3) e8 ↥(U ⊔ B.aeb) ∞)
          (T : Ql CylModel (𝓡 3) e8 B.aeb ∞)
          (E : Ql CylModel CylModel e8 e8 ∞),
          (∀ p : e8, 0 < p.2 → (D p : M) = T p) ∧
          (∀ p : e8, s < (B.dD (T p)).2 ↔ 0 < p.2) ∧
          (∀ p : e8, p.2 ≤ 0 → (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, (F p : M) ∉ A.a9l f →
            (D (E.symm p) : M) = F p) ∧
          (∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => B.cO (q, s)) := by
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
    U F T₀ b hbf cgF cml j8 aDB
  obtain ⟨r, DA, T, hr, ct2, dRU, bXc, aX6, hagree⟩ :=
    ycl A B hA hB s hs hc f hf hfd hrange kH
  let E₀ := DA.trans T₀.symm
  let D₀ := E₀.trans F
  have dn4 (p : e8) : T₀ (E₀ p) = DA p := T₀.apply_symm_apply _
  have hEpos (p : e8) (hp : 0 < p.2) : 0 < (E₀ p).2 := by
    apply (cml (E₀ p)).mp
    rw [dn4]
    have hgt : f p.1 < (A.dD (DA p)).2 :=
      lt_of_not_ge (fun h => (not_le_of_gt hp) ((bXc p).mp h))
    exact (hbf _).trans hgt
  have bqq (q : aZ) : 0 < (E₀ (q, 0)).2 := by
    apply (cml (E₀ (q, 0))).mp
    rw [dn4, dRU]
    exact hbf q
  let V : Opens e8 := ⟨{p | 0 < (E₀ p).2},
    isOpen_lt continuous_const (continuous_snd.comp E₀.continuous)⟩
  obtain ⟨δ, hδ, hδV⟩ := aOB.dn3 V bqq
  have dn5 (p : e8) (hp : 0 < (E₀ p).2) :
      (D₀ p : M) = DA p := by
    change (F (E₀ p) : M) = DA p
    exact (cgF (E₀ p) hp).trans (congrArg Subtype.val (dn4 p))
  have agh (p : e8) (hp : |p.2| < min r δ) :
      (D₀ p : M) = T p :=
    (dn5 p (hδV p (hp.trans_le (min_le_right _ _)))).trans
      (hagree p (hp.trans_le (min_le_left _ _)))
  have mo : (fun p : e8 => (D₀ p : M)) '' {p | 0 < p.2} =
      A.a9l f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change (D₀ p : M) ∈ A.a9l f
      rw [dn5 p (hEpos p hp)]
      refine ⟨(DA p).property, ?_⟩
      rw [ct2]
      exact lt_of_not_ge (fun h => (not_le_of_gt hp) ((bXc p).mp h))
    · intro hx
      obtain ⟨p, hp⟩ := DA.surjective ⟨x, hx.1⟩
      have hpx : (DA p : M) = x := congrArg Subtype.val hp
      have hlt := hx.2
      rw [← hpx, ct2] at hlt
      have hpos : 0 < p.2 := lt_of_not_ge fun hn => hlt.not_ge ((bXc p).mpr hn)
      exact ⟨p, hpos, (dn5 p (hEpos p hpos)).trans hpx⟩
  have hleft : (fun p : e8 => (D₀ p : M)) '' {p | p.2 ≤ 0} =
      (U : Set M) \ A.a9l f := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(D₀ p).property, ?_⟩
      rw [← mo]
      rintro ⟨q, hq, heq⟩
      have hqp : q = p := D₀.injective (Subtype.ext heq)
      change p.2 ≤ 0 at hp
      change 0 < q.2 at hq
      exact (not_lt.mpr hp) (hqp ▸ hq)
    · rintro ⟨hxU, igS⟩
      obtain ⟨p, hp⟩ := D₀.surjective ⟨x, hxU⟩
      refine ⟨p, ?_, congrArg Subtype.val hp⟩
      change p.2 ≤ 0
      apply le_of_not_gt
      intro hgt
      apply igS
      rw [← mo]
      exact ⟨p, hgt, congrArg Subtype.val hp⟩
  have hright : (fun p : e8 => (T p : M)) '' {p | 0 < p.2} =
      B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(T p).property, (aX6 p).mpr hp,
        (B.aa3 (T p) (T p).property).2.2⟩
    · intro hx
      obtain ⟨p, hp⟩ := T.surjective ⟨x, hx.1⟩
      have hpx : (T p : M) = x := congrArg Subtype.val hp
      exact ⟨p, (aX6 p).mp (hpx.symm ▸ hx.2.1), hpx⟩
  have hsep (p q : e8) (hp : p.2 ≤ 0) (hq : 0 < q.2) :
      (D₀ p : M) ≠ T q := by
    intro heq
    apply Set.disjoint_left.mp aDB
    · rw [← hleft]
      exact ⟨p, hp, rfl⟩
    · rw [← hright]
      exact ⟨q, hq, heq.symm⟩
  obtain ⟨W, D, hD, hW⟩ := Poincare.fPu U B.aeb D₀ T
    (min r δ) (lt_min hr hδ) agh hsep
  rw [hleft, hright, ← j8] at hW
  have hW' : W = U ⊔ B.aeb := SetLike.coe_injective hW
  subst W
  have alI (p : e8) (hp : (E₀.symm p).2 ≤ 0) :
      (D (E₀.symm p) : M) = F p := by
    calc
      (D (E₀.symm p) : M) = D₀ (E₀.symm p) := (hD _).trans (if_pos hp)
      _ = F p := by
        change (F (E₀ (E₀.symm p)) : M) = F p
        rw [E₀.apply_symm_apply]
  have dn6 (p : e8) (hp : p.2 ≤ 0) : (E₀.symm p).2 < 0 := by
    have nW : (A.dD (T₀ p)).2 ≤ b := by
      apply le_of_not_gt
      intro hgt
      exact (not_lt.mpr hp) ((cml p).mp hgt)
    have hle : (E₀.symm p).2 ≤ 0 := by
      apply (bXc (E₀.symm p)).mp
      rw [← dn4, E₀.apply_symm_apply]
      exact nW.trans (hbf _).le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hpair : E₀.symm p = ((E₀.symm p).1, 0) := Prod.ext rfl heq
    have hpos := bqq (E₀.symm p).1
    rw [← hpair, E₀.apply_symm_apply] at hpos
    exact (not_lt.mpr hp) hpos
  refine ⟨D, T, E₀, fun p hp => (hD p).trans (if_neg (not_le_of_gt hp)), aX6,
    fun p hp => alI p (dn6 p hp).le, ?_, dn6, ?_⟩
  · intro p hp
    apply alI
    apply le_of_not_gt
    intro hgt
    apply hp
    rw [← mo]
    refine ⟨E₀.symm p, hgt, ?_⟩
    change (F (E₀ (E₀.symm p)) : M) = F p
    rw [E₀.apply_symm_apply]
  · have hzero (q : aZ) : (D (q, 0) : M) = A.cO (q, f q) := by
      calc
        (D (q, 0) : M) = D₀ (q, 0) := (hD _).trans (if_pos (le_refl 0))
        _ = DA (q, 0) := dn5 _ (bqq q)
        _ = A.cO (q, f q) := by
          have jU := A.aif (DA (q, 0)).property
          rw [dRU] at jU
          exact jU.symm
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => A.cO (q, f q)) from funext hzero]
    exact hrange
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
local macro "stage[" S:term "," T:term "," M:term "," B:term "]" : term =>
  `(∀ A : ℝ, 0 < A → ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
    ∃ e : aJN $S k A $T $B eta,
      (∀ s hs y, y ∈ ($S).aj2 k A →
        (($S).flow k).scalar (e.embedding.aaF s hs y) ≤ $M * ($S).scale k) ∧
      (∀ s hs y, y ∈ ($S).aj2 k A → chx
        (($S).flow k) (e.embedding.aaF s hs y) bMH 1))
theorem xU8
    (P : c2Y.{u}) :
    ∃ ddP : ℝ, 0 < ddP ∧ ddP ≤ 1 / 200 ∧
      ∀ {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
        [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M k)]
        [∀ k, IsManifold (𝓡 3) ∞ (M k)] [∀ k, MeasurableSpace (M k)]
        [∀ k, BorelSpace (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {terminal : ℕ → ℝ}
        (H : ∀ k, zX (F k) (terminal k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (terminal k)).carrier)
        (hpos : ∀ k, 0 < ((Q k).extension.extended.connection
          (terminal k)).aF (x k))
        (hdiv : Tendsto (fun k => ((Q k).extension.extended.connection
          (terminal k)).aF (x k)) atTop atTop)
        (cnR : aKf.{u}) {bA4 cnS bMJ : ℝ},
        0 < bA4 → 0 < cnS → 0 < bMJ →
        (∀ k, (H k).r₀⁻¹ ^ 2 < bA4) →
        (∀ k, (H k).awW = cnS) →
        (∀ k, (H k).constant ≤ bMJ) →
        (∀ k, anJ * (H k).epsilon ≤ ddP) →
        (∀ k, anJ * (H k).epsilon ≤ cnR.l8) →
      ∀ horn : ∀ k, apt (Q k).extension (anJ * (H k).epsilon),
        (∀ k, x k ∈ (horn k).carrier) →
        (∀ k, ∀ y ∈ (horn k).aa4,
          ((Q k).extension.extended.connection (terminal k)).aF y ≤ bA4) →
      ∀ {J0 : Set ℝ} (G0 : ab9
          (a10 H Q x hpos hdiv) J0) {epsilon C : ℝ},
        bf6 (a10 H Q x hpos hdiv)
          epsilon C bMH 1 (1 / 2) →
        let S0 := dU7 (a10 H Q x hpos hdiv)
          G0.subsequence G0.ahP
        ∃ bA5 B c : ℝ, 0 < bA5 ∧ 0 < B ∧ 0 < c ∧ c = 1 / (4 * bA5) ∧
          (∀ n : ℕ, stage[S0, (n : ℝ) * c, bA5, B]) ∧
          Nonempty (cS5 S0 epsilon C bMH 1 (1 / 2) ⊤) := by
  obtain ⟨ddP, bm6, biS, chL⟩ :=
    xU9 P
  refine ⟨ddP, bm6, biS, ?_⟩
  intro M _ _ _ _ _ _ _ _ F terminal H Q x hpos hdiv cnR bA4 cnS bMJ
    b64 baZ ddO aix aVy hconstant hepsilon htop horn hx fq
    J0 G0 epsilon C common
  let S := a10 H Q x hpos hdiv
  let S0 := dU7 S G0.subsequence G0.ahP
  obtain ⟨bA5, B, c, hM, hB, hc, cZv, agz⟩ :=
    chL H Q x hpos hdiv cnR b64 baZ ddO aix aVy hconstant
      hepsilon htop horn hx fq common.bXL G0
  have aJO : ∀ n : ℕ, ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      Nonempty (bAW S0 k A ((n : ℝ) * c) bMH 1) := by
    intro n A hA
    filter_upwards [agz n A hA 1 zero_lt_one] with k hk
    obtain ⟨e, _hscalar, ark⟩ := hk
    exact ⟨{
      embedding := iyH e.embedding Ioc_subset_Icc_self
      aL2 := fun hs y hy => e.aL2 (Ioc_subset_Icc_self hs) y hy
      asd := fun s hs y hy => ark s (Ioc_subset_Icc_self hs) y hy }⟩
  exact ⟨bA5, B, c, hM, hB, hc, cZv, agz,
    ⟨xVa
      (xVb S G0.subsequence G0.ahP common)
      hc aJO⟩⟩
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x4b
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qm A)
    (x₀ : H.aej g9)
    (hx₀ : 0 < (H.agV g9).aF x₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t),
          N.epsilon ≤ nJ.gJi.{u} →
          N.aan ≤ H.constant → N.connection = F.connection t →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ N.core →
          ∀ p ∈ N.vQ, ∀ r : ℝ, 0 < r →
            (F.metric t).ball p r ⊆ N.carrier →
            aem (F.metric t) N.connection ((F.metric t).ball p r) = r⁻¹ ^ 2 →
          ∀ b : ℝ, -N.epsilon⁻¹ + 40 ≤ b →
            closure ((F.metric t).ball p (r + δ)) ⊆
              N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b ∧
            Qm (closure ((F.metric t).ball p (r + δ))) := by
  let B := (H.agV g9).aF x₀ + 1
  have hB : 0 < B := by dsimp [B]; linarith
  let δ := (H.constant * B) ^ (-1 / 2 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (mul_pos H.an2 hB) _
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have aIB : ∀ᶠ t in 𝓝[<] T, H.reference.scalar t x₀ < B :=
    (H.cTE g9 x₀).eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [aIB] with t aIB
  intro ht N hε hconstant aeS w7 cb8 p hp r hr hball atI b hb
  have izC := N.aWy cb8
  have hpos := N.ahx _ izC
  have jg := (N.l5s hconstant izC).1
  rw [aeS, H.reference.aBH] at hpos jg
  have hpow : δ ≤ (H.constant * H.reference.scalar t x₀) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos H.an2 hpos)
      (mul_le_mul_of_nonneg_left aIB.le H.an2.le) (by norm_num)
  have bvy : δ ≤ N.j9.scale := hpow.trans jg.le
  have lU : closure ((F.metric t).ball p (r + δ / 2)) ⊆
      N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b := by
    intro y hy
    rw [RiemannianMetric.gJd _ p (by positivity)] at hy
    by_contra hout
    have nW := N.x4k hε hr hp hb hout hball atI
    have hstrict : ENNReal.ofReal (r + δ / 2) <
        ENNReal.ofReal (r + N.j9.scale) :=
      ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
    exact (not_lt_of_ge (nW.trans hy)) hstrict
  refine ⟨lU, ?_⟩
  let f : H.aej g9 → (F.slice t).carrier :=
    fun x => H.reference.forward t ht x
  have hf : Continuous f :=
    (H.reference.aa6 t ht).continuous.comp continuous_subtype_val
  have a1K : N.carrier ⊆ f '' A := by
    intro y hy
    obtain ⟨x, hx, heq⟩ := w7 ⟨y, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    change H.reference.forward t ht x = y
    rw [heq, H.reference.z7]
  have o7 : N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b ⊆ N.carrier :=
    union_subset N.a3e
      ((N.j9.bW9 _ _).trans N.aoh)
  exact (hA.image hf).of_isClosed_subset isClosed_closure
    (lU.trans (o7.trans a1K))
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
theorem x4E :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ C : nJ g, C.epsilon ≤ ε₀ →
      ∀ b r : ℝ, -C.epsilon⁻¹ < b → b < -C.epsilon⁻¹ / 2 → 0 < r →
        r < (0.9 : ℝ) * (C.epsilon⁻¹ + b) - 5 * Real.pi →
        C.tZ.region (-r) r ⊆
          C.vQ ∪ C.j9.region (-C.epsilon⁻¹) b := by
  obtain ⟨ε₁, hε₁, cQ, hdomain⟩ := dTm.{u}
  obtain ⟨ε₂, hε₂, _, ju⟩ := d9.lFC.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε b r hb hb' hr aSe
  have hL := inv_pos.mpr C.epsilon_pos
  have hbL : b < C.epsilon⁻¹ := by linarith
  have hrL : r ≤ C.epsilon⁻¹ := by linarith [Real.pi_pos]
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) b)
  let V := C.tZ.region (-r) r
  obtain ⟨hK, _, hI, cW, _, pTj⟩ :=
    hdomain C (hε.trans (min_le_left _ _)) b ⟨hb, hbL⟩
  change IsCompact K at hK
  change interior K = _ at hI
  change frontier K = _ at cW
  change C.vQ ⊆ interior K at pTj
  have hxB : C.tZ.center ∈ C.aa4 :=
    C.ar5.symm ▸ C.tZ.aay
  have ag8 : C.tZ.center ∈ frontier C.j9.reversed.carrier := by
    exact (C.a87 ▸ hxB).2
  have eVU : C.tZ.center ∈ closure (C.j9.reversed.region
      (C.j9.reversed.epsilon⁻¹ / 2) C.j9.reversed.epsilon⁻¹) := by
    simpa only [d9.a26, d9.b1u,
      C.afa, neg_div] using C.aUy hxB
  obtain ⟨σ, hσ, x4F⟩ := ju C.j9.reversed C.tZ
    (by simpa only [d9.a26, C.afa] using
      hε.trans (min_le_right _ _))
    (by rw [d9.a26, C.aA0, C.afa])
    C.tZ.center ag8 eVU C.tZ.aay
  have kO : Disjoint V (frontier K) := by
    rw [disjoint_left]
    intro y hy auv
    rw [cW] at auv
    obtain ⟨q, rfl⟩ := auv
    have hz := (x4F q (-b)
      (by rw [d9.a26, C.afa]; exact ⟨by linarith, by linarith⟩)).2
    simp only [d9.eQj, neg_neg,
      d9.a26, C.afa, sub_neg_eq_add] at hz
    have cN2 := hy.2.1
    have cN3 := hy.2.2
    rcases hσ with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hz <;> linarith
  have hcover : V ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases hyK : y ∈ K
    · left
      by_contra hyn
      exact disjoint_left.mp kO hy ⟨hK.isClosed.closure_eq.symm ▸ hyK, hyn⟩
    · exact Or.inr hyK
  have hconn : IsPreconnected V :=
    (C.tZ.aXh
      (by rw [C.aA0]; exact neg_le_neg hrL)
      (by rw [C.aA0]; exact hrL) (by linarith)).isPreconnected
  rcases hconn.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with lU | abY
  · exact hI ▸ lU
  · have hxV : C.tZ.center ∈ V := by
      have hx := (C.tZ.aDr _).mp C.tZ.aay
      exact ⟨hx.1, by rw [hx.2]; exact neg_lt_zero.mpr hr, by rw [hx.2]; exact hr⟩
    exact False.elim (abY hxV (interior_subset (pTj (C.boX hxB))))
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT
namespace aho
private def l5Y {F : uO.{u}}
    {C : l5.{u}} {origin q q' : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (h : q = q') (e : abI F C origin q I U) :
    abI F C origin q' I U := h ▸ e
private theorem x6j {F : uO.{u}}
    {C : l5.{u}} {origin q q' : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (h : q = q') (e : abI F C origin q I U)
    (s : ℝ) (hs : s ∈ I) (x : C.carrier) :
    (l5Y h e).aaF s hs x = e.aaF s hs x := by
  subst q'
  rfl
private theorem x6k {F : uO.{u}}
    {C : l5.{u}} {origin q q' : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (h : q = q') (e : abI F C origin q I U)
    (f : e8 → C.carrier) :
    avJ (l5Y h e) f = avJ e f := by
  subst q'
  rfl
end aho
namespace zX
open aho
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
  (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (x₀ : H.aej g9)
  (hcenter : N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x₀)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
  {δ : ℝ} (hεδ : H.epsilon ≤ δ)
  (w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
    N.carrier H.reference.anV)
  (lZ : aiP δ (Ioc (-1 : ℝ) 0)
    (H.eVX g9 hΩ ht N x₀ hR hεδ))
def pTR : zS (H.bA6 g9 hΩ).extended T δ := by
  let Q := (H.agV g9).aF x₀
  let W := N.ba1 hεδ
  have hQ : 0 < Q := N.aiy.trans hR
  have ddW : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      W.carrier H.reference.anV :=
    fun _ hy => w7 (N.iy4 hεδ hy)
  have hscalar : ((H.bA6 g9 hΩ).extended.connection T).aF
      ((H.aQH g9).symm x₀) = Q := by
    change (H.aYf g9 T).connection.aF _ = Q
    rw [← H.jWV g9, Homeomorph.apply_symm_apply]
  have jg : (Q ^ (-1 / 2 : ℝ))⁻¹ ^ 2 = Q := by
    rw [neg_div, Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow, inv_inv, Real.sq_sqrt hQ.le]
  exact {
    epsilon_pos := H.epsilon_pos.trans_le hεδ
    center := (H.aQH g9).symm x₀
    aiy := hscalar.symm ▸ hQ
    scale := Q ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hQ _
    bII := by rw [hscalar]
    carrier := H.ec9 g9 ⟨ht.1.le, ht.2⟩ W
    rO := H.l5P g9 ⟨ht.1.le, ht.2⟩ W
    coordinate := H.jWP g9 ⟨ht.1.le, ht.2⟩ W x₀ ddW
    cO := H.ddX g9 ⟨ht.1.le, ht.2⟩ W x₀
    cO_eq := H.pTD g9 ⟨ht.1.le, ht.2⟩ W x₀ ddW
    acz := H.l5Q g9 ⟨ht.1.le, ht.2⟩ W x₀ ddW
    dD := H.izQ g9 ⟨ht.1.le, ht.2⟩ W
    aa3 := H.x6l g9 ⟨ht.1.le, ht.2⟩ W
    dD_left := H.x6m g9 ⟨ht.1.le, ht.2⟩ W x₀ ddW
    dD_right := H.x6n g9 ⟨ht.1.le, ht.2⟩ W x₀
    afX := H.x6o g9 ⟨ht.1.le, ht.2⟩ W
    lK := H.izR g9 ⟨ht.1.le, ht.2⟩ W x₀
    amF := H.x6p g9 ⟨ht.1.le, ht.2⟩ W x₀
    aay := H.x6q g9 ⟨ht.1.le, ht.2⟩ W x₀ hcenter
    abQ := H.x6r g9 ⟨ht.1.le, ht.2⟩ W x₀ ddW
    alC := l5Y jg.symm
      (H.fZn g9 hΩ ht N x₀ hR hεδ)
    bWY := by
      intro h x _
      rw [x6j]
      exact H.x6s g9 hΩ ht N x₀ hR hεδ h x
    aj0 := by
      rw [x6k]
      exact lZ }
theorem x6c :
    (H.pTR g9 hΩ ht N x₀ hcenter hR hεδ w7 lZ).center =
      (H.aQH g9).symm x₀ := rfl
end zX
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 10
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
  (H : zX F T M) (g9 : kD.{u})
def foi {t ε : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t ε) (x₀ : H.aej g9) :
    e8 → H.aej g9 :=
  aho.chX (H.aej g9) x₀ ∘
    (H.reference.inverse t ht ∘ N.cO)
theorem x6e {t ε : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t ε) (x₀ : H.aej g9)
    (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV)
    (z : e8) (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    H.cnV g9 ht (H.foi g9 ht N x₀ z) = N.cO z := by
  have hmem : N.cO z ∈ N.carrier :=
    N.cO_eq (z.1, ⟨z.2, hz⟩) ▸ (N.coordinate (z.1, ⟨z.2, hz⟩)).property
  change H.reference.forward t ht
    (aho.chX (H.aej g9) x₀
      (H.reference.inverse t ht (N.cO z)) : M) = _
  rw [aho.exY _ _ (w7 hmem), H.reference.z7]
theorem l5K {t ε : ℝ} (ht : t ∈ Ico H.reference.kQ T)
    (N : zS F t ε) (x₀ : H.aej g9)
    (w7 : MapsTo (H.reference.inverse t ht) N.carrier H.reference.anV) :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H.foi g9 ht N x₀)
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) := by
  intro z hz
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff (H.aej g9)]
  apply (((H.reference.yF t ht).comp_contMDiffOn N.acz) z hz).congr_of_mem
  · intro y hy
    exact aho.exY _ _ (w7
      (N.cO_eq (y.1, ⟨y.2, hy.2⟩) ▸ (N.coordinate (y.1, ⟨y.2, hy.2⟩)).property))
  · exact hz
theorem x6f {t ε : ℝ}
    (ht : t ∈ Ico H.reference.kQ T) (N : zS F t ε)
    (x₀ : H.aej g9) (z : e8) :
    H.aQH g9 (H.ddX g9 ht N x₀ z) =
      H.foi g9 ht N x₀ z := by
  simp only [ddX, dq2, Function.comp_apply,
    Homeomorph.apply_symm_apply]
  rfl
theorem x6g {t ε : ℝ}
    (ht : t ∈ Ico H.reference.kQ T) (N : zS F t ε)
    (hε : ε < 1 / 2) (x₀ : H.aej g9) (z : e8) :
    H.foi g9 ht N x₀ ∘ adY.aw9 z.1 z.2 =
      H.cKd g9 ht N hε x₀ z := rfl
variable (hΩ : H.reference.anV.Nonempty)
  {t : ℝ} (ht : t ∈ Ioo H.reference.kQ T)
  (N : zS F t H.epsilon) (x₀ : H.aej g9)
  (hR : (F.connection t).aF N.center <
    (H.agV g9).aF x₀)
  {δ : ℝ} (hεδ : H.epsilon ≤ δ)
  (w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
    N.carrier H.reference.anV)
include w7
theorem x6h
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (hr : T + s / (H.agV g9).aF x₀ ∈ Ioc H.reference.kQ T)
    (z : e8) (hz : z.2 ∈ Ioo (-δ⁻¹) δ⁻¹) :
    (H.fZn g9 hΩ ht N x₀ hR hεδ).aaF s hs
        (H.ddX g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ) x₀ z) =
      (⟨T + s / (H.agV g9).aF x₀,
        (H.cnX g9 hΩ).forward _ hr
          (H.foi g9 ⟨ht.1.le, ht.2⟩ N x₀ z)⟩ : H.bQe g9) := by
  change (H.foh g9 hΩ ht N x₀ hR).aaF s hs _ = _
  rw [foh, abI.l5T]
  change (H.fZo g9 hΩ ht N x₀ hR).aaF s hs
    (H.aQH g9 (H.ddX g9 ⟨ht.1.le, ht.2⟩
      (N.ba1 hεδ) x₀ z)) = _
  rw [H.x6f]
  have hz' := aEd.bC8 H.epsilon_pos hεδ hz
  have hx : H.cnV g9 ⟨ht.1.le, ht.2⟩
      (H.foi g9 ⟨ht.1.le, ht.2⟩ N x₀ z) ∈ N.carrier := by
    rw [H.x6e g9 ⟨ht.1.le, ht.2⟩ N x₀ w7 z hz']
    exact N.cO_eq (z.1, ⟨z.2, hz'⟩) ▸ (N.coordinate (z.1, ⟨z.2, hz'⟩)).property
  simp only [fZo, abI.jWS,
    abI.aaF, abI.ddY]
  split_ifs with j8
  · apply congrArg (Sigma.mk _)
    exact H.pTG g9 hΩ ⟨ht.1.le, ht.2⟩ N x₀
      ⟨hr.1, j8.trans_lt ht.2⟩ _ _ hx
  · rfl
theorem pTw
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0)
    (hr : T + s / (H.agV g9).aF x₀ ∈ Ioc H.reference.kQ T)
    (z : e8) (hz : z.2 ∈ Ioo (-δ⁻¹) δ⁻¹)
    (v w : aiK z) :
    H.eVX g9 hΩ ht N x₀ hR hεδ s z v w =
      (H.agV g9).aF x₀ *
        oP ((H.am8 g9).metric
          (T + s / (H.agV g9).aF x₀))
          (H.foi g9 ⟨ht.1.le, ht.2⟩ N x₀) z v w := by
  let E := H.bA6 g9 hΩ
  let e := H.fZn g9 hΩ ht N x₀ hR hεδ
  let f := H.ddX g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ) x₀
  let g := H.foi g9 ⟨ht.1.le, ht.2⟩ N x₀
  let τ := T + s / (H.agV g9).aF x₀
  have ddW : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      (N.ba1 hεδ).carrier H.reference.anV :=
    fun _ hy => w7 (N.iy4 hεδ hy)
  have hf := H.l5Q g9 ⟨ht.1.le, ht.2⟩
    (N.ba1 hεδ) x₀ ddW
  have hg := (H.l5K g9 ⟨ht.1.le, ht.2⟩ N x₀ w7).mono
    (prod_mono subset_rfl (aEd.bC8 H.epsilon_pos hεδ))
  have aEP : MapsTo f (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹)
      (H.ec9 g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ)) := by
    intro y hy
    change H.dq3 g9 ⟨ht.1.le, ht.2⟩ (f y) ∈ (N.ba1 hεδ).carrier
    erw [H.pTS g9 ⟨ht.1.le, ht.2⟩
      (N.ba1 hεδ) x₀ ddW y hy.2]
    exact (N.ba1 hεδ).cO_eq (y.1, ⟨y.2, hy.2⟩) ▸
      ((N.ba1 hεδ).coordinate (y.1, ⟨y.2, hy.2⟩)).property
  have hpoint (y : e8) (hy : y.2 ∈ Ioo (-δ⁻¹) δ⁻¹) :
      (⟨τ, (e.forward s hs ∘ f) y⟩ : E.extended.point) =
        ⟨τ, ((H.cnX g9 hΩ).forward τ hr ∘ g) y⟩ :=
    H.x6h g9 hΩ ht N x₀ hR hεδ w7 hs hr y hy
  change avJ e f s z v w = _
  rw [e.l5W
    (H.l5P g9 ⟨ht.1.le, ht.2⟩ (N.ba1 hεδ)) hf aEP s hs z hz]
  rw [E.extended.pTT rfl (e.forward s hs ∘ f)
    ((H.cnX g9 hΩ).forward τ hr ∘ g) hpoint z hz]
  congr 1
  have hgz := (hg.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show z ∈ (univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ : Set e8) from
      ⟨mem_univ _, hz⟩))).mdifferentiableAt (by simp)
  simp only [oP, mfderiv_comp z
    (((H.cnX g9 hΩ).aa6 τ hr (g z)).mdifferentiableAt (by simp)) hgz,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  exact (H.cnX g9 hΩ).amg τ hr (g z) _ _
end PoincareMT.zX
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace Poincare
theorem z1i
    {Y : Type*} [Qb Y] [T2Space Y]
    [Qc (Qa ℝ (Fin 3)) Y] [Qe (𝓡 3) ∞ Y]
    (T : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (Metric.sphere (0 : Qa ℝ (Fin 3)) 1 × ℝ) Y ∞)
    {δ : ℝ} (hδ : 0 < δ)
    (c : Qj
      (Metric.sphere (0 : Qa ℝ (Fin 3)) 1 × ℝ) Y)
    (hsource : c.source = Set.univ ×ˢ Set.Ioo (-δ) δ)
    (hc : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c c.source)
    (hci : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c.symm c.target)
    (A B : Set Y) (hA : IsOpen A) (hB : IsOpen B)
    (hcA : IsConnected A) (hcB : IsConnected B) (hdis : Disjoint A B)
    (hcover : A ∪ B =
      (Set.range (fun q : Metric.sphere (0 : Qa ℝ (Fin 3)) 1 =>
        c (q, 0)))ᶜ)
    (alQ : ∀ L : Set Y, Qm L → ¬ A ⊆ L ∧ ¬ B ⊆ L) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∃ F : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (Metric.sphere (0 : Qa ℝ (Fin 3)) 1 × ℝ) Y ∞,
        ∀ p : Metric.sphere (0 : Qa ℝ (Fin 3)) 1 × ℝ,
          |p.2| < η → F p = c p := by
  let J := T.symm.trans bBi
  obtain ⟨F, hF⟩ :
      ∃ F : Ql (𝓡 3) (𝓡 3)
          (Qa ℝ (Fin 3)) (Qa ℝ (Fin 3)) ∞,
        ∀ q : Metric.sphere (0 : Qa ℝ (Fin 3)) 1,
          F q = (J (c (q, 0)) : Qa ℝ (Fin 3)) := by
    let C : Qn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (Metric.sphere (0 : Qa ℝ (Fin 3)) 1 × ℝ) Y ∞ := {
      toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hc
      contMDiffOn_invFun := hci }
    let d := (C.trans T.symm.toPartialDiffeomorph).trans bDJ
    have hds : d.source = c.source := by
      ext p
      simp [d, C, PartialDiffeomorph.trans, Diffeomorph.toPartialDiffeomorph]
    exact mx0 d.toOpenPartialHomeomorph
      d.contMDiffOn_toFun d.contMDiffOn_invFun hδ (hds.trans hsource)
  obtain ⟨G, hG⟩ := z1d
    J (fun q => c (q, 0)) F hF A B hcA.isPreconnected hcB.isPreconnected hcover alQ
  exact qBO hδ c hsource.ge hc hci G hG
end Poincare
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
namespace nJ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWE (C D : nJ g)
    {x : M} (hx : x ∈ D.core \ C.carrier)
    (nZ : (D.vQ ∩ C.carrier).Nonempty) :
    (frontier C.carrier ∩ D.core).Nonempty := by
  obtain ⟨p, hpD, hpC⟩ := nZ
  obtain ⟨q, hqC, hqD⟩ := mem_closure_iff.mp
    (D.dKV.symm ▸ hpD) C.carrier C.rO hpC
  by_contra hnone
  have hdisj : Disjoint D.core (frontier C.carrier) := by
    apply Disjoint.symm
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnone)
  have hsub := Poincare.Topology.beV
    D.cKi.isPreconnected hdisj
    ⟨q, hqD, C.rO.interior_eq.symm ▸ hqC⟩
  exact hx.2 (interior_subset (hsub hx.1))
end nJ
namespace avV
theorem pds :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (H : avV g) (C D : nJ g),
          H.epsilon ≤ ε₀ → C ∈ H.caps → D ∈ H.caps →
          (∀ A ∈ H.caps, C.carrier ⊆ A.carrier →
            Disjoint (frontier C.carrier) A.vQ) →
          ∀ x ∈ H.X, x ∈ D.core → x ∉ C.carrier →
            (D.vQ ∩ C.carrier).Nonempty →
            H.X ⊆ C.carrier ∪ D.carrier ∧
              C.carrier ∪ D.carrier = connectedComponent C.tZ.center ∧
                Qm (C.carrier ∪ D.carrier) := by
  obtain ⟨ε₁, hε₁, -, lZ⟩ := nJ.adsB.{u}
  refine ⟨min ε₁ (1 / 1000), lt_min hε₁ (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ _ g H C D hε hC hD hmax x hxX hxD atQ nZ
  have kS := C.pWE D ⟨hxD, atQ⟩ nZ
  have g1F : ¬ C.carrier ⊆ D.carrier := by
    intro hCD
    obtain ⟨p, ah0, hpD⟩ := kS
    exact disjoint_left.mp (hmax D hD hCD) ah0 (D.aUF hpD)
  obtain ⟨heq, hcompact⟩ := lZ C D
    ((H.aPS C hC).trans_le (hε.trans (min_le_left _ _)))
    ((H.aPS D hD).trans (H.aPS C hC).symm) kS g1F
  have ecL : x ∈ connectedComponent C.tZ.center :=
    heq ▸ Or.inr (D.aWy hxD)
  refine ⟨?_, heq, hcompact⟩
  rw [heq, connectedComponent_eq ecL]
  exact H.bho.isPreconnected.subset_connectedComponent hxX
end avV
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem lE6 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
          Disjoint (C.b9 i).carrier ((C.b9 j).region (ε⁻¹ / 2) ε⁻¹) := by
  obtain ⟨ε₀, hε₀, cQ, hfinite⟩ := d9.rWT.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε i hi j hj hij
  classical
  have hei := C.aaX i hi
  have hej := C.aaX j hj
  have aqp : 0 < ε := hei ▸ (C.b9 i).epsilon_pos
  have hinv := inv_pos.mpr aqp
  let n := (j - i).toNat
  have hn : (n : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  let xs : List (d9 g) :=
    List.ofFn fun k : Fin n => C.b9 (i + (k.val : ℤ) + 1)
  have hindex (k : Fin (n + 1)) : i + (k.val : ℤ) ∈ C.shape.active :=
    C.shape.cIw.out hi hj ⟨by omega, by have hk := k.isLt; omega⟩
  have d8N (k : Fin n) : i + (k.val : ℤ) + 1 ∈ C.shape.active :=
    C.shape.cIw.out hi hj ⟨by omega, by have hk := k.isLt; omega⟩
  have hlist : C.b9 i :: xs = List.ofFn (fun k : Fin (n + 1) =>
      C.b9 (i + (k.val : ℤ))) := by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Int.natCast_zero, add_zero, Fin.val_succ,
      Int.natCast_add, Int.natCast_one, ← add_assoc]
    rfl
  have cQ : ∀ N ∈ C.b9 i :: xs, N.epsilon ≤ ε₀ := by
    intro N hN
    rw [hlist] at hN
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hN
    rw [C.aaX _ (hindex k)]
    exact hε
  have hchain : List.IsChain (fun A B : d9 g =>
      (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
      A.carrier ∩ B.carrier ⊆ A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (C.b9 i :: xs) := by
    rw [hlist, List.isChain_ofFn]
    intro k hk
    have hki : i + (k : ℤ) ∈ C.shape.active := hindex ⟨k, by omega⟩
    have hk' : i + (k : ℤ) + 1 ∈ C.shape.active := d8N ⟨k, by omega⟩
    have he := C.aaX _ hki
    have he' := C.aaX _ hk'
    simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc, he, he'] using
      And.intro (C.aBY _ hki hk').2
        (C.aGi _ hki hk')
  let J := (Finset.univ : Finset (Fin n)).image fun k => i + (k.val : ℤ) + 1
  have hJ : ∀ k ∈ J, k ∈ C.shape.active ∧ i < k := by
    intro k hk
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨d8N l, by omega⟩
  let cut := -(3 / 4 : ℝ) * ε⁻¹
  have j8 : cut ∈ Ioo (-ε⁻¹) ε⁻¹ := by dsimp [cut]; constructor <;> linarith
  have eQl : cut < -ε⁻¹ / 2 := by dsimp [cut]; linarith
  obtain ⟨c, hc, kO⟩ := C.fhQ hi J hJ j8.1
  have d8O : c ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    rw [hei]
    exact ⟨hc.1, hc.2.trans j8.2⟩
  have bqC : ∀ B ∈ xs,
      Disjoint B.carrier ((C.b9 i).region (-(C.b9 i).epsilon⁻¹) c) := by
    intro B hB
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hB
    rw [hei]
    exact kO _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  obtain ⟨_, N, _, _, _, _, hlast, bfI⟩ := hfinite (C.b9 i) xs cQ c cut d8O
    (by simpa only [hei] using j8) hc.2 (by simpa only [hei] using eQl) hchain bqC
  have hN : N = C.b9 j := by
    simp only [hlist, List.getLast_ofFn_succ] at hlast
    have heq : i + (n : ℤ) = j := by omega
    simpa only [Fin.val_last, heq] using hlast
  have hxs : xs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [xs, List.length_ofFn, List.length_nil] at hlen
    omega
  simpa only [hN, hej] using bfI hxs
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
private theorem adua (N : d9 g)
    {x : M} (hx : x ∈ N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal
      ((2 * Real.pi + Real.sqrt (1 + N.epsilon) * |(N.dD x).2|) * N.scale) := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.iO
  let z := N.dD x
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := (N.aa3 x hx).2
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU : N.cO z = x := by
    have h := congrArg Subtype.val (N.dD_right x hx)
    rwa [N.cO_eq] at h
  have agO : N.cO (z.1, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have aIm := N.dCf z.1 hzero hz
  simp only [sub_zero] at aIm
  rw [Prod.eta z, jU] at aIm
  calc
    g.edist N.center x ≤ g.edist N.center (N.cO (z.1, 0)) +
        g.edist (N.cO (z.1, 0)) x := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((2 * Real.pi) * N.scale) +
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * |z.2|) :=
      add_le_add (N.bR1
        N.aay agO) aIm
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [z]
      ring
private theorem adub (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x : M}
    (hx : x ∈ N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹)) :
    g.edist N.center x ≤ ENNReal.ofReal ((0.7 : ℝ) * N.scale * N.epsilon⁻¹) := by
  apply (adua N hx.1).trans
  apply ENNReal.ofReal_le_ofReal
  have hi := inv_pos.mpr N.epsilon_pos
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε hi.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.001 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have habs : |(N.dD x).2| ≤ (0.6 : ℝ) * N.epsilon⁻¹ :=
    abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2.le⟩
  have hmul := mul_le_mul hroot habs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1.001)
  have hbound : 2 * Real.pi + Real.sqrt (1 + N.epsilon) * |(N.dD x).2| ≤
      (0.7 : ℝ) * N.epsilon⁻¹ := by nlinarith [Real.pi_le_four]
  nlinarith [mul_le_mul_of_nonneg_right hbound N.iO.le]
theorem aduc
    (N Q : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (jg : Q.scale ≤ (1.01 : ℝ) * N.scale) (hout : Q.center ∉ N.carrier) :
    Disjoint (N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹))
      Q.lK := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply disjoint_left.mpr
  intro x hx hxQ
  have hs := N.iO
  have hQ := Q.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have hbound := (N.dbv hε hout).trans
    (Manifold.riemannianEDist_triangle.trans (add_le_add
      (adub N hε hx)
      (Q.bR1 hxQ Q.aay)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hbound
  have hnum := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε hi.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hdiam : (2 * Real.pi) * Q.scale ≤ (8.08 : ℝ) * N.scale := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four Q.iO.le]
  nlinarith [mul_le_mul_of_nonneg_left hinv N.iO.le, N.iO]
theorem adud
    (N Q : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : Q.epsilon = N.epsilon)
    (i7A : (0.99 : ℝ) * N.scale ≤ Q.scale)
    (i7B : Q.scale ≤ (1.01 : ℝ) * N.scale)
    (hout : Q.center ∉ N.carrier) {γ : ℝ → M}
    (hγ : Qk 𝓘(ℝ, ℝ) (𝓡 3) 1 γ) (hstart : γ 0 = N.center)
    (mJ : Q.epsilon⁻¹ / 2 ≤ (Q.dD (γ 1)).2)
    {t : ℝ} (ht : t ∈ Icc 0 1) (mD : γ t ∈ Q.lK) :
    ENNReal.ofReal ((1.4 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.pathELength γ 0 1 := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.iO
  have hQs := Q.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have hQi := inv_pos.mpr Q.epsilon_pos
  have hQε : Q.epsilon ≤ 1 / 1000 := by simpa only [heq] using hε
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hε hi.le
    rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at h
    linarith
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - Q.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - Q.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - Q.epsilon)]
  have abY : γ 1 ∉ Q.cO ''
      (univ ×ˢ Icc (-((0.49 : ℝ) * Q.epsilon⁻¹)) ((0.49 : ℝ) * Q.epsilon⁻¹)) := by
    intro hx
    have h := (Q.bPx (by linarith) (by linarith)).mp hx
    linarith [h.2.2]
  have nti : ENNReal.ofReal ((0.48 : ℝ) * Q.scale * Q.epsilon⁻¹) ≤
      g.edist Q.center (γ 1) := by
    apply le_trans (ENNReal.ofReal_le_ofReal ?_)
      (Q.ntg
        (r := (0.49 : ℝ) * Q.epsilon⁻¹) ⟨by positivity, by linarith⟩ abY)
    nlinarith [mul_le_mul_of_nonneg_right hroot (mul_nonneg hQs.le hQi.le)]
  have hdiam := Q.bR1
    Q.aay mD
  have adue : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      g.edist Q.center (γ 0) := by
    rw [hstart, show g.edist Q.center N.center = g.edist N.center Q.center from
      Manifold.riemannianEDist_comm]
    exact N.dbv hε hout
  have hleft : ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
      ENNReal.ofReal ((2 * Real.pi) * Q.scale) + g.pathELength γ 0 t := by
    apply adue.trans
    calc
      _ ≤ g.edist Q.center (γ t) + g.edist (γ t) (γ 0) :=
        Manifold.riemannianEDist_triangle
      _ = g.edist Q.center (γ t) + g.edist (γ 0) (γ t) := by
        rw [show g.edist (γ t) (γ 0) = g.edist (γ 0) (γ t) from
          Manifold.riemannianEDist_comm]
      _ ≤ _ := add_le_add hdiam
        (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht.1)
  have hright : ENNReal.ofReal ((0.48 : ℝ) * Q.scale * Q.epsilon⁻¹) ≤
      ENNReal.ofReal ((2 * Real.pi) * Q.scale) + g.pathELength γ t 1 :=
    nti.trans (Manifold.riemannianEDist_triangle.trans (add_le_add hdiam
      (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl rfl ht.2)))
  have hsum := add_le_add hleft hright
  have hadd : g.pathELength γ 0 t + g.pathELength γ t 1 = g.pathELength γ 0 1 :=
    Manifold.pathELength_add ht.1 ht.2
  rw [add_add_add_comm, hadd] at hsum
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), heq] at hsum
  by_contra hnot
  have tO := lt_of_not_ge hnot
  have hlt := ENNReal.add_lt_add_left
    (ENNReal.ofReal_ne_top (r := (2 * Real.pi) * Q.scale + (2 * Real.pi) * Q.scale))
    tO
  have hstrict := hsum.trans_lt hlt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hstrict
  have hnum := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hstrict
  have hpi : (2 * Real.pi) * Q.scale ≤ (8.08 : ℝ) * N.scale := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hQs.le]
  have abK := mul_le_mul_of_nonneg_right i7A hi.le
  have hlen := mul_le_mul_of_nonneg_left hinv hs.le
  nlinarith
theorem aduf
    (N Q : d9 g) (hε : N.epsilon ≤ 1 / 1000)
    (heq : Q.epsilon = N.epsilon)
    (i7A : (0.99 : ℝ) * N.scale ≤ Q.scale)
    (i7B : Q.scale ≤ (1.01 : ℝ) * N.scale)
    (hout : Q.center ∉ N.carrier) {x : M}
    (hx : x ∈ N.carrier) (mJ : Q.epsilon⁻¹ / 2 ≤ (Q.dD x).2) :
    x ∈ connectedComponentIn Q.lKᶜ N.center := by
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hs := N.iO
  have hi := inv_pos.mpr N.epsilon_pos
  have j4 := N.kys hε (subset_closure hx)
  have hstrict : g.edist N.center x <
      ENNReal.ofReal ((1.4 : ℝ) * N.scale * N.epsilon⁻¹) := by
    apply j4.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [mul_pos hs hi]
  obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hstrict
      (show (0 : ℝ) < 1 by norm_num)
  have kO : γ '' Icc 0 1 ⊆ Q.lKᶜ := by
    rintro y ⟨t, ht, rfl⟩ mD
    have jG := N.adud Q hε
      heq i7A i7B hout hγ hγ0 (hγ1 ▸ mJ) ht mD
    exact not_lt_of_ge jG uj
  have hconnected : IsPreconnected (γ '' Icc 0 1) :=
    isPreconnected_Icc.image γ hγ.continuous.continuousOn
  exact hconnected.subset_connectedComponentIn
    ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ kO
    ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
theorem adug
    (N Q : d9 g) (hQ : Q.IsSeparating)
    (hε : N.epsilon ≤ 1 / 1000) (heq : Q.epsilon = N.epsilon)
    (i7A : (0.99 : ℝ) * N.scale ≤ Q.scale)
    (i7B : Q.scale ≤ (1.01 : ℝ) * N.scale)
    (hout : Q.center ∉ N.carrier)
    (abH : Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
      N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹)) :
    N.carrier ∩ Q.carrier ⊆ Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2) := by
  have hi := inv_pos.mpr N.epsilon_pos
  have agG := N.aXh
    (a := -(0.2 : ℝ) * N.epsilon⁻¹) (b := (0.6 : ℝ) * N.epsilon⁻¹)
    (by linarith) (by linarith) (by linarith)
  have hcenter : N.center ∈ N.region
      (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) := by
    have hc := (N.aDr N.center).mp N.aay
    exact ⟨hc.1, by rw [hc.2]; linarith, by rw [hc.2]; linarith⟩
  have aduh := N.aduc Q hε i7B hout
  have adui := agG.isPreconnected.subset_connectedComponentIn
    hcenter aduh.subset_compl_right
  obtain ⟨y, hy⟩ := (Q.aXh
    (a := -N.epsilon⁻¹) (b := -N.epsilon⁻¹ / 2)
    (by rw [heq]) (by rw [heq]; linarith) (by linarith)).nonempty
  intro x hx
  refine ⟨hx.2, by simpa only [heq] using (Q.aa3 x hx.2).2.1, ?_⟩
  by_contra hn
  have mJ : Q.epsilon⁻¹ / 2 ≤ (Q.dD x).2 := by
    rw [heq]
    exact le_of_not_gt hn
  let U := connectedComponentIn Q.lKᶜ N.center
  have hxU : x ∈ U := N.aduf Q
    hε heq i7A i7B hout hx.1 mJ
  have hU : IsPreconnected U := isPreconnected_connectedComponentIn
  have xO : U ⊆ connectedComponent Q.center := by
    rw [connectedComponent_eq (Q.bhJ hx.2)]
    exact hU.subset_connectedComponent hxU
  have kO : Disjoint U Q.lK := by
    apply disjoint_left.mpr
    intro z hz aaW
    exact connectedComponentIn_subset Q.lKᶜ N.center hz aaW
  apply Q.fnR hQ hU xO kO
  refine ⟨⟨y, adui (abH hy), hy.1, ?_, ?_⟩,
    ⟨x, hxU, hx.2, ?_, (Q.aa3 x hx.2).2.2⟩⟩
  · simpa only [heq] using hy.2.1
  · linarith [hy.2.2]
  · rw [heq] at mJ
    linarith
theorem peb :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
      ∀ (N P : d9 g), N.IsSeparating → N.epsilon ≤ ε₀ →
        P.epsilon = N.epsilon →
        P.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        P.center ∉ N.carrier →
        ∃ Q : d9 g, Q.btt P ∧
          N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ Q.carrier ∧
          Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆ N.carrier ∧
          N.carrier ∩ Q.carrier ⊆
            N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
              Q.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2) ∧
          Q.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆
            N.region (-(0.2 : ℝ) * N.epsilon⁻¹) ((0.6 : ℝ) * N.epsilon⁻¹) ∧
          Q.IsSeparating := by
  obtain ⟨ε₁, hε₁, _, aG2⟩ := ac6V.{u}
  obtain ⟨ε₂, hε₂, _, jg⟩ := rWM.{u}
  refine ⟨min ε₁ (min ε₂ (1 / 1000)),
    lt_min hε₁ (lt_min hε₂ (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hε heq cW hout
  obtain ⟨Q, hQ, mo, abH, hsep, _⟩ :=
    aG2 N P (hε.trans (min_le_left _ _)) heq cW hout
  have aap : Q.btt P := by
    rcases hQ with rfl | rfl
    · exact btt.refl _
    · exact P.igm
  have hQε : Q.epsilon = N.epsilon := aap.aaX.trans heq
  have bd0 : Q.center ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) := by
    rwa [aap.bfG]
  have cMV : Q.center ∉ N.carrier := by rwa [aap.bfG]
  have aSb := jg N Q
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (closure_mono (N.bW9 _ _) bd0)
  have cQ : N.epsilon ≤ 1 / 1000 :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hold := N.aduj Q hN cQ hQε
    aSb.2 cMV bd0
  have hnew := N.adug Q (hsep.mpr hN) cQ hQε
    aSb.1 aSb.2 cMV abH
  exact ⟨Q, aap, mo, fun _ hx => (abH hx).1,
    fun _ hx => ⟨hold hx, hnew hx⟩, abH, hsep.mpr hN⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem rQC :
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
        let Sp : Set M := range (fun q : aZ =>
          B.cO (q, 3 * L / 4))
        let a27 : Set M := connectedComponentIn (U \ Sp)
          (B.cO ((B.dD B.center).1, 7 * L / 8))
        ∃ (P : OpenPartialHomeomorph M e8)
          (upper beta : aZ → ℝ),
          ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper ∧
          ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ beta ∧
          (∀ q, L ≤ upper q ∧ L / 2 < beta q ∧ beta q < upper q) ∧
          P.source = U ∧
          P.target = {z : e8 | -L < z.2 ∧ z.2 < upper z.1} ∧
          ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source ∧
          ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P.symm P.target ∧
          (∀ z ∈ N.acG, z.2 ≤ -(3 * L / 4) →
            P (N.cO z) = z ∧ P.symm z = N.cO z) ∧
          P '' Sp = range (fun q : aZ => (q, beta q)) ∧
          P '' a27 = {z : e8 | beta z.1 < z.2 ∧ z.2 < upper z.1} ∧
          (∀ (h : aZ → ℝ), Continuous h →
            (∀ q, -(9 * L / 10) < h q ∧ h q < -(4 * L / 5)) →
            let Sm : Set M := range (fun q => N.cO (q, h q))
            let bzy : Set M := N.cO ''
              {z : e8 | -L < z.2 ∧ z.2 < h z.1}
            let K : Set M := U \ (bzy ∪ a27)
            let D : Set e8 := {z | h z.1 ≤ z.2 ∧ z.2 ≤ beta z.1}
            IsCompact K ∧ frontier K = Sm ∪ Sp ∧
            P '' Sm = range (fun q : aZ => (q, h q)) ∧
            P '' bzy = {z : e8 | -L < z.2 ∧ z.2 < h z.1} ∧
            D ⊆ P.target ∧ P '' K = D ∧ P.source ∩ P ⁻¹' D = K ∧ P.symm '' D = K ∧
            P '' interior K = {z : e8 | h z.1 < z.2 ∧ z.2 < beta z.1}) := by
  obtain ⟨ec, hcp, hcc, chart⟩ := i5o.{u}
  obtain ⟨eh, hhp, _, heights⟩ := kxv.{u}
  obtain ⟨ek, hkp, _, cut⟩ := noH.{u}
  refine ⟨min ec (min eh ek), lt_min hcp (lt_min hhp hkp),
    (min_le_left _ _).trans hcc, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape hepsilon
  classical
  let L : ℝ := epsilon⁻¹
  let N := C.b9 a
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let d : ℝ := 3 * L / 4
  let c : ℝ := 25 * L / 32
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let neg : ℤ → ℝ → Set M := fun i t => connectedComponentIn (U \ S i t)
    ((C.b9 i).cO (q0 i, (t - L) / 2))
  let pos : ℤ → ℝ → Set M := fun i t => connectedComponentIn (U \ S i t)
    ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then pos (i - 1) (23 * L / 32) else univ)) ∩
      (if i + 1 ∈ C.shape.active then neg i c else univ) else ∅
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have hNe : N.epsilon = epsilon := C.aaX a ha
  have hL : 0 < L := inv_pos.mpr (hNe ▸ N.epsilon_pos)
  have hd : d ∈ Ioo (-L) L := by dsimp only [d]; constructor <;> linarith
  have hc : c ∈ Ioo (-L) L := by dsimp only [c]; constructor <;> linarith
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  obtain ⟨H, hH⟩ := heights C hshape
    (hepsilon.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hUopen, _, _, ahw, horder⟩ :=
    C.i6M hshape H hH
  have rS9 (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      U ∩ (H i) ⁻¹' {t} = S i t := (ahw i hi t ht).1
  have kxw (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      neg i t = U ∩ (H i) ⁻¹' Iio t := (ahw i hi t ht).2.1
  have g1j (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      pos i t = U ∩ (H i) ⁻¹' Ioi t := (ahw i hi t ht).2.2.1
  obtain ⟨e, F, B, P0, hFa, _, he, fO, hmono, _, j4,
    hbounds, bgh, hP0t, rTa, adh0, oA⟩ :=
    chart C hshape (hepsilon.trans (min_le_left _ _)) a ha
  let upper : aZ → ℝ := fun q => (F b ((B b).symm q, L)).2
  let V : Set e8 := {z | -L < z.2 ∧ z.2 < upper z.1}
  change P0.source = U at bgh
  have kxB : P0.target = V := by
    simpa only [hshape, hFa, Diffeomorph.coe_refl, id_eq] using hP0t
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper := by
    simpa only [hshape] using j4
  have huL (q : aZ) : L ≤ upper q := by
    simpa only [hshape] using (hbounds q).2
  have rTb : ContinuousOn P0 U := bgh ▸ rTa.continuousOn
  have dKS (i : ℤ) (hi : i ∈ C.shape.active) {q : aZ} {s : ℝ}
      (hs : s ∈ Ioo (-L) L) : (q, s) ∈ (e i).source := by
    rw [(he i hi).1]
    exact ⟨mem_univ _, hs⟩
  have rTc (i : ℤ) (hi : i ∈ C.shape.active) {x : M}
      (hx : x ∈ (C.b9 i).carrier) :
      ((e i).symm x).2 = ((C.b9 i).dD x).2 := by
    have hxt : x ∈ (e i).target := (he i hi).2.1.symm ▸ hx
    have h := (he i hi).2.2.2.2.1 _ ((e i).map_target hxt)
    rw [(e i).right_inv hxt] at h
    exact h.symm
  have sO (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      S i t = range (fun q : aZ => e i (q, t)) := by
    have hdom (q : aZ) : (q, t) ∈ (C.b9 i).acG := by
      rw [d9.acG, C.aaX i hi]
      exact ⟨mem_univ _, ht⟩
    apply Subset.antisymm
    · rintro _ ⟨q, rfl⟩
      have hx := (C.b9 i).acj (hdom q)
      refine ⟨((e i).symm ((C.b9 i).cO (q, t))).1, ?_⟩
      have hh := rTc i hi hx
      rw [(C.b9 i).aib (hdom q)] at hh
      change ((e i).symm ((C.b9 i).cO (q, t))).2 = t at hh
      change e i (((e i).symm ((C.b9 i).cO (q, t))).1, t) = _
      have hp : (((e i).symm ((C.b9 i).cO (q, t))).1, t) =
          (e i).symm ((C.b9 i).cO (q, t)) := Prod.ext rfl hh.symm
      exact (congrArg (e i) hp).trans
        ((e i).right_inv ((he i hi).2.1.symm ▸ hx))
    · rintro _ ⟨q, rfl⟩
      have hx : e i (q, t) ∈ (C.b9 i).carrier :=
        (he i hi).2.1 ▸ (e i).map_source (dKS i hi ht)
      refine ⟨((C.b9 i).dD (e i (q, t))).1, ?_⟩
      have hh := (he i hi).2.2.2.2.1 (q, t) (dKS i hi ht)
      change ((C.b9 i).dD (e i (q, t))).2 = t at hh
      change (C.b9 i).cO
        (((C.b9 i).dD (e i (q, t))).1, t) = _
      have hp : (((C.b9 i).dD (e i (q, t))).1, t) =
          (C.b9 i).dD (e i (q, t)) := Prod.ext rfl hh.symm
      exact (congrArg (C.b9 i).cO hp).trans
        ((C.b9 i).aif hx)
  have hWa {x : M} (hx : x ∈ N.carrier)
      (ht : (N.dD x).2 < c) : x ∈ W a := by
    have hp : a - 1 ∉ C.shape.active := by
      intro hi
      have h := ((aaD (a - 1)).mp hi).1
      omega
    dsimp only [W]
    rw [if_pos ha, if_neg hp]
    refine ⟨⟨hx, mem_univ _⟩, ?_⟩
    split_ifs with hn
    · rw [kxw a ha c hc]
      refine ⟨hNU a ha hx, ?_⟩
      change H a x < c
      rw [(hH a ha).2.1 x hx]
      exact ht
    · exact mem_univ _
  have rTd {x : M} (hx : x ∈ N.carrier)
      (ht : (N.dD x).2 < c) : P0 x = (e a).symm x := by
    have h := (oA a).1 (hWa hx ht)
    simpa only [hFa, Diffeomorph.coe_refl, id_eq] using h
  have z5 (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-L) c) :
      P0 (e a (q, s)) = (q, s) := by
    have hsc : s ∈ Ioo (-L) L := ⟨hs.1, hs.2.trans hc.2⟩
    have hx : e a (q, s) ∈ N.carrier :=
      (he a ha).2.1 ▸ (e a).map_source (dKS a ha hsc)
    rw [rTd hx (by rw [(he a ha).2.2.2.2.1 _ (dKS a ha hsc)]; exact hs.2),
      (e a).left_inv (dKS a ha hsc)]
  have hWsub (i : ℤ) (hi : i ∈ C.shape.active) : W i ⊆ U := by
    intro x hx
    dsimp only [W] at hx
    rw [if_pos hi] at hx
    exact hNU i hi hx.1.1
  have amu (i : ℤ) (hi : i ∈ C.shape.active) : IsOpen (W i) := by
    dsimp only [W]
    rw [if_pos hi]
    apply IsOpen.inter
    · apply (C.b9 i).rO.inter
      split_ifs with hp
      · exact (ahw (i - 1) hp (23 * L / 32)
          (by constructor <;> linarith)).2.2.2.2.1
      · exact isOpen_univ
    · split_ifs with hn
      · exact (ahw i hi c hc).2.2.2.1
      · exact isOpen_univ
  let beta : aZ → ℝ := fun q => (F b ((B b).symm q, d)).2
  have aam : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ beta :=
    ((F b).contMDiff.comp ((B b).symm.contMDiff.prodMk contMDiff_const)).snd
  have kxC (q : aZ) : beta q < upper q := hmono b _ hd.2
  have dsi (i : ℤ) {z : e8} (hz : z ∈ (e i).source)
      (hw : e i z ∈ W i) : P0 (e i z) = F i z :=
    ((oA i).1 hw).trans (congrArg (F i) ((e i).left_inv hz))
  have nrj : P0 '' S b d = range (fun q : aZ => (q, beta q)) := by
    rw [sO b hb hd]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      refine ⟨B b q, ?_⟩
      change (B b q, beta (B b q)) = P0 (e b (q, d))
      rw [dsi b (dKS b hb hd) ((he b hb).2.2.2.2.2.2 q)]
      apply Prod.ext
      · exact (fO b (q, d)).1.symm
      · simp only [beta, (B b).symm_apply_apply]
    · rintro ⟨q, rfl⟩
      refine ⟨e b ((B b).symm q, d), ⟨(B b).symm q, rfl⟩, ?_⟩
      change P0 (e b ((B b).symm q, d)) = (q, beta q)
      rw [dsi b (dKS b hb hd) ((he b hb).2.2.2.2.2.2 _)]
      exact Prod.ext ((fO b _).1.trans ((B b).apply_symm_apply q)) rfl
  have fSM (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L)
      (f : aZ → ℝ) (hf : Continuous f)
      (r7 : P0 '' S i t = range (fun q : aZ => (q, f q)))
      (hm : ∃ x ∈ U, H i x < t ∧ (P0 x).2 < f (P0 x).1)
      (hp : ∃ x ∈ U, t < H i x ∧ f (P0 x).1 < (P0 x).2) :
      ∀ x ∈ U, (H i x < t ↔ (P0 x).2 < f (P0 x).1) ∧
        (t < H i x ↔ f (P0 x).1 < (P0 x).2) := by
    obtain ⟨_, _, _, _, _, hcn, rTe, _⟩ := ahw i hi t ht
    have oW := rS9 i hi t ht
    have hn := kxw i hi t ht
    have kxD := g1j i hi t ht
    change IsConnected (neg i t) at hcn
    change IsConnected (pos i t) at rTe
    have hzero {x : M} (hx : x ∈ U) : H i x = t ↔ (P0 x).2 = f (P0 x).1 := by
      constructor
      · intro hxt
        have hxS : x ∈ S i t := oW ▸ ⟨hx, hxt⟩
        obtain ⟨q, hq⟩ := r7 ▸ (mem_image_of_mem P0 hxS)
        rw [← hq]
      · intro hxt
        have hxg : P0 x ∈ range (fun q : aZ => (q, f q)) :=
          ⟨(P0 x).1, Prod.ext rfl hxt.symm⟩
        obtain ⟨y, hy, hyx⟩ := r7.symm ▸ hxg
        have hyU : y ∈ U := (oW.symm ▸ hy).1
        have dAt : y = x := P0.injOn (bgh.symm ▸ hyU) (bgh.symm ▸ hx) hyx
        exact dAt ▸ (oW.symm ▸ hy).2
    let G : M → ℝ := fun x => (P0 x).2 - f (P0 x).1
    have hGc : ContinuousOn G U := rTb.snd.sub (hf.comp_continuousOn rTb.fst)
    have hnU : neg i t ⊆ U := hn ▸ inter_subset_left
    have hpU : pos i t ⊆ U := kxD ▸ inter_subset_left
    have hgn : ∀ x ∈ neg i t, G x < 0 := by
      apply hcn.isPreconnected.gt_of_ne (hGc.mono hnU)
      · intro x hx hg
        have heq := (hzero (hnU hx)).mpr (sub_eq_zero.mp hg)
        exact (ne_of_lt (hn ▸ hx).2) heq
      · obtain ⟨x, hx, hxt, hxf⟩ := hm
        exact ⟨x, hn.symm ▸ ⟨hx, hxt⟩, sub_neg.mpr hxf⟩
    have hgp : ∀ x ∈ pos i t, 0 < G x := by
      apply rTe.isPreconnected.lt_of_ne (hGc.mono hpU)
      · intro x hx hg
        have heq := (hzero (hpU hx)).mpr (sub_eq_zero.mp hg)
        exact (ne_of_gt (kxD ▸ hx).2) heq
      · obtain ⟨x, hx, hxt, hxf⟩ := hp
        exact ⟨x, kxD.symm ▸ ⟨hx, hxt⟩, sub_pos.mpr hxf⟩
    intro x hx
    rcases lt_trichotomy (H i x) t with hm' | heq | hp'
    · have hs := sub_neg.mp (hgn x (hn.symm ▸ ⟨hx, hm'⟩))
      exact ⟨iff_of_true hm' hs, iff_of_false (not_lt_of_ge hm'.le) (not_lt_of_ge hs.le)⟩
    · have hs := (hzero hx).mp heq
      simp only [heq, hs, lt_self_iff_false, iff_self, and_self]
    · have hs := sub_pos.mp (hgp x (kxD.symm ▸ ⟨hx, hp'⟩))
      exact ⟨iff_of_false (not_lt_of_ge hp'.le) (not_lt_of_ge hs.le), iff_of_true hp' hs⟩
  have rTf :
      (∃ x ∈ U, H b x < d ∧ (P0 x).2 < beta (P0 x).1) ∧
      (∃ x ∈ U, d < H b x ∧ beta (P0 x).1 < (P0 x).2) := by
    let q := q0 b
    have w8 : ContinuousAt (fun s : ℝ => e b (q, s)) d :=
      ((he b hb).2.2.1.continuousOn.continuousAt
        ((e b).open_source.mem_nhds (dKS b hb hd))).comp
          (continuous_const.prodMk continuous_id).continuousAt
    have iJ : {s : ℝ | e b (q, s) ∈ W b} ∈ nhds d :=
      w8.preimage_mem_nhds ((amu b hb).mem_nhds ((he b hb).2.2.2.2.2.2 q))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
    let v := min r (L / 8) / 2
    have hv : 0 < v := by dsimp only [v]; positivity
    have hvr : v < r := by dsimp only [v]; linarith [min_le_left r (L / 8)]
    have hvL : v < L / 8 := by dsimp only [v]; linarith [min_le_right r (L / 8)]
    have hret (s : ℝ) (hs : s = d - v ∨ s = d + v) :
        s ∈ Ioo (-L) L ∧ e b (q, s) ∈ W b := by
      rcases hs with rfl | rfl
      · refine ⟨by dsimp only [d]; constructor <;> linarith, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      · refine ⟨by dsimp only [d]; constructor <;> linarith, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith
    have hval (s : ℝ) (hs : s = d - v ∨ s = d + v) :
        H b (e b (q, s)) = s ∧ P0 (e b (q, s)) = F b (q, s) := by
      have h := hret s hs
      have hx : e b (q, s) ∈ (C.b9 b).carrier :=
        (he b hb).2.1 ▸ (e b).map_source (dKS b hb h.1)
      refine ⟨((hH b hb).2.1 _ hx).trans ((he b hb).2.2.2.2.1 _ (dKS b hb h.1)), ?_⟩
      exact dsi b (dKS b hb h.1) h.2
    constructor
    · refine ⟨e b (q, d - v), hWsub b hb (hret _ (Or.inl rfl)).2, ?_, ?_⟩
      · rw [(hval _ (Or.inl rfl)).1]; linarith
      · rw [(hval _ (Or.inl rfl)).2, (fO b _).1]
        simpa only [beta, (B b).symm_apply_apply] using hmono b q (show d - v < d by linarith)
    · refine ⟨e b (q, d + v), hWsub b hb (hret _ (Or.inr rfl)).2, ?_, ?_⟩
      · rw [(hval _ (Or.inr rfl)).1]; linarith
      · rw [(hval _ (Or.inr rfl)).2, (fO b _).1]
        simpa only [beta, (B b).symm_apply_apply] using hmono b q (show d < d + v by linarith)
  have hlast := fSM b hb d hd beta aam.continuous nrj
    rTf.1 rTf.2
  let tau : ℝ := 3 * L / 5
  have kB : tau ∈ Ioo (-L) c := by dsimp only [tau, c]; constructor <;> linarith
  have adh1 : P0 '' S a tau = range (fun q : aZ => (q, tau)) := by
    rw [sO a ha ⟨kB.1, kB.2.trans hc.2⟩]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, (z5 q kB).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨e a (q, tau), ⟨q, rfl⟩, z5 q kB⟩
  have rTg :
      (∃ x ∈ U, H a x < tau ∧ (P0 x).2 < tau) ∧
      (∃ x ∈ U, tau < H a x ∧ tau < (P0 x).2) := by
    have hval (s : ℝ) (hs : s ∈ Ioo (-L) c) :
        e a (q0 a, s) ∈ U ∧ H a (e a (q0 a, s)) = s := by
      have hx : e a (q0 a, s) ∈ N.carrier :=
        (he a ha).2.1 ▸ (e a).map_source (dKS a ha ⟨hs.1, hs.2.trans hc.2⟩)
      exact ⟨hNU a ha hx, ((hH a ha).2.1 _ hx).trans
        ((he a ha).2.2.2.2.1 _ (dKS a ha ⟨hs.1, hs.2.trans hc.2⟩))⟩
    have hz : (0 : ℝ) ∈ Ioo (-L) c := by dsimp only [c]; constructor <;> linarith
    have hv : (tau + c) / 2 ∈ Ioo (-L) c := by constructor <;> linarith [kB.1, kB.2]
    constructor
    · refine ⟨e a (q0 a, 0), (hval 0 hz).1, ?_, ?_⟩
      · rw [(hval 0 hz).2]; dsimp only [tau]; positivity
      · rw [z5 _ hz]; dsimp only [tau]; positivity
    · refine ⟨e a (q0 a, (tau + c) / 2), (hval _ hv).1, ?_, ?_⟩
      · rw [(hval _ hv).2]; linarith [kB.2]
      · rw [z5 _ hv]; dsimp only; linarith [kB.2]
  have adh2 := fSM a ha tau ⟨kB.1, kB.2.trans hc.2⟩
    (fun _ => tau) continuous_const adh1 rTg.1 rTg.2
  have ggH (q : aZ) : L / 2 < beta q := by
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hf : F b = Diffeomorph.refl ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 ∞ :=
        heq ▸ hFa
      simp only [beta, hf, Diffeomorph.coe_refl, id_eq]
      dsimp only [d]
      linarith
    · obtain ⟨x, hxS, hpx⟩ := nrj.symm ▸
        (show (q, beta q) ∈ range (fun r : aZ => (r, beta r)) from ⟨q, rfl⟩)
      obtain ⟨oW, _, _, _, _, _, _, _, _, hclosed, _⟩ := ahw b hb d hd
      have hxH : x ∈ U ∩ (H b) ⁻¹' {d} := oW.symm ▸ hxS
      have an3 : x ∈ U ∩ closure (pos b d) := hclosed.symm ▸ ⟨hxH.1, hxH.2.ge⟩
      have hxpos := (horder a ha b hb hlt tau
        (by dsimp only [tau]; constructor <;> linarith) d
        (by dsimp only [d]; constructor <;> linarith)).2 an3
      have hxt : tau < H a x := ((ahw a ha tau ⟨kB.1, kB.2.trans hc.2⟩).2.2.1 ▸ hxpos).2
      have ht := ((adh2 x hxH.1).2.mp hxt)
      rw [hpx] at ht
      dsimp only [tau] at ht
      linarith
  let Sp := S b d
  let a27 : Set M := connectedComponentIn (U \ Sp)
    ((C.b9 b).cO (q0 b, 7 * L / 8))
  have nrk : a27 = pos b d := by
    have ht : (d + L) / 2 = 7 * L / 8 := by dsimp only [d]; ring
    dsimp only [a27, pos, Sp]
    rw [ht]
  have kns : P0 '' a27 = {z : e8 |
      beta z.1 < z.2 ∧ z.2 < upper z.1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxH : x ∈ U ∩ (H b) ⁻¹' Ioi d := g1j b hb d hd ▸ (nrk ▸ hx)
      exact ⟨(hlast x hxH.1).2.mp hxH.2,
        (kxB ▸ P0.map_source (bgh.symm ▸ hxH.1)).2⟩
    · intro hz
      change beta z.1 < z.2 ∧ z.2 < upper z.1 at hz
      have hzV : z ∈ P0.target := kxB.symm ▸
        ⟨by linarith [ggH z.1, hz.1], hz.2⟩
      have hxU : P0.symm z ∈ U := bgh ▸ P0.map_target hzV
      refine ⟨P0.symm z, ?_, P0.right_inv hzV⟩
      rw [nrk, g1j b hb d hd]
      refine ⟨hxU, (hlast _ hxU).2.mpr ?_⟩
      rw [P0.right_inv hzV]
      exact hz.1
  obtain ⟨A, hAs, hAt, cQa, cJ3, _, _, bK8, jEw, rTh⟩ :=
    N.adh3 (e a)
      (by rw [(he a ha).1, d9.acG, hNe])
      (he a ha).2.1 (he a ha).2.2.1 (he a ha).2.2.2.1
      (he a ha).2.2.2.2.1 (he a ha).2.2.2.2.2.1
  simp only [hNe] at hAs hAt cQa cJ3 bK8 jEw rTh
  let P := P0.trans A
  have fJM : V ⊆ univ ×ˢ Ioi (-L) := fun _ hz => ⟨mem_univ _, hz.1⟩
  have hPs : P.source = U := by
    change P0.source ∩ P0 ⁻¹' A.source = U
    apply Subset.antisymm
    · exact fun _ hx => bgh ▸ hx.1
    · intro x hx
      exact ⟨bgh.symm ▸ hx, hAs.symm ▸ fJM
        (kxB ▸ P0.map_source (bgh.symm ▸ hx))⟩
  have hPt : P.target = V := by
    change A.target ∩ A.symm ⁻¹' P0.target = V
    rw [hAt, kxB]
    exact (rTh upper huL).2.2.2
  have dzi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ P P.source :=
    cQa.comp (rTa.mono inter_subset_left) (fun x hx => hAs ▸ hx.2)
  have czK : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ P.symm P.target :=
    adh0.comp (cJ3.mono (fun x hx => hAt ▸ hx.1)) (fun _ hx => hx.2)
  have nW (z : e8) (hz : z ∈ N.acG)
      (hs : z.2 ≤ -(3 * L / 4)) :
      P (N.cO z) = z ∧ P.symm z = N.cO z := by
    have hzL : z.2 ∈ Ioo (-L) L := by simpa only [hNe] using hz.2
    have hx := N.acj hz
    have ht : (N.dD (N.cO z)).2 < c := by
      rw [N.aib hz]
      dsimp only [c]
      linarith
    have hw : (e a).symm (N.cO z) ∈ N.acG := by
      rw [d9.acG, hNe, ← (he a ha).1]
      exact (e a).map_target ((he a ha).2.1.symm ▸ hx)
    have hws : ((e a).symm (N.cO z)).2 ≤ -(3 * L / 4) := by
      rw [rTc a ha hx, N.aib hz]
      exact hs
    have yI : P (N.cO z) = z := by
      change A (P0 (N.cO z)) = z
      rw [rTd hx ht, (bK8 _ hw hws).1,
        (e a).right_inv ((he a ha).2.1.symm ▸ hx), N.aib hz]
    refine ⟨yI, ?_⟩
    calc
      P.symm z = P.symm (P (N.cO z)) := congrArg P.symm yI.symm
      _ = N.cO z := P.left_inv (hPs.symm ▸ hNU a ha hx)
  have g1l {z : e8} (hz : beta z.1 ≤ z.2)
      (hzV : z ∈ V) : A z = z :=
    (jEw z (fJM hzV) (by linarith [ggH z.1])).1
  have nrl : P '' Sp = range (fun q : aZ => (q, beta q)) := by
    change (A ∘ P0) '' Sp = _
    rw [image_comp, nrj]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      have heq := g1l (z := (q, beta q)) le_rfl
        ⟨by linarith [ggH q], kxC q⟩
      exact ⟨q, heq.symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, beta q), ⟨q, rfl⟩,
        g1l le_rfl ⟨by linarith [ggH q], kxC q⟩⟩
  have rTi : P '' a27 = {z : e8 |
      beta z.1 < z.2 ∧ z.2 < upper z.1} := by
    change (A ∘ P0) '' a27 = _
    rw [image_comp, kns]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [g1l hw.1.le ⟨by linarith [ggH w.1, hw.1], hw.2⟩]
    · intro hz
      exact ⟨z, hz, g1l hz.1.le ⟨by linarith [ggH z.1, hz.1], hz.2⟩⟩
  refine ⟨P, upper, beta, hu, aam, fun q => ⟨huL q, ggH q, kxC q⟩,
    hPs, hPt, dzi, czK, nW, nrl, rTi, ?_⟩
  intro h hh hbound
  let Sm : Set M := range (fun q => N.cO (q, h q))
  let Dm : Set e8 := {z | -L < z.2 ∧ z.2 < h z.1}
  let Gm : Set M := N.cO '' Dm
  let K : Set M := U \ (Gm ∪ a27)
  let D : Set e8 := {z | h z.1 ≤ z.2 ∧ z.2 ≤ beta z.1}
  obtain ⟨_, _, _, _, _, _, hKcompact, _, _, cN5, aUt, _⟩ :=
    cut C hshape (hepsilon.trans ((min_le_right _ _).trans (min_le_right _ _))) h hh hbound
  have hdom {z : e8} (hlo : -L < z.2) (hhi : z.2 ≤ h z.1) :
      z ∈ N.acG ∧ z.2 ≤ -(3 * L / 4) := by
    refine ⟨?_, by linarith [(hbound z.1).2]⟩
    rw [d9.acG, hNe]
    exact ⟨mem_univ _, hlo, by linarith [(hbound z.1).2]⟩
  have nrm : P '' Sm = range (fun q : aZ => (q, h q)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      have hdq := hdom (z := (q, h q)) (by linarith [(hbound q).1]) le_rfl
      exact ⟨q, (nW _ hdq.1 hdq.2).1.symm⟩
    · rintro ⟨q, rfl⟩
      have hdq := hdom (z := (q, h q)) (by linarith [(hbound q).1]) le_rfl
      exact ⟨N.cO (q, h q), ⟨q, rfl⟩, (nW _ hdq.1 hdq.2).1⟩
  have a15 : P '' Gm = Dm := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hdw := hdom hw.1 hw.2.le
      rwa [(nW _ hdw.1 hdw.2).1]
    · intro hz
      have hdz := hdom hz.1 hz.2.le
      exact ⟨N.cO z, ⟨z, hz, rfl⟩, (nW _ hdz.1 hdz.2).1⟩
  have hDU : D ⊆ P.target := by
    intro z hz
    rw [hPt]
    exact ⟨by linarith [hz.1, (hbound z.1).1], hz.2.trans_lt (kxC z.1)⟩
  have cgl : Gm ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hNU a ha (N.acj (hdom hz.1 hz.2.le).1)
  have aFO : a27 ⊆ U := by
    rw [nrk, g1j b hb d hd]
    exact inter_subset_left
  have adh4 : Sm ⊆ U := by
    rintro _ ⟨q, rfl⟩
    exact hNU a ha (N.acj
      (hdom (z := (q, h q)) (by linarith [(hbound q).1]) le_rfl).1)
  have adh5 : Sp ⊆ U := by
    intro x hx
    change x ∈ S b d at hx
    exact ((rS9 b hb d hd).symm ▸ hx).1
  have kxE (T : Set M) (hT : T ⊆ U) {x : M} (hx : x ∈ U) :
      P x ∈ P '' T ↔ x ∈ T := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (P.injOn (hPs.symm ▸ hT hy) (hPs.symm ▸ hx) hyx) ▸ hy
    · exact mem_image_of_mem P
  have geV {x : M} (hx : x ∈ U) : x ∈ K ↔ P x ∈ D := by
    have hg := kxE Gm cgl hx
    have hp := kxE a27 aFO hx
    rw [a15] at hg
    rw [rTi] at hp
    have hv : P x ∈ V := hPt ▸ P.map_source (hPs.symm ▸ hx)
    change (x ∈ U ∧ ¬ (x ∈ Gm ∨ x ∈ a27)) ↔ _
    rw [← hg, ← hp]
    change (x ∈ U ∧ ¬ ((-L < (P x).2 ∧ (P x).2 < h (P x).1) ∨
      (beta (P x).1 < (P x).2 ∧ (P x).2 < upper (P x).1))) ↔
        (h (P x).1 ≤ (P x).2 ∧ (P x).2 ≤ beta (P x).1)
    constructor
    · rintro ⟨_, hn⟩
      exact ⟨le_of_not_gt (fun hlt => hn (Or.inl ⟨hv.1, hlt⟩)),
        le_of_not_gt (fun hlt => hn (Or.inr ⟨hlt, hv.2⟩))⟩
    · rintro ⟨hl, hu'⟩
      exact ⟨hx, fun hbad => hbad.elim (fun hm => (not_lt_of_ge hl) hm.2)
        (fun hp' => (not_lt_of_ge hu') hp'.1)⟩
  have bn3 : P '' K = D := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (geV hx.1).mp hx
    · intro hz
      have hxU : P.symm z ∈ U := hPs ▸ P.map_target (hDU hz)
      exact ⟨P.symm z, (geV hxU).mpr (by rwa [P.right_inv (hDU hz)]),
        P.right_inv (hDU hz)⟩
  have aHl : P.source ∩ P ⁻¹' D = K := by
    ext x
    rw [hPs]
    exact ⟨fun hx => (geV hx.1).mpr hx.2, fun hx => ⟨hx.1, (geV hx.1).mp hx⟩⟩
  have adh6 : P.symm '' D = K := by
    rw [← bn3]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [P.left_inv (hPs.symm ▸ hy.1)]
    · intro hx
      exact ⟨P x, ⟨x, hx, rfl⟩, P.left_inv (hPs.symm ▸ hx.1)⟩
  refine ⟨hKcompact, aUt, nrm, a15, hDU, bn3, aHl, adh6, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ K \ (Sm ∪ Sp) := cN5 ▸ hx
    have hD := (geV hx'.1.1).mp hx'.1
    have hm : (P x).2 ≠ h (P x).1 := by
      intro heq
      apply hx'.2
      left
      apply (kxE Sm adh4 hx'.1.1).mp
      rw [nrm]
      exact ⟨(P x).1, Prod.ext rfl heq.symm⟩
    have hp : (P x).2 ≠ beta (P x).1 := by
      intro heq
      apply hx'.2
      right
      apply (kxE Sp adh5 hx'.1.1).mp
      rw [nrl]
      exact ⟨(P x).1, Prod.ext rfl heq.symm⟩
    exact ⟨lt_of_le_of_ne hD.1 (Ne.symm hm), lt_of_le_of_ne hD.2 hp⟩
  · intro hz
    have hzD : z ∈ D := ⟨hz.1.le, hz.2.le⟩
    obtain ⟨x, hx, hpx⟩ := bn3.symm ▸ hzD
    refine ⟨x, ?_, hpx⟩
    rw [cN5]
    refine ⟨hx, ?_⟩
    intro hbad
    rcases hbad with hm | hp
    · obtain ⟨q, hq⟩ := nrm ▸ mem_image_of_mem P hm
      rw [hpx] at hq
      rw [← hq] at hz
      exact (lt_irrefl _ hz.1)
    · obtain ⟨q, hq⟩ := nrl ▸ mem_image_of_mem P hp
      rw [hpx] at hq
      rw [← hq] at hz
      exact (lt_irrefl _ hz.2)
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.adh7 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      H.X = Set.univ →
      ∀ (N : d9 g), N ∈ H.vP →
        let L := H.epsilon⁻¹
        ∀ (q : aZ)
          (γ : Path (N.cO (q, -L / 2))
            (N.cO (q, L / 2))),
          (∀ t, γ t ∉ N.lK) →
          let K : Set M := Set.range γ ∪ {N.center}
          ∃ (b : ℕ) (C : aaz g H.epsilon)
            (R : d9 g),
            let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
            C.shape = ae6.finite 0 (b : ℤ) ∧
            C.axq = H.vP ∧ C.b9 0 = N ∧
            (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
              closure ((C.b9 i).region (L / 2) L) ⊆
                  (C.b9 (i + 1)).carrier ∧
                closure ((C.b9 (i + 1)).region (-L) (-L / 2)) ⊆
                  (C.b9 i).carrier) ∧
            (∀ i ∈ C.shape.active, (C.b9 i).center ∈ K) ∧
            (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
              i < j → (C.b9 j).center ∉ (C.b9 i).carrier) ∧
            (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
              (C.b9 (i + 1)).center ∈
                closure ((C.b9 i).region 0 L)) ∧
            R ∈ H.vP ∧ R.epsilon = H.epsilon ∧
            R.center ∈ Set.range γ ∧ R.center ∈ frontier U ∧
            R.center ∉ U ∧
            R.center ∈ closure ((C.b9 (b : ℤ)).region 0 L) ∧
            (∀ c ∈ Set.Ioo (-L) 0,
              ¬ Disjoint R.carrier (N.region (-L) c)) := by
  obtain ⟨ec, hcpos, dnB, hcount⟩ :=
    axp.adgB.{u}
  obtain ⟨ee, aqp, _, bLA⟩ :=
    aaz.kwl.{u}
  refine ⟨min ec ee, lt_min hcpos aqp, (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g H cQ oL N hN
  dsimp only
  intro q γ hγ
  classical
  let L : ℝ := H.epsilon⁻¹
  let K : Set M := Set.range γ ∪ {N.center}
  let U (C : aaz g H.epsilon) : Set M :=
    ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let Good (n : ℕ) (C : aaz g H.epsilon) : Prop :=
    C.shape = ae6.finite 0 (n : ℤ) ∧
      C.axq = H.vP ∧ C.b9 0 = N ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        closure ((C.b9 i).region (L / 2) L) ⊆
            (C.b9 (i + 1)).carrier ∧
          closure ((C.b9 (i + 1)).region (-L) (-L / 2)) ⊆
            (C.b9 i).carrier) ∧
      (∀ i ∈ C.shape.active, (C.b9 i).center ∈ K) ∧
      (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
        i < j → (C.b9 j).center ∉ (C.b9 i).carrier) ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        (C.b9 (i + 1)).center ∈ closure ((C.b9 i).region 0 L))
  have hK : IsCompact K :=
    (isCompact_range γ.continuous).union isCompact_singleton
  have hKX : K ⊆ H.X := by
    intro x _
    rw [oL]
    exact mem_univ x
  obtain ⟨B, hB⟩ := hcount H (cQ.trans (min_le_left _ _)) K hK hKX
  by_contra hnot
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
  have aqD : ∃ C, Good 0 C := by
    refine ⟨C0, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro _ hi hi1
      exact (af9 hi hi1).elim
    · intro _ _
      exact Or.inr rfl
    · intro i hi j hj hij
      change 0 ≤ i ∧ i ≤ 0 at hi
      change 0 ≤ j ∧ j ≤ 0 at hj
      omega
    · intro _ hi hi1
      exact (af9 hi hi1).elim
  have hnext (n : ℕ) (C : aaz g H.epsilon) (adX : Good n C) :
      ∃ D, Good (n + 1) D := by
    rcases adX with ⟨hshape, hsource, hstart, aG2, akf,
      ddr, bcq⟩
    have aaD (i : ℤ) : i ∈ C.shape.active ↔ 0 ≤ i ∧ i ≤ (n : ℤ) := by
      rw [hshape]
      rfl
    have rTj : (n : ℤ) ∈ C.shape.active :=
      (aaD _).mpr ⟨by omega, le_rfl⟩
    have adh8 : (0 : ℤ) ∈ C.shape.active :=
      (aaD _).mpr ⟨le_rfl, by omega⟩
    let γC : Path ((C.b9 0).cO (q, -L / 2))
        ((C.b9 0).cO (q, L / 2)) :=
      γ.cast (by rw [hstart]) (by rw [hstart])
    have hγC : ∀ t, γC t ∉ (C.b9 0).lK := by
      intro t
      change γ t ∉ (C.b9 0).lK
      rw [hstart]
      exact hγ t
    obtain ⟨N', rTl, rTm, abf, afW, hout, mo⟩ :=
      H.adhv oL C hshape
        hsource aG2 q γC hγC
    change N'.center ∈ Set.range γ at abf
    change N'.center ∈ frontier (U C) at afW
    change N'.center ∉ U C at hout
    change N'.center ∈ closure ((C.b9 (n : ℤ)).region 0 L) at mo
    rcases bLA C hshape (cQ.trans (min_le_right _ _)) N' rTl
        rTm mo hout with h8L | aqe
    · obtain ⟨S, D, _, aap, cRy, bkJ, bS5, adh9,
        adia⟩ := h8L
      have hSc : S.center = N'.center := aap.2.2.1
      have dBN (i : ℤ) :
          i ∈ D.shape.active ↔ 0 ≤ i ∧ i ≤ (n : ℤ) + 1 := by
        rw [cRy]
        rfl
      have cAD : D.b9 ((n : ℤ) + 1) = S := by
        rw [bS5, Function.update_self]
      have bIP (i : ℤ) (hi : i ∈ C.shape.active) : D.b9 i = C.b9 i := by
        have gx6 : i ≤ (n : ℤ) := ((aaD i).mp hi).2
        have hine : i ≠ (n : ℤ) + 1 := by omega
        rw [bS5, Function.update_of_ne hine]
      have gx2 : ∀ i ∈ D.shape.active, (D.b9 i).center ∈ K := by
        intro i hi
        obtain ⟨c3J, f2I⟩ := (dBN i).mp hi
        by_cases dKI : i = (n : ℤ) + 1
        · rw [dKI, cAD, hSc]
          exact Or.inl abf
        · have bZg : i ∈ C.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          rw [bIP i bZg]
          exact akf i bZg
      have adib : ∀ i ∈ D.shape.active, ∀ j ∈ D.shape.active,
          i < j → (D.b9 j).center ∉ (D.b9 i).carrier := by
        intro i hi j hj hij
        obtain ⟨c3J, f2I⟩ := (dBN i).mp hi
        obtain ⟨cku, cGq⟩ := (dBN j).mp hj
        by_cases e88 : j = (n : ℤ) + 1
        · have bZg : i ∈ C.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          rw [e88, cAD, hSc, bIP i bZg]
          intro hx
          exact hout (mem_iUnion₂.mpr ⟨i, bZg, hx⟩)
        · have bZg : i ∈ C.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          have djN : j ∈ C.shape.active := (aaD j).mpr ⟨cku, by omega⟩
          rw [bIP i bZg, bIP j djN]
          exact ddr i bZg j djN hij
      have fN7 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          closure ((D.b9 i).region (L / 2) L) ⊆
              (D.b9 (i + 1)).carrier ∧
            closure ((D.b9 (i + 1)).region (-L) (-L / 2)) ⊆
              (D.b9 i).carrier := by
        intro i hi hi1
        have c3J := ((dBN i).mp hi).1
        have rO5 := ((dBN (i + 1)).mp hi1).2
        by_cases hin : i = (n : ℤ)
        · rw [hin, bIP (n : ℤ) rTj, cAD]
          exact ⟨adh9, adia⟩
        · have bZg : i ∈ C.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          have i6X : i + 1 ∈ C.shape.active :=
            (aaD (i + 1)).mpr ⟨by omega, by omega⟩
          rw [bIP i bZg, bIP (i + 1) i6X]
          exact aG2 i bZg i6X
      have gx3 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 L) := by
        intro i hi hi1
        have c3J := ((dBN i).mp hi).1
        have rO5 := ((dBN (i + 1)).mp hi1).2
        by_cases hin : i = (n : ℤ)
        · rw [hin, bIP (n : ℤ) rTj, cAD, hSc]
          exact mo
        · have bZg : i ∈ C.shape.active := (aaD i).mpr ⟨c3J, by omega⟩
          have i6X : i + 1 ∈ C.shape.active :=
            (aaD (i + 1)).mpr ⟨by omega, by omega⟩
          rw [bIP i bZg, bIP (i + 1) i6X]
          exact bcq i bZg i6X
      refine ⟨D, ?_, bkJ.trans hsource, (bIP 0 adh8).trans hstart,
        fN7, gx2, adib, gx3⟩
      simpa only [Int.natCast_add_one] using cRy
    · exfalso
      apply hnot
      refine ⟨n, C, N', hshape, hsource, hstart, aG2, akf,
        ddr, bcq, ?_, rTm, abf, afW, hout, mo, ?_⟩
      · simpa only [hsource] using rTl
      · simpa only [hstart] using aqe
  have chL : ∀ n : ℕ, ∃ C, Good n C := by
    intro n
    induction n with
    | zero => exact aqD
    | succ n ih =>
      obtain ⟨C, hC⟩ := ih
      exact hnext n C hC
  obtain ⟨C, hC⟩ := chL B
  rcases hC with ⟨hshape, _hsource, _hstart, _hquarters, akf,
    ddr, _hincidence⟩
  let F : Fin (B + 1) → d9 g := fun i => C.b9 (i.val : ℤ)
  have aaD (i : Fin (B + 1)) : (i.val : ℤ) ∈ C.shape.active := by
    rw [hshape]
    change 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ (B : ℤ)
    have hi := i.isLt
    constructor <;> omega
  have nnC (i : Fin (B + 1)) : (F i).epsilon = H.epsilon :=
    C.aaX (i.val : ℤ) (aaD i)
  have adid (i : Fin (B + 1)) : (F i).center ∈ K :=
    akf (i.val : ℤ) (aaD i)
  have adie (i j : Fin (B + 1)) (hij : i < j) :
      (F j).center ∉ (F i).carrier := by
    exact ddr (i.val : ℤ) (aaD i) (j.val : ℤ) (aaD j)
      (Int.ofNat_lt.mpr (show i.val < j.val from hij))
  have hbound : B + 1 ≤ B := hB (B + 1) F nnC adid adie
  omega
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem aaz.ac8h :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
      ∀ (N' : d9 g), N' ∈ C.axq →
      N'.epsilon = epsilon →
      N'.center ∈ closure ((C.b9 a).region (-epsilon⁻¹) 0) →
      N'.center ∉ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      (∃ (R : d9 g) (D : aaz g epsilon),
        (R = N' ∨ R = N'.reverse) ∧ R.btt N' ∧
        D.shape = ae6.finite (a - 1) b ∧
        D.axq = C.axq ∧
        D.b9 = Function.update C.b9 (a - 1) R ∧
        closure (R.region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
          (C.b9 a).carrier ∧
        closure ((C.b9 a).region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆
          R.carrier) ∨
      (∀ c ∈ Ioo (0 : ℝ) epsilon⁻¹,
        ¬ Disjoint N'.carrier ((C.b9 b).region c epsilon⁻¹)) := by
  classical
  obtain ⟨ee, aqp, cgi, hext⟩ :=
    aaz.kwl.{u}
  obtain ⟨et, htpos, _, aeF⟩ :=
    d9.i6K.{u}
  obtain ⟨el, bsA, _, jG⟩ := d9.rTt.{u}
  obtain ⟨es, agR, _, jg⟩ :=
    d9.b1i.{u} (α := (1 / 1000 : ℝ))
      (by norm_num)
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  have hden : 0 < 1000 * (B0 + 1) := by positivity
  refine ⟨min ee (min et (min el (min es
    (min (1 / 1000) (1 / (1000 * (B0 + 1))))))),
    lt_min aqp (lt_min htpos (lt_min bsA (lt_min agR
      (lt_min (by norm_num) (div_pos zero_lt_one hden))))),
    (min_le_left _ _).trans cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape he N' hsource fzR hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : Bundle.RiemannianBundle (Qh (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcomm (x y : M) : g.edist x y = g.edist y x := Manifold.riemannianEDist_comm
  rcases le_min_iff.mp he with ⟨hee, hrest⟩
  rcases le_min_iff.mp hrest with ⟨het, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hel, hrest⟩
  rcases le_min_iff.mp hrest with ⟨hes, hrest⟩
  rcases le_min_iff.mp hrest with ⟨eET, i6Y⟩
  let L : ℝ := epsilon⁻¹
  let A := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let W : Set M := U ∪ N'.carrier
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have heA : A.epsilon = epsilon := C.aaX a ha
  have heB : B.epsilon = epsilon := C.aaX b hb
  have iDK : 0 < epsilon := heA ▸ A.epsilon_pos
  have hL : 0 < L := inv_pos.mpr iDK
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hUW : U ⊆ W := subset_union_left
  have nro : N'.carrier ⊆ W := subset_union_right
  have hNW (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ W :=
    (hNU i hi).trans hUW
  have cFv : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  change N'.center ∈ closure (A.region (-L) 0) at hy
  change N'.center ∉ U at aoF
  by_cases aqe : ∀ c ∈ Ioo (0 : ℝ) L, ¬ Disjoint N'.carrier (B.region c L)
  · exact Or.inr aqe
  push Not at aqe
  obtain ⟨c, hc, j8⟩ := aqe
  let G : M → ℝ := fun x => if x ∈ B.carrier then (B.dD x).2 else -L
  have aWl (x : M) (hx : x ∈ B.carrier) : G x = (B.dD x).2 := by
    simp only [G, if_pos hx]
  have anQ (x : M) (hx : x ∉ B.carrier) : G x = -L := by
    simp only [G, if_neg hx]
  have hGU : Qi G U := by
    let P : ℤ → Prop := fun i => ∃ F : M → ℝ,
      Qi F U ∧
      (∀ x ∈ (C.b9 i).carrier, F x = ((C.b9 i).dD x).2) ∧
      (∀ x ∈ U, x ∉ (C.b9 i).carrier → F x = -L ∨ F x = L) ∧
      (∀ x ∈ ⋃ k ∈ Icc a i, (C.b9 k).carrier,
        x ∉ (C.b9 i).carrier → F x = -L)
    have hbase : P a := by
      refine ⟨fun x => if x ∈ A.carrier then (A.dD x).2 else L,
        (C.eFl hshape).1, ?_, ?_, ?_⟩
      · intro x hx
        exact if_pos hx
      · intro x _ hx
        exact Or.inr (if_neg hx)
      · intro x hx atQ
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        have hka : k = a := le_antisymm hk.2 hk.1
        exact False.elim (atQ (by simpa only [hka] using hxk))
    have hstep (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
        (hPi : P i) : P (i + 1) := by
      obtain ⟨F, hFc, aL7, ayo, edU⟩ := hPi
      let ekQ : M → ℝ := fun x => if x ∈ (C.b9 (i + 1)).carrier then
        ((C.b9 (i + 1)).dD x).2
        else if F x < 3 * L / 4 then -L else L
      have adx := aeF (C.b9 i) (C.b9 (i + 1))
        (by rw [C.aaX i hi]; exact het)
        ((C.aaX (i + 1) hn).trans (C.aaX i hi).symm)
      simp only [C.aaX i hi] at adx
      refine ⟨ekQ, adx (C.aBY i hi hn).1
        (C.aGi i hi hn) U (hNU i hi) (hNU (i + 1) hn)
        F hFc aL7 ayo, ?_, ?_, ?_⟩
      · intro x hx
        simp only [ekQ, if_pos hx]
      · intro x _ hx
        by_cases ht : F x < 3 * L / 4
        · exact Or.inl (by simp only [ekQ, if_neg hx, if_pos ht])
        · exact Or.inr (by simp only [ekQ, if_neg hx, if_neg ht])
      · intro x hx atQ
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        have cIE : k ≠ i + 1 := by
          intro hki
          exact atQ (by simpa only [hki] using hxk)
        have hki : k ≤ i := by have h := hk.2; omega
        have nqI : x ∈ ⋃ k ∈ Icc a i, (C.b9 k).carrier :=
          mem_iUnion₂.mpr ⟨k, ⟨hk.1, hki⟩, hxk⟩
        have hbelow : F x < 3 * L / 4 := by
          by_cases ajL : x ∈ (C.b9 i).carrier
          · have beQ : ((C.b9 i).dD x).2 < L := by
              simpa only [C.aaX i hi] using
                ((C.b9 i).aa3 x ajL).2.2
            have kF : ((C.b9 i).dD x).2 ≤ L / 2 := by
              by_contra h
              exact atQ ((C.aBY i hi hn).1
                ⟨ajL, lt_of_not_ge h, beQ⟩)
            rw [aL7 x ajL]
            linarith only [kF, hL]
          · rw [edU x nqI ajL]
            linarith only [hL]
        simp only [ekQ, if_neg atQ, if_pos hbelow]
    have g1m (i : ℤ) (hi : i ∈ C.shape.active) : P i := by
      refine Int.leInduction (m := a) (motive := fun k _ => k ≤ b → P k)
        (fun _ => hbase) ?_ i ((aaD i).mp hi).1 ((aaD i).mp hi).2
      intro k hak ih hkb
      exact hstep k ((aaD k).mpr ⟨hak, by omega⟩)
        ((aaD (k + 1)).mpr ⟨by omega, hkb⟩) (ih (by omega))
    obtain ⟨F, hFc, aL7, _, edU⟩ := g1m b hb
    apply hFc.congr
    intro x hx
    by_cases hxB : x ∈ B.carrier
    · rw [aWl x hxB]
      exact (aL7 x hxB).symm
    · rw [anQ x hxB]
      apply (edU x ?_ hxB).symm
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, (aaD i).mp hi, hxi⟩
  have a1t (x : M) : -L ≤ G x := by
    by_cases hxB : x ∈ B.carrier
    · rw [aWl x hxB]
      simpa only [heB] using (B.aa3 x hxB).2.1.le
    · rw [anQ x hxB]
  have hGW : Qi G W := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    by_cases hxU : x ∈ U
    · exact hGU.continuousAt (cFv.mem_nhds hxU)
    have kxF : x ∈ N'.carrier := hx.resolve_left hxU
    have hxB : x ∉ B.carrier := fun h => hxU (hNU b hb h)
    change Filter.Tendsto G (nhds x) (nhds (G x))
    rw [anQ x hxB]
    apply tendsto_order.mpr
    constructor
    · intro d hd
      exact Filter.Eventually.of_forall fun z => hd.trans_le (a1t z)
    · intro d hd
      let K := B.cO '' (univ ×ˢ Icc d c)
      have aB9 : IsClosed K :=
        (B.aOz (by rw [heB]; exact hd)
          (by rw [heB]; exact hc.2)).isClosed
      have hKsub : K ⊆ B.carrier := by
        rintro z ⟨w, hw, rfl⟩
        apply B.acj
        refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [heB]
        · exact hd.trans_le hw.2.1
        · exact hw.2.2.trans_lt hc.2
      have hxK : x ∉ K := fun h => hxB (hKsub h)
      filter_upwards [(N'.rO.inter aB9.isOpen_compl).mem_nhds
        ⟨kxF, hxK⟩] with z hz
      by_cases hzB : z ∈ B.carrier
      · rw [aWl z hzB]
        have hzc : (B.dD z).2 ≤ c := by
          by_contra h
          have hh := (B.aa3 z hzB).2.2
          rw [heB] at hh
          exact Set.disjoint_left.mp j8 hz.1 ⟨hzB, lt_of_not_ge h, hh⟩
        by_contra h
        exact hz.2 ⟨B.dD z, ⟨mem_univ _, le_of_not_gt h, hzc⟩,
          B.an7 hzB⟩
      · rw [anQ z hzB]
        exact hd
  let P : ℤ → Prop := fun i => ∃ F : M → ℝ,
    Qi F W ∧
    (∀ x ∈ (C.b9 i).carrier, F x = ((C.b9 i).dD x).2) ∧
    (∀ x ∈ W, x ∉ (C.b9 i).carrier → F x = -L ∨ F x = L) ∧
    (∀ x ∈ ⋃ k ∈ Icc i b, (C.b9 k).carrier,
      x ∉ (C.b9 i).carrier → F x = L) ∧
    (∀ x ∈ W, x ∉ U → F x = -L)
  have hbase : P b := by
    refine ⟨G, hGW, aWl, ?_, ?_, ?_⟩
    · intro x _ hx
      exact Or.inl (anQ x hx)
    · intro x hx atQ
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      have hkb : k = b := le_antisymm hk.2 hk.1
      exact False.elim (atQ (by simpa only [hkb] using hxk))
    · intro x _ hx
      exact anQ x (fun h => hx (hNU b hb h))
  have wL (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
      (hPn : P (i + 1)) : P i := by
    obtain ⟨F, hFc, aL7, ayo, nrp, dsw⟩ := hPn
    have hei : (C.b9 i).reverse.epsilon = epsilon := C.aaX i hi
    have hen : (C.b9 (i + 1)).reverse.epsilon = epsilon := C.aaX (i + 1) hn
    have aiw : (C.b9 (i + 1)).reverse.region (L / 2) L ⊆
        (C.b9 i).reverse.carrier := by
      intro x hx
      apply (C.aBY i hi hn).2
      change x ∈ (C.b9 (i + 1)).carrier ∧
        -L < ((C.b9 (i + 1)).dD x).2 ∧
          ((C.b9 (i + 1)).dD x).2 < -L / 2
      change x ∈ (C.b9 (i + 1)).carrier ∧
        L / 2 < -((C.b9 (i + 1)).dD x).2 ∧
          -((C.b9 (i + 1)).dD x).2 < L at hx
      exact ⟨hx.1, by linarith only [hx.2.2], by linarith only [hx.2.1]⟩
    have adq : (C.b9 (i + 1)).reverse.carrier ∩ (C.b9 i).reverse.carrier ⊆
        (C.b9 (i + 1)).reverse.region (-L / 2) L ∩
          (C.b9 i).reverse.region (-L) (L / 2) := by
      intro x hx
      have h := C.aGi i hi hn ⟨hx.2, hx.1⟩
      constructor
      · rw [d9.bFP]
        simpa only [neg_div, neg_neg] using h.2
      · rw [d9.bFP]
        simpa only [neg_div, neg_neg] using h.1
    have adx := aeF (C.b9 (i + 1)).reverse (C.b9 i).reverse
      (by rw [hen]; exact het) (hei.trans hen.symm)
    simp only [hen] at adx
    have adim : ∀ x ∈ (C.b9 (i + 1)).reverse.carrier,
        -F x = ((C.b9 (i + 1)).reverse.dD x).2 := by
      intro x hx
      change -F x = -((C.b9 (i + 1)).dD x).2
      rw [aL7 x hx]
    have adin : ∀ x ∈ W, x ∉ (C.b9 (i + 1)).reverse.carrier →
        -F x = -L ∨ -F x = L := by
      intro x hx atQ
      rcases ayo x hx atQ with h | h
      · exact Or.inr (by rw [h]; simp only [neg_neg])
      · exact Or.inl (by rw [h])
    have hHc := adx aiw adq W (hNW (i + 1) hn) (hNW i hi)
      (fun x => -F x) hFc.neg adim adin
    change ContinuousOn (fun x => if x ∈ (C.b9 i).carrier then
      -((C.b9 i).dD x).2 else if -F x < 3 * L / 4 then -L else L) W
      at hHc
    let J : M → ℝ := fun x => if x ∈ (C.b9 i).carrier then
      ((C.b9 i).dD x).2 else if -F x < 3 * L / 4 then L else -L
    have hJc : Qi J W := by
      apply hHc.neg.congr
      intro x _
      change J x = -(if x ∈ (C.b9 i).carrier then
        -((C.b9 i).dD x).2 else if -F x < 3 * L / 4 then -L else L)
      dsimp only [J]
      split_ifs <;> ring
    refine ⟨J, hJc, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [J, if_pos hx]
    · intro x _ hx
      by_cases ht : -F x < 3 * L / 4
      · exact Or.inr (by simp only [J, if_neg hx, if_pos ht])
      · exact Or.inl (by simp only [J, if_neg hx, if_neg ht])
    · intro x hx atQ
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      have cIE : k ≠ i := by
        intro hki
        exact atQ (by simpa only [hki] using hxk)
      have hki : i + 1 ≤ k := by have h := hk.1; omega
      have adio : x ∈ ⋃ k ∈ Icc (i + 1) b, (C.b9 k).carrier :=
        mem_iUnion₂.mpr ⟨k, ⟨hki, hk.2⟩, hxk⟩
      have hbelow : -F x < 3 * L / 4 := by
        by_cases aPb : x ∈ (C.b9 (i + 1)).carrier
        · have beQ : -L < ((C.b9 (i + 1)).dD x).2 := by
            simpa only [C.aaX (i + 1) hn] using
              ((C.b9 (i + 1)).aa3 x aPb).2.1
          have kF : -L / 2 ≤ ((C.b9 (i + 1)).dD x).2 := by
            by_contra h
            exact atQ ((C.aBY i hi hn).2
              ⟨aPb, beQ, lt_of_not_ge h⟩)
          rw [aL7 x aPb]
          linarith only [kF, hL]
        · rw [nrp x adio aPb]
          linarith only [hL]
      simp only [J, if_neg atQ, if_pos hbelow]
    · intro x hx atQ
      have hxi : x ∉ (C.b9 i).carrier := fun h => atQ (hNU i hi h)
      rw [show J x = (if -F x < 3 * L / 4 then L else -L) from if_neg hxi,
        dsw x hx atQ]
      simp only [neg_neg, if_neg (by linarith only [hL] : ¬ L < 3 * L / 4)]
  have g1m (i : ℤ) (hi : i ∈ C.shape.active) : P i := by
    refine Int.leInductionDown (m := b) (motive := fun k _ => a ≤ k → P k)
      (fun _ => hbase) ?_ i ((aaD i).mp hi).2 ((aaD i).mp hi).1
    intro k hkb ih hak
    have aeH : k - 1 + 1 = k := by omega
    have hk : k ∈ C.shape.active := (aaD k).mpr ⟨by omega, hkb⟩
    exact wL (k - 1) ((aaD (k - 1)).mpr ⟨hak, by omega⟩)
      (by simpa only [aeH] using hk) (by simpa only [aeH] using ih (by omega))
  obtain ⟨F, hFc, aL7, ayo, nrp, dsw⟩ := g1m a ha
  have lnr (x : M) (hx : x ∈ U) : -L < F x := by
    by_cases hxA : x ∈ A.carrier
    · rw [aL7 x hxA]
      simpa only [heA] using (A.aa3 x hxA).2.1
    · have df3 : x ∈ ⋃ k ∈ Icc a b, (C.b9 k).carrier := by
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨k, (aaD k).mp hk, hxk⟩
      rw [nrp x df3 hxA]
      linarith only [hL]
  have j4 : ∀ x ∈ N'.carrier, F x < L / 5 := by
    have nrq : A.reverse.epsilon = epsilon := heA
    have h := jG A.reverse N' (by rw [nrq]; exact hel) (fzR.trans nrq.symm)
    simp only [nrq] at h
    have hcenter : -F N'.center = L := by
      rw [dsw N'.center
        (nro (N'.abQ N'.aay)) aoF]
      exact neg_neg L
    have nW := h W nro (fun x => -F x) hFc.neg (by
      intro x hx
      change -F x = -(A.dD x).2
      rw [aL7 x hx]) (by
      intro x hx atQ
      change -F x = -L ∨ -F x = L
      rcases ayo x hx atQ with hh | hh
      · exact Or.inr ((congrArg Neg.neg hh).trans (neg_neg L))
      · exact Or.inl (congrArg Neg.neg hh)) hcenter
    intro x hx
    have hh := nW x hx
    linarith only [hh]
  have adip : Disjoint N'.carrier (A.region (L / 2) L) := by
    apply Set.disjoint_left.mpr
    intro x hx hxa
    have hh := j4 x hx
    rw [aL7 x hxa.1] at hh
    linarith only [hh, hxa.2.1, hL]
  have hself : A.reverse.btt A.reverse := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
    intro z _
    simp only [one_mul]
  have kxG (i : ℤ) (hi : i ∈ Icc (0 : ℤ) 0) (hn : i + 1 ∈ Icc (0 : ℤ) 0) :
      False := by
    rcases hi with ⟨c3J, f2I⟩
    rcases hn with ⟨lVa, lVb⟩
    omega
  let C0 : aaz g epsilon := {
    shape := .finite 0 0
    b9 := fun _ => A.reverse
    axq := {A.reverse, N'}
    selected := fun _ _ => ⟨A.reverse, by simp, hself⟩
    aBj := ⟨0, le_rfl, le_rfl⟩
    aaX := fun _ _ => heA
    boJ := by
      intro i hi j hj hij
      change i ∈ Icc (0 : ℤ) 0 at hi
      change j ∈ Icc (0 : ℤ) 0 at hj
      exact False.elim (hij ((le_antisymm hi.2 hi.1).trans (le_antisymm hj.2 hj.1).symm))
    aX5 := fun i hi hn => (kxG i hi hn).elim
    aBY := fun i hi hn => (kxG i hi hn).elim
    aGi := fun i hi hn => (kxG i hi hn).elim
    bcp := by
      intro i hi j hj hij
      change i ∈ Icc (0 : ℤ) 0 at hi
      change j ∈ Icc (0 : ℤ) 0 at hj
      have hi0 : i = 0 := le_antisymm hi.2 hi.1
      have hj0 : j = 0 := le_antisymm hj.2 hj.1
      omega
    bkI := fun i hi hn => (kxG i hi hn).elim }
  have hyA : N'.center ∉ A.carrier := fun hx => aoF (hNU a ha hx)
  have jCa : N'.center ∈ closure (A.reverse.region 0 L) := by
    simpa only [d9.bFP, neg_zero] using hy
  have m5m : N'.center ∉ ⋃ i ∈ C0.shape.active, (C0.b9 i).carrier := by
    intro hx
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
    have hx : N'.center ∈ A.carrier := hxi
    exact hyA hx
  rcases hext C0 (a := 0) (b := 0) rfl hee N' (by simp [C0]) fzR jCa m5m
    with hpair | hbad
  swap
  · apply False.elim
    apply hbad (-L / 2) ⟨by linarith only [hL], by linarith only [hL]⟩
    change Disjoint N'.carrier (A.reverse.region (-L) (-L / 2))
    simpa only [d9.bFP, neg_div, neg_neg] using adip
  obtain ⟨T, E, lno, ie0, e53, _, e54, kxH, g1n⟩ := hpair
  have hE0 : E.b9 0 = A.reverse := by
    rw [e54]
    exact Function.update_of_ne (by norm_num : (0 : ℤ) ≠ 0 + 1) T C0.b9
  have hE1 : E.b9 1 = T := by
    rw [e54]
    exact Function.update_self (0 + 1) T C0.b9
  have fLa : (0 : ℤ) ∈ E.shape.active := by rw [e53]; change 0 ≤ 0 ∧ 0 ≤ 0 + 1; omega
  have rTu : (1 : ℤ) ∈ E.shape.active := by rw [e53]; change 0 ≤ 1 ∧ 1 ≤ 0 + 1; omega
  have es9 := E.aX5 0 fLa rTu
  have ie1 := E.aGi 0 fLa rTu
  change ((E.b9 0).carrier ∩ (E.b9 1).carrier).Nonempty at es9
  simp only [zero_add] at ie1
  rw [hE0, hE1] at es9 ie1
  change closure (A.reverse.region (L / 2) L) ⊆ T.carrier at kxH
  change closure (T.region (-L) (-L / 2)) ⊆ A.carrier at g1n
  obtain ⟨R, atG, fg1⟩ : ∃ R : d9 g,
      (R = N' ∨ R = N'.reverse) ∧
        ∀ p q : ℝ, T.region p q = R.region (-q) (-p) := by
    rcases lno with h | h
    · refine ⟨N'.reverse, Or.inr rfl, ?_⟩
      intro p q
      rw [h, d9.bFP]
      simp only [neg_neg]
    · refine ⟨N', Or.inl rfl, ?_⟩
      intro p q
      rw [h]
      exact N'.bFP p q
  have hRc : R.center = N'.center := by rcases atG with rfl | rfl <;> rfl
  have hRu : R.carrier = N'.carrier := by rcases atG with rfl | rfl <;> rfl
  have hRe : R.epsilon = epsilon := by rcases atG with rfl | rfl <;> exact fzR
  have fg2 : T.carrier = R.carrier := ie0.2.2.2.1.trans hRu.symm
  have aeG : R.btt N' := by
    rcases atG with rfl | rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp only [one_mul]
    · refine ⟨rfl, rfl, rfl, rfl, rfl, -1, Or.inr rfl, ?_⟩
      intro z _
      change N'.cO (z.1, -z.2) = N'.cO (z.1, -1 * z.2)
      simp
  have hclosed : closure (R.region (L / 2) L) ⊆ A.carrier ∧
      closure (A.region (-L) (-L / 2)) ⊆ R.carrier := by
    constructor
    · rw [fg1] at g1n
      simpa only [neg_div, neg_neg] using g1n
    · simpa only [d9.bFP, fg2, neg_div] using kxH
  have aiw : R.region (L / 2) L ⊆ A.carrier ∧
      A.region (-L) (-L / 2) ⊆ R.carrier :=
    ⟨fun _ hx => hclosed.1 (subset_closure hx), fun _ hx => hclosed.2 (subset_closure hx)⟩
  have adq : R.carrier ∩ A.carrier ⊆
      R.region (-L / 2) L ∩ A.region (-L) (L / 2) := by
    intro x hx
    have h := ie1 ⟨hx.2, fg2.symm ▸ hx.1⟩
    constructor
    · have hh := h.2
      rw [fg1] at hh
      simpa only [neg_div, neg_neg] using hh
    · simpa only [d9.bFP, neg_div, neg_neg] using h.1
  have hinter : (R.carrier ∩ A.carrier).Nonempty := by
    obtain ⟨x, hxA, hxT⟩ := es9
    exact ⟨x, fg2 ▸ hxT, hxA⟩
  have adiq (x : M) (hx : x ∈ R.region (-L) (-L / 2)) : F x = -L := by
    have hxA : x ∉ A.carrier := by
      intro hxa
      have hh := (adq ⟨hx.1, hxa⟩).1.2.1
      linarith only [hh, hx.2.2]
    have kxF : x ∈ N'.carrier := hRu ▸ hx.1
    rcases ayo x (nro kxF) hxA with h | h
    · exact h
    · have hh := j4 x kxF
      linarith only [h, hh, hL]
  have fOl {j : ℤ} (hj : j ∈ C.shape.active) :
      Disjoint (C.b9 j).carrier (R.region (-L) (-L / 2)) := by
    apply Set.disjoint_left.mpr
    intro x hxj hxR
    have hh := lnr x (hNU j hj hxj)
    rw [adiq x hxR] at hh
    exact lt_irrefl _ hh
  have hratio := (jg R A (by rw [hRe]; exact hes)
    (by rw [heA]; exact hes) hinter).2
  have v8F : 0 < R.scale := R.iO
  have fFw : (999 : ℝ) / 1000 * R.scale ≤ A.scale :=
    ((lt_div_iff₀ R.iO).mp (show (999 : ℝ) / 1000 < A.scale / R.scale by
      linarith only [(abs_lt.mp hratio).1])).le
  have g1l : A.scale ≤ (1001 : ℝ) / 1000 * R.scale :=
    ((div_lt_iff₀ R.iO).mp (show A.scale / R.scale < (1001 : ℝ) / 1000 by
      linarith only [(abs_lt.mp hratio).2])).le
  have fg0 : (999 : ℝ) / 1000 ≤ Real.sqrt (1 - epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [eET])
  have gx4 : Real.sqrt (1 + epsilon) ≤ (1001 : ℝ) / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [eET]⟩
  have dvP : B0 ≤ L / 1000 := by
    have aed := (le_div_iff₀ hden).mp i6Y
    have hBe : B0 * epsilon ≤ 1 / 1000 := by nlinarith only [aed, iDK]
    calc
      B0 ≤ (1 / 1000) / epsilon := (le_div_iff₀ iDK).mpr hBe
      _ = L / 1000 := by dsimp only [L]; ring
  have bqz :
      ENNReal.ofReal ((0.99 : ℝ) * R.scale * epsilon⁻¹) ≤ g.edist R.center A.center ∧
        g.edist R.center A.center ≤ ENNReal.ofReal ((1.01 : ℝ) * R.scale * epsilon⁻¹) := by
    rw [hcomm R.center A.center, hRc]
    have hd := A.jBW (closure_mono (fun _ hx => hx.1) hy) hyA
    rw [heA] at hd
    constructor
    · apply (ENNReal.ofReal_le_ofReal ?_).trans hd.1
      change (0.99 : ℝ) * R.scale * L ≤ A.scale * Real.sqrt (1 - epsilon) * L
      calc
        _ ≤ ((999 / 1000) * R.scale) * (999 / 1000) * L := by
          nlinarith only [mul_pos R.iO hL]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul fFw fg0 (by norm_num) A.iO.le) hL.le
    · apply hd.2.trans (ENNReal.ofReal_le_ofReal ?_)
      change A.scale * Real.sqrt (1 + epsilon) * (L + B0) ≤ (1.01 : ℝ) * R.scale * L
      calc
        _ ≤ ((1001 / 1000) * R.scale) * (1001 / 1000) * (L + B0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul g1l gx4 (Real.sqrt_nonneg _) (by positivity))
            (by positivity)
        _ ≤ ((1001 / 1000) * R.scale) * (1001 / 1000) * (L + L / 1000) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl dvP) (by positivity)
        _ ≤ _ := by nlinarith only [mul_pos R.iO hL]
  have akf {j : ℤ} (hj : j ∈ C.shape.active) : (C.b9 j).center ≠ R.center := by
    intro h
    apply aoF
    apply hNU j hj
    rw [← hRc, ← h]
    exact (C.b9 j).abQ (C.b9 j).aay
  let V := Function.update C.b9 (a - 1) R
  have bhp : V (a - 1) = R := Function.update_self _ _ _
  have aC6 {i : ℤ} (hi : i ∈ C.shape.active) : V i = C.b9 i := by
    have gx6 : a ≤ i := ((aaD i).mp hi).1
    exact Function.update_of_ne (by omega : i ≠ a - 1) R C.b9
  have hold {i : ℤ} (hi : i ∈ Icc (a - 1) b) (hne : i ≠ a - 1) :
      i ∈ C.shape.active := by
    apply (aaD i).mpr
    rcases hi with ⟨hia, hib⟩
    exact ⟨by omega, hib⟩
  have ctN {i : ℤ} (hi : i ∈ Icc (a - 1) b) (hn : i + 1 ∈ Icc (a - 1) b)
      (hne : i ≠ a - 1) : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active := by
    rcases hi with ⟨hia, hib⟩
    rcases hn with ⟨hna, hnb⟩
    exact ⟨(aaD i).mpr ⟨by omega, hib⟩,
      (aaD (i + 1)).mpr ⟨by omega, hnb⟩⟩
  have etd : a - 1 + 1 = a := by omega
  let D : aaz g epsilon := {
    shape := .finite (a - 1) b
    b9 := V
    axq := C.axq
    selected := by
      intro i hi
      change i ∈ Icc (a - 1) b at hi
      by_cases hin : i = a - 1
      · subst i
        exact ⟨N', hsource, bhp ▸ aeG⟩
      · have hio := hold hi hin
        simpa only [aC6 hio] using C.selected i hio
    aBj := ⟨a, by omega, hab⟩
    aaX := by
      intro i hi
      change i ∈ Icc (a - 1) b at hi
      by_cases hin : i = a - 1
      · subst i
        rw [bhp]
        exact hRe
      · rw [aC6 (hold hi hin)]
        exact C.aaX i (hold hi hin)
    boJ := by
      intro i hi j hj hij
      change i ∈ Icc (a - 1) b at hi
      change j ∈ Icc (a - 1) b at hj
      by_cases hin : i = a - 1
      · subst i
        have hjo := hold hj (Ne.symm hij)
        rw [bhp, aC6 hjo]
        exact (akf hjo).symm
      · have hio := hold hi hin
        by_cases hjn : j = a - 1
        · subst j
          rw [aC6 hio, bhp]
          exact akf hio
        · have hjo := hold hj hjn
          rw [aC6 hio, aC6 hjo]
          exact C.boJ hio hjo hij
    aX5 := by
      intro i hi hn
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hn
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact hinter
      · obtain ⟨hio, hno⟩ := ctN hi hn hin
        rw [aC6 hio, aC6 hno]
        exact C.aX5 i hio hno
    aBY := by
      intro i hi hn
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hn
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact aiw
      · obtain ⟨hio, hno⟩ := ctN hi hn hin
        rw [aC6 hio, aC6 hno]
        exact C.aBY i hio hno
    aGi := by
      intro i hi hn
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hn
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact adq
      · obtain ⟨hio, hno⟩ := ctN hi hn hin
        rw [aC6 hio, aC6 hno]
        exact C.aGi i hio hno
    bcp := by
      intro i hi j hj hij
      change i ∈ Icc (a - 1) b at hi
      change j ∈ Icc (a - 1) b at hj
      have hjo : j ∈ C.shape.active := by
        apply (aaD j).mpr
        rcases hi with ⟨hia, hib⟩
        rcases hj with ⟨hja, hjb⟩
        exact ⟨by omega, hjb⟩
      by_cases hin : i = a - 1
      · subst i
        refine ⟨-L / 2, ⟨by linarith only [hL], by linarith only [hL]⟩, ?_⟩
        rw [aC6 hjo, bhp]
        exact fOl hjo
      · have hio := hold hi hin
        simpa only [aC6 hio, aC6 hjo] using
          C.bcp i hio j hjo hij
    bkI := by
      intro i hi hn
      change i ∈ Icc (a - 1) b at hi
      change i + 1 ∈ Icc (a - 1) b at hn
      by_cases hin : i = a - 1
      · subst i
        rw [etd, bhp, aC6 ha]
        exact bqz
      · obtain ⟨hio, hno⟩ := ctN hi hn hin
        rw [aC6 hio, aC6 hno]
        exact C.bkI i hio hno }
  exact Or.inl ⟨R, D, atG, aeG, rfl, rfl, rfl, hclosed.1, hclosed.2⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem ac8t :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) (X : Set M) {a0 b0 : ℤ},
      C.shape = ae6.finite a0 b0 → epsilon ≤ oB →
      X ⊆ (⋃ i ∈ C.shape.active, (C.b9 i).carrier) →
      ∃ T : auu g X,
        T.epsilon = epsilon ∧ HEq T.chain C ∧
        T.carrier = (⋃ i ∈ C.shape.active, (C.b9 i).carrier) := by
  classical
  obtain ⟨oB, he0, fOh, lC⟩ :=
    i5o.{u}
  refine ⟨oB, he0, fOh, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C X a0 b0 hshape hepsilon an4
  obtain ⟨k, hk⟩ := C.aBj
  have aqp : 0 < epsilon := by
    rw [← C.aaX k hk]
    exact (C.b9 k).epsilon_pos
  let L : ℝ := epsilon⁻¹
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let d : ℝ := 3 * L / 4
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  have alq : 0 < L := inv_pos.mpr aqp
  have akF : 0 < d := by dsimp [d]; positivity
  have hdmem : d ∈ Ioo (-L) L := by
    dsimp [d]
    constructor <;> linarith
  have daB (i : ℤ) (hi : i ∈ C.shape.active) {x : M}
      (hx : x ∈ (C.b9 i).carrier) : x ∈ U :=
    mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hWsub (i : ℤ) (hi : i ∈ C.shape.active) : W i ⊆ U := by
    intro x hx
    dsimp only [W] at hx
    rw [if_pos hi] at hx
    exact daB i hi hx.1.1
  obtain ⟨e, F, B, P, _, _, he, fO, _, hell, j4, hbounds,
    bam, bFN, hPs, hPi, oA⟩ := lC C hshape hepsilon k hk
  let ell : aZ → ℝ := fun r => match C.shape with
    | .finite first _ => (F first ((B first).symm r, -L)).2
    | .forward first => (F first ((B first).symm r, -L)).2
    | .backward _ => -L
    | .aD7 => -L
  let upper : aZ → ℝ := fun r => match C.shape with
    | .finite _ last => (F last ((B last).symm r, L)).2
    | .forward _ => L
    | .backward last => (F last ((B last).symm r, L)).2
    | .aD7 => L
  let V : Set e8 := match C.shape with
    | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
    | .forward _ => {z | ell z.1 < z.2}
    | .backward _ => {z | z.2 < upper z.1}
    | .aD7 => univ
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell at hell
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ upper at j4
  change ∀ r : aZ, ell r ≤ -L ∧ L ≤ upper r at hbounds
  change P.source = U at bam
  change P.target = V at bFN
  have oT (r : aZ) : ell r < upper r := by
    have hr := hbounds r
    linarith
  have htarget : P.target = match C.shape with
      | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
      | .forward _ => {z | ell z.1 < z.2}
      | .backward _ => {z | z.2 < upper z.1}
      | .aD7 => univ := by
    simpa [V] using bFN
  obtain ⟨T0, middle, agG, ePt, ePu⟩ :
      ∃ (T0 : ae2 U) (middle : aZ → ℝ),
        Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ middle ∧
        (∀ q : aZ, (q, middle q) ∈ P.target) ∧
        T0.asu = range (fun q => P.symm (q, middle q)) := by
    obtain ⟨T0, _, _, agG, ePt, ePu⟩ :=
      ae2.lm4 C.shape ell upper
        hell j4 oT P bam htarget hPs hPi
    exact ⟨T0, _, agG, ePt, ePu⟩
  have lnk : ∀ i ∈ C.shape.active,
      at2 U (C.b9 i).lK T0.asu := by
    intro i hi
    obtain ⟨aMX, ctM, hes, hei, _, as4, hed⟩ := he i hi
    change (e i).source = univ ×ˢ Ioo (-L) L at aMX
    change ∀ r : aZ, e i (r, d) ∈ W i at hed
    let q : aZ → aZ := (B i).symm
    let height : aZ → ℝ := fun r => (F i (q r, d)).2
    have ju : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ height :=
      ((F i).contMDiff.comp
        ((B i).symm.contMDiff.prodMk contMDiff_const)).snd
    have a8z (r : aZ) : (q r, d) ∈ (e i).source := by
      rw [aMX]
      exact ⟨mem_univ _, hdmem⟩
    have daT (r : aZ) : F i (q r, d) = (r, height r) := by
      apply Prod.ext
      · exact ((fO i (q r, d)).1).trans ((B i).apply_symm_apply r)
      · rfl
    have hPg (r : aZ) : P (e i (q r, d)) = (r, height r) := by
      calc
        P (e i (q r, d)) = F i ((e i).symm (e i (q r, d))) :=
          (oA i).1 (hed (q r))
        _ = F i (q r, d) := congrArg (F i) ((e i).left_inv (a8z r))
        _ = (r, height r) := daT r
    have ieQ (r : aZ) : (r, height r) ∈ P.target := by
      rw [← hPg r]
      exact P.map_source (bam.symm ▸ hWsub i hi (hed (q r)))
    have hjoin (r : aZ) : P.symm (r, height r) = e i (q r, d) := by
      rw [← hPg r]
      exact P.left_inv (bam.symm ▸ hWsub i hi (hed (q r)))
    let R : Ql ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞ :=
      (B i).symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
    let J : Qj e8 M :=
      R.toHomeomorph.toOpenPartialHomeomorph.trans (e i)
    have fOi : J.source = univ ×ˢ Ioo (-L) L := by
      ext z
      change (z ∈ univ ∧ (q z.1, z.2) ∈ (e i).source) ↔
        z ∈ univ ×ˢ Ioo (-L) L
      rw [aMX]
      simp only [mem_prod, mem_univ, true_and]
    have hJs : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J J.source :=
      hes.comp R.contMDiff.contMDiffOn (fun z hz => hz.2)
    have hJi : Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ J.symm J.target :=
      R.symm.contMDiff.comp_contMDiffOn (hei.mono (fun x hx => hx.1))
    have sO (c : ℝ) (hc : c ∈ Ioo (-L) L) :
        Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
          (fun r : aZ => e i (q r, c)) := by
      have h := J.ieR hJs hJi
        (RiemannianMetric.alu 2) c
        (fun r => fOi.symm ▸ ⟨mem_univ r, hc⟩)
      exact h
    let alpha : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
    let beta : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 3)
    have has : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ alpha :=
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_id)).contMDiff
    have hbs : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ beta :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
    have fgV (t : ℝ) : alpha t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have fgW (t : ℝ) : beta t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have bTa (t : ℝ) (ht : 1 / 4 ≤ t) : alpha t = 1 := by
      apply Real.smoothTransition.one_of_one_le
      linarith
    have aDA (t : ℝ) (ht : t ≤ 3 / 4) : beta t = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      linarith
    have d8a (t : ℝ) : d * alpha t ∈ Ioo (-L) L := by
      have ha := fgV t
      refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr alq) (mul_nonneg akF.le ha.1), ?_⟩
      calc
        d * alpha t ≤ d * 1 := mul_le_mul_of_nonneg_left ha.2 akF.le
        _ = d := mul_one d
        _ < L := hdmem.2
    have hconvex (r : aZ) :
        @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          {s : ℝ | (r, s) ∈ P.target} := by
      rw [bFN]
      cases kxx : C.shape with
      | finite first last =>
        simp only [V, kxx, Set.mem_ofPred_eq]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (Ioo (ell r) (upper r))
        exact convex_Ioo _ _
      | forward first =>
        simp only [V, kxx, Set.mem_ofPred_eq]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (Ioi (ell r))
        exact convex_Ioi _
      | backward last =>
        simp only [V, kxx, Set.mem_ofPred_eq]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (Iio (upper r))
        exact convex_Iio _
      | aD7 =>
        simp only [V, kxx]
        change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
          (univ : Set ℝ)
        exact convex_univ
    let aSQ : ℝ × aZ → ℝ := fun z =>
      (1 - beta z.1) * height z.2 + beta z.1 * middle z.2
    have bVT : Qk (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ aSQ :=
      ((contMDiff_const.sub (hbs.comp contMDiff_fst)).mul
        (ju.comp contMDiff_snd)).add
        ((hbs.comp contMDiff_fst).mul (agG.comp contMDiff_snd))
    have d8b (t : ℝ) (r : aZ) : (r, aSQ (t, r)) ∈ P.target := by
      change (1 - beta t) * height r + beta t * middle r ∈
        {s : ℝ | (r, s) ∈ P.target}
      simpa only [smul_eq_mul] using
        (hconvex r (ieQ r) (ePt r)
          (sub_nonneg.mpr (fgW t).2) (fgW t).1 (by ring))
    let H0 : ℝ × aZ → M := fun z => e i (q z.2, d * alpha z.1)
    let H1 : ℝ × aZ → M := fun z => P.symm (z.2, aSQ z)
    have h0s : Qk (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H0 := by
      apply hes.comp_contMDiff
        (((B i).symm.contMDiff.comp contMDiff_snd).prodMk
          (contMDiff_const.mul (has.comp contMDiff_fst)))
      intro z
      rw [aMX]
      exact ⟨mem_univ _, d8a z.1⟩
    have h1s : Qk (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H1 :=
      hPi.comp_contMDiff (contMDiff_snd.prodMk bVT)
        (fun z => d8b z.1 z.2)
    have ieS (t : ℝ) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
        (fun r : aZ => H0 (t, r)) :=
      sO (d * alpha t) (d8a t)
    have ieT (t : ℝ) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
        (fun r : aZ => H1 (t, r)) :=
      let r7 : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun r : aZ => aSQ (t, r)) := by
        change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
          (fun r : aZ => (1 - beta t) * height r + beta t * middle r)
        exact (contMDiff_const.mul ju).add (contMDiff_const.mul agG)
      P.symm.jBL hPi hPs (RiemannianMetric.alu 2)
        (fun r => aSQ (t, r))
        r7
        (d8b t)
    have ieU (t : ℝ) : range (fun r : aZ => H0 (t, r)) ⊆ U := by
      rintro x ⟨r, rfl⟩
      apply daB i hi
      rw [← ctM]
      apply (e i).map_source
      rw [aMX]
      exact ⟨mem_univ _, d8a t⟩
    have ieV (t : ℝ) : range (fun r : aZ => H1 (t, r)) ⊆ U := by
      rintro x ⟨r, rfl⟩
      exact bam ▸ P.map_target (d8b t r)
    have fgX (t : ℝ) (ht : 1 / 4 ≤ t) (r : aZ) :
        H0 (t, r) = e i (q r, d) := by
      dsimp only [H0]
      rw [bTa t ht, mul_one]
    have fgY (t : ℝ) (ht : t ≤ 3 / 4) (r : aZ) :
        H1 (t, r) = e i (q r, d) := by
      dsimp only [H1, aSQ]
      rw [aDA t ht, sub_zero, one_mul, zero_mul, add_zero]
      exact hjoin r
    let H : ℝ × aZ → M := fun z =>
      if z.1 ≤ 1 / 2 then H0 z else H1 z
    have hH0 (z : ℝ × aZ) (hz : z.1 < 3 / 4) : H z = H0 z := by
      change (if z.1 ≤ 1 / 2 then H0 z else H1 z) = H0 z
      split_ifs with ht
      · rfl
      · exact (fgY z.1 hz.le z.2).trans
          (fgX z.1 (by linarith) z.2).symm
    have hH1 (z : ℝ × aZ) (hz : 1 / 4 < z.1) : H z = H1 z := by
      change (if z.1 ≤ 1 / 2 then H0 z else H1 z) = H1 z
      split_ifs with ht
      · exact (fgX z.1 hz.le z.2).trans
          (fgY z.1 (by linarith) z.2).symm
      · rfl
    have hHs : Qg (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H univ := by
      have ieW : Qg (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H0 univ :=
        h0s.contMDiffOn
      have ieX : Qg (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H1 univ :=
        h1s.contMDiffOn
      apply contMDiffOn_of_locally_contMDiffOn
      intro z _
      by_cases ht : z.1 < 3 / 4
      · refine ⟨{w : ℝ × aZ | w.1 < 3 / 4},
          isOpen_lt continuous_fst continuous_const, ht, ?_⟩
        exact ieW.congr_mono (fun w hw => hH0 w hw.2) (subset_univ _)
      · refine ⟨{w : ℝ × aZ | 1 / 4 < w.1},
          isOpen_lt continuous_const continuous_fst, ?_, ?_⟩
        · change (1 / 4 : ℝ) < z.1
          linarith
        · exact ieX.congr_mono (fun w hw => hH1 w hw.2) (subset_univ _)
    refine ⟨H, hHs.mono (subset_univ _), ?_, ?_, ?_⟩
    · intro t _
      by_cases ht : t ≤ 1 / 2
      · have hf : (fun r : aZ => H (t, r)) = fun r => H0 (t, r) := by
          funext r
          exact if_pos ht
        rw [hf]
        exact ⟨ieS t, ieU t⟩
      · have hf : (fun r : aZ => H (t, r)) = fun r => H1 (t, r) := by
          funext r
          exact if_neg ht
        rw [hf]
        exact ⟨ieT t, ieV t⟩
    · have ha0 : alpha 0 = 0 :=
        Real.smoothTransition.zero_of_nonpos (by norm_num)
      have hf : (fun r : aZ => H (0, r)) =
          fun r => (C.b9 i).cO (q r, 0) := by
        funext r
        change (if (0 : ℝ) ≤ 1 / 2 then H0 (0, r) else H1 (0, r)) = _
        rw [if_pos (by norm_num)]
        dsimp only [H0]
        rw [ha0, mul_zero]
        exact as4 (q r)
      rw [hf, ← (C.b9 i).cRx]
      ext x
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨q r, rfl⟩
      · rintro ⟨r, rfl⟩
        refine ⟨B i r, ?_⟩
        change (C.b9 i).cO ((B i).symm (B i r), 0) = _
        rw [(B i).symm_apply_apply]
    · have hb1 : beta 1 = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      rw [ePu]
      congr 1
      funext r
      change (if (1 : ℝ) ≤ 1 / 2 then H0 (1, r) else H1 (1, r)) = _
      rw [if_neg (by norm_num)]
      dsimp only [H1, aSQ]
      rw [hb1, sub_self, zero_mul, one_mul, zero_add]
  let T : auu g X :=
    { epsilon := epsilon
      epsilon_pos := aqp
      aBZ := hepsilon.trans fOh
      carrier := U
      rO := bam ▸ P.open_source
      aCA := an4
      chain := C
      aCZ_chain_union := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
        · intro hx
          obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
          exact mem_iUnion₂.mpr ⟨i.1, i.2, hxi⟩
      cylinder := T0
      bTb := lnk }
  exact ⟨T, rfl, HEq.rfl, rfl⟩
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem rPa :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
        let L := epsilon⁻¹
        let U : Set M := ⋃ j ∈ C.shape.active, (C.b9 j).carrier
        ∀ i ∈ C.shape.active,
          at2 U (C.b9 i).lK
            (range (fun q : aZ => (C.b9 b).cO (q, 3 * L / 4))) := by
  classical
  obtain ⟨oB, he0, fOh, lC⟩ :=
    i5o.{u}
  refine ⟨oB, he0, fOh, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a0 b0 hshape hepsilon
  have hab : a0 ≤ b0 := by
    obtain ⟨j, hj⟩ := C.aBj
    rw [hshape] at hj
    exact hj.1.trans hj.2
  have hb : b0 ∈ C.shape.active := by
    rw [hshape]
    exact ⟨hab, le_rfl⟩
  have aqp : 0 < epsilon := by
    rw [← C.aaX b0 hb]
    exact (C.b9 b0).epsilon_pos
  let L : ℝ := epsilon⁻¹
  let a : ℝ := 23 * L / 32
  let b : ℝ := 25 * L / 32
  let d : ℝ := 3 * L / 4
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let q0 : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun q : aZ => (C.b9 i).cO (q, t))
  let bkH : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q0 i, (t - L) / 2))
  let bmJ : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (U \ S i t)
      ((C.b9 i).cO (q0 i, (t + L) / 2))
  let W : ℤ → Set M := fun i => if i ∈ C.shape.active then
    ((C.b9 i).carrier ∩
      (if i - 1 ∈ C.shape.active then bmJ (i - 1) a else univ)) ∩
      (if i + 1 ∈ C.shape.active then bkH i b else univ) else ∅
  have alq : 0 < L := inv_pos.mpr aqp
  have akF : 0 < d := by dsimp [d]; positivity
  have hdmem : d ∈ Ioo (-L) L := by
    dsimp [d]
    constructor <;> linarith
  have daB (i : ℤ) (hi : i ∈ C.shape.active) {x : M}
      (hx : x ∈ (C.b9 i).carrier) : x ∈ U :=
    mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hWsub (i : ℤ) (hi : i ∈ C.shape.active) : W i ⊆ U := by
    intro x hx
    dsimp only [W] at hx
    rw [if_pos hi] at hx
    exact daB i hi hx.1.1
  obtain ⟨e, F, B, P, hFb, _, he, fO, _, _, _, hbounds,
    bam, bFN, hPs, hPi, oA⟩ := lC C hshape hepsilon b0 hb
  let ell : aZ → ℝ := fun r => match C.shape with
    | .finite first _ => (F first ((B first).symm r, -L)).2
    | .forward first => (F first ((B first).symm r, -L)).2
    | .backward _ => -L
    | .aD7 => -L
  let upper : aZ → ℝ := fun r => match C.shape with
    | .finite _ last => (F last ((B last).symm r, L)).2
    | .forward _ => L
    | .backward last => (F last ((B last).symm r, L)).2
    | .aD7 => L
  change ∀ r : aZ, ell r ≤ -L ∧ L ≤ upper r at hbounds
  change P.source = U at bam
  change P.target = (match C.shape with
    | .finite _ _ => {z | ell z.1 < z.2 ∧ z.2 < upper z.1}
    | .forward _ => {z | ell z.1 < z.2}
    | .backward _ => {z | z.2 < upper z.1}
    | .aD7 => univ) at bFN
  have htarget : P.target = {z : e8 | ell z.1 < z.2 ∧ z.2 < upper z.1} := by
    simpa only [hshape] using bFN
  have ePt (r : aZ) : (r, d) ∈ P.target := by
    rw [htarget]
    exact ⟨lt_of_le_of_lt (hbounds r).1 hdmem.1,
      lt_of_lt_of_le hdmem.2 (hbounds r).2⟩
  obtain ⟨adif, rTn, _, _, rTo, _, rTp⟩ := he b0 hb
  have nrn (r : aZ) : (r, d) ∈ (e b0).source := by
    rw [adif]
    exact ⟨mem_univ _, hdmem⟩
  have mXI (r : aZ) : P (e b0 (r, d)) = (r, d) := by
    calc
      P (e b0 (r, d)) = F b0 ((e b0).symm (e b0 (r, d))) :=
        (oA b0).1 (rTp r)
      _ = F b0 (r, d) := congrArg (F b0) ((e b0).left_inv (nrn r))
      _ = (r, d) := by rw [hFb]; rfl
  have adig (r : aZ) : P.symm (r, d) = e b0 (r, d) := by
    calc
      P.symm (r, d) = P.symm (P (e b0 (r, d))) := congrArg P.symm (mXI r).symm
      _ = e b0 (r, d) := P.left_inv (bam.symm ▸ hWsub b0 hb (rTp r))
  have rTq : d ∈ Ioo (-(C.b9 b0).epsilon⁻¹) (C.b9 b0).epsilon⁻¹ := by
    rw [C.aaX b0 hb]
    exact hdmem
  have jl8 : range (fun r : aZ => e b0 (r, d)) =
      range (fun r : aZ => (C.b9 b0).cO (r, d)) := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      have hx : e b0 (r, d) ∈ (C.b9 b0).carrier :=
        rTn ▸ (e b0).map_source (nrn r)
      have hh := rTo (r, d) (nrn r)
      refine ⟨((C.b9 b0).dD (e b0 (r, d))).1, ?_⟩
      calc
        (C.b9 b0).cO
            (((C.b9 b0).dD (e b0 (r, d))).1, d) =
            (C.b9 b0).cO
              ((C.b9 b0).dD (e b0 (r, d))) :=
          congrArg (C.b9 b0).cO (Prod.ext rfl hh.symm)
        _ = e b0 (r, d) := (C.b9 b0).an7 hx
    · rintro ⟨r, rfl⟩
      let x := (C.b9 b0).cO (r, d)
      have hx : x ∈ (e b0).target := rTn.symm ▸
        (C.b9 b0).acj ⟨mem_univ _, rTq⟩
      let z := (e b0).symm x
      have hz : z ∈ (e b0).source := (e b0).map_target hx
      have hzx : e b0 z = x := (e b0).right_inv hx
      have hzd : z.2 = d := by
        calc
          z.2 = ((C.b9 b0).dD (e b0 z)).2 := (rTo z hz).symm
          _ = ((C.b9 b0).dD x).2 := by rw [hzx]
          _ = d := congrArg Prod.snd ((C.b9 b0).aon (r, d) rTq)
      refine ⟨z.1, ?_⟩
      have efo : (z.1, d) = z := Prod.ext rfl hzd.symm
      exact (congrArg (e b0) efo).trans hzx
  have ePu : range (fun r : aZ => P.symm (r, d)) =
      range (fun r : aZ => (C.b9 b0).cO (r, d)) := by
    calc
      range (fun r : aZ => P.symm (r, d)) =
          range (fun r : aZ => e b0 (r, d)) :=
        congrArg range (funext adig)
      _ = _ := jl8
  change ∀ i ∈ C.shape.active,
    at2 U (C.b9 i).lK
      (range (fun r : aZ => (C.b9 b0).cO (r, d)))
  intro i hi
  obtain ⟨aMX, ctM, hes, hei, _, as4, hed⟩ := he i hi
  change (e i).source = univ ×ˢ Ioo (-L) L at aMX
  change ∀ r : aZ, e i (r, d) ∈ W i at hed
  let q : aZ → aZ := (B i).symm
  let height : aZ → ℝ := fun r => (F i (q r, d)).2
  have ju : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ height :=
    ((F i).contMDiff.comp
      ((B i).symm.contMDiff.prodMk contMDiff_const)).snd
  have a8z (r : aZ) : (q r, d) ∈ (e i).source := by
    rw [aMX]
    exact ⟨mem_univ _, hdmem⟩
  have daT (r : aZ) : F i (q r, d) = (r, height r) := by
    apply Prod.ext
    · exact ((fO i (q r, d)).1).trans ((B i).apply_symm_apply r)
    · rfl
  have hPg (r : aZ) : P (e i (q r, d)) = (r, height r) := by
    calc
      P (e i (q r, d)) = F i ((e i).symm (e i (q r, d))) :=
        (oA i).1 (hed (q r))
      _ = F i (q r, d) := congrArg (F i) ((e i).left_inv (a8z r))
      _ = (r, height r) := daT r
  have ieQ (r : aZ) : (r, height r) ∈ P.target := by
    rw [← hPg r]
    exact P.map_source (bam.symm ▸ hWsub i hi (hed (q r)))
  have hjoin (r : aZ) : P.symm (r, height r) = e i (q r, d) := by
    rw [← hPg r]
    exact P.left_inv (bam.symm ▸ hWsub i hi (hed (q r)))
  let R : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞ :=
    (B i).symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let J : OpenPartialHomeomorph e8 M :=
    R.toHomeomorph.toOpenPartialHomeomorph.trans (e i)
  have fOi : J.source = univ ×ˢ Ioo (-L) L := by
    ext z
    change (z ∈ univ ∧ (q z.1, z.2) ∈ (e i).source) ↔
      z ∈ univ ×ˢ Ioo (-L) L
    rw [aMX]
    simp only [mem_prod, mem_univ, true_and]
  have hJs : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ J J.source :=
    hes.comp R.contMDiff.contMDiffOn (fun z hz => hz.2)
  have hJi : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ J.symm J.target :=
    R.symm.contMDiff.comp_contMDiffOn (hei.mono (fun x hx => hx.1))
  have sO (c : ℝ) (hc : c ∈ Ioo (-L) L) :
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
        (fun r : aZ => e i (q r, c)) := by
    have h := J.ieR hJs hJi
      (RiemannianMetric.alu 2) c
      (fun r => fOi.symm ▸ ⟨mem_univ r, hc⟩)
    exact h
  let alpha : ℝ → ℝ := fun t => Real.smoothTransition (4 * t)
  let beta : ℝ → ℝ := fun t => Real.smoothTransition (4 * t - 3)
  have has : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ alpha :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).contMDiff
  have hbs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ beta :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
  have fgV (t : ℝ) : alpha t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have fgW (t : ℝ) : beta t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have bTa (t : ℝ) (ht : 1 / 4 ≤ t) : alpha t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  have aDA (t : ℝ) (ht : t ≤ 3 / 4) : beta t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  have d8a (t : ℝ) : d * alpha t ∈ Ioo (-L) L := by
    have ha := fgV t
    refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr alq) (mul_nonneg akF.le ha.1), ?_⟩
    calc
      d * alpha t ≤ d * 1 := mul_le_mul_of_nonneg_left ha.2 akF.le
      _ = d := mul_one d
      _ < L := hdmem.2
  have hconvex (r : aZ) :
      @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
        {s : ℝ | (r, s) ∈ P.target} := by
    rw [htarget]
    change @Convex ℝ ℝ _ _ _ DistribMulAction.toDistribSMul.toSMul
      (Ioo (ell r) (upper r))
    exact convex_Ioo _ _
  let aSQ : ℝ × aZ → ℝ := fun z =>
    (1 - beta z.1) * height z.2 + beta z.1 * d
  have bVT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ aSQ :=
    ((contMDiff_const.sub (hbs.comp contMDiff_fst)).mul
      (ju.comp contMDiff_snd)).add
      ((hbs.comp contMDiff_fst).mul contMDiff_const)
  have d8b (t : ℝ) (r : aZ) : (r, aSQ (t, r)) ∈ P.target := by
    change (1 - beta t) * height r + beta t * d ∈
      {s : ℝ | (r, s) ∈ P.target}
    simpa only [smul_eq_mul] using
      (hconvex r (ieQ r) (ePt r)
        (sub_nonneg.mpr (fgW t).2) (fgW t).1 (by ring))
  let H0 : ℝ × aZ → M := fun z => e i (q z.2, d * alpha z.1)
  let H1 : ℝ × aZ → M := fun z => P.symm (z.2, aSQ z)
  have h0s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H0 := by
    apply hes.comp_contMDiff
      (((B i).symm.contMDiff.comp contMDiff_snd).prodMk
        (contMDiff_const.mul (has.comp contMDiff_fst)))
    intro z
    rw [aMX]
    exact ⟨mem_univ _, d8a z.1⟩
  have h1s : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H1 :=
    hPi.comp_contMDiff (contMDiff_snd.prodMk bVT)
      (fun z => d8b z.1 z.2)
  have ieS (t : ℝ) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun r : aZ => H0 (t, r)) :=
    sO (d * alpha t) (d8a t)
  have ieT (t : ℝ) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun r : aZ => H1 (t, r)) :=
    let r7 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun r : aZ => aSQ (t, r)) := by
      change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
        (fun r : aZ => (1 - beta t) * height r + beta t * d)
      exact (contMDiff_const.mul ju).add (contMDiff_const.mul contMDiff_const)
    P.symm.jBL hPi hPs (RiemannianMetric.alu 2)
      (fun r => aSQ (t, r)) r7 (d8b t)
  have ieU (t : ℝ) : range (fun r : aZ => H0 (t, r)) ⊆ U := by
    rintro x ⟨r, rfl⟩
    apply daB i hi
    rw [← ctM]
    apply (e i).map_source
    rw [aMX]
    exact ⟨mem_univ _, d8a t⟩
  have ieV (t : ℝ) : range (fun r : aZ => H1 (t, r)) ⊆ U := by
    rintro x ⟨r, rfl⟩
    exact bam ▸ P.map_target (d8b t r)
  have fgX (t : ℝ) (ht : 1 / 4 ≤ t) (r : aZ) :
      H0 (t, r) = e i (q r, d) := by
    dsimp only [H0]
    rw [bTa t ht, mul_one]
  have fgY (t : ℝ) (ht : t ≤ 3 / 4) (r : aZ) :
      H1 (t, r) = e i (q r, d) := by
    dsimp only [H1, aSQ]
    rw [aDA t ht, sub_zero, one_mul, zero_mul, add_zero]
    exact hjoin r
  let H : ℝ × aZ → M := fun z =>
    if z.1 ≤ 1 / 2 then H0 z else H1 z
  have hH0 (z : ℝ × aZ) (hz : z.1 < 3 / 4) : H z = H0 z := by
    change (if z.1 ≤ 1 / 2 then H0 z else H1 z) = H0 z
    split_ifs with ht
    · rfl
    · exact (fgY z.1 hz.le z.2).trans
        (fgX z.1 (by linarith) z.2).symm
  have hH1 (z : ℝ × aZ) (hz : 1 / 4 < z.1) : H z = H1 z := by
    change (if z.1 ≤ 1 / 2 then H0 z else H1 z) = H1 z
    split_ifs with ht
    · exact (fgX z.1 hz.le z.2).trans
        (fgY z.1 (by linarith) z.2).symm
    · rfl
  have hHs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H univ := by
    have ieW : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H0 univ :=
      h0s.contMDiffOn
    have ieX : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H1 univ :=
      h1s.contMDiffOn
    apply contMDiffOn_of_locally_contMDiffOn
    intro z _
    by_cases ht : z.1 < 3 / 4
    · refine ⟨{w : ℝ × aZ | w.1 < 3 / 4},
        isOpen_lt continuous_fst continuous_const, ht, ?_⟩
      exact ieW.congr_mono (fun w hw => hH0 w hw.2) (subset_univ _)
    · refine ⟨{w : ℝ × aZ | 1 / 4 < w.1},
        isOpen_lt continuous_const continuous_fst, ?_, ?_⟩
      · change (1 / 4 : ℝ) < z.1
        linarith
      · exact ieX.congr_mono (fun w hw => hH1 w hw.2) (subset_univ _)
  refine ⟨H, hHs.mono (subset_univ _), ?_, ?_, ?_⟩
  · intro t _
    by_cases ht : t ≤ 1 / 2
    · have hf : (fun r : aZ => H (t, r)) = fun r => H0 (t, r) := by
        funext r
        exact if_pos ht
      rw [hf]
      exact ⟨ieS t, ieU t⟩
    · have hf : (fun r : aZ => H (t, r)) = fun r => H1 (t, r) := by
        funext r
        exact if_neg ht
      rw [hf]
      exact ⟨ieT t, ieV t⟩
  · have ha0 : alpha 0 = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hf : (fun r : aZ => H (0, r)) =
        fun r => (C.b9 i).cO (q r, 0) := by
      funext r
      change (if (0 : ℝ) ≤ 1 / 2 then H0 (0, r) else H1 (0, r)) = _
      rw [if_pos (by norm_num)]
      dsimp only [H0]
      rw [ha0, mul_zero]
      exact as4 (q r)
    rw [hf, ← (C.b9 i).cRx]
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨q r, rfl⟩
    · rintro ⟨r, rfl⟩
      refine ⟨B i r, ?_⟩
      change (C.b9 i).cO ((B i).symm (B i r), 0) = _
      rw [(B i).symm_apply_apply]
  · have hb1 : beta 1 = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    rw [← ePu]
    congr 1
    funext r
    change (if (1 : ℝ) ≤ 1 / 2 then H0 (1, r) else H1 (1, r)) = _
    rw [if_neg (by norm_num)]
    dsimp only [H1, aSQ]
    rw [hb1, sub_self, zero_mul, one_mul, zero_add]
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem axp.adhS :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      H.X = Set.univ →
      ∀ (C : aaz g H.epsilon),
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := H.epsilon⁻¹
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        let q0 := ((C.b9 a).dD (C.b9 a).center).1
        ∀ (R : d9 g), R.epsilon = H.epsilon →
          R.center ∈ closure ((C.b9 b).region 0 L) →
          R.center ∉ U →
          (∀ c ∈ Set.Ioo (-L) 0,
            ¬ Disjoint R.carrier ((C.b9 a).region (-L) c)) →
          ∃ (P Q : d9 g),
            P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧
            Q.epsilon = H.epsilon ∧
            Q.center = (C.b9 a).cO (q0, -(17 * L / 20)) ∧
            (U ∪ R.carrier) ∪ Q.carrier = Set.univ ∧
            IsCompact (Set.univ : Set M) := by
  obtain ⟨oB, hpos, hcap, adhT⟩ :=
    axp.rS5.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon hX C a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L : ℝ := H.epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro R ekH afW hout aqe
  obtain ⟨P, Q, lo, rlo, rhi, hP, hQP, i6W, bTi,
    hlo, _, cIB, _, cIC, hcover⟩ :=
    adhT H hepsilon hX C a b hshape R ekH afW hout aqe
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have hfinite : C.shape.active.Finite := by
    rw [hshape]
    exact Set.finite_Icc a b
  have hold : IsCompact (⋃ i ∈ C.shape.active,
      (C.b9 i).cO '' (univ ×ˢ Icc (lo i) (3 * L / 4))) := by
    apply hfinite.isCompact_biUnion
    intro i hi
    apply (C.b9 i).kwq
    · simpa only [C.aaX i hi] using (hlo i hi).1
    · rw [C.aaX i hi]
      change 3 * L / 4 < L
      linarith
  have hR : IsCompact (R.cO '' (univ ×ˢ Icc rlo rhi)) := by
    apply R.kwq
    · simpa only [ekH] using cIB
    · simpa only [ekH] using cIC
  have hQ : IsCompact (Q.cO ''
      (univ ×ˢ Icc (-L / 2) (19 * L / 20))) := by
    apply Q.kwq
    · rw [i6W]
      change -L < -L / 2
      linarith
    · rw [i6W]
      change 19 * L / 20 < L
      linarith
  have hcompact : IsCompact ((U ∪ R.carrier) ∪ Q.carrier) := by
    rw [hcover]
    exact (hold.union hR).union hQ
  have hopen : IsOpen ((U ∪ R.carrier) ∪ Q.carrier) := by
    have hU : IsOpen U :=
      isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
    exact (hU.union R.rO).union Q.rO
  have nZ : (H.X ∩ ((U ∪ R.carrier) ∪ Q.carrier)).Nonempty := by
    refine ⟨R.center, ?_, Or.inl (Or.inr ?_)⟩
    · rw [hX]
      exact mem_univ _
    · exact R.abQ R.aay
  have adhU : H.X ⊆ (U ∪ R.carrier) ∪ Q.carrier :=
    H.bho.isPreconnected.subset_isClopen ⟨hcompact.isClosed, hopen⟩ nZ
  have oL : (U ∪ R.carrier) ∪ Q.carrier = univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    simpa only [hX] using adhU
  refine ⟨P, Q, hP, hQP, i6W, bTi, oL, ?_⟩
  simpa only [oL] using hcompact
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem axp.adhW :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      H.X = Set.univ →
      ∀ (C : aaz g H.epsilon),
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := H.epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        let q0 := (N.dD N.center).1
        ∀ (R : d9 g), R.epsilon = H.epsilon →
          R.center ∈ closure (B.region 0 L) →
          R.center ∉ U →
          (∀ c ∈ Set.Ioo (-L) 0,
            ¬ Disjoint R.carrier (N.region (-L) c)) →
          ∃ (P Q Rh : d9 g)
            (f hN hR : aZ → ℝ)
            (lo : ℤ → ℝ) (rlo rhi : ℝ),
            let TN := (Q.aMz.restr
              (Set.univ ×ˢ Set.Ioo (-L / 40) (L / 40))).trans
                N.aMz.symm
            let TR := (Q.aMz.restr
              (Set.univ ×ˢ Set.Ioo (-(13 * L / 50)) (-(6 * L / 25)))).trans
                Rh.aMz.symm
            P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧
            (Rh = R ∨ Rh = R.reverse) ∧
            Q.epsilon = H.epsilon ∧ Rh.epsilon = H.epsilon ∧
            Q.center = N.cO (q0, -(17 * L / 20)) ∧
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
            (∀ q, -(3 * L / 10) < f q ∧ f q < -(L / 5)) ∧
            Set.range (fun q : aZ =>
              B.cO (q, 3 * L / 4)) =
              Set.range (fun q : aZ =>
                Rh.cO (q, f q)) ∧
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hN ∧
            (∀ q, -(9 * L / 10) < hN q ∧ hN q < -(4 * L / 5)) ∧
            Set.range (fun q : aZ =>
              N.cO (q, hN q)) =
              Set.range (fun q : aZ => Q.cO (q, 0)) ∧
            ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ hR ∧
            (∀ q, -(L / 5) < hR q ∧ hR q < 19 * L / 20) ∧
            Set.range (fun q : aZ =>
              Rh.cO (q, hR q)) =
              Set.range (fun q : aZ => Q.cO (q, -L / 4)) ∧
            (∀ (q : aZ) (s : ℝ), s ∈ Set.Icc (-L / 40) (L / 40) →
              Q.cO (q, s) ∈ N.carrier ∧
              (N.dD (Q.cO (q, s))).2 ∈
                Set.Ioo (-(9 * L / 10)) (-(4 * L / 5)) ∧
              0 < N.scale * mvfderiv (𝓡 3)
                (fun x => (N.dD x).2) (Q.cO (q, s))
                (Q.aMA (Q.cO (q, s)))) ∧
            (∀ (q : aZ) (s : ℝ),
              s ∈ Set.Icc (-(13 * L / 50)) (-(6 * L / 25)) →
              Q.cO (q, s) ∈ Rh.carrier ∧
              (Rh.dD (Q.cO (q, s))).2 ∈
                Set.Ioo (-(L / 5)) (19 * L / 20) ∧
              0 < Rh.scale * mvfderiv (𝓡 3)
                (fun x => (Rh.dD x).2) (Q.cO (q, s))
                (Q.aMA (Q.cO (q, s)))) ∧
            TN.source = Set.univ ×ˢ Set.Ioo (-L / 40) (L / 40) ∧
            TN.target = N.dD '' Q.region (-L / 40) (L / 40) ∧
            ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
              TN TN.source ∧
            ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
              TN.symm TN.target ∧
            (∀ z ∈ TN.source, TN z = N.dD (Q.cO z)) ∧
            (∀ z ∈ TN.target,
              TN.symm z = Q.dD (N.cO z)) ∧
            TR.source = Set.univ ×ˢ
              Set.Ioo (-(13 * L / 50)) (-(6 * L / 25)) ∧
            TR.target = Rh.dD ''
              Q.region (-(13 * L / 50)) (-(6 * L / 25)) ∧
            ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
              TR TR.source ∧
            ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
              TR.symm TR.target ∧
            (∀ z ∈ TR.source, TR z = Rh.dD (Q.cO z)) ∧
            (∀ z ∈ TR.target,
              TR.symm z = Q.dD (Rh.cO z)) ∧
            (∀ i ∈ C.shape.active, -L < lo i ∧ lo i ≤ -L / 2) ∧
            lo a = -L / 2 ∧
            -L < rlo ∧ rlo ≤ rhi ∧ rhi < L ∧
            (U ∪ R.carrier) ∪ Q.carrier =
              ((⋃ i ∈ C.shape.active,
                (C.b9 i).cO ''
                  (Set.univ ×ˢ Set.Icc (lo i) (3 * L / 4))) ∪
                R.cO '' (Set.univ ×ˢ Set.Icc rlo rhi)) ∪
                Q.cO ''
                  (Set.univ ×ˢ Set.Icc (-(19 * L / 20)) (19 * L / 20)) := by
  obtain ⟨ec, hcp, dnB, adiC⟩ := axp.rS5.{u}
  obtain ⟨ej, hjp, _, hj⟩ :=
    aaz.gfP.{u}
  obtain ⟨eg, hgp, _, hg⟩ := d9.gxT.{u}
  obtain ⟨el, hlp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ev, hvp, _, d04⟩ := d9.i5l.{u}
  obtain ⟨ep, hpp, _, cxx⟩ := d9.gfQ.{u}
  obtain ⟨eo, hop, _, aAg⟩ :=
    d9.e56.{u} (η := (1 / 1000 : ℝ))
      (by constructor <;> norm_num)
  obtain ⟨eh, hhp, _, aPC⟩ :=
    d9.nq9.{u}
      (α := (1 : ℝ)) (by norm_num)
  obtain ⟨et, htp, _, adiD⟩ := d9.dRi.{u}
  let B0 : ℝ := Real.sqrt 2 * (Real.pi + 1)
  have hB0 : 0 < B0 := by dsimp only [B0]; positivity
  refine ⟨min ec (min ej (min eg (min el (min ev (min ep (min eo
    (min eh (min et (min (1 / 10000) (1 / (10000 * (B0 + Real.pi + 1)))))))))))),
    by positivity, (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g H hepsilon oL C a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  rcases le_min_iff.mp hepsilon with ⟨hec, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hej, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heg, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hel, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hev, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨hep, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heo, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨heh, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨het, hepsilon⟩
  rcases le_min_iff.mp hepsilon with ⟨_, c6k⟩
  let L : ℝ := H.epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let q0 := (N.dD N.center).1
  let height (A : d9 g) (x : M) : ℝ := (A.dD x).2
  let cross (A D : d9 g) (x : M) : ℝ := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (A.aMA x)
  let slab (A : d9 g) (c d : ℝ) : Set M :=
    A.cO '' (univ ×ˢ Icc c d)
  let F : M → ℝ := fun x => if x ∈ N.carrier then height N x else L
  dsimp only
  intro R heR hy hout aqe
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    exact ((aaD i).mp hi).1.trans ((aaD i).mp hi).2
  have ha : a ∈ C.shape.active := (aaD a).mpr ⟨le_rfl, hab⟩
  have hb : b ∈ C.shape.active := (aaD b).mpr ⟨hab, le_rfl⟩
  have heN : N.epsilon = H.epsilon := C.aaX a ha
  have heB : B.epsilon = H.epsilon := C.aaX b hb
  have small (A : d9 g) (heA : A.epsilon = H.epsilon)
      {e : ℝ} (h : H.epsilon ≤ e) : A.epsilon ≤ e := by rw [heA]; exact h
  have dom (A : d9 g) (heA : A.epsilon = H.epsilon)
      {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-L) L) : (q, s) ∈ A.acG :=
    ⟨mem_univ _, by simpa only [heA] using hs⟩
  have interval (A : d9 g) (heA : A.epsilon = H.epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [heA] using hs
  have coord (A : d9 g) (heA : A.epsilon = H.epsilon)
      {x : M} (hx : x ∈ A.carrier) : height A x ∈ Ioo (-L) L := by
    simpa only [heA] using (A.aa3 x hx).2
  obtain ⟨P, fnr, lo, rlo, rhi, hP, iwP, _, rTC, hlo, c6n,
    cIB, nno, cIC, rTD⟩ :=
    adiC H hec oL C a b hshape R heR hy hout aqe
  have d05 (A : d9 g) (heA : A.epsilon = H.epsilon)
      {c d : ℝ} (hc : -L < c) (hd : d < L) : slab A c d ⊆ A.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact A.acj (dom A heA ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩)
  have aed : (B0 + Real.pi + 1) * H.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ (by positivity : 0 < 10000 * (B0 + Real.pi + 1))).mp c6k
    nlinarith only [h]
  have bvc : B0 ≤ L / 10000 ∧ Real.pi ≤ L / 10000 := by
    have h := (le_div_iff₀ H.epsilon_pos).mpr aed
    have heq : (1 / 10000 : ℝ) / H.epsilon = L / 10000 := by dsimp only [L]; ring
    rw [heq] at h
    constructor <;> linarith only [h, hB0, Real.pi_pos]
  have cNh (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (x : M) (hxA : x ∈ A.carrier) (hxD : x ∈ D.carrier) :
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
    change |1 - sigma * D.scale * _| < (1 / 1000 : ℝ) at h
    have hh : |1 - sigma * cross A D x| < (1 / 1000 : ℝ) := by
      simpa only [cross, mul_assoc] using h
    exact ⟨sigma, oO, by linarith only [hL, (abs_lt.mp hh).2]⟩
  have ggj {sigma v : ℝ} (oO : sigma = 1 ∨ sigma = -1)
      (hv : 0 < v) (hsv : 0 < sigma * v) : sigma = 1 := by
    rcases oO with rfl | rfl
    · rfl
    · norm_num at hsv
      linarith only [hv, hsv]
  have c6l (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) (p : aZ) (s : ℝ)
      (hs : s ∈ Ioo (-L) L) (hx : A.cO (p, s) ∈ D.carrier)
      (hh : |height D (A.cO (p, s))| ≤ (99 / 100 : ℝ) * L)
      (hp : 0 < cross A D (A.cO (p, s))) :
      ∀ q : aZ, A.cO (q, s) ∈ D.carrier ∧
        |height D (A.cO (q, s)) - height D (A.cO (p, s))| ≤
          Real.pi ∧ 0 < cross A D (A.cO (q, s)) := by
    obtain ⟨hm, ho, sigma, oO, hc⟩ := d04 A D (small A heA hev)
      (heD.trans heA.symm) p s (interval A heA hs) hx (by simpa only [heD] using hh)
    have hsig : sigma = 1 := ggj oO hp (hc p).2
    subst sigma
    exact fun q => ⟨hm q, ho p q, by simpa only [one_mul] using (hc q).2⟩
  let line (A D : d9 g) (heA : A.epsilon = H.epsilon)
      (heD : D.epsilon = H.epsilon) := cNg A D (small A heA hel) (heD.trans heA.symm)
  have hBU : B.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  obtain ⟨Rh, f, hRh, buX, avs, hf0, nrb⟩ := hg B R (small B heB heg)
    (heR.trans heB.symm) (by simpa only [heB] using hy) (fun hx => hout (hBU hx))
  have amY : Rh.epsilon = H.epsilon := by rcases hRh with rfl | rfl <;> exact heR
  have gfR : Rh.carrier = R.carrier := by rcases hRh with rfl | rfl <;> rfl
  have c6m : Rh.center = R.center := by rcases hRh with rfl | rfl <;> rfl
  have hf (q : aZ) : -(3 * L / 10) < f q ∧ f q < -(L / 5) := by
    simpa only [heB] using hf0 q
  have r7 : range (fun q => B.cO (q, 3 * L / 4)) =
      range (fun q => Rh.cO (q, f q)) := by simpa only [heB] using nrb
  have hJ := hj C hej a b hshape Rh amY (by rw [c6m]; exact hy)
    (by rw [c6m]; exact hout) f hf r7
  change (∀ q, 7 * L / 10 < F (B.cO (q, 3 * L / 4))) ∧
    (∀ q s, -L < s → s ≤ -(L / 20) →
      Rh.cO (q, s) ∈ U ∧ -(L / 5) < F (Rh.cO (q, s))) at hJ
  have e57 (q : aZ) : 7 * L / 10 < F (Rh.cO (q, f q)) := by
    have hm : Rh.cO (q, f q) ∈ range (fun p => B.cO (p, 3 * L / 4)) := by
      rw [r7]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hm
    rw [← hp]
    exact hJ.1 p
  obtain ⟨w, hwR, hwN, hu0, hu1⟩ := Set.not_disjoint_iff.mp
    (aqe (-(199 * L / 200))
      ⟨by linarith only [hL], by linarith only [hL]⟩)
  change w ∈ N.carrier at hwN
  have bNR : w ∈ Rh.carrier := gfR.symm ▸ hwR
  let r0 := height Rh w
  let qr := (Rh.dD w).1
  let u := height N w
  change -L < u at hu0
  change u < -(199 * L / 200) at hu1
  have hRw : Rh.cO (qr, r0) = w := Rh.an7 bNR
  have hr0 : r0 ∈ Ioo (-(L / 20)) L := by
    refine ⟨?_, (coord Rh amY bNR).2⟩
    by_contra hnot
    have hh := (hJ.2 qr r0 (coord Rh amY bNR).1 (le_of_not_gt hnot)).2
    rw [hRw] at hh
    simp only [F, if_pos hwN] at hh
    linarith only [hh, hu1, hL]
  have gfS : 0 < cross Rh N w := by
    obtain ⟨sigma, oO, hs⟩ := cNh Rh N amY heN w bNR hwN
    rcases oO with rfl | rfl
    · simpa only [one_mul] using hs
    · have nrc : f qr ≤ r0 := by linarith only [(hf qr).2, hr0.1, hL]
      have ht0 := coord Rh amY bNR
      have w8 := line Rh N amY heN qr r0 (f qr) (-1) u (8 * L / 25)
        (interval Rh amY ht0) (avs qr) (Or.inr rfl) (by rw [hRw]; exact hwN)
        (by
          change 0 < (-1 : ℝ) * cross Rh N (Rh.cO (qr, r0))
          rw [hRw]
          exact hs) (by rw [heN]; exact hu0)
        (by rw [heN]; change _ < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_ge nrc] at ht
          rw [hRw]
          change u ≤ u + (-1) * (t - r0) - (1 / 100 : ℝ) * |t - r0| ∧
            u + (-1) * (t - r0) + (1 / 100 : ℝ) * |t - r0| ≤ 8 * L / 25
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          constructor <;> nlinarith only [(hf qr).1, hr0.2, ht.1, ht.2, hu1, hL])
      have j6 := w8 (f qr) right_mem_uIcc
      have hh := e57 qr
      simp only [F, if_pos j6.1] at hh
      linarith only [hh, j6.2.1.2, hL]
  let z := N.cO (q0, -(17 * L / 20))
  have hz0 : -(17 * L / 20) ∈ Ioo (-L) L :=
    ⟨by linarith only [hL], by linarith only [hL]⟩
  have hzN : z ∈ N.carrier := N.acj (dom N heN hz0)
  have cP5 : P.center = z := by
    rcases iwP with h | h
    · simpa only [h] using rTC
    · have hcenter : P.reverse.center = P.center := rfl
      simpa only [h, hcenter] using rTC
  have heP : P.epsilon = H.epsilon := H.aR8 P hP
  have hzP : z ∈ P.carrier := cP5 ▸ P.abQ P.aay
  obtain ⟨sigma, oO, hsig⟩ := cNh N P heN heP z hzN hzP
  obtain ⟨Q, hQP, heQ, bTi, fzE⟩ :
      ∃ Q : d9 g, (Q = P ∨ Q = P.reverse) ∧ Q.epsilon = H.epsilon ∧
        Q.center = z ∧ 0 < cross N Q z := by
    rcases oO with rfl | rfl
    · exact ⟨P, Or.inl rfl, heP, cP5, by simpa only [one_mul] using hsig⟩
    · refine ⟨P.reverse, Or.inr rfl, heP, cP5, ?_⟩
      have hneg : cross N P.reverse z = -(cross N P z) := by
        change P.scale * mvfderiv (𝓡 3) (fun y => -(P.dD y).2) z
          (N.aMA z) = _
        rw [mvfderiv_fun_neg]
        simp only [neg_apply, mul_neg, cross]
      rw [hneg]
      simpa only [neg_one_mul] using hsig
  have hzQ : z ∈ Q.carrier := bTi ▸ Q.abQ Q.aay
  have hQ0 : height Q z = 0 := by
    rw [← bTi]
    exact ((Q.aDr _).mp Q.aay).2
  have hNz : height N z = -(17 * L / 20) :=
    congrArg Prod.snd (N.aon (q0, -(17 * L / 20)) (interval N heN hz0))
  have aiz (t : ℝ) (ht : t ∈ Ioo (-L) (-(2 * L / 5))) :
      ∀ q : aZ, N.cO (q, t) ∈ Q.carrier ∧
        0 < cross N Q (N.cO (q, t)) ∧
        |height Q (N.cO (q, t)) - (t + 17 * L / 20)| ≤
          (1 / 100 : ℝ) * |t + 17 * L / 20| + Real.pi := by
    have htL : t ∈ Ioo (-L) L := ⟨ht.1, by linarith only [hL, ht.2]⟩
    have hbase := line N Q heN heQ q0 (-(17 * L / 20)) t 1 (-L / 2) (L / 2)
      (interval N heN hz0) (interval N heN htL) (Or.inl rfl) hzQ
      (by simpa only [cross, one_mul] using fzE)
      (by rw [heQ]; change -L < -L / 2; linarith only [hL])
      (by rw [heQ]; change L / 2 < L; linarith only [hL]) (by
        intro r hr
        have hrange : -L < r ∧ r < -(2 * L / 5) := by
          rcases le_total (-(17 * L / 20)) t with hst | hts
          · rw [uIcc_of_le hst] at hr
            constructor <;> linarith only [hL, hr.1, hr.2, ht.2]
          · rw [uIcc_of_ge hts] at hr
            constructor <;> linarith only [hL, hr.1, hr.2, ht.1]
        change -L / 2 ≤ height Q z + 1 * (r - -(17 * L / 20)) - _ ∧
          height Q z + 1 * (r - -(17 * L / 20)) + _ ≤ L / 2
        rw [hQ0]
        by_cases hnonneg : 0 ≤ r - -(17 * L / 20)
        · rw [abs_of_nonneg hnonneg]
          constructor <;> linarith only [hL, hrange.1, hrange.2]
        · rw [abs_of_neg (lt_of_not_ge hnonneg)]
          constructor <;> linarith only [hL, hrange.1, hrange.2])
    have hb := hbase t right_mem_uIcc
    have habs : |height Q (N.cO (q0, t))| ≤ (99 / 100 : ℝ) * L := by
      apply abs_le.mpr
      constructor <;> linarith only [hL, hb.2.1.1, hb.2.1.2]
    have hs := c6l N Q heN heQ q0 t htL hb.1 habs
      (by simpa only [one_mul] using hb.2.2.2)
    have zL : |height Q (N.cO (q0, t)) - (t + 17 * L / 20)| ≤
        (1 / 100 : ℝ) * |t + 17 * L / 20| := by
      have h := hb.2.2.1
      change |height Q (N.cO (q0, t)) - height Q z -
        1 * (t - -(17 * L / 20))| ≤ _ at h
      simpa only [hQ0, sub_zero, one_mul, sub_neg_eq_add] using h
    intro q
    have aE5 : |height Q (N.cO (q, t)) -
        height Q (N.cO (q0, t))| ≤ Real.pi := by
      simpa only [one_mul] using d9.nrd
        (N.nre Q (interval N heN htL) (fun p => (hs p).1))
        (α := (1 : ℝ)) (by norm_num) (fun p v =>
          aPC               N Q (small N heN heh) (small Q heQ heh)
            (p, t) (dom N heN htL) (hs p).1 v) q0 q
    refine ⟨(hs q).1, (hs q).2.2, ?_⟩
    exact (abs_sub_le (height Q (N.cO (q, t)))
      (height Q (N.cO (q0, t))) (t + 17 * L / 20)).trans
        (by linarith only [aE5, zL])
  have cXm := aiz u ⟨hu0, by linarith only [hL, hu1]⟩ (N.dD w).1
  rw [N.an7 hwN] at cXm
  have hwQ : w ∈ Q.carrier := cXm.1
  let t0 := height Q w
  have ht0 : -(4 * L / 25) < t0 ∧ t0 < -(7 * L / 50) := by
    have ht : |u + 17 * L / 20| ≤ 3 * L / 20 := by
      apply abs_le.mpr
      constructor <;> linarith only [hu0, hu1, hL]
    have he := abs_le.mp cXm.2.2
    constructor <;> nlinarith only [hL, he.1, he.2, ht, hu0, hu1, bvc.2]
  have ajv := cxx Rh N Q (small Rh amY hep) (small N heN hep)
    (small Q heQ hep) w bNR hwN hwQ gfS cXm.2.1
  have nrf := (cxx N N Q (small N heN hep) (small N heN hep)
    (small Q heQ hep) z hzN hzN hzQ
    (by simpa only [N.ePq hzN] using
      (zero_lt_one : (0 : ℝ) < 1)) fzE).2
  let qz := (Q.dD z).1
  have hQz : Q.cO (qz, 0) = z := by
    change Q.cO ((Q.dD z).1, 0) = z
    rw [← hQ0]
    exact Q.an7 hzQ
  have agO := c6l Q N heQ heN qz 0 ⟨by linarith only [hL], hL⟩
    (by rw [hQz]; exact hzN)
    (by
      rw [hQz, hNz, abs_neg, abs_of_pos (by positivity : 0 < 17 * L / 20)]
      linarith only [hL])
    (by rw [hQz]; exact nrf)
  have eAq (q : aZ) :
      -(43 * L / 50) < height N (Q.cO (q, 0)) ∧
        height N (Q.cO (q, 0)) < -(21 * L / 25) := by
    have hh := (agO q).2.1
    rw [hQz, hNz] at hh
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2, bvc.2]
  let qw := (Q.dD w).1
  have hQw : Q.cO (qw, t0) = w := Q.an7 hwQ
  have hdown := line Q Rh heQ amY qw t0 (-L / 4) 1 (-(17 * L / 100)) r0
    (interval Q heQ (coord Q heQ hwQ))
    (interval Q heQ ⟨by linarith only [hL], by linarith only [hL]⟩)
    (Or.inl rfl) (by rw [hQw]; exact bNR)
    (by
      change 0 < (1 : ℝ) * cross Q Rh (Q.cO (qw, t0))
      rw [hQw, one_mul]
      exact ajv.2)
    (by rw [amY]; change -L < _; linarith only [hL])
    (by rw [amY]; exact hr0.2) (by
      intro r hr
      rw [uIcc_of_ge (by linarith only [hL, ht0.1] : -L / 4 ≤ t0)] at hr
      rw [hQw, one_mul, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      constructor <;> linarith only [hL, hr.1, hr.2, hr0.1, ht0.2])
  let v := Q.cO (qw, -L / 4)
  have hv := hdown (-L / 4) right_mem_uIcc
  have e6w : -(17 * L / 100) < height Rh v ∧ height Rh v < 23 * L / 25 := by
    have hh := hv.2.2.1
    rw [hQw, one_mul, abs_of_neg (by linarith only [hL, ht0.1] : -L / 4 - t0 < 0)] at hh
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2,
      ht0.1, ht0.2, hr0.1, hr0.2]
  have dSB := c6l Q Rh heQ amY qw (-L / 4)
    ⟨by linarith only [hL], by linarith only [hL]⟩ hv.1
    (by apply abs_le.mpr; constructor <;> linarith only [hL, e6w.1, e6w.2])
    (by simpa only [one_mul] using hv.2.2.2)
  have i6P (q : aZ) :
      -(9 * L / 50) < height Rh (Q.cO (q, -L / 4)) ∧
        height Rh (Q.cO (q, -L / 4)) < 93 * L / 100 := by
    have hh := (dSB q).2.1
    constructor <;> linarith only [hL, (abs_le.mp hh).1, (abs_le.mp hh).2,
      e6w.1, e6w.2, bvc.2]
  have rTE (D : d9 g) (heD : D.epsilon = H.epsilon)
      (s0 delta a0 b0 c d : ℝ) (hs0 : s0 ∈ Ioo (-L) L)
      (hc : -L < c) (hd : d < L)
      (nW : c < a0 - (101 / 100 : ℝ) * delta)
      (apz : b0 + (101 / 100 : ℝ) * delta < d)
      (hstart : ∀ q : aZ, Q.cO (q, s0) ∈ D.carrier ∧
        a0 < height D (Q.cO (q, s0)) ∧
        height D (Q.cO (q, s0)) < b0 ∧
        0 < cross Q D (Q.cO (q, s0))) :
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-L) L → |s - s0| ≤ delta →
        Q.cO (q, s) ∈ D.carrier ∧
        height D (Q.cO (q, s)) ∈ Ioo c d ∧
        0 < cross Q D (Q.cO (q, s)) := by
    intro q s hs hdelta
    have hd0 : 0 ≤ delta := (abs_nonneg _).trans hdelta
    have hprefix (t : ℝ) (ht : t ∈ uIcc s0 s) : |t - s0| ≤ delta := by
      have c3X := abs_le.mp hdelta
      apply abs_le.mpr
      rcases le_total s0 s with hle | hge
      · rw [uIcc_of_le hle] at ht
        constructor <;> linarith only [ht.1, ht.2, c3X.2, hd0]
      · rw [uIcc_of_ge hge] at ht
        constructor <;> linarith only [ht.1, ht.2, c3X.1, hd0]
    have w8 := line Q D heQ heD q s0 s 1 c d
      (interval Q heQ hs0) (interval Q heQ hs) (Or.inl rfl) (hstart q).1
      (by simpa only [one_mul] using (hstart q).2.2.2)
      (by simpa only [heD] using hc) (by simpa only [heD] using hd) (by
        intro t ht
        have hp := hprefix t ht
        have c3X := abs_le.mp hp
        change c ≤ height D (Q.cO (q, s0)) +
            1 * (t - s0) - (1 / 100 : ℝ) * |t - s0| ∧
          height D (Q.cO (q, s0)) +
            1 * (t - s0) + (1 / 100 : ℝ) * |t - s0| ≤ d
        constructor <;> linarith only [nW, apz, (hstart q).2.1,
          (hstart q).2.2.1, c3X.1, c3X.2, hp])
    have hh := w8 s right_mem_uIcc
    have he := abs_le.mp hh.2.2.1
    have c3X := abs_le.mp hdelta
    refine ⟨hh.1, ⟨?_, ?_⟩, by simpa only [one_mul] using hh.2.2.2⟩ <;>
      linarith only [nW, apz, (hstart q).2.1, (hstart q).2.2.1,
        c3X.1, c3X.2, hdelta, he.1, he.2]
  have cjJ (q : aZ) (s : ℝ) (hs : s ∈ Icc (-L / 40) (L / 40)) :
      Q.cO (q, s) ∈ N.carrier ∧
      height N (Q.cO (q, s)) ∈ Ioo (-(9 * L / 10)) (-(4 * L / 5)) ∧
      0 < cross Q N (Q.cO (q, s)) := by
    apply rTE N heN 0 (L / 40) (-(43 * L / 50)) (-(21 * L / 25))
      (-(9 * L / 10)) (-(4 * L / 5))
      ⟨by linarith only [hL], hL⟩
      (by linarith only [hL]) (by linarith only [hL])
      (by linarith only [hL]) (by linarith only [hL])
      (fun p => ⟨(agO p).1, (eAq p).1,
        (eAq p).2, (agO p).2.2⟩) q s
      ⟨by linarith only [hL, hs.1], by linarith only [hL, hs.2]⟩
    exact abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have cjK (q : aZ) (s : ℝ)
      (hs : s ∈ Icc (-(13 * L / 50)) (-(6 * L / 25))) :
      Q.cO (q, s) ∈ Rh.carrier ∧
      height Rh (Q.cO (q, s)) ∈ Ioo (-(L / 5)) (19 * L / 20) ∧
      0 < cross Q Rh (Q.cO (q, s)) := by
    apply rTE Rh amY (-L / 4) (L / 100) (-(9 * L / 50)) (93 * L / 100)
      (-(L / 5)) (19 * L / 20)
      ⟨by linarith only [hL], by linarith only [hL]⟩
      (by linarith only [hL]) (by linarith only [hL])
      (by linarith only [hL]) (by linarith only [hL])
      (fun p => ⟨(dSB p).1, (i6P p).1,
        (i6P p).2, (dSB p).2.2⟩) q s
      ⟨by linarith only [hL, hs.1], by linarith only [hL, hs.2]⟩
    apply abs_le.mpr
    constructor <;> linarith only [hs.1, hs.2]
  have rTF (D : d9 g) (heD : D.epsilon = H.epsilon)
      (s c d : ℝ) (hs : s ∈ Ioo (-L) L)
      (hm : ∀ q : aZ, Q.cO (q, s) ∈ D.carrier)
      (aq1 : ∀ q : aZ, c < height D (Q.cO (q, s)) ∧
        height D (Q.cO (q, s)) < d) :
      ∃ h : aZ → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h ∧
        (∀ q, c < h q ∧ h q < d) ∧
        range (fun q => D.cO (q, h q)) =
          range (fun q => Q.cO (q, s)) := by
    obtain ⟨⟨h, hsm, hdom, rTG⟩, _⟩ := adiD D Q
      (small D heD het) (small Q heQ het) s (interval Q heQ hs) hm
    refine ⟨h, hsm, ?_, rTG⟩
    intro q
    have hx : D.cO (q, h q) ∈ range (fun p => Q.cO (p, s)) := by
      rw [← rTG]
      exact mem_range_self q
    obtain ⟨p, hp⟩ := hx
    change Q.cO (p, s) = D.cO (q, h q) at hp
    have hbound := aq1 p
    rw [hp] at hbound
    simpa only [height, D.aon (q, h q) (hdom q)] using hbound
  have hzero : (0 : ℝ) ∈ Icc (-L / 40) (L / 40) := by
    constructor <;> linarith only [hL]
  have aiw : -L / 4 ∈ Icc (-(13 * L / 50)) (-(6 * L / 25)) := by
    constructor <;> linarith only [hL]
  obtain ⟨hN, adiE, adiF, jEx⟩ :=
    rTF N heN 0 (-(9 * L / 10)) (-(4 * L / 5))
      ⟨by linarith only [hL], hL⟩ (fun q => (cjJ q 0 hzero).1)
      (fun q => (cjJ q 0 hzero).2.1)
  obtain ⟨hR, fTL, mo9, mpt⟩ :=
    rTF Rh amY (-L / 4) (-(L / 5)) (19 * L / 20)
      ⟨by linarith only [hL], by linarith only [hL]⟩
      (fun q => (cjK q (-L / 4) aiw).1)
      (fun q => (cjK q (-L / 4) aiw).2.1)
  have transition (D : d9 g) (c d : ℝ) (hc : -L < c) (hd : d < L)
      (hsub : ∀ (q : aZ) (s : ℝ), s ∈ Ioo c d →
        Q.cO (q, s) ∈ D.carrier) :
      let J := univ ×ˢ Ioo c d
      let T := (Q.aMz.restr J).trans
        D.aMz.symm
      T.source = J ∧ T.target = D.dD '' Q.region c d ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ T T.source ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ T.symm T.target ∧
      (∀ z ∈ T.source, T z = D.dD (Q.cO z)) ∧
      (∀ z ∈ T.target, T.symm z = Q.dD (D.cO z)) := by
    let J : Set e8 := univ ×ˢ Ioo c d
    let T := (Q.aMz.restr J).trans
      D.aMz.symm
    change T.source = J ∧ T.target = D.dD '' Q.region c d ∧
      ContMDiffOn _ _ ∞ T T.source ∧ ContMDiffOn _ _ ∞ T.symm T.target ∧
      (∀ z ∈ T.source, T z = D.dD (Q.cO z)) ∧
      (∀ z ∈ T.target, T.symm z = Q.dD (D.cO z))
    have cRD : IsOpen J := isOpen_univ.prod isOpen_Ioo
    have kxM : J ⊆ Q.acG := by
      intro z hz
      exact dom Q heQ ⟨hc.trans hz.2.1, hz.2.2.trans hd⟩
    have hsrc : T.source = J := by
      change ((Q.aMz.restr J).trans
        D.aMz.symm).source = J
      rw [OpenPartialHomeomorph.trans_source,
        Q.aMz.restr_source' J cRD]
      apply Subset.antisymm
      · intro z hz
        exact hz.1.2
      · intro z hz
        exact ⟨⟨kxM hz, hz⟩, hsub z.1 z.2 hz.2⟩
    have himg : Q.cO '' J = Q.region c d := by
      apply Subset.antisymm
      · rintro x ⟨z, hz, rfl⟩
        refine ⟨Q.acj (kxM hz), ?_⟩
        rw [Q.aib (kxM hz)]
        exact hz.2
      · intro x hx
        exact ⟨Q.dD x, ⟨mem_univ _, hx.2⟩,
          Q.an7 hx.1⟩
    have aKg : T.target = D.dD '' Q.region c d := by
      rw [← T.image_source_eq_target, hsrc, ← himg]
      change (fun z => D.dD (Q.cO z)) '' J =
        D.dD '' (Q.cO '' J)
      exact (image_image _ _ _).symm
    have htarget (z : e8) (hz : z ∈ T.target) :
        z ∈ D.acG ∧ D.cO z ∈ Q.carrier := by
      rw [aKg] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hxD : x ∈ D.carrier := by
        have hm := hsub (Q.dD x).1 (Q.dD x).2 hx.2
        rwa [Q.an7 hx.1] at hm
      exact ⟨D.aa3 x hxD,
        by rw [D.an7 hxD]; exact hx.1⟩
    refine ⟨hsrc, aKg, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rw [hsrc]
      exact D.afX.comp (Q.acz.mono kxM)
        (fun z hz => hsub z.1 z.2 hz.2)
    · exact Q.afX.comp
        (D.acz.mono (fun z hz => (htarget z hz).1))
        (fun z hz => (htarget z hz).2)
  obtain ⟨adiG, adiH, adiI, adiJ, adiK, adiL⟩ :=
    transition N (-L / 40) (L / 40)
      (by linarith only [hL]) (by linarith only [hL])
      (fun q s hs => (cjJ q s ⟨hs.1.le, hs.2.le⟩).1)
  obtain ⟨adiM, adiN, adiO, adiP, adiQ, adiR⟩ :=
    transition Rh (-(13 * L / 50)) (-(6 * L / 25))
      (by linarith only [hL]) (by linarith only [hL])
      (fun q s hs => (cjK q s ⟨hs.1.le, hs.2.le⟩).1)
  let K : Set M := ⋃ i ∈ C.shape.active, slab (C.b9 i) (lo i) (3 * L / 4)
  change (U ∪ R.carrier) ∪ fnr.carrier =
    (K ∪ slab R rlo rhi) ∪ slab fnr (-L / 2) (19 * L / 20) at rTD
  have aap : fnr.carrier = Q.carrier := by
    rcases iwP with rfl | rfl <;> rcases hQP with rfl | rfl <;> rfl
  have adiS : slab fnr (-L / 2) (19 * L / 20) ⊆
      slab Q (-(19 * L / 20)) (19 * L / 20) := by
    rintro x ⟨⟨q, s⟩, hs, rfl⟩
    rcases iwP with rfl | rfl <;> rcases hQP with rfl | rfl
    · exact ⟨(q, s), ⟨mem_univ _, by
        constructor <;> linarith only [hL, hs.2.1, hs.2.2]⟩, rfl⟩
    · refine ⟨(q, -s), ⟨mem_univ _, ?_⟩, ?_⟩
      · constructor <;> linarith only [hL, hs.2.1, hs.2.2]
      · simp only [d9.reverse, neg_neg]
    · refine ⟨(q, -s), ⟨mem_univ _, ?_⟩, rfl⟩
      constructor <;> linarith only [hL, hs.2.1, hs.2.2]
    · exact ⟨(q, s), ⟨mem_univ _, by
        constructor <;> linarith only [hL, hs.2.1, hs.2.2]⟩, rfl⟩
  have hcover : (U ∪ R.carrier) ∪ Q.carrier =
      (K ∪ slab R rlo rhi) ∪ slab Q (-(19 * L / 20)) (19 * L / 20) := by
    apply Subset.antisymm
    · intro x hx
      have ajL : x ∈ (U ∪ R.carrier) ∪ fnr.carrier := by rwa [aap]
      rw [rTD] at ajL
      exact ajL.elim Or.inl (fun h => Or.inr (adiS h))
    · rintro x ((hx | hx) | hx)
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨i, hi,
          d05 (C.b9 i) (C.aaX i hi) (hlo i hi).1
            (by linarith only [hL]) hxi⟩))
      · exact Or.inl (Or.inr (d05 R heR cIB cIC hx))
      · exact Or.inr (d05 Q heQ
          (by linarith only [hL]) (by linarith only [hL]) hx)
  exact ⟨P, Q, Rh, f, hN, hR, lo, rlo, rhi, hP, hQP, hRh, heQ, amY, bTi,
    buX, hf, r7, adiE, adiF, jEx, fTL, mo9, mpt,
    cjJ, cjK, adiG, adiH, adiI, adiJ, adiK, adiL,
    adiM, adiN, adiO, adiP, adiQ, adiR, hlo, c6n,
    cIB, nno, cIC, hcover⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.i5h :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g) (D : aaz g C0.epsilon)
        {b : ℤ},
      C0.epsilon ≤ oB →
      C1.epsilon = C0.epsilon →
      D.shape = ae6.finite 0 b →
      D.b9 0 = C0.j9 →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      (∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C0.carrier) →
      (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
        closure ((D.b9 i).region (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹) ⊆
            (D.b9 (i + 1)).carrier ∧
          closure ((D.b9 (i + 1)).region
              (-C0.epsilon⁻¹) (-C0.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) →
      (¬ (C0.carrier \ C0.j9.region
        (C0.epsilon⁻¹ / 2) C0.epsilon⁻¹ ⊆ C1.core)) →
      ∀ y : M, y ∈ C1.core →
      y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) →
      y ∉ C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) →
      ((C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) ∩
        C1.aa4).Nonempty →
      let V : TopologicalSpace.Opens M :=
        ⟨C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier),
          C0.rO.union
            (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
      let V0 : TopologicalSpace.Opens M := ⟨C0.carrier, C0.rO⟩
      ∃ d : Diffeomorph (𝓡 3) (𝓡 3) V V0 ∞,
        (∀ x : V, x.val ∈ C0.vQ ∪
            C0.j9.region (-C0.epsilon⁻¹) 0 → (d x).val = x.val) ∧
        (∀ x : V0, x.val ∈ C0.vQ ∪
            C0.j9.region (-C0.epsilon⁻¹) 0 → (d.symm x).val = x.val) ∧
        y ∈ closure (V : Set M) ∧
        ∃ (R : d9 g) (f : aZ → ℝ)
          (N : d9 g) (s : ℝ),
          (R = C1.tZ ∨ R = C1.tZ.reverse) ∧
          R.epsilon = C1.epsilon ∧ R.carrier = C1.tZ.carrier ∧
          R.lK = C1.aa4 ∧
          R.carrier ∩ C1.core = R.region (-C1.epsilon⁻¹) 0 ∧
          R.carrier ∩ C1.j9.carrier = R.region 0 C1.epsilon⁻¹ ∧
          ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧
          (∀ q, f q ∈ Ico (0 : ℝ) C1.epsilon⁻¹) ∧
          s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ ∧
          range (fun q : aZ => R.cO (q, f q)) =
            range (fun q : aZ => N.cO (q, s)) ∧
          range (fun q : aZ =>
            R.cO (q, f q)) ⊆ (V : Set M) ∧
          ((C1.aa4 ⊆ (V : Set M) ∧
              N = R ∧ s = 0 ∧ f = fun _ => 0) ∨
            ∃ z : M,
              z ∈ C1.aa4 ∧ z ∈ frontier (V : Set M) ∧
              z ∉ (V : Set M) ∧
              z ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) ∧
              z ∉ (D.b9 b).carrier ∧ y ≠ z ∧
              N = D.b9 b ∧ s = 3 * C0.epsilon⁻¹ / 4 ∧
              (∀ q, C0.epsilon⁻¹ / 5 < f q ∧
                f q < 3 * C0.epsilon⁻¹ / 10) ∧
              range (fun q : aZ =>
                R.cO (q, f q)) ⊆ C1.j9.carrier) := by
  obtain ⟨baE, hG, b0u, r7⟩ :=
    d9.adaN.{u}
  obtain ⟨bFO, hF, _, adaO⟩ :=
    nJ.rPo.{u}
  refine ⟨min baE bFO, lt_min hG hF,
    (min_le_left _ _).trans b0u, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 D b hepsilon heq hshape hstart hsep hout aG2 hno
    y aMC a3k aoF nZ
  classical
  let V : Set M := C0.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)
  have in9 : C0.epsilon ≤ baE := hepsilon.trans (min_le_left _ _)
  have adaP : C0.epsilon ≤ bFO := hepsilon.trans (min_le_right _ _)
  have hL : 0 < C0.epsilon⁻¹ := inv_pos.mpr C0.epsilon_pos
  have hL1 : 0 < C1.epsilon⁻¹ := inv_pos.mpr C1.epsilon_pos
  have hnonneg : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    exact hi.1.trans hi.2
  have hb : b ∈ D.shape.active := by
    rw [hshape]
    exact ⟨hnonneg, le_rfl⟩
  have g0Y : (D.b9 b).epsilon = C0.epsilon := D.aaX b hb
  have hlast : (D.b9 b).carrier ⊆ V := by
    intro x hx
    exact Or.inr (mem_iUnion₂.mpr ⟨b, hb, hx⟩)
  have mo : (D.b9 b).region 0 C0.epsilon⁻¹ ⊆ V := fun _ hx => hlast hx.1
  have hyV : y ∈ closure V := closure_mono mo a3k
  obtain ⟨d, hd, hdi⟩ := adaO C0 D hshape adaP hstart hsep hout
  obtain ⟨R, hR, heR, hRc, hRs, chT, iu2⟩ := C1.i5A
  refine ⟨d, hd, hdi, hyV, ?_⟩
  rcases C0.adaQ C1 D hshape hstart aG2
      nZ with aRG | ⟨z, rQb, avH, hzV, dDN, i5I⟩
  · refine ⟨R, fun _ => 0, R, 0, hR, heR, hRc, hRs, chT, iu2,
      contMDiff_const, ?_, ?_, rfl, ?_, Or.inl ⟨aRG, rfl, rfl, rfl⟩⟩
    · intro q
      exact ⟨le_rfl, hL1⟩
    · simpa only [heR] using
        (show (0 : ℝ) ∈ Ioo (-C1.epsilon⁻¹) C1.epsilon⁻¹ from
          ⟨neg_lt_zero.mpr hL1, hL1⟩)
    · rw [R.cRx, hRs]
      exact aRG
  · have d8F : z ∈ C1.aa4 := by
      simpa only [C1.ar5] using rQb
    have fVb : C1.tZ.epsilon = (D.b9 b).epsilon :=
      C1.aA0.trans (heq.trans g0Y.symm)
    have adaR : (D.b9 b).epsilon ≤ baE := by
      simpa only [g0Y] using in9
    have adaS : z ∈ closure ((D.b9 b).region 0 (D.b9 b).epsilon⁻¹) := by
      simpa only [g0Y] using dDN
    obtain ⟨Rsg, fsg, noz, hfsg, noA, adaU, hsg⟩ :=
      r7 (D.b9 b) C1.tZ adaR fVb z rQb
        adaS i5I
    have adaV : Rsg.epsilon = C1.epsilon := by
      rcases noz with rfl | rfl <;> exact C1.aA0
    have hbounds (q : aZ) :
        -(3 * C0.epsilon⁻¹ / 10) < fsg q ∧ fsg q < -(C0.epsilon⁻¹ / 5) := by
      simpa only [g0Y] using adaU q
    have kwO (q : aZ) : fsg q < 0 := by
      linarith only [hL, (hbounds q).2]
    have i1X :
        range (fun q : aZ =>
          (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) =
        range (fun q : aZ => Rsg.cO (q, fsg q)) := by
      simpa only [g0Y] using hsg
    obtain ⟨_, _, _, hyne, kH⟩ :=
      C0.adaW C1 D hshape hstart hsep
        Rsg fsg noz noA kwO i1X y z aMC a3k aoF d8F
        dDN i5I
    have ksI : range (fun q : aZ =>
        (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) ⊆
          C1.j9.carrier := by
      rcases kH with adX | hbad
      · exact adX
      · exact (hno hbad.2).elim
    have hne : Rsg ≠ R := by
      intro he
      let q := (Rsg.dD Rsg.center).1
      have hdom : (q, fsg q) ∈ Rsg.acG := ⟨mem_univ _, noA q⟩
      have hxneg : Rsg.cO (q, fsg q) ∈ Rsg.region (-C1.epsilon⁻¹) 0 := by
        refine ⟨Rsg.acj hdom, ?_⟩
        rw [Rsg.aib hdom]
        exact ⟨by simpa only [adaV] using (noA q).1, kwO q⟩
      have adaX : Rsg.carrier ∩ C1.core = Rsg.region (-C1.epsilon⁻¹) 0 := by
        simpa only [he] using chT
      have aj8 : Rsg.cO (q, fsg q) ∈ C1.core :=
        (show Rsg.cO (q, fsg q) ∈ Rsg.carrier ∩ C1.core from
          adaX.symm ▸ hxneg).2
      have arW : Rsg.cO (q, fsg q) ∈ C1.j9.carrier := by
        apply ksI
        rw [i1X]
        exact ⟨q, rfl⟩
      have bty : Rsg.cO (q, fsg q) ∈ C1.vQ := by
        rw [C1.ar6] at aj8
        exact interior_subset aj8
      rw [C1.al8] at bty
      exact bty.2 arW
    have aCw (q : aZ) :
        R.cO (q, -fsg q) = Rsg.cO (q, fsg q) := by
      rcases hR with hR0 | hR0 <;> rcases noz with hS0 | hS0
      · exact (hne (hS0.trans hR0.symm)).elim
      · rw [hR0, hS0]
        rfl
      · rw [hR0, hS0]
        change C1.tZ.cO (q, -(-fsg q)) =
          C1.tZ.cO (q, fsg q)
        rw [neg_neg]
      · exact (hne (hS0.trans hR0.symm)).elim
    have hfpos (q : aZ) :
        C0.epsilon⁻¹ / 5 < -fsg q ∧ -fsg q < 3 * C0.epsilon⁻¹ / 10 := by
      constructor <;> linarith only [(hbounds q).1, (hbounds q).2]
    have avs (q : aZ) : -fsg q ∈ Ico (0 : ℝ) C1.epsilon⁻¹ := by
      change 0 ≤ -fsg q ∧ -fsg q < C1.epsilon⁻¹
      rw [heq]
      constructor <;> linarith only [hL, (hfpos q).1, (hfpos q).2]
    have hs : 3 * C0.epsilon⁻¹ / 4 ∈
        Ioo (-(D.b9 b).epsilon⁻¹) (D.b9 b).epsilon⁻¹ := by
      rw [g0Y]
      constructor <;> linarith only [hL]
    have oW : range (fun q : aZ => R.cO (q, -fsg q)) =
        range (fun q : aZ =>
          (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) := by
      calc
        _ = range (fun q : aZ => Rsg.cO (q, fsg q)) := by
          congr 1
          funext q
          exact aCw q
        _ = _ := i1X.symm
    have kuQ : range (fun q : aZ =>
        R.cO (q, -fsg q)) ⊆ V := by
      rw [oW]
      rintro x ⟨q, rfl⟩
      exact hlast ((D.b9 b).acj ⟨mem_univ _, hs⟩)
    have adaY : range (fun q : aZ =>
        R.cO (q, -fsg q)) ⊆ C1.j9.carrier := by
      rw [oW]
      exact ksI
    refine ⟨R, fun q => -fsg q, D.b9 b, 3 * C0.epsilon⁻¹ / 4,
      hR, heR, hRc, hRs, chT, iu2, contDiff_neg.contMDiff.comp hfsg,
      avs, hs, oW, kuQ, Or.inr ?_⟩
    exact ⟨z, d8F, avH, hzV, dDN, i5I, hyne,
      rfl, rfl, hfpos, adaY⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem avV.ac7w :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : avV g), H.epsilon ≤ oB →
      ∀ (C : nJ g), C ∈ H.caps →
      (H.X ∩ C.carrier).Nonempty →
      (∃ K : aKh g,
        K.cap = C ∧ K.iG.epsilon = H.epsilon ∧ H.X ⊆ K.carrier) ∨
      (∃ (b : ℤ) (D : aaz g C.epsilon),
        0 ≤ b ∧ D.shape = ae6.finite 0 b ∧
        D.axq = insert C.j9 H.vP ∧ D.b9 0 = C.j9 ∧
        (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) ∧
        (∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∈ H.X \ C.carrier) ∧
        (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          closure ((D.b9 i).region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ⊆
              (D.b9 (i + 1)).carrier ∧
            closure ((D.b9 (i + 1)).region
                (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆ (D.b9 i).carrier) ∧
        (∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
          (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 C.epsilon⁻¹) ∧
            (D.b9 (i + 1)).center ∉ (D.b9 i).carrier) ∧
        ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
          y ∈ C1.core ∧
          y ∉ C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
          y ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹)) := by
  classical
  obtain ⟨avU, hS, cIk, chL⟩ :=
    avV.ac7x.{u}
  obtain ⟨byq, hT, _, ajU⟩ :=
    nJ.rO0.{u}
  obtain ⟨bFO, hF, _, afW⟩ :=
    aaz.jBT.{u}
  refine ⟨min avU (min byq bFO), lt_min hS (lt_min hT hF),
    (min_le_left _ _).trans cIk, ?_⟩
  intro M _ _ _ _ _ _ g H he C hC nZ
  have hCe : C.epsilon = H.epsilon := H.aPS C hC
  have heT : C.epsilon ≤ byq := by
    rw [hCe]
    exact he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heF : C.epsilon ≤ bFO := by
    rw [hCe]
    exact he.trans ((min_le_right _ _).trans (min_le_right _ _))
  let U (D : aaz g C.epsilon) : Set M :=
    ⋃ i ∈ D.shape.active, (D.b9 i).carrier
  let Stop (b : ℤ) (D : aaz g C.epsilon) : Prop :=
    H.X ⊆ C.carrier ∪ U D ∨
      ∃ C1 ∈ H.caps, ∃ y ∈ H.X,
        y ∈ C1.core ∧ y ∉ C.carrier ∪ U D ∧
          y ∈ closure ((D.b9 b).region 0 C.epsilon⁻¹)
  have fo4 (D : aaz g C.epsilon)
      (hzero : (0 : ℤ) ∈ D.shape.active)
      (fO : ∀ i ∈ D.shape.active, 0 ≤ i)
      (hstart : D.b9 0 = C.j9)
      (hsep : ∀ i ∈ D.shape.active, (D.b9 i).IsSeparating)
      (hout : ∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C.carrier)
      (hcover : H.X ⊆ C.carrier ∪ U D) :
      ∃ K : aKh g,
        K.cap = C ∧ K.iG.epsilon = H.epsilon ∧ H.X ⊆ K.carrier := by
    obtain ⟨K, bVq, igl, _, _, bXU⟩ :=
      ajU C D heT hzero fO hstart hsep hout
    refine ⟨K, bVq, igl.trans hCe, ?_⟩
    rw [bXU]
    exact hcover
  obtain ⟨b, E, hb0, _, hshape, hsource, eZk, alI, hstart,
    hsep, akf, aG2, bcq, _, ePh⟩ :=
    chL H (he.trans (min_le_left _ _)) C hC nZ
  have nng (n : ℕ) : 0 ≤ b n := by
    have h := eZk (Nat.zero_le n)
    rwa [hb0] at h
  by_cases hfinite : ∃ n, Stop (b n) (E n)
  · obtain ⟨n, hn⟩ := hfinite
    rcases hn with cf0 | lP
    · have hzero : (0 : ℤ) ∈ (E n).shape.active := by
        rw [hshape n]
        exact ⟨le_rfl, nng n⟩
      have fO : ∀ i ∈ (E n).shape.active, (0 : ℤ) ≤ i := by
        intro i hi
        rw [hshape n] at hi
        exact hi.1
      exact Or.inl (fo4 (E n) hzero fO (hstart n) (hsep n)
        (fun i hi hi0 => (akf n i hi hi0).2) cf0)
    · exact Or.inr ⟨b n, E n, nng n, hshape n, hsource n, hstart n,
        hsep n, akf n, aG2 n, bcq n, lP⟩
  have hnot (n : ℕ) : ¬ Stop (b n) (E n) := fun hn => hfinite ⟨n, hn⟩
  have hbn (n : ℕ) : b n = (n : ℤ) := by
    induction n with
    | zero => exact hb0
    | succ n ih =>
      simpa only [Int.natCast_succ, ih] using ePh n (hnot n)
  have aaD (n : ℕ) (i : ℤ) : i ∈ (E n).shape.active ↔ 0 ≤ i ∧ i ≤ b n := by
    rw [hshape n]
    rfl
  have hmono : Monotone (fun n => (E n).shape.active) := by
    intro n m hnm i hi
    have hii := (aaD n i).mp hi
    exact (aaD m i).mpr ⟨hii.1, hii.2.trans (eZk hnm)⟩
  obtain ⟨D, dBN, _, bS5⟩ :=
    aaz.jBH E (fun _ => 0) b hshape
      (fun n => hmono (Nat.le_succ n)) alI
      (fun n => (hsource n).trans (hsource 0).symm)
  have ac7y : D.shape.active = Ici (0 : ℤ) := by
    rw [dBN]
    ext i
    constructor
    · intro hi
      obtain ⟨n, hn⟩ := mem_iUnion.mp hi
      exact ((aaD n i).mp hn).1
    · intro hi
      refine mem_iUnion.mpr ⟨i.toNat, (aaD i.toNat i).mpr ⟨hi, ?_⟩⟩
      rw [hbn, Int.toNat_of_nonneg (show 0 ≤ i from hi)]
  have cIj (i : ℤ) : i ∈ D.shape.active ↔ 0 ≤ i := by
    rw [ac7y]
    rfl
  have kwm : D.shape = ae6.forward 0 := by
    cases hs : D.shape with
    | finite a c =>
      have hzero : a ≤ 0 ∧ 0 ≤ c := by
        simpa only [hs, ae6.active, mem_Icc] using (cIj 0).mpr le_rfl
      have hnonneg : 0 ≤ c + 1 := by omega
      have hnext : a ≤ c + 1 ∧ c + 1 ≤ c := by
        simpa only [hs, ae6.active, mem_Icc] using (cIj (c + 1)).mpr hnonneg
      omega
    | forward a =>
      have hle : a ≤ 0 := by
        simpa only [hs, ae6.active, mem_Ici] using (cIj 0).mpr le_rfl
      have ha : a ∈ D.shape.active := by
        rw [hs]
        change a ≤ a
        exact le_rfl
      have hge : 0 ≤ a := (cIj a).mp ha
      have ha0 : a = 0 := le_antisymm hle hge
      rw [ha0]
    | backward c =>
      have hneg : min c (-1) ∈ D.shape.active := by
        rw [hs]
        change min c (-1) ≤ c
        exact min_le_left _ _
      have hnonneg : 0 ≤ min c (-1) := (cIj _).mp hneg
      have hle : min c (-1) ≤ -1 := min_le_right _ _
      omega
    | aD7 =>
      have hneg : (-1 : ℤ) ∈ D.shape.active := by
        rw [hs]
        exact mem_univ _
      have hnonneg : (0 : ℤ) ≤ -1 := (cIj _).mp hneg
      omega
  have agz {i : ℤ} (hi : i ∈ D.shape.active) : ∃ n, i ∈ (E n).shape.active := by
    rw [dBN] at hi
    exact mem_iUnion.mp hi
  have agh {i j : ℤ} (hi : i ∈ D.shape.active) (hj : j ∈ D.shape.active) :
      ∃ n, i ∈ (E n).shape.active ∧ j ∈ (E n).shape.active := by
    obtain ⟨n, hn⟩ := agz hi
    obtain ⟨m, hm⟩ := agz hj
    exact ⟨max n m, hmono (Nat.le_max_left _ _) hn,
      hmono (Nat.le_max_right _ _) hm⟩
  have fY1 : (0 : ℤ) ∈ (E 0).shape.active :=
    (aaD 0 0).mpr ⟨le_rfl, nng 0⟩
  have nnh : D.b9 0 = C.j9 :=
    (bS5 0 0 fY1).trans (hstart 0)
  have iKX : ∀ i ∈ D.shape.active, (D.b9 i).IsSeparating := by
    intro i hi
    obtain ⟨n, hn⟩ := agz hi
    rw [bS5 n i hn]
    exact hsep n i hn
  have gx2 : ∀ i ∈ D.shape.active, 0 < i →
      (D.b9 i).center ∈ H.X \ C.carrier := by
    intro i hi hi0
    obtain ⟨n, hn⟩ := agz hi
    rw [bS5 n i hn]
    exact akf n i hn hi0
  have gx3 : ∀ i ∈ D.shape.active, i + 1 ∈ D.shape.active →
      (D.b9 (i + 1)).center ∈ closure ((D.b9 i).region 0 C.epsilon⁻¹) ∧
        (D.b9 (i + 1)).center ∉ (D.b9 i).carrier := by
    intro i hi hi1
    obtain ⟨n, hni, eLd⟩ := agh hi hi1
    rw [bS5 n i hni, bS5 n (i + 1) eLd]
    exact bcq n i hni eLd
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let V : Set M := C.carrier ∪ U D
  have a6F : frontier (U D) ⊆ closure (C.j9.region (-C.epsilon⁻¹) 0) := by
    have h := afW D heF (fun i hi hi1 => Or.inl (gx3 i hi hi1))
    change frontier (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ⊆ _
    simpa only [kwm, nnh] using h
  have hNU : C.j9.carrier ⊆ U D := by
    intro x hx
    refine mem_iUnion₂.mpr ⟨0, (cIj 0).mpr le_rfl, ?_⟩
    simpa only [nnh] using hx
  have hL : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hzero : (0 : ℝ) ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ :=
    ⟨neg_lt_zero.mpr hL, hL⟩
  let K := C.carrier \ C.j9.region 0 C.epsilon⁻¹
  have aB9 : IsClosed K := (C.cFu hzero).isClosed
  have eYW : C.j9.region (-C.epsilon⁻¹) 0 ⊆ K := by
    intro x hx
    refine ⟨C.aoh hx.1, ?_⟩
    intro hxpos
    exact lt_asymm hx.2.2 hxpos.2.1
  have hneg : closure (C.j9.region (-C.epsilon⁻¹) 0) ⊆ C.carrier :=
    (closure_minimal eYW aB9).trans (show K ⊆ C.carrier from sdiff_subset)
  have cQ4 : frontier C.carrier ⊆
      closure (C.j9.region 0 C.epsilon⁻¹) :=
    (C.bNQ hzero).2.2.2.2.2.2
  have nm9 : C.j9.region 0 C.epsilon⁻¹ ⊆ U D :=
    fun _ hx => hNU hx.1
  have cFv : IsOpen (U D) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO
  have eUR : IsOpen V := C.rO.union cFv
  have ac7z (x : M) : x ∉ frontier V := by
    intro hx
    rw [eUR.frontier_eq] at hx
    have hxC : x ∉ C.carrier := fun hxC => hx.2 (Or.inl hxC)
    have hxU : x ∉ U D := fun hxU => hx.2 (Or.inr hxU)
    have nnb : x ∈ closure (U D) := by
      have eBw : x ∈ closure C.carrier ∪ closure (U D) := by
        simpa only [V, closure_union] using hx.1
      rcases eBw with aLX | if5
      · have nnc : x ∈ frontier C.carrier := by
          rw [C.rO.frontier_eq]
          exact ⟨aLX, hxC⟩
        exact closure_mono nm9 (cQ4 nnc)
      · exact if5
    have nnd : x ∈ frontier (U D) := by
      rw [cFv.frontier_eq]
      exact ⟨nnb, hxU⟩
    exact hxC (hneg (a6F nnd))
  have ac7A : IsClosed V :=
    frontier_subset_iff_isClosed.mp (fun x hx => (ac7z x hx).elim)
  have ac7B : (H.X ∩ V).Nonempty := by
    obtain ⟨x, hxX, hxC⟩ := nZ
    exact ⟨x, hxX, Or.inl hxC⟩
  have hXV : H.X ⊆ V := by
    apply H.bho.isPreconnected.subset_of_closure_inter_subset eUR ac7B
    rw [ac7A.closure_eq]
    exact inter_subset_left
  exact Or.inl (fo4 D ((cIj 0).mpr le_rfl)
    (fun i hi => (cIj i).mp hi) nnh iKX
    (fun i hi hi0 => (gx2 i hi hi0).2) hXV)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.ac8D :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C : nJ g) (D : aaz g C.epsilon) {b : ℤ},
      D.shape = ae6.finite 0 b →
      C.epsilon ≤ oB →
      D.b9 0 = C.j9 →
      (∀ i ∈ D.shape.active, (D.b9 i).IsSeparating) →
      (∀ i ∈ D.shape.active, 0 < i → (D.b9 i).center ∉ C.carrier) →
      ∃ dQ : Qj M M,
        dQ.source = C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) ∧
        dQ.target = C.carrier ∧
        Qg (𝓡 3) (𝓡 3) ∞ dQ
          (C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier)) ∧
        Qg (𝓡 3) (𝓡 3) ∞ dQ.symm C.carrier ∧
        EqOn (dQ : M → M) id
          (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) 0) ∧
        EqOn (dQ.symm : M → M) id
          (C.vQ ∪ C.j9.region (-C.epsilon⁻¹) 0) := by
  obtain ⟨oB, hpos, hcap, hFC⟩ :=
    nJ.rPo.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g C D b hshape hepsilon hstart hsep hout
  let U : TopologicalSpace.Opens M :=
    ⟨C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier),
      C.rO.union
        (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
  let V : TopologicalSpace.Opens M := ⟨C.carrier, C.rO⟩
  obtain ⟨d, hdf, hdi⟩ := hFC C D hshape hepsilon hstart hsep hout
  have hcenter : C.j9.center ∈ C.carrier :=
    C.aoh
      (C.j9.abQ C.j9.aay)
  have hU : Nonempty U := ⟨⟨C.j9.center, Or.inl hcenter⟩⟩
  obtain ⟨dQ, hs, ht, hf, hi, yI, yQ⟩ :=
    Diffeomorph.ac8E (U := U) (V := V) d hU
  change dQ.source = C.carrier ∪ (⋃ i ∈ D.shape.active, (D.b9 i).carrier) at hs
  change dQ.target = C.carrier at ht
  have hW : C.vQ ∪ C.j9.region (-C.epsilon⁻¹) 0 ⊆ C.carrier := by
    rintro x (hx | hx)
    · exact (C.al8 ▸ hx).1
    · exact C.aoh hx.1
  refine ⟨dQ, hs, ht, ?_, ?_, ?_, ?_⟩
  · exact hs ▸ hf
  · exact ht ▸ hi
  · intro x hx
    exact (yI x (Or.inl (hW hx))).trans (hdf ⟨x, Or.inl (hW hx)⟩ hx)
  · intro x hx
    exact (yQ x (hW hx)).trans (hdi ⟨x, hW hx⟩ hx)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem axp.ac7f :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (N : d9 g), N.epsilon = H.epsilon →
        N.center ∈ H.X → ¬ H.X ⊆ N.carrier →
        let L := H.epsilon⁻¹
        Disjoint H.X (N.region (-L) (-(4 * L / 5))) →
        ∃ (P Q : d9 g),
          P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧
          Q.epsilon = H.epsilon ∧ Q.center ∈ H.X ∧
          Disjoint H.X (closure (Q.region (-L) (-(99 * L / 100)))) ∧
          (∀ V : Set M,
            H.X ∩ (N.carrier ∪ V) ⊆ Q.carrier ∪ V) ∧
          (H.X ⊆ Q.carrier ∨
            ∃ S ∈ H.vP,
              S.center ∈ H.X ∩ Q.region (-L) (-(4 * L / 5))) := by
  obtain ⟨es, hsp, diu, select⟩ :=
    axp.ac7T.{u}
  obtain ⟨el, hlp, _, cNg⟩ := d9.e55.{u}
  obtain ⟨ev, hvp, _, d04⟩ := d9.i5l.{u}
  obtain ⟨ep, hpp, _, cxx⟩ := d9.gfQ.{u}
  have hden : 0 < 10000 * (Real.pi + 1) := by positivity
  refine ⟨min es (min el (min ev (min ep
    (min (1 / 10000) (1 / (10000 * (Real.pi + 1))))))),
    by positivity, (min_le_left _ _).trans diu, ?_⟩
  intro M _ _ _ _ _ _ g H oQ N heN hcenter hnot
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L : ℝ := H.epsilon⁻¹
  let height (A : d9 g) (x : M) : ℝ := (A.dD x).2
  let cross (A D : d9 g) (x : M) : ℝ := D.scale *
    mvfderiv (𝓡 3) (fun y => (D.dD y).2) x (A.aMA x)
  let slab (A : d9 g) (c d : ℝ) :=
    A.cO '' (univ ×ˢ Icc c d)
  dsimp only
  intro kO
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  rcases le_min_iff.mp oQ with ⟨hes, oQ⟩
  rcases le_min_iff.mp oQ with ⟨hel, oQ⟩
  rcases le_min_iff.mp oQ with ⟨hev, oQ⟩
  rcases le_min_iff.mp oQ with ⟨hep, oQ⟩
  rcases le_min_iff.mp oQ with ⟨_, c6k⟩
  have aed : (Real.pi + 1) * H.epsilon ≤ 1 / 10000 := by
    have h := (le_div_iff₀ hden).mp c6k
    nlinarith only [h]
  have hpi : Real.pi ≤ L / 10000 := by
    have h := (le_div_iff₀ H.epsilon_pos).mpr aed
    have heq : (1 / 10000 : ℝ) / H.epsilon = L / 10000 := by
      dsimp only [L]
      ring
    rw [heq] at h
    linarith only [h]
  have small (A : d9 g) (heA : A.epsilon = H.epsilon)
      {e : ℝ} (h : H.epsilon ≤ e) : A.epsilon ≤ e := by rw [heA]; exact h
  have interval (A : d9 g) (heA : A.epsilon = H.epsilon)
      {s : ℝ} (hs : s ∈ Ioo (-L) L) : s ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [heA] using hs
  have coord (A : d9 g) (heA : A.epsilon = H.epsilon)
      {x : M} (hx : x ∈ A.carrier) : height A x ∈ Ioo (-L) L := by
    simpa only [heA] using (A.aa3 x hx).2
  have b8m (A : d9 g) {x : M} (hx : x ∈ A.carrier)
      {c d : ℝ} (hh : height A x ∈ Icc c d) : x ∈ slab A c d :=
    ⟨A.dD x, ⟨mem_univ _, hh⟩, A.an7 hx⟩
  have kwu (A : d9 g) (heA : A.epsilon = H.epsilon)
      {c d : ℝ} (hc : -L < c) (hd : d < L) :
      IsClosed (slab A c d) ∧
        ∀ x ∈ slab A c d, x ∈ A.carrier ∧ height A x ∈ Icc c d := by
    constructor
    · exact (A.aOz (by rw [heA]; exact hc)
        (by rw [heA]; exact hd)).isClosed
    · rintro x ⟨z, hz, rfl⟩
      have hzA : z ∈ A.acG :=
        ⟨mem_univ _, interval A heA ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩⟩
      refine ⟨A.acj hzA, ?_⟩
      change (A.dD (A.cO z)).2 ∈ Icc c d
      rw [A.aib hzA]
      exact hz.2
  have rO7 (A : d9 g) (heA : A.epsilon = H.epsilon)
      (hcA : A.center ∈ H.X) (krb : ¬ H.X ⊆ A.carrier)
      (cHL : Disjoint H.X (A.region (-L) (-(4 * L / 5)))) :
      ∃ (P E : d9 g),
        P ∈ H.vP ∧ (E = P ∨ E = P.reverse) ∧ E.epsilon = H.epsilon ∧
        E.center ∈ H.X ∧
        Disjoint H.X (closure (E.region (-L) (-(99 * L / 100)))) ∧
        ∀ x ∈ H.X ∩ A.carrier,
          x ∈ E.carrier ∧ height E x ≤ height A x - 7 * L / 50 := by
    have abH : ¬ ∃ S ∈ H.vP, S.epsilon = H.epsilon ∧
        S.center ∈ H.X ∩ A.region (-L) (-(4 * L / 5)) := by
      rintro ⟨S, _, _, hS⟩
      exact (Set.disjoint_left.mp cHL) hS.1 hS.2
    obtain ⟨_, P, Q0, hP, hQ0P, heP, _, hy0, hAy0, _, _, _⟩ :=
      (select H hes A heA hcA krb).resolve_left abH
    let y := Q0.center
    have hy : y ∈ H.X ∩ A.carrier := hy0
    have hAy : height A y = 3 * L / 20 := hAy0
    have hPc : P.center = y := by
      dsimp only [y]
      rcases hQ0P with rfl | rfl <;> rfl
    have hyP : y ∈ P.carrier := hPc ▸ P.abQ P.aay
    have a35 : (P.dD y).2 = 0 := by
      rw [← hPc]
      exact ((P.aDr _).mp P.aay).2
    let qA := (A.dD y).1
    have b2A : A.cO (qA, 3 * L / 20) = y := by
      rw [← hAy]
      exact A.an7 hy.2
    obtain ⟨_, _, sigma, oO, hsig⟩ := d04 A P (small A heA hev)
      (heP.trans heA.symm) qA (3 * L / 20)
      (interval A heA ⟨by linarith only [hL], by linarith only [hL]⟩)
      (by rw [b2A]; exact hyP) (by rw [b2A, a35, abs_zero, heP]; positivity)
    have fIX : 0 < sigma * cross A P y := by
      have hh := (hsig qA).2
      change 0 < sigma * cross A P (A.cO (qA, 3 * L / 20)) at hh
      rw [b2A] at hh
      exact hh
    obtain ⟨E, hEP, heE, hEc, rO8⟩ :
        ∃ E : d9 g, (E = P ∨ E = P.reverse) ∧ E.epsilon = H.epsilon ∧
          E.center = y ∧ 0 < cross A E y := by
      rcases oO with rfl | rfl
      · exact ⟨P, Or.inl rfl, heP, hPc, by simpa only [one_mul] using fIX⟩
      · refine ⟨P.reverse, Or.inr rfl, heP, hPc, ?_⟩
        have hneg : cross A P.reverse y = -(cross A P y) := by
          change P.scale * mvfderiv (𝓡 3) (fun x => -(P.dD x).2) y
            (A.aMA y) = _
          rw [mvfderiv_fun_neg]
          simp only [neg_apply, mul_neg, cross]
        rw [hneg]
        simpa only [neg_one_mul] using fIX
    have hyE : y ∈ E.carrier := hEc ▸ E.abQ E.aay
    have bqq : (E.dD y).2 = 0 := by
      rw [← hEc]
      exact ((E.aDr _).mp E.aay).2
    have alI (x : M) (hx : x ∈ H.X ∩ A.carrier) :
        x ∈ E.carrier ∧ height E x ≤ height A x - 7 * L / 50 := by
      let s := height A x
      let q := (A.dD x).1
      have hs : s ∈ Ioo (-L) L := coord A heA hx.2
      have nW : -(4 * L / 5) ≤ s := by
        by_contra h
        exact (Set.disjoint_left.mp cHL) hx.1
          ⟨hx.2, hs.1, lt_of_not_ge h⟩
      have hdelta : |s - 3 * L / 20| ≤ 19 * L / 20 := by
        apply abs_le.mpr
        constructor <;> linarith only [nW, hs.2, hL]
      have w8 := cNg A E (small A heA hel) (heE.trans heA.symm)
        qA (3 * L / 20) s 1 (-(97 * L / 100)) (87 * L / 100)
        (interval A heA ⟨by linarith only [hL], by linarith only [hL]⟩)
        (interval A heA hs) (Or.inl rfl)
        (by rw [b2A]; exact hyE)
        (by rw [b2A]; simpa only [one_mul, cross] using rO8)
        (by rw [heE]; change -L < -(97 * L / 100); linarith only [hL])
        (by rw [heE]; change 87 * L / 100 < L; linarith only [hL]) (by
          intro t ht
          have cTK : -(4 * L / 5) ≤ t ∧ t ≤ L := by
            rcases le_total (3 * L / 20) s with h | h
            · rw [uIcc_of_le h] at ht
              constructor <;> linarith only [ht.1, ht.2, hs.2, hL]
            · rw [uIcc_of_ge h] at ht
              constructor <;> linarith only [ht.1, ht.2, nW, hL]
          have loO : |t - 3 * L / 20| ≤ 19 * L / 20 := by
            apply abs_le.mpr
            constructor <;> linarith only [cTK.1, cTK.2, hL]
          rw [b2A, bqq, zero_add, one_mul]
          constructor <;> linarith only [cTK.1, cTK.2, loO, hL])
      have j6 := w8 s right_mem_uIcc
      have zL := j6.2.2.1
      rw [b2A, bqq, sub_zero, one_mul] at zL
      change |height E (A.cO (qA, s)) - (s - 3 * L / 20)| ≤
        (1 / 100 : ℝ) * |s - 3 * L / 20| at zL
      have adr : |height E (A.cO (qA, s))| ≤ (99 / 100 : ℝ) * L := by
        apply abs_le.mpr
        constructor <;> linarith only [(abs_le.mp zL).1, (abs_le.mp zL).2,
          hdelta, nW, hs.2, hL]
      obtain ⟨oL, aE5, _, _, _⟩ := d04 A E (small A heA hev)
        (heE.trans heA.symm) qA s (interval A heA hs) j6.1 (by
          rw [heE]
          exact adr)
      have cmk : A.cO (q, s) = x := A.an7 hx.2
      have hxE : x ∈ E.carrier := by simpa only [cmk] using oL q
      have hh := aE5 qA q
      change |height E (A.cO (q, s)) -
        height E (A.cO (qA, s))| ≤ Real.pi at hh
      rw [cmk] at hh
      refine ⟨hxE, ?_⟩
      change height E x ≤ s - 7 * L / 50
      linarith only [(abs_le.mp hh).2, (abs_le.mp zL).2, hdelta, hpi, hL]
    have eVg := (cxx A A E (small A heA hep) (small A heA hep)
      (small E heE hep) y hy.2 hy.2 hyE
      (by simpa only [A.ePq hy.2] using
        (zero_lt_one : (0 : ℝ) < 1)) rO8).2
    let qE := (E.dD y).1
    have fd4 : E.cO (qE, 0) = y := by
      rw [← bqq]
      exact E.an7 hyE
    obtain ⟨oL, aE5, rho, jD, hsign⟩ := d04 E A (small E heE hev)
      (heA.trans heE.symm) qE 0 (interval E heE ⟨by linarith only [hL], hL⟩)
      (by rw [fd4]; exact hy.2) (by
        rw [fd4, heA]
        change |height A y| ≤ (99 / 100 : ℝ) * L
        rw [hAy, abs_of_pos (by positivity : 0 < 3 * L / 20)]
        linarith only [hL])
    have ac7W : rho = 1 := by
      rcases jD with rfl | rfl
      · rfl
      · have hbad := (hsign qE).2
        rw [fd4] at hbad
        change 0 < (-1 : ℝ) * cross E A y at hbad
        change 0 < cross E A y at eVg
        exfalso
        linarith only [hbad, eVg]
    subst rho
    have agO (q : aZ) :
        E.cO (q, 0) ∈ A.carrier ∧
          ((1499 / 10000 : ℝ) * L ≤ height A (E.cO (q, 0)) ∧
            height A (E.cO (q, 0)) ≤ (1501 / 10000 : ℝ) * L) ∧
          0 < cross E A (E.cO (q, 0)) := by
      refine ⟨oL q, ?_, by simpa only [one_mul, cross] using (hsign q).2⟩
      have hh := aE5 qE q
      change |height A (E.cO (q, 0)) -
        height A (E.cO (qE, 0))| ≤ Real.pi at hh
      rw [fd4, hAy] at hh
      constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, hpi]
    let nnq := slab A (-(87 * L / 100)) (-(82 * L / 100))
    have dx0 := kwu A heA (c := -(87 * L / 100)) (d := -(82 * L / 100))
      (by linarith only [hL]) (by linarith only [hL])
    have htail : E.region (-L) (-(99 * L / 100)) ⊆ nnq := by
      intro x hx
      let q := (E.dD x).1
      let s := height E x
      have hs : s ∈ Ioo (-L) (-(99 * L / 100)) := hx.2
      have hsL : s ∈ Ioo (-L) L := ⟨hs.1, by linarith only [hs.2, hL]⟩
      have hmap : E.cO (q, s) = x := E.an7 hx.1
      have hc := agO q
      have w8 := cNg E A (small E heE hel) (heA.trans heE.symm)
        q 0 s 1 (-(87 * L / 100)) (L / 5)
        (interval E heE ⟨by linarith only [hL], hL⟩) (interval E heE hsL)
        (Or.inl rfl) hc.1 (by simpa only [one_mul, cross] using hc.2.2)
        (by rw [heA]; change -L < -(87 * L / 100); linarith only [hL])
        (by rw [heA]; change L / 5 < L; linarith only [hL]) (by
          intro t ht
          rw [uIcc_of_ge (by linarith only [hs.2, hL] : s ≤ 0)] at ht
          rw [sub_zero, one_mul, abs_of_nonpos ht.2]
          change -(87 * L / 100) ≤ height A (E.cO (q, 0)) +
              t - (1 / 100 : ℝ) * (-t) ∧
            height A (E.cO (q, 0)) + t + (1 / 100 : ℝ) * (-t) ≤ L / 5
          constructor <;> linarith only [hc.2.1.1, hc.2.1.2, ht.1, ht.2, hs.1, hL])
      have j6 := w8 s right_mem_uIcc
      have ac7X : x ∈ A.carrier := by simpa only [hmap] using j6.1
      have hh := j6.2.2.1
      rw [hmap, sub_zero, one_mul,
        abs_of_neg (by linarith only [hs.2, hL] : s < 0)] at hh
      change |height A x - height A (E.cO (q, 0)) - s| ≤
        (1 / 100 : ℝ) * (-s) at hh
      apply b8m A ac7X
      constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
        hc.2.1.1, hc.2.1.2, hs.1, hs.2, hL]
    have auI : Disjoint H.X (closure (E.region (-L) (-(99 * L / 100)))) := by
      apply Set.disjoint_left.mpr
      intro x hxX hx
      obtain ⟨hxA, hh⟩ := dx0.2 x (closure_minimal htail dx0.1 hx)
      apply (Set.disjoint_left.mp cHL) hxX
      refine ⟨hxA, ?_, ?_⟩
      · change -L < height A x
        linarith only [hh.1, hL]
      · change height A x < -(4 * L / 5)
        linarith only [hh.2, hL]
    refine ⟨P, E, hP, hEP, heE, ?_, auI, alI⟩
    rw [hEc]
    exact hy.1
  by_contra ax8
  have rO9 (P Q : d9 g) (hP : P ∈ H.vP)
      (hQP : Q = P ∨ Q = P.reverse) (heQ : Q.epsilon = H.epsilon)
      (hcQ : Q.center ∈ H.X)
      (auI : Disjoint H.X (closure (Q.region (-L) (-(99 * L / 100)))))
      (aas : H.X ∩ N.carrier ⊆ Q.carrier) :
      ¬ H.X ⊆ Q.carrier ∧ Disjoint H.X (Q.region (-L) (-(4 * L / 5))) := by
    have hV (V : Set M) : H.X ∩ (N.carrier ∪ V) ⊆ Q.carrier ∪ V := by
      intro x hx
      rcases hx.2 with hxN | hxV
      · exact Or.inl (aas ⟨hx.1, hxN⟩)
      · exact Or.inr hxV
    constructor
    · intro cf0
      exact ax8 ⟨P, Q, hP, hQP, heQ, hcQ, auI, hV, Or.inl cf0⟩
    · apply Set.disjoint_left.mpr
      intro x hxX hxneg
      obtain ⟨S, hS, hSc⟩ := H.bCK x hxX
      apply ax8
      refine ⟨P, Q, hP, hQP, heQ, hcQ, auI, hV, Or.inr ⟨S, hS, ?_⟩⟩
      rw [hSc]
      exact ⟨hxX, hxneg⟩
  let State (n : ℕ) : Prop := ∃ P Q : d9 g,
    P ∈ H.vP ∧ (Q = P ∨ Q = P.reverse) ∧ Q.epsilon = H.epsilon ∧
      Q.center ∈ H.X ∧
      Disjoint H.X (closure (Q.region (-L) (-(99 * L / 100)))) ∧
      (H.X ∩ N.carrier ⊆ Q.carrier) ∧
      height Q N.center ≤ -(((n : ℝ) + 1) * (7 * L / 50))
  have hx0 : N.center ∈ H.X ∩ N.carrier :=
    ⟨hcenter, N.abQ N.aay⟩
  have hzero : height N N.center = 0 :=
    ((N.aDr _).mp N.aay).2
  have states (n : ℕ) : State n := by
    induction n with
    | zero =>
      obtain ⟨P, Q, hP, hQP, heQ, hcQ, auI, aas⟩ :=
        rO7 N heN hcenter hnot kO
      refine ⟨P, Q, hP, hQP, heQ, hcQ, auI, fun x hx => (aas x hx).1, ?_⟩
      have hh := (aas N.center hx0).2
      rw [hzero] at hh
      simpa only [Nat.cast_zero, zero_add, one_mul, zero_sub] using hh
    | succ n ih =>
      obtain ⟨P, Q, hP, hQP, heQ, hcQ, auI, aas, hbound⟩ := ih
      obtain ⟨hnQ, havQ⟩ := rO9 P Q hP hQP heQ hcQ auI aas
      obtain ⟨P', E, hP', hEP', heE, hcE, fyJ, hstep⟩ :=
        rO7 Q heQ hcQ hnQ havQ
      refine ⟨P', E, hP', hEP', heE, hcE, fyJ,
        fun x hx => (hstep x ⟨hx.1, aas hx⟩).1, ?_⟩
      calc
        height E N.center ≤ height Q N.center - 7 * L / 50 :=
          (hstep N.center ⟨hcenter, aas hx0⟩).2
        _ ≤ -(((n : ℝ) + 1) * (7 * L / 50)) - 7 * L / 50 :=
          sub_le_sub_right hbound _
        _ = -((((n + 1 : ℕ) : ℝ) + 1) * (7 * L / 50)) := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
  obtain ⟨P, Q, hP, hQP, heQ, hcQ, auI, aas, hbound⟩ := states 5
  have hxQ : N.center ∈ Q.carrier := aas hx0
  have abH : N.center ∈ Q.region (-L) (-(4 * L / 5)) := by
    refine ⟨hxQ, (coord Q heQ hxQ).1, ?_⟩
    change height Q N.center < -(4 * L / 5)
    norm_num only [Nat.cast_ofNat] at hbound
    linarith only [hbound, hL]
  exact (Set.disjoint_left.mp (rO9 P Q hP hQP heQ hcQ auI aas).2)
    hcenter abH
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
theorem nJ.ac67 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (C0 C1 : nJ g) (D : aaz g C0.epsilon)
        {b : ℤ},
      C0.epsilon ≤ oB → C1.epsilon = C0.epsilon →
      D.shape = ae6.finite 0 b →
      let U : Set M := ⋃ i ∈ D.shape.active, (D.b9 i).carrier
      let V : TopologicalSpace.Opens M :=
        ⟨C0.carrier ∪ U, C0.rO.union
          (isOpen_iUnion fun i => isOpen_iUnion fun _ => (D.b9 i).rO)⟩
      C0.carrier ∩ U = C0.j9.carrier →
      Disjoint C0.vQ C1.carrier →
      ∀ d : V ≃ₜ (⟨C0.carrier, C0.rO⟩ : TopologicalSpace.Opens M),
      ∀ (R : d9 g),
      (R = C1.tZ ∨ R = C1.tZ.reverse) →
      R.carrier ∩ C1.core = R.region (-C1.epsilon⁻¹) 0 →
      ∀ f : aZ → ℝ, Continuous f →
      (∀ q, f q ∈ Ioo (0 : ℝ) C1.epsilon⁻¹) →
      range (fun q : aZ => R.cO (q, f q)) =
        range (fun q : aZ =>
          (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) →
      range (fun q : aZ =>
        (D.b9 b).cO (q, 3 * C0.epsilon⁻¹ / 4)) ⊆
          C1.j9.carrier →
      ∀ y : M, y ∈ C1.core →
      y ∈ closure ((D.b9 b).region 0 C0.epsilon⁻¹) →
      y ∉ (V : Set M) →
      Nonempty (ae2 (C1.carrier ∩ U)) := by
  obtain ⟨ec, hcp, dnB, chart⟩ :=
    aaz.i5o.{u}
  obtain ⟨eg, hgp, _, graph⟩ := d9.dRi.{u}
  refine ⟨min ec eg, lt_min hcp hgp, (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g C0 C1 D b he he1 hshape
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
  let V : TopologicalSpace.Opens M := ⟨C0.carrier ∪ U, C0.rO.union hUopen⟩
  dsimp only
  intro fO hdisjoint d R hR lP f hf avs oW hSE y aMC a3k aoF
  have hb0 : (0 : ℤ) ≤ b := by
    obtain ⟨i, hi⟩ := D.aBj
    rw [hshape] at hi
    exact hi.1.trans hi.2
  have hb : b ∈ D.shape.active := by rw [hshape]; exact ⟨hb0, le_rfl⟩
  let N := D.b9 b
  let E := C1.j9
  let L : ℝ := C0.epsilon⁻¹
  let s : ℝ := 3 * L / 4
  let S : Set M := range (fun q : aZ => N.cO (q, s))
  have hL : 0 < L := inv_pos.mpr C0.epsilon_pos
  have hs : s ∈ Ioo (-L) L := by
    dsimp only [s]
    constructor <;> linarith only [hL]
  have hNe : N.epsilon = C0.epsilon := D.aaX b hb
  have hEe : E.epsilon = C0.epsilon := C1.afa.trans he1
  have hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by rwa [hNe]
  change range (fun q : aZ => R.cO (q, f q)) = S at oW
  change S ⊆ E.carrier at hSE
  change C0.carrier ∩ U = C0.j9.carrier at fO
  change V ≃ₜ (⟨C0.carrier, C0.rO⟩ : TopologicalSpace.Opens M) at d
  change y ∉ (V : Set M) at aoF
  have hNU : N.carrier ⊆ U := fun _ hx => mem_iUnion₂.mpr ⟨b, hb, hx⟩
  have hSU : S ⊆ U := by
    rintro x ⟨q, rfl⟩
    exact hNU (N.acj ⟨mem_univ _, hsN⟩)
  have hSC : S ⊆ C1.carrier := hSE.trans C1.aoh
  have hNV : N.region 0 L ⊆ (V : Set M) := fun _ hx => Or.inr (hNU hx.1)
  have hyV : y ∈ closure (V : Set M) := closure_mono hNV a3k
  have aJy {x : M} (hxC : x ∈ C1.carrier) (hxV : x ∈ (V : Set M)) : x ∈ U := by
    by_contra hxU
    have hx0 : x ∈ C0.carrier := hxV.resolve_right hxU
    have hxK : x ∈ C0.vQ := by
      rw [C0.al8]
      refine ⟨hx0, ?_⟩
      intro hxE
      exact hxU (show x ∈ C0.carrier ∩ U from fO.symm ▸ hxE).2
    exact disjoint_left.mp hdisjoint hxK hxC
  let q0 := (R.dD R.center).1
  let a := R.cO (q0, -L / 2)
  let c := R.cO (q0, (f q0 + L) / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ c
  let W : Set M := (V : Set M) ∪ C1.carrier
  have rPh (q : aZ) : f q ∈ Ico (0 : ℝ) C1.epsilon⁻¹ :=
    ⟨(avs q).1.le, (avs q).2⟩
  obtain ⟨hne, bej, aCk, _, aZD, _, _, hBV, _, _, hcover, _, _, _, _⟩ :=
    C0.g0O C1 V d R hR lP
      f hf rPh N s hsN oW (fun _ hx => Or.inr (hSU (oW ▸ hx)))
      y aMC hyV aoF
  simp only [he1, oW] at hne bej aCk aZD hBV hcover
  change A ≠ B at hne
  change frontier A = S at bej
  change frontier B = S at aCk
  change closure A ⊆ C1.carrier at aZD
  change closure B ⊆ (V : Set M) at hBV
  change W = closure A ∪ closure B at hcover
  have aH8 := (C1.fzF R hR lP f hf rPh).1
  simp only [he1, oW] at aH8
  change C1.core ∪ R.cO ''
    {z : e8 | -L < z.2 ∧ z.2 < f z.1} = A at aH8
  have ddB : R.lK = C1.aa4 := by
    rcases hR with h | h <;> rw [h] <;> exact C1.ar5.symm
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
    exact Or.inr ⟨z, by
      change -L < z.2 ∧ z.2 < f z.1
      rw [show z.2 = 0 from hz.2]
      exact ⟨neg_lt_zero.mpr hL, (avs z.1).1⟩, hzx⟩
  have aNE : IsClosed S := by rw [← bej]; exact isClosed_frontier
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
  obtain ⟨e0, F0, B0, P, hFb, hBb, hed, _, _, hell, _, hbounds,
    hPs, nnD, hP, hPi, hlocal⟩ := chart D hshape (le_min_iff.mp he).1 b hb
  let ell : aZ → ℝ := fun q => (F0 0 ((B0 0).symm q, -L)).2
  have rPi : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ell := by
    simpa only [hshape] using hell
  have hz5 (q : aZ) : ell q ≤ -L := by
    simpa only [hshape] using (hbounds q).1
  have kwv (q : aZ) : ell q < s := (hz5 q).trans_lt hs.1
  change P.source = U at hPs
  have rPj : P.target =
      {z : e8 | ell z.1 < z.2 ∧
        z.2 < (F0 b ((B0 b).symm z.1, L)).2} := by
    simpa only [hshape] using nnD
  have hPt : P.target = {z : e8 | ell z.1 < z.2 ∧ z.2 < L} := by
    rw [hFb, hBb] at rPj
    exact rPj
  have heq (q : aZ) : (q, s) ∈ (e0 b).source := by
    rw [(hed b hb).1]
    exact ⟨mem_univ _, hs⟩
  have hPe (q : aZ) : P (e0 b (q, s)) = (q, s) := by
    rw [(hlocal b).1 ((hed b hb).2.2.2.2.2.2 q), hFb]
    change (e0 b).symm (e0 b (q, s)) = (q, s)
    exact (e0 b).left_inv (heq q)
  have i5p : range (fun q : aZ => e0 b (q, s)) = S := by
    apply Subset.antisymm
    · rintro x ⟨q, rfl⟩
      have hx : e0 b (q, s) ∈ N.carrier :=
        (hed b hb).2.1 ▸ (e0 b).map_source (heq q)
      have ht := (hed b hb).2.2.2.2.1 (q, s) (heq q)
      refine ⟨(N.dD (e0 b (q, s))).1, ?_⟩
      have hz : ((N.dD (e0 b (q, s))).1, s) =
          N.dD (e0 b (q, s)) := Prod.ext rfl ht.symm
      exact (congrArg N.cO hz).trans
        (N.an7 hx)
    · rintro x ⟨q, rfl⟩
      let x := N.cO (q, s)
      have hx : x ∈ (e0 b).target :=
        (hed b hb).2.1.symm ▸ N.acj ⟨mem_univ _, hsN⟩
      have hz := (e0 b).map_target hx
      have ht := (hed b hb).2.2.2.2.1 ((e0 b).symm x) hz
      rw [(e0 b).right_inv hx, N.aon _ hsN] at ht
      refine ⟨((e0 b).symm x).1, ?_⟩
      have hz' : (((e0 b).symm x).1, s) = (e0 b).symm x := Prod.ext rfl ht
      exact (congrArg (e0 b) hz').trans ((e0 b).right_inv hx)
  have aZv : P '' S = univ ×ˢ ({s} : Set ℝ) := by
    rw [← i5p, ← range_comp']
    simp only [hPe]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨mem_univ _, rfl⟩
    · rintro ⟨_, hz⟩
      exact ⟨z.1, Prod.ext rfl (mem_singleton_iff.mp hz).symm⟩
  have hzero : range (fun q : aZ => P.symm (q, s)) = S := by
    apply Subset.antisymm
    · rintro x ⟨q, rfl⟩
      have hq : (q, s) ∈ P '' S := aZv.symm ▸ ⟨mem_univ _, rfl⟩
      obtain ⟨x, hx, hpx⟩ := hq
      have hinv : P.symm (q, s) = x := by
        rw [← hpx]
        exact P.left_inv (hPs.symm ▸ hSU hx)
      change P.symm (q, s) ∈ S
      rwa [hinv]
    · intro x hx
      have hp : P x ∈ univ ×ˢ ({s} : Set ℝ) := aZv ▸ mem_image_of_mem P hx
      refine ⟨(P x).1, ?_⟩
      change P.symm ((P x).1, s) = x
      rw [← show (P x).2 = s from hp.2, Prod.mk.eta]
      exact P.left_inv (hPs.symm ▸ hSU hx)
  let Zm : Set e8 := {z | ell z.1 < z.2 ∧ z.2 < s}
  let Zp : Set e8 := univ ×ˢ Ioo s L
  let Um := P.symm '' Zm
  let Up := P.symm '' Zp
  have hZm : Zm ⊆ P.target := by
    intro z hz
    rw [hPt]
    exact ⟨hz.1, hz.2.trans hs.2⟩
  have hZp : Zp ⊆ P.target := by
    intro z hz
    rw [hPt]
    exact ⟨(kwv z.1).trans hz.2.1, hz.2.2⟩
  have i5q : Um ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact hPs ▸ P.map_target (hZm hz)
  have i5r : Up ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact hPs ▸ P.map_target (hZp hz)
  have hUm : IsConnected Um :=
    (bW2 rPi.continuous continuous_const
      kwv).image P.symm (P.symm.continuousOn.mono hZm)
  have hUp : IsConnected Up :=
    (isConnected_univ.prod (isConnected_Ioo hs.2)).image
      P.symm (P.symm.continuousOn.mono hZp)
  have efh {x : M} (hx : x ∈ S) : (P x).2 = s :=
    (show P x ∈ univ ×ˢ ({s} : Set ℝ) from aZv ▸ mem_image_of_mem P hx).2
  have nnE : Disjoint Um S := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hxS
    have h := efh hxS
    rw [P.right_inv (hZm hz)] at h
    exact (ne_of_lt hz.2) h
  have nnF : Disjoint Up S := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hxS
    have h := efh hxS
    rw [P.right_inv (hZp hz)] at h
    exact (ne_of_gt hz.2.1) h
  have e59 : U = (Um ∪ S) ∪ Up := by
    apply Subset.antisymm
    · intro x hx
      have hxs : x ∈ P.source := hPs.symm ▸ hx
      have hp : P x ∈ {z : e8 | ell z.1 < z.2 ∧ z.2 < L} :=
        hPt ▸ P.map_source hxs
      rcases lt_trichotomy (P x).2 s with hm | hz | hp'
      · exact Or.inl (Or.inl ⟨P x, ⟨hp.1, hm⟩, P.left_inv hxs⟩)
      · apply Or.inl
        apply Or.inr
        rw [← hzero]
        refine ⟨(P x).1, ?_⟩
        change P.symm ((P x).1, s) = x
        rw [← hz, Prod.mk.eta, P.left_inv hxs]
      · exact Or.inr ⟨P x, ⟨mem_univ _, hp', hp.2⟩, P.left_inv hxs⟩
    · exact union_subset (union_subset i5q hSU) i5r
  let qN := (N.dD N.center).1
  have hAU : (U ∩ A).Nonempty := mem_closure_iff.mp
    ((show N.cO (qN, s) ∈ frontier A from
      bej.symm ▸ mem_range_self qN).1) U hUopen (hSU (mem_range_self qN))
  have hBU : (U ∩ B).Nonempty := mem_closure_iff.mp
    ((show N.cO (qN, s) ∈ frontier B from
      aCk.symm ▸ mem_range_self qN).1) U hUopen (hSU (mem_range_self qN))
  have dmx : (Um ⊆ A ∧ Up ⊆ B) ∨ (Up ⊆ A ∧ Um ⊆ B) := by
    rcases side hUm (fun _ hx => Or.inl (Or.inr (i5q hx))) nnE with hm | hm <;>
      rcases side hUp (fun _ hx => Or.inl (Or.inr (i5r hx))) nnF with hp | hp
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
  have dbq : E.epsilon ≤ eg := by rw [hEe]; exact (le_min_iff.mp he).2
  have aY0 : N.epsilon ≤ eg := by rw [hNe]; exact (le_min_iff.mp he).2
  obtain ⟨⟨h, hh, hdom, r7⟩, _⟩ :=
    graph E N dbq aY0 s hsN (fun q => hSE (mem_range_self q))
  have hd (q : aZ) : h q ∈ Ioo (-L) L := by
    simpa only [hEe] using hdom q
  change range (fun q => E.cO (q, h q)) = S at r7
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
    rcases side hEm (fun _ hx => Or.inr (C1.aoh (i5s hx))) g0R with hm | hm
    · exact hm
    · exact False.elim (disjoint_left.mp hAB nnH (hm nnI))
  obtain ⟨xp, fNV, i5u⟩ := mem_closure_iff.mp
    ((show N.cO (qN, s) ∈ frontier B from
      aCk.symm ▸ mem_range_self qN).1)
    C1.carrier C1.rO (hSC (mem_range_self qN))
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
    rcases side hEp (fun _ hx => Or.inr (C1.aoh (e6a hx))) g0S with hp | hp
    · exact False.elim (disjoint_left.mp hAB (hp (i5v ⟨fNV, i5u⟩)) i5u)
    · exact hp
  have nnJ : Ep ⊆ U := fun _ hx =>
    aJy (C1.aoh (e6a hx)) (hBV (subset_closure (gfW hx)))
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
      · exact ⟨C1.aoh (e6a hxE), nnJ hxE⟩
  let affine (a w : aZ → ℝ)
      (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
      (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w) (hn : ∀ q, w q ≠ 0) :
      Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        e8 e8 ∞ :=
    { toFun := fun z => (z.1, a z.1 + w z.1 * z.2)
      invFun := fun z => (z.1, (z.2 - a z.1) / w z.1)
      left_inv := by
        intro z
        apply Prod.ext
        · rfl
        · change (a z.1 + w z.1 * z.2 - a z.1) / w z.1 = z.2
          field_simp [hn z.1]
          ring
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · change a z.1 + w z.1 * ((z.2 - a z.1) / w z.1) = z.2
          field_simp [hn z.1]
          ring
      contMDiff_toFun := contMDiff_fst.prodMk
        ((ha.comp contMDiff_fst).add ((hw.comp contMDiff_fst).mul contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contMDiff_snd.sub (ha.comp contMDiff_fst)).div₀
          (hw.comp contMDiff_fst) (fun z => hn z.1)) }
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
    · have hw (q : aZ) : 0 < s - ell q := sub_pos.mpr (kwv q)
      let F := affine (fun _ => s) (fun q => s - ell q) contMDiff_const
        (contMDiff_const.sub rPi) (fun q => (hw q).ne')
      let e := F.toHomeomorph.transOpenPartialHomeomorph P.symm
      have as4 : range (fun q : aZ => e (q, 0)) = S := by
        change range (fun q : aZ => P.symm (q, s + (s - ell q) * 0)) = S
        simpa only [mul_zero, add_zero] using hzero
      have caG : e '' (univ ×ˢ Ioo (-1 : ℝ) 0) = Um := by
        apply Subset.antisymm
        · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
          refine ⟨F (q, t), ?_, rfl⟩
          change ell q < s + (s - ell q) * t ∧ s + (s - ell q) * t < s
          have hlo := mul_lt_mul_of_pos_left ht.1 (hw q)
          have hhi := mul_lt_mul_of_pos_left ht.2 (hw q)
          constructor <;> linarith only [hlo, hhi]
        · rintro x ⟨⟨q, t⟩, ht, rfl⟩
          refine ⟨(q, (t - s) / (s - ell q)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
          · apply (lt_div_iff₀ (hw q)).mpr
            linarith only [ht.1]
          · apply (div_lt_iff₀ (hw q)).mpr
            linarith only [ht.2]
          · change P.symm (q, s + (s - ell q) * ((t - s) / (s - ell q))) = P.symm (q, t)
            apply congrArg P.symm
            apply Prod.ext
            · rfl
            · field_simp [(hw q).ne']
              ring
      refine ⟨e, ?_, hPi.comp F.contMDiff.contMDiffOn (fun _ hz => hz),
        F.symm.contMDiff.comp_contMDiffOn hP, ?_, as4⟩
      · intro z hz
        change F z ∈ P.target
        rw [hPt]
        change ell z.1 < s + (s - ell z.1) * z.2 ∧
          s + (s - ell z.1) * z.2 < L
        have hlo := mul_lt_mul_of_pos_left hz.2.1 (hw z.1)
        have hhi := mul_nonpos_of_nonneg_of_nonpos (hw z.1).le hz.2.2
        constructor <;> linarith only [hlo, hhi, hs.2]
      · rw [kF, caG, as4, a8f e59 hm hp]
    · have hw : 0 < L - s := sub_pos.mpr hs.2
      let F := affine (fun _ => s) (fun _ => s - L) contMDiff_const
        contMDiff_const (fun _ => sub_ne_zero.mpr hs.2.ne)
      let e := F.toHomeomorph.transOpenPartialHomeomorph P.symm
      have as4 : range (fun q : aZ => e (q, 0)) = S := by
        change range (fun q : aZ => P.symm (q, s + (s - L) * 0)) = S
        simpa only [mul_zero, add_zero] using hzero
      have caG : e '' (univ ×ˢ Ioo (-1 : ℝ) 0) = Up := by
        apply Subset.antisymm
        · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
          refine ⟨F (q, t), ⟨mem_univ _, ?_, ?_⟩, rfl⟩
          · change s < s + (s - L) * t
            have hprod := mul_neg_of_pos_of_neg hw ht.2
            nlinarith only [hprod]
          · change s + (s - L) * t < L
            have hprod := mul_lt_mul_of_pos_left ht.1 hw
            nlinarith only [hprod]
        · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
          refine ⟨(q, (s - t) / (L - s)), ⟨mem_univ _, ?_, ?_⟩, ?_⟩
          · apply (lt_div_iff₀ hw).mpr
            linarith only [ht.2]
          · apply (div_lt_iff₀ hw).mpr
            linarith only [ht.1]
          · change P.symm (q, s + (s - L) * ((s - t) / (L - s))) = P.symm (q, t)
            apply congrArg P.symm
            apply Prod.ext
            · rfl
            · field_simp [hw.ne']
              ring
      refine ⟨e, ?_, hPi.comp F.contMDiff.contMDiffOn (fun _ hz => hz),
        F.symm.contMDiff.comp_contMDiffOn hP, ?_, as4⟩
      · intro z hz
        change F z ∈ P.target
        rw [hPt]
        change ell z.1 < s + (s - L) * z.2 ∧ s + (s - L) * z.2 < L
        have hlo := mul_nonpos_of_nonneg_of_nonpos hw.le hz.2.2
        have hhi := mul_lt_mul_of_pos_left hz.2.1 hw
        constructor <;> nlinarith only [hlo, hhi, kwv z.1]
      · have nnM : U = (Up ∪ S) ∪ Um := by
          rw [e59]
          ext x
          simp only [mem_union]
          tauto
        rw [kF, caG, as4, a8f nnM hp hm]
  obtain ⟨e, aSk, d71, d72, caG, as4⟩ := hleft
  have hw (q : aZ) : 0 < L - h q := sub_pos.mpr (hd q).2
  let F := affine h (fun q => L - h q) hh
    (contMDiff_const.sub hh) (fun q => (hw q).ne')
  let j := F.toHomeomorph.transOpenPartialHomeomorph E.aMz
  have ac8l : univ ×ˢ Ico (0 : ℝ) 1 ⊆ j.source := by
    intro z hz
    change F z ∈ E.acG
    rw [d9.acG, hEe]
    change z.1 ∈ univ ∧ -L < h z.1 + (L - h z.1) * z.2 ∧
      h z.1 + (L - h z.1) * z.2 < L
    have nW := mul_nonneg (hw z.1).le hz.2.1
    have tW := mul_lt_mul_of_pos_left hz.2.2 (hw z.1)
    exact ⟨mem_univ _, by linarith only [(hd z.1).1, nW],
      by linarith only [tW]⟩
  have i5w : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j j.source :=
    E.acz.comp F.contMDiff.contMDiffOn (fun _ hz => hz)
  have ac8m : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ j.symm j.target :=
    F.symm.contMDiff.comp_contMDiffOn E.afX
  have cQ3 : range (fun q : aZ => j (q, 0)) = S := by
    change range (fun q : aZ => E.cO (q, h q + (L - h q) * 0)) = S
    simpa only [mul_zero, add_zero] using r7
  have brG : j '' (univ ×ˢ Ico (0 : ℝ) 1) = Ep ∪ S := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · apply Or.inr
        rw [← cQ3]
        have ht0' : (0 : ℝ) = t := ht0
        exact ⟨q, by change j (q, 0) = j (q, t); rw [ht0']⟩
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
      · obtain ⟨q, rfl⟩ := cQ3.symm ▸ hxS
        exact ⟨(q, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hinter : (e '' (univ ×ˢ Ioc (-1 : ℝ) 0)) ∩
      (j '' (univ ×ˢ Ico (0 : ℝ) 1)) = range (fun q : aZ => e (q, 0)) := by
    rw [caG, brG, as4]
    apply Subset.antisymm
    · rintro x ⟨(hxA | hxS), (hxE | ftE)⟩
      · exact False.elim (disjoint_left.mp hAB hxA.2 (gfW hxE))
      · exact ftE
      · exact hxS
      · exact hxS
    · intro x hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have hunion : (e '' (univ ×ˢ Ioc (-1 : ℝ) 0)) ∪
      (j '' (univ ×ˢ Ico (0 : ℝ) 1)) = C1.carrier ∩ U := by
    rw [caG, brG, adq]
    ext x
    simp only [mem_union]
    tauto
  have oq := M25.abJ.rPk
    e j aSk ac8l d71 d72 i5w ac8m (as4.trans cQ3.symm) hinter
  simpa only [hunion] using oq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem qna : ca5 := by
  intro ψ hψ δ hδ hδ1
  obtain ⟨e, he, hsource, htarget, hsymm⟩ := kya ψ hψ
  have yI :
      Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3) ∞ e e.source := by
    rw [hsource, he]
    exact hψ.1
  obtain ⟨F, hF⟩ := Poincare.mx0
    e yI hsymm zero_lt_one (by simpa using hsource)
  let B : cxA E3 E3 := {
    chart := F.toHomeomorph.toOpenPartialHomeomorph
    b2K := by simp
    smooth := F.contDiff.contDiffOn
    ce9 := F.symm.contDiff.contDiffOn }
  have fq : B.boundary = ψ '' (univ ×ˢ {0}) := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      let q : aZ := ⟨x, hx⟩
      refine ⟨(q, 0), ⟨mem_univ _, mem_singleton 0⟩, ?_⟩
      simpa [B, he] using (hF q).symm
    · rintro y ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := mem_singleton_iff.mp ht
      subst t
      refine ⟨(q : E3), q.property, ?_⟩
      simpa [B, he] using hF q
  exact adnz ψ hψ B fq δ hδ hδ1
end PoincareMT.M25.abJ
end
