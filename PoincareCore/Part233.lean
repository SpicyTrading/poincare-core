/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import PoincareCore.Part229
import PoincareCore.Part231
import PoincareCore.Part232
import PoincareCore.Part230
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => IsManifold
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => OpenPartialHomeomorph
local notation:max "Qi" => IsCompact
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => ConnectedSpace
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => TangentBundle
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => Diffeomorph
local notation:max "Qt" => MDifferentiableAt
local notation:max "Qu" => ContinuousOn
local notation:max "Qv" => Continuous
local notation:max "Qw" => ContDiff
local notation:max "Qx" => TendstoUniformlyOn
local notation:max "Qy" => TendstoLocallyUniformly
local notation:max "Qz" => HasDerivAt
local notation:max "Ja" => AffineBasis
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter MeasureTheory
open Poincare.apI Poincare.Geometry.Manifold.ahV
open Poincare.GromovHausdorff
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.RiemannianMetric
theorem ssH
    {m : ℕ} (hm : 1 ≤ m) {M : ℕ → Type}
    [∀ j, TopologicalSpace (M j)] [∀ j, T3Space (M j)]
    [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) (M j)]
    [∀ j, IsManifold (𝓡 (m + 2)) ∞ (M j)] [∀ j, PreconnectedSpace (M j)]
    (g : ∀ j, RiemannianMetric (m + 2) (M j)) (D : ∀ j, aO (g j))
    (hcomplete : ∀ j, mC (g j))
    (hsec : ∀ j x (v w : TangentSpace (𝓡 (m + 2)) x),
      -1 ≤ (D j).oH x v w)
    (p : ∀ j, M j)
    {Y : axe.{0}} [ProperSpace Y.carrier]
    (hconv : aVe (fun j => (g j).toBasedMetricSpace (p j)) Y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {δ aMd c aJv cap : ℝ}
    (hδ : 0 < δ) (aqC : δ ≤ 1 / 256)
    (iJ : 1 - δ ^ 2 / 8 < aMd) (aec : aMd < c)
    (aeB : c < aJv) (cx1 : aJv < 1) (hcap : 0 < cap) (cj8 : cap ≤ 1)
    {R : ℝ} (hR : 1 < R)
    (abo : ∀ K : ℝ, ∃ j,
      K < ∫ x in (g j).ball (p j) 1, (D j).aF x ∂(g j).e6) :
    ∃ (B : Y.carrier → ℝ) (S : Finset Y.carrier) (b ρ : ℝ)
      (φ : ℕ → ℕ) (ref : ∀ j, Y.carrier → M (φ j))
      (q : ∀ j, S → M (φ j)) (A : Finset (Y.carrier × ℝ)),
      (∀ x, 0 < B x ∧ 2 * B x ≤ cap) ∧
      (∀ x y : Y.carrier, 0 < dist x y → dist x y < 2 * B x →
        aNs aMd x y) ∧
      (∀ x : Y.carrier, ∀ a : ℝ, 0 ≤ a → 2 * a ≤ cap →
        (∀ y : Y.carrier, 0 < dist x y → dist x y < 2 * a →
          aNs aMd x y) → a ≤ B x) ∧
      (S : Set Y.carrier) =
        {x | x ∈ Metric.closedBall Y.base R ∧ ∀ y : Y.carrier, y ≠ x → B y / 4 ≤ dist y x} ∧
      0 < b ∧ b ≤ cap ∧ 0 < ρ ∧ ρ < b / 8 ∧
      (∀ i : S, ∀ y : Y.carrier, 0 < dist i.val y → dist i.val y ≤ b →
        aNs aJv i.val y) ∧
      StrictMono φ ∧
      (∀ y : Y.carrier,
        Tendsto (fun j => ((g (φ j)).edist (p (φ j)) (ref j y)).toReal)
          atTop (𝓝 (dist Y.base y))) ∧
      (∀ y : Y.carrier,
        aVe
          (fun j => (g (φ j)).toBasedMetricSpace (ref j y)) (Y.bsk y)) ∧
      (∀ j, ∀ i : S, letI := (g (φ j)).toMetricSpace
        dist (ref j i.val) (q j i) ≤ ρ ∧
        aoR c b (q j i) ≤ aoR c b (ref j i.val) ∧
        ∀ z : M (φ j), dist (ref j i.val) z ≤ ρ →
          aoR c b (q j i) ≤ 2 * aoR c b z) ∧
      (∀ i : S,
        Tendsto (fun j => letI := (g (φ j)).toMetricSpace
          aoR c b (ref j i.val)) atTop (𝓝 0) ∧
        Tendsto (fun j => letI := (g (φ j)).toMetricSpace
          aoR c b (q j i)) atTop (𝓝 0) ∧
        Tendsto (fun j => ((g (φ j)).edist (ref j i.val) (q j i)).toReal)
          atTop (𝓝 0)) ∧
      (∀ z ∈ A, 0 < z.2 ∧ z.2 ≤ 1 / 2 ∧ 3 * z.2 < 2 * B z.1) ∧
      (∀ j, (g (φ j)).ball (p (φ j)) 1 ⊆
        (⋃ z : A, {x : M (φ j) | ((g (φ j)).edist (ref j z.val.1) x).toReal ∈
          Icc (113 * z.val.2 / 96) (19 * z.val.2 / 16)}) ∪
            ⋃ i : S, (g (φ j)).ball (q j i) (b / 12)) ∧
      Tendsto (fun j => ∫ x in (g (φ j)).ball (p (φ j)) 1,
        (D (φ j)).aF x ∂(g (φ j)).e6) atTop atTop ∧
    letI (j : ℕ) := (g (φ j)).toMetricSpace
    let τ := 1 / (1 + δ ^ 2 / 8)
    let a := fun j i => aoR c b (q j i)
    let T := fun j => A ⊕ {ir : S × ℝ // 0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2}
    let center := fun j => Sum.elim (fun z : A => ref j z.val.1) (fun ir : {ir : S × ℝ //
      0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => q j ir.val.1)
    let radius := fun j => Sum.elim (fun z : A => z.val.2) (fun ir : {ir : S × ℝ //
      0 < ir.2 ∧ ir.2 ≤ b / 6 ∧ 2 * a j ir.1 ≤ ir.2} => ir.val.2)
    ∃ (f u : ∀ j, T j → M (φ j) → ℝ)
      (hf : ∀ j w, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ (f j w))
      (_hu : ∀ j w, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ (u j w)),
      (∀ j w, let r := radius j w
        let ε := δ ^ 4 * r / 1048576
        let s := τ * r / 1024
        let I := Ioo (9 * r / 16) (15 * r / 16)
      (∀ x, (f j w) x = (u j w) x / (2 * τ)) ∧
      IsProperMap (I.restrictPreimage (f j w)) ∧
      (∀ x : (M (φ j)), (f j w) x ∈ I → mfderiv (𝓡 (m + 2)) 𝓘(ℝ, ℝ) (f j w) x ≠ 0) ∧
      (∀ x : (M (φ j)), (f j w) x ∈ I →
        r < ((g (φ j)).edist (center j w) x).toReal ∧ ((g (φ j)).edist (center j w) x).toReal < 2 * r) ∧
      (∀ x : (M (φ j)), r < ((g (φ j)).edist (center j w) x).toReal → ((g (φ j)).edist (center j w) x).toReal < 2 * r →
        |(f j w) x - ((g (φ j)).edist (center j w) x).toReal / 2| ≤ ε / 2 ∧
        (1 / 4 : ℝ) ≤ (g (φ j)).cV x ((D (φ j)).gradient (f j w) x) ∧
        (g (φ j)).cV x ((D (φ j)).gradient (f j w) x) ≤ 1 ∧
        (∀ v : TangentSpace (𝓡 (m + 2)) x,
          (D (φ j)).k8 (f j w) x v v ≤ (5 / r) * (g (φ j)).inner x v v) ∧
        1 - δ ^ 2 ≤ (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ∧
        (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ≤ 1 ∧
        ∀ v : TangentSpace (𝓡 (m + 2)) x,
          (D (φ j)).k8 (u j w) x v v ≤ (5 / r) * (g (φ j)).inner x v v) ∧
      (f j w) ⁻¹' Icc (55 * r / 96) (9 * r / 10) ⊆ (g (φ j)).ball (center j w) (2 * r) ∧
      {x : (M (φ j)) | ((g (φ j)).edist (center j w) x).toReal ∈ Icc (113 * r / 96) (19 * r / 16)} ⊆
        (f j w) ⁻¹' Icc (7 * r / 12) (3 * r / 5) ∧
      ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
        IsCompact ((f j w) ⁻¹' {t}) ∧
        ∃ h : (M (φ j)) → ℝ, ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, ℝ) ∞ h ∧
          let U := (u j w) ⁻¹' Ioo (2 * τ * t - s / 4) (2 * τ * t + s / 4)
          (∀ x : (M (φ j)), (f j w) x = t → Metric.closedBall x (s / 16) ⊆ U) ∧
          ∀ x ∈ U,
            (1 / 2 : ℝ) ≤ (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ∧
            (g (φ j)).cV x ((D (φ j)).gradient (u j w) x) ≤ 1 ∧
            (1 / 2 : ℝ) ≤ (g (φ j)).cV x ((D (φ j)).gradient h x) ∧
            (g (φ j)).cV x ((D (φ j)).gradient h x) ≤ 1 ∧
            (g (φ j)).inner x ((D (φ j)).gradient (u j w) x) ((D (φ j)).gradient h x) ≤ -1 + 128 * δ ∧
            ∀ v : TangentSpace (𝓡 (m + 2)) x,
              (D (φ j)).k8 (u j w) x v v ≤ (3 / s) * (g (φ j)).inner x v v ∧
              (D (φ j)).k8 h x v v ≤ (3 / s) * (g (φ j)).inner x v v) ∧
      (∀ j w, let r := radius j w
        ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
          let U := (g (φ j)).ahS (hf j w)
          let hreg := (g (φ j)).atu (hf j w)
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI := ahu (hf j w) U hreg (m + 1) t
          letI := alx (hf j w) U hreg (m + 1) t
          let L := akZ (f j w) U t
          let gL := (g (φ j)).arI (hf j w) U hreg t
          let N := ⌈akE (m + 2) 1 3 / akE (m + 2) 1 (1 / 10485760)⌉₊
          mC gL ∧ Finite (ConnectedComponents L) ∧
            Nat.card (ConnectedComponents L) ≤ N ∧
            ∀ x y : L, y ∈ connectedComponent x →
              gL.edist x y ≤ ENNReal.ofReal ((N : ℝ) * 36 * Real.exp (3 / 10) * r)) ∧
      ∀ C : ℝ, 0 ≤ C →
        (∀ᶠ j in atTop, ∀ w : T j,
          let r := radius j w
          let U := (g (φ j)).ahS (hf j w)
          letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = m + 2) :=
            ⟨finrank_euclideanSpace_fin⟩
          letI (t : ℝ) := ahu (hf j w) U
            ((g (φ j)).atu (hf j w)) (m + 1) t
          letI (t : ℝ) := alx (hf j w) U
            ((g (φ j)).atu (hf j w)) (m + 1) t
          let DL := fun t => (RiemannianMetric.arI
            (hf j w) U ((g (φ j)).atu (hf j w)) t (g (φ j))).abj
          ∀ t ∈ Icc (7 * r / 12) (9 * r / 10),
            (∫ z, max 0 ((DL t).aF z)
              ∂(g (φ j)).awL (hf j w) U ((g (φ j)).atu (hf j w)) t) ≤
            C * (r ^ (m - 1) + ∫ z,
              (D (φ j)).bVD (f j w) (fun _ => 1)
                (d2A m / t) (aai (f j w) U t z)
              ∂(g (φ j)).awL (hf j w) U ((g (φ j)).atu (hf j w)) t)) →
        ∃ i : S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          (∀ j, 0 < a (ψ j) i) ∧
          Tendsto (fun j => ∫ x in (g (φ (ψ j))).ball (q (ψ j) i) (4 * a (ψ j) i),
            (D (φ (ψ j))).aF x ∂(g (φ (ψ j))).e6) atTop atTop := by
  classical
  obtain ⟨B,S,b,ρ,φ,ref,q,A,hB,dw0,hBmax,hS,hb,bBN,hρ,hρb,
      awx,hφ,href,eG8,hq,hzero,hA,hcover,al5,rest⟩ :=
    sr8 hm
      g D hcomplete hsec p hconv cj7 hδ aqC iJ aec aeB cx1
      hcap cj8 hR abo
  let (j:ℕ) := (g (φ j)).toMetricSpace
  obtain ⟨f,u,hf,hu,apj,kGL⟩ := rest
  refine ⟨B,S,b,ρ,φ,ref,q,A,hB,dw0,hBmax,hS,hb,bBN,hρ,hρb,awx,hφ,
    href,eG8,hq,hzero,hA,hcover,al5,f,u,hf,hu,apj,?_,kGL⟩
  intro j w
  dsimp only
  intro t ht
  let r := Sum.elim (fun z:A => z.val.2) (fun ir => ir.val.2) w
  have hr : 0<r ∧ r≤1/2 := by
    cases w with
    | inl z => exact ⟨(hA z.val z.property).1,(hA z.val z.property).2.1⟩
    | inr ir =>
      exact ⟨ir.property.1,ir.property.2.1.trans (by linarith)⟩
  let τ : ℝ := 1/(1+δ^2/8)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hτ1 : τ≤1 := by
    dsimp [τ]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg δ]
  have e8J : (1/2:ℝ)≤τ := by
    dsimp [τ]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  obtain ⟨hFu,kZ,hreg,sW,lP,hball,hrad,g6v⟩ := apj j w
  obtain ⟨hcompact,h,hh,adr,oR⟩ := g6v t ht
  let U : TopologicalSpace.Opens (M (φ j)) :=
    ⟨u j w ⁻¹' Ioo (2*τ*t-(τ*r/1024)/4) (2*τ*t+(τ*r/1024)/4),
      isOpen_Ioo.preimage (hu j w).continuous⟩
  apply (g (φ j)).ssI (D (φ j))
    (hcomplete (φ j)) (hsec (φ j)) (hf j w) (hu j w) hh U
    hr.1 hr.2 e8J hτ1 hFu (Sum.elim (fun z:A => ref j z.val.1)
      (fun ir => q j ir.val.1) w) t
  · intro x hx
    apply hreg
    rw [hx]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro x hx
    apply hball
    change f j w x∈Icc (55*r/96) (9*r/10)
    rw [hx]
    exact ⟨by linarith [ht.1],ht.2⟩
  · intro x hx y hy
    apply adr x hx
    change dist y x≤(τ*r/1024)/16
    rw [dist_comm]
    change (g (φ j)).edist x y≤ENNReal.ofReal ((τ*r/1024)/16) at hy
    change ((g (φ j)).edist x y).toReal≤_
    exact (ENNReal.toReal_le_toReal ((g (φ j)).edist_ne_top x y)
      ENNReal.ofReal_ne_top).mpr hy |>.trans_eq (ENNReal.toReal_ofReal (by have hrpos := hr.1; positivity))
  · intro x hx
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := oR x hx
    exact ⟨h1,h2,h3,h4,by linarith,h6⟩
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation
open Set Filter Topology MeasureTheory Function
open PoincareMT Poincare.GromovHausdorff Poincare.apI Poincare.Alexandrov
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle
private theorem sxF {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    ∃ aMd c aJv θ : ℝ,
      v < aMd ∧ aMd < c ∧ c < aJv ∧ aJv < 1 ∧
      0 ≤ c ∧ 0 < θ ∧ θ < Real.pi/2 ∧ c < Real.cos (2*θ) := by
  let d := 1-v
  have hd : 0 < d := sub_pos.mpr hv1
  have hd1 : d < 1 := by dsimp [d]; linarith
  refine ⟨1-d/2, 1-d/4, 1-d/8, d/16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [d]; linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · positivity
  · linarith [Real.pi_gt_three]
  · have hcos := Real.one_sub_sq_div_two_le_cos (x := 2*(d/16))
    nlinarith
theorem PoincareMT.nOx
    (m k : ℕ) (hm : 1 ≤ m) (Δ : ℝ) (hΔ : 0 < Δ)
    (hΔ₁ : Δ ≤ 1/(16*((k:ℝ)+1)))
    (hΔ₂ : Δ ≤ 1/(256*((k:ℝ)+2)^2))
    (hIH : ∀ H : ℝ, 0 ≤ H → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 < C ∧ ∀ (M : Type)
        [Qb M] [T3Space M] [Qg M] [Ql M]
        [Qc (Qa ℝ (Fin ((m+2)+k))) M]
        [Qd (𝓡 ((m+2)+k)) ∞ M],
        dxd ((m+2)+k) (m+1) (k+1) (by omega)
          M Δ H η C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ H : ℝ, 0 ≤ H →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ A : a2u (m+2) k δ₀ H,
        A.cj9 ≤ B := by
  classical
  obtain ⟨hv, hv1, δ₀, hδ₀, aT9⟩ :=
    RiemannianMetric.sxG.{0}
      m k hm hΔ hΔ₁ hΔ₂ (by
        intro H η hH hη
        obtain ⟨C,hC,hbound⟩ := hIH H hH η hη
        exact ⟨C,hC.le,hbound⟩)
  let ε := Δ/(8*((k:ℝ)+1))
  let σ := ε^2/2048
  let v := 1-σ^2/8
  change 0 < v at hv
  change v < 1 at hv1
  obtain ⟨aMd,c,aJv,θ,fCC,aec,aeB,cx1,hc,hθ,bN7,hcθ⟩ :=
    sxF hv hv1
  obtain ⟨N,dwZ⟩ := ss7
    (m+2) k (by omega) θ hθ
  refine ⟨δ₀,hδ₀,?_⟩
  intro H hH
  obtain ⟨r₀,C,hr₀,a9N,hC,jez⟩ := aT9 H hH
  by_contra aKA
  have abo : ∀ B : ℝ, ∃ A : a2u (m+2) k δ₀ H,
      B < A.cj9 := by
    intro B
    by_contra h
    push Not at h
    exact aKA ⟨max 0 B,le_max_left _ _,fun A => (h A).trans (le_max_right _ _)⟩
  obtain ⟨A,T,K,hlim,hdiv,djE,hall,hN,hmax⟩ := dwZ δ₀ H abo
  have sxH (A : a2u (m+2) k δ₀ H)
      (p : afj A.joint A.domain A.value) :=
    jez A.carrier A.metric A.connection A.complete A.a6h
      A.f A.h A.f_smooth A.h_smooth A.domain δ₀ hδ₀.le le_rfl
      (fun x hx i => ⟨(A.unit x hx i).1,(A.unit x hx i).2,A.opposite x hx i⟩)
      A.cross A.tight A.k8_upper A.regular A.value p A.error
      A.gkJ A.gkP A.gkO
  obtain ⟨y,hy,φ,hφ,ref,q,b,ρ,a,hb,hρ,aLC,href,eG8,jeN,
      aKC,ha,hazero,adD,aFj⟩ :=
    ssf hm hv.le fCC aec
      aeB cx1 hr₀ hC
      (fun A p => by
        let := A.metric.toMetricSpace
        exact sxH A p)
      A T K hlim hdiv
  obtain ⟨A',T',K',hlim',fCw,hrank⟩ :=
    stZ (by omega) hH
      (fun j => A (φ j)) T K (hlim.comp φ hφ.tendsto_atTop)
      (hdiv.comp hφ.tendsto_atTop) y hy ref q href eG8 jeN
      hθ bN7 hc hcθ aeB hb hρ aLC aKC a ha hazero adD aFj
  exact (not_lt_of_ge (hmax A' T' K' hlim' fCw)) hrank
end
section
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
open abq ah8
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem uhG [CompactSpace M]
    {g : RiemannianMetric n M} (D : aO g) {k : ℕ}
    {e : M → Qa ℝ (Fin k)} (he : Qo (𝓡 n) (𝓡 k) ∞ e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : M) (u : aW → Qa ℝ (Fin n))
      (f : aW → M) (p : aW), ContDiffAt ℝ 2 u p →
      u p ∈ (extChartAt (𝓡 n) q).target →
      ((extChartAt (𝓡 n) q).symm ∘ u) =ᶠ[𝓝 p] f →
      (∑ i : Fin 2, aco
        (aaZ (g.c7 (extChartAt (𝓡 n) q).symm)) u
        (fun x => fderiv ℝ u x (b i)) (b i) p) = 0 →
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ (e ∘ f)) p (b i) (b i)‖ ≤
        B * agl g f p := by
  have hs (j : Fin k) : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => e x j) :=
    (contMDiff_iff_contDiff.mpr (EuclideanSpace.proj j).contDiff).comp he
  choose B hB hbound using fun j : Fin k =>
    D.g72 (hs j) isCompact_univ
  refine ⟨∑ j, 2 * B j, Finset.sum_nonneg (fun j _ => mul_nonneg (by norm_num) (hB j)),
    fun q u f p hu hut hmap ai3 => ?_⟩
  have hscalar (j : Fin k) :
      |∑ i : Fin 2, fderiv ℝ (fderiv ℝ ((fun x => e x j) ∘ f)) p (b i) (b i)| ≤
        (2 * B j) * agl g f p := by
    rw [uhH D (hs j) q hu hut hmap ai3]
    calc
      _ ≤ ∑ i : Fin 2, |D.k8 (fun x => e x j) (f p)
          (mfderiv (𝓡 2) (𝓡 n) f p (b i)) (mfderiv (𝓡 2) (𝓡 n) f p (b i))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, B j * xZ g f p i i :=
        Finset.sum_le_sum fun i _ => hbound j (f p) (mem_univ _) _
      _ = _ := by
        simp only [agl, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        ring
  have hcs : Qn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q).symm (u p) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hut)
  have hf : Qn (𝓡 2) (𝓡 n) 2 f p :=
    ((hcs.of_le (WithTop.coe_le_coe.mpr le_top)).comp p hu.contMDiffAt
      ).congr_of_eventuallyEq hmap.symm
  have hU : ContDiffAt ℝ 2 (e ∘ f) p := contMDiffAt_iff_contDiffAt.mp
    ((he.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp p hf)
  let U := e ∘ f
  let W := ∑ i : Fin 2, fderiv ℝ (fderiv ℝ U) p (b i) (b i)
  let basis := EuclideanSpace.basisFun (Fin k) ℝ
  have hc (j : Fin k) : W j =
      ∑ i : Fin 2, fderiv ℝ (fderiv ℝ ((fun x => e x j) ∘ f)) p (b i) (b i) := by
    simp only [W, WithLp.ofLp_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    let L := EuclideanSpace.proj (𝕜 := ℝ) j
    change _ = fderiv ℝ (fderiv ℝ (L ∘ U)) p _ _
    rw [q6.dj9 (L.contDiff.contDiffAt : ContDiffAt ℝ 2 L (U p)) hU]
    have hL : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [hL]
    erw [fderiv_const]
    change _ = 0 + _
    exact (zero_add _).symm
  calc
    ‖W‖ = ‖∑ j, basis.repr W j • basis j‖ := congrArg norm (basis.sum_repr W).symm
    _ ≤ ∑ j, ‖basis.repr W j • basis j‖ := norm_sum_le _ _
    _ = ∑ j, |W j| := by
      simp only [norm_smul, basis, EuclideanSpace.basisFun_repr, Real.norm_eq_abs,
        OrthonormalBasis.norm_eq_one, mul_one]
    _ ≤ ∑ j, (2 * B j) * agl g f p := by
      apply Finset.sum_le_sum
      intro j _
      rw [hc j]
      exact hscalar j
    _ = _ := (Finset.sum_mul _ _ _).symm
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem juT {H φ : Plane → ℝ}
    (hHc : Qv H) (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hφs : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ)
    (g95 : ∀ x ∈ aaP, 0 ≤ D.laplacian φ x) (a C : ℝ)
    (fq : ∀ x, a2T x = 0 → φ x - a * H x ≤ C) :
    ∀ x, 0 ≤ a2T x → φ x - a * H x ≤ C := by
  apply ov5 D
    (hφs.continuous.sub (continuous_const.mul hHc))
    (hφs.contMDiffOn.sub (contMDiffOn_const.mul hHs)) ?_ fq
  intro x hx
  obtain ⟨U, hUs, -, -, hUH⟩ := dMM a5t hHs hx
  have heq : (fun y => φ y - a * U y) =ᶠ[𝓝 x] (fun y => φ y - a * H y) := by
    filter_upwards [hUH] with y hy
    rw [hy]
  have haU : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => a * U y) :=
    contMDiff_const.mul hUs
  have h := D.laplacian_sub hφs haU x
  rw [D.aUf heq, D.beZ,
    D.aUf hUH, ab7 x hx, mul_zero, sub_zero] at h
  change 0 ≤ D.laplacian (fun y => φ y - a * H y) x
  rw [h]
  exact g95 x hx
theorem uiA {H : Plane → ℝ} (hHc : Qv H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨alpha, aal, avZ⟩ := ov6 D
  have hs (c : ℝ) : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun y : Plane => Real.exp (c * ‖y‖ ^ 2)) := by
    apply contMDiff_iff_contDiff.mpr
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hclosed (x : Plane) (hx : x ∈ aaP) : 0 ≤ a2T x :=
    ((csL x).mpr hx).le
  have hu := juT D hHc hHs ab7 (hs alpha)
    (fun x hx => (avZ x (hclosed x hx)).1.le)
    (Real.exp (alpha * 4) - Real.exp alpha) (Real.exp alpha) (fun x hx => by
      rcases (fKk x).mp hx with h | h
      · simp [h, hinner x h]
      · norm_num [h, o9 x h])
  have hl := juT D hHc hHs ab7 (hs (-alpha))
    (fun x hx => (avZ x (hclosed x hx)).2.le)
    (-(Real.exp (-alpha) - Real.exp (-alpha * 4))) (Real.exp (-alpha)) (fun x hx => by
      rcases (fKk x).mp hx with h | h
      · simp [h, hinner x h]
      · norm_num [h, o9 x h])
  have hap : 0 < Real.exp (alpha * 4) - Real.exp alpha := by
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have han : 0 < Real.exp (-alpha) - Real.exp (-alpha * 4) := by
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  intro x hx
  have fes : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
  have csM : 1 < ‖x‖ ^ 2 := by nlinarith [hx.1]
  have cZW : ‖x‖ ^ 2 < 4 := by nlinarith [hx.2]
  have hup := hu x (hclosed x hx)
  have hlo := hl x (hclosed x hx)
  have ae0U : Real.exp alpha < Real.exp (alpha * ‖x‖ ^ 2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have ae0V : Real.exp (-alpha * 4) < Real.exp (-alpha * ‖x‖ ^ 2) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  constructor
  · nlinarith
  · nlinarith
theorem uiB :
    ∃ (H : Plane → ℝ) (u : aeI D aaP),
      Qv H ∧ Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      H =ᵐ[g.e6.restrict aaP]
        (cfP D aaP bcb
          bqx bs5 u : Plane → ℝ) ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      (∀ x ∈ aaP, H x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ v : aeI D aaP,
        aIA D aaP u v = cQv D aaP
          bcb bqx
          bs5 v := by
  obtain ⟨H, u, hHc, hHs, aXS, ab7, hinner, o9, ayH⟩ :=
    ov7 D
  exact ⟨H, u, hHc, hHs, aXS, ab7, hinner, o9,
    uiA D hHc hHs ab7 hinner o9, ayH⟩
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space adL.dVF
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M] {K : oz n M}
noncomputable abbrev fps
    (S : afq K) (P : agf K) (j : ℕ) :=
  S.gK0 j (S.mcy P j)
abbrev iCB (S : afq K)
    (P : agf K) (j : ℕ) :=
  b17 (S.fps P j)
structure p44 (S : afq K)
    (P : agf K) (j : ℕ) (G : S.iCB P j) where
  next : S.iCB P (j + 1)
  refinement : ℕ → ℕ
  p5a : StrictMono refinement
  p49 : next.apv.subsequence = G.apv.subsequence ∘ refinement
  equiv : Qs (𝓡 n) (𝓡 n) G.apv.f9.carrier
    next.apv.f9.carrier ∞
  p45 : equiv G.apv.m4.base = next.apv.m4.base
  do4_eq : ∀ t,
    t ∈ Ioo (ccg j + 1) (bUl j + 1) →
    t ∈ Ioo (ccg (j + 1) + 1) (bUl (j + 1) + 1) →
    ∀ x (v w : Qe (𝓡 n) x),
      (next.apv.m4.w9 t).inner (equiv x)
        (mfderiv (𝓡 n) (𝓡 n) equiv x v) (mfderiv (𝓡 n) (𝓡 n) equiv x w) =
      (G.apv.m4.w9 t).inner x v w
theorem yDt (S : afq K)
    (P : agf K) (j : ℕ) (Q : S.iCB P j) :
    Nonempty (S.p44 P j Q) := by
  let H := (S.fps P (j + 1)).subsequence
    Q.apv.subsequence Q.apv.ahP
  obtain ⟨R⟩ := P.dEa H.aTF.1 H.aTF.2 H
  let G := Q.apv.eWL R.apv.subsequence
    R.apv.ahP
  let L := R.apv.c2f Q.apv.ahP
  have aBC := (S.fps P j).aTF
  have aET := (S.fps P (j + 1)).aTF
  have azO : G.f9.aio (G.m4.w9 0) :=
    Q.drp 0 aBC
  have aHw : L.f9.aio (L.m4.w9 0) :=
    R.drp 0 aET
  have ahJ : ∀ k r,
      (S.cTV j (G.subsequence k)).awj 0 r =
        (S.cTV (j + 1) (L.subsequence k)).awj 0 r := by
    intro k r
    rfl
  have yD0 : ∀ k t,
      t ∈ Ioo (ccg j + 1) (bUl j + 1) →
      t ∈ Ioo (ccg (j + 1) + 1) (bUl (j + 1) + 1) →
      (S.cTV j (G.subsequence k)).w9 t =
        (S.cTV (j + 1) (L.subsequence k)).w9 t := by
    intro k t _ _
    rfl
  obtain ⟨σ, hσ, e, hbase, d7, _, _⟩ :=
    adL.yD1
      (a4G (M := M)) (S.cTV j) (S.cTV (j + 1))
      G L aBC aET azO aHw ahJ yD0
  refine ⟨{
    next := R.c2f.eWL σ hσ
    refinement := R.apv.subsequence ∘ σ
    p5a := R.apv.ahP.comp hσ
    p49 := rfl
    equiv := e
    p45 := hbase
    do4_eq := d7 }⟩
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
open Poincare.Analysis RiemannianMetric
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
  {K : oz n M} {S : afq K}
  (G : ahf S)
theorem yBP
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ τ ∈ Icc α β,
      ∀ x : G.limit.carrier.carrier,
        Real.exp (-l (x, τ) / 2) ≤ A * Real.exp
          (-a * ((G.limit.flow.metric (-τ)).edist G.limit.base x).toReal ^ 2) := by
  let D := 4 * (16 * (2 * (n : ℝ) + 604) ^ 2 * β)
  let B := (n : ℝ) / 2 * max (β ^ 2) (α ^ 2)⁻¹ + 1
  have hβ : 0 < β := hα.trans_le hαβ
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D⁻¹ / 2, Real.exp (B / 2), by positivity, Real.exp_pos _, ?_⟩
  intro τ hτ x
  have bOD : 0 < τ := hα.trans_le hτ.1
  have hτ2 : τ ^ 2 ≤ β ^ 2 := (sq_le_sq₀ bOD.le hβ.le).mpr hτ.2
  have hα2 : α ^ 2 ≤ τ ^ 2 := (sq_le_sq₀ hα.le bOD.le).mpr hτ.1
  have hinv : (τ ^ 2)⁻¹ ≤ (α ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hα) hα2
  have hmax : max (τ ^ 2) (τ ^ 2)⁻¹ ≤ max (β ^ 2) (α ^ 2)⁻¹ :=
    max_le_max hτ2 hinv
  have hB := mul_le_mul_of_nonneg_left hmax (show 0 ≤ (n : ℝ) / 2 by positivity)
  have hden : 4 * (16 * (2 * (n : ℝ) + 604) ^ 2 * τ) ≤ D := by
    dsimp [D]
    gcongr
    exact hτ.2
  have cyh : 0 < 4 * (16 * (2 * (n : ℝ) + 604) ^ 2 * τ) := by positivity
  have hd := div_le_div_of_nonneg_left
    (sq_nonneg (((G.limit.flow.metric (-τ)).edist G.limit.base x).toReal)) cyh hden
  have jG := G.yBQ P hlim bOD x
  have hl : ((G.limit.flow.metric (-τ)).edist G.limit.base x).toReal ^ 2 / D - B ≤
      l (x, τ) := by dsimp [B]; linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [div_eq_mul_inv] at hl ⊢
  nlinarith
theorem yBN
    (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : TendstoLocallyUniformlyOn
      (fun k z => G.aA5 k z.1 z.2) l atTop (univ ×ˢ Ioi (0 : ℝ)))
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ τ ∈ Icc α β, ∀ R : ℝ, 0 ≤ R →
      (∫⁻ x in ((G.limit.flow.metric (-τ)).ball G.limit.base R)ᶜ,
        ENNReal.ofReal (Real.exp (-l (x, τ) / 2))
          ∂m7 (G.limit.flow.metric (-τ))) ≤
        ENNReal.ofReal (C * Real.exp (-a * R ^ 2)) := by
  obtain ⟨a, A, ha, hA, afr⟩ :=
    G.yBP P hlim hα hαβ
  let C := A * (axf n * edM n (a / 2))
  have hC : 0 ≤ C := mul_nonneg hA.le (mul_nonneg
    (cF1 n) (yBR n (a / 2)))
  refine ⟨a / 2, C, by positivity, hC, ?_⟩
  intro τ hτ R hR
  have bOD : 0 < τ := hα.trans_le hτ.1
  let g := G.limit.flow.metric (-τ)
  let : PreconnectedSpace G.limit.carrier.carrier :=
    ⟨G.limit.carrier.connected.isPreconnected⟩
  let := g.toMetricSpace
  let d := fun x => (g.edist G.limit.base x).toReal
  have hd : Measurable d := (continuous_const.dist continuous_id).measurable
  have hvol (m : ℕ) : m7 g {x | d x < (m : ℝ) + 1} ≤
      ENNReal.ofReal (axf n * ((m : ℝ) + 1) ^ n) := by
    have heq : {x | d x < (m : ℝ) + 1} = g.ball G.limit.base ((m : ℝ) + 1) := by
      ext x
      exact (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top G.limit.base x)).symm
    rw [heq]
    exact G.yBS P bOD G.limit.base (by positivity)
  have hcomp : (g.ball G.limit.base R)ᶜ = {x | R ≤ d x} := by
    ext x
    change ¬ g.edist G.limit.base x < ENNReal.ofReal R ↔ R ≤ d x
    rw [ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top G.limit.base x), not_lt]
  have htail := p4x hd
    (fun x => ENNReal.toReal_nonneg) ha (cF1 n) hR hvol
  change (∫⁻ x in (g.ball G.limit.base R)ᶜ,
    ENNReal.ofReal (Real.exp (-l (x, τ) / 2)) ∂m7 g) ≤ _
  rw [hcomp]
  calc
    (∫⁻ x in {x | R ≤ d x}, ENNReal.ofReal (Real.exp (-l (x, τ) / 2))
        ∂m7 g) ≤
        ∫⁻ x in {x | R ≤ d x}, ENNReal.ofReal A *
          ENNReal.ofReal (Real.exp (-a * (d x) ^ 2)) ∂m7 g := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul hA.le]
      exact ENNReal.ofReal_le_ofReal (afr τ hτ x)
    _ = ENNReal.ofReal A * (∫⁻ x in {x | R ≤ d x},
        ENNReal.ofReal (Real.exp (-a * (d x) ^ 2)) ∂m7 g) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal
        (Real.exp (-a / 2 * R ^ 2) *
          (axf n * edM n (a / 2))) := by gcongr
    _ = ENNReal.ofReal (C * Real.exp (-(a / 2) * R ^ 2)) := by
      rw [← ENNReal.ofReal_mul hA.le]
      simp only [neg_div]
      congr 1
      dsimp [C]
      ring
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.afq
open Poincare.Analysis RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M] {K : oz n M}
theorem yBF
    (S : afq K) (P : agf K)
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun q => Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
      (m7 ((S.rescaling k).flow.metric (-τ))) := by
  have hc := (P.cvt S.reference (S.scale k * τ)
    (mul_pos (S.iO k) hτ)).neg.rexp
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun q => Real.exp_nonneg _))]
  have h := S.p4w P k hτ (le_refl (0 : ℝ))
  have hempty : ((S.rescaling k).flow.metric (-τ)).ball (S.base k) 0 = ∅ := by
    ext q
    simp [RiemannianMetric.ball]
  rw [hempty, compl_empty, setLIntegral_univ] at h
  exact h.trans_lt ENNReal.ofReal_lt_top
theorem yBG
    (S : afq K) (P : agf K)
    (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun q => τ ^ (-(n : ℝ) / 2) *
      Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
      (m7 ((S.rescaling k).flow.metric (-τ))) :=
  (S.yBF P k hτ).const_mul _
theorem yBH
    (S : afq K) (P : agf K)
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ,
      ∫⁻ q in (((S.rescaling k).flow.metric (-τ)).ball (S.base k) R)ᶜ,
        ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) *
          Real.exp (-aat K.flow 0 S.reference q (S.scale k * τ)))
            ∂m7 ((S.rescaling k).flow.metric (-τ)) ≤ ENNReal.ofReal ε := by
  let a := (16 * (2 * (n : ℝ) + 604) ^ 2 * τ)⁻¹ / 2
  let c := τ ^ (-(n : ℝ) / 2)
  let A := Real.exp ((n : ℝ) / 2 * max (τ ^ 2) (τ ^ 2)⁻¹ + 1)
  let C := axf n * edM n a
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 ≤ c := Real.rpow_nonneg hτ.le _
  have hlim : Tendsto (fun R : ℝ => c * (A * (Real.exp (-a * R ^ 2) * C)))
      atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop ha)
    simpa only [Function.comp_def, neg_mul, zero_mul, mul_zero] using
      ((hexp.mul_const C).const_mul A).const_mul c
  obtain ⟨R, hR, cQ⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  refine ⟨R, hR, ?_⟩
  intro k
  simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hτ.le (-(n : ℝ) / 2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (ENNReal.ofReal_le_ofReal cQ.le)
  rw [ENNReal.ofReal_mul hc]
  gcongr
  convert! S.p4w P k hτ hR.le using 1
  dsimp [a, A, C]
  congr 4
  ring
end PoincareMT.afq
end
section
noncomputable section
open Set
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.cvx
theorem yJc
    {α W : ℝ} (hα : 0 < α) (hW : 0 ≤ W) :
    ∃ ε₀ > 0, ε₀ ≤ 1 / 4 ∧
      ∀ {M : Type u} [Qb M] [T2Space M] [T3Space M]
        [Qk M] [Qg M] [Ql M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (_D : aO g) (_hc : mC g)
        (f : e8 → M) {ε r : ℝ}, 0 < ε → 0 < r → ε ≤ ε₀ →
        IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
          (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) →
        acF ε 0
          (fun z v w => r⁻¹ ^ 2 * oP g f z v w) →
        ∀ {a : M → ℝ},
        Qf (𝓡 3) 𝓘(ℝ, ℝ) ∞ a (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) →
        (∀ z ∈ univ ×ˢ Ioo (-ε⁻¹) ε⁻¹, a (f z) = z.2) →
        ∀ {z : e8} {p : M}, z.2 ∈ Ioo (-ε⁻¹) ε⁻¹ → |z.2| ≤ W →
        p ∉ f '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) →
        ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ γ 0 = f z ∧ γ L = p ∧
          g.og γ (Icc 0 L) ∧
          (∀ t ∈ Icc 0 L,
            g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) = 1) ∧
          (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
            g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) ∧
          ∃ σ : ℝ, |σ| = 1 ∧
            g.cV (f z)
              (σ • (show TangentSpace (𝓡 3) (f z) from
                  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 1) -
                r⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f z (0, 1)) < α := by
  obtain ⟨ε₁, hε₁, lF0, aIm⟩ := yI6.{u} hα
  let ε₀ := min ε₁ (1 / (4 * (W + 1)))
  have bx1 : 0 < W + 1 := by linarith
  have aiw : 1 / (4 * (W + 1)) ≤ (1 / 4 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (W + 1))).mpr
    nlinarith
  refine ⟨ε₀, lt_min hε₁ (by positivity), (min_le_right _ _).trans aiw, ?_⟩
  intro M _ _ _ _ _ _ _ _ g D hc f ε r hε hr au7 hf lZ a ha hvalue z p hz mJ hp
  have aHu : ε < 1 / 2 := (au7.trans (min_le_left _ _)).trans_lt lF0
  have hεW : ε * (W + 1) ≤ 1 / 4 := by
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * (W + 1))).mp
      (au7.trans (min_le_right _ _))
    nlinarith
  have hi : 0 < ε⁻¹ := inv_pos.mpr hε
  have yIx : W < ε⁻¹ / 4 := by
    rw [inv_eq_one_div, div_div]
    apply (lt_div_iff₀ (by positivity : 0 < ε * 4)).mpr
    nlinarith
  have fPK : f z ∈ f '' (univ ×ˢ Icc (-ε⁻¹ / 2) (ε⁻¹ / 2)) :=
    ⟨z, ⟨mem_univ _, by linarith [(abs_le.mp mJ).1],
      by linarith [(abs_le.mp mJ).2]⟩, rfl⟩
  have hxp : f z ≠ p := fun heq => hp (heq ▸ fPK)
  let := g.toMetricSpace
  let L := (g.edist (f z) p).toReal
  have hL : 0 < L := dist_pos.mpr hxp
  obtain ⟨γ, h0, dqS, hγ, oM, hmin⟩ :=
    g.cGa hc (f z) p hL
  have hstart : γ 0 ∈ f '' (univ ×ˢ Ioo (-ε⁻¹ / 2) (ε⁻¹ / 2)) := by
    rw [h0]
    exact ⟨z, ⟨mem_univ _, by linarith [(abs_le.mp mJ).1],
      by linarith [(abs_le.mp mJ).2]⟩, rfl⟩
  obtain ⟨T, hT, o7, bqV⟩ := yI9
    hε hf hvalue hL.le hγ.contMDiffOn.continuousOn hstart
    (by simpa only [L, dqS] using hp)
  have hsub : Icc 0 T ⊆ Icc 0 L := fun _ ht => ⟨ht.1, ht.2.trans hT.2⟩
  have atN : r / (100 * ε) < T := by
    have aWY := iok g hε aHu hr hf lZ ha hvalue
      hT.1.le (fun t ht => hγ t (hsub ht)) o7 (fun t ht => oM t (hsub ht))
    have adp := abs_sub_abs_le_abs_sub (a (γ T)) (a (γ 0))
    rw [bqV, h0, hvalue z ⟨mem_univ _, hz⟩] at adp
    have hdiff : 1 / (4 * ε) ≤ |a (γ T) - a (γ 0)| := by
      rw [h0, hvalue z ⟨mem_univ _, hz⟩]
      have hid : 1 / (4 * ε) = ε⁻¹ / 4 := by ring
      rw [hid]
      linarith
    have abK := mul_le_mul_of_nonneg_left (hdiff.trans aWY) hr.le
    have hcancel : r * (2 / r * T) = 2 * T := by field_simp
    rw [hcancel] at abK
    have jG : r / (8 * ε) ≤ T := by
      have heq : r / (8 * ε) = (r * (1 / (4 * ε))) / 2 := by ring
      rw [heq]
      linarith
    exact (div_lt_div_of_pos_left hr (by positivity) (by nlinarith)).trans_le jG
  have cHh : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      s ≤ t → ENNReal.ofReal (t - s) ≤
        adk g (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) (γ s) (γ t) := by
    intro s hs t ht hst
    have hd := g.bqQ (f '' (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹)) (γ s) (γ t)
    rw [hmin s (hsub hs) t (hsub ht), abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)] at hd
    exact hd
  have hsign : ∃ σ : ℝ, |σ| = 1 ∧ σ * a (γ 0) < σ * a (γ T) := by
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ ε⁻¹ / 2)).mp bqV with he | he
    · refine ⟨1, by norm_num, ?_⟩
      simp only [one_mul, h0, hvalue z ⟨mem_univ _, hz⟩, he]
      linarith [(abs_le.mp mJ).2]
    · refine ⟨-1, by norm_num, ?_⟩
      simp only [neg_one_mul, h0, hvalue z ⟨mem_univ _, hz⟩, he]
      linarith [(abs_le.mp mJ).1]
  obtain ⟨σ, hσ, aAg⟩ := hsign
  refine ⟨L, γ, hL, h0, dqS, hγ, oM, hmin, σ, hσ, ?_⟩
  have hh := aIm g D f hε (au7.trans (min_le_left _ _)) hr hf lZ a ha hvalue
    atN (fun t ht => hγ t (hsub ht)) (fun t ht => o7 ht)
    (fun t ht => oM t (hsub ht)) cHh hσ aAg
    0 ⟨le_rfl, hT.1.le⟩ z ⟨mem_univ _, hz⟩ h0.symm
  rwa [h0] at hh
end PoincareMT.cvx
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.axa
open aaI aaI.Bootstrap
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
theorem yFY
    {T' T : ℝ}
    (H : axa 3 T' T)
    (P : auG)
    {A ρ R : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hρR : ρ < R) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ p ∈ F.azx A,
        ∀ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3)
            (EuclideanSpace ℝ (Fin 3)) C.carrier ∞,
          Φ.source = Metric.ball 0 R → Φ.target = (F.w9 0).ball p R →
          Φ 0 = p →
          (∀ u v, (F.w9 0).c7
            (extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p)
            (L u) (L v) = inner ℝ u v) →
          HasFDerivAt (fun w => extChartAt (𝓡 3) p (Φ w))
            L.toContinuousLinearMap 0 →
          (∀ w ∈ Metric.ball 0 R,
            (F.w9 0).og (fun t => Φ (t • w))
              {t : ℝ | t • w ∈ Metric.ball 0 R}) →
          ∀ x ∈ Metric.closedBall 0 ρ,
            ‖iteratedFDeriv ℝ m ((F.w9 0).c7 Φ) x‖ ≤ B := by
  have hR : 0 < R := hρ.trans hρR
  choose D hD kq using fun l =>
    H.yEG
      P (A + R) (by positivity) l
  obtain ⟨B, hB, hbound⟩ := abq.fFi
    3 m hρ hρR D (fun l => (hD l).le)
  refine ⟨B, hB, ?_⟩
  filter_upwards [(eventually_all_finite (Set.finite_Iic m)).mpr
    (fun l _ => kq l)] with k hk
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  let g := F.w9 0
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  intro p hp L Φ hsource htarget hzero hL hderiv ow
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ (Metric.ball 0 R) := by
    simpa only [hsource] using Φ.contMDiffOn
  have hnorm := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    hzero hderiv hL
  apply hbound g (F.flow.connection 0) Φ he
  · intro x hx
    exact ⟨(Φ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (hsource.symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  · exact hnorm
  · exact abq.eon g he ow
      (fun v hv t ht =>
        g.esR p L hzero hL hderiv ow hv ht)
  · intro l hl x hx
    apply hk l hl (Φ x)
    have hxp : Φ x ∈ g.ball p R := by
      rw [← htarget]
      exact Φ.map_source (hsource.symm ▸ hx)
    change g.edist F.base (Φ x) < ENNReal.ofReal (A + R)
    rw [ENNReal.ofReal_add hA.le hR.le]
    exact Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hp hxp)
theorem yFZ
    {T' T : ℝ} (H : axa 3 T' T)
    (P : auG)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ) (hρR : ρ < R) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ C : axo F.w9 F.base T' T A R ρ a b N,
        C.idI m B := by
  obtain ⟨B, hB, hbound⟩ :=
    H.yFY
      P hA hρ hρR m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound] with k hk
  let C := H.sequence.carrier k
  let F := H.sequence.flow k
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
  dsimp only
  intro C i x hx
  obtain ⟨L, hL, hderiv⟩ := C.normalized i
  exact hk (C.centre i) (C.cRo i) L (C.chart i) (C.source i) (C.target i)
    (C.map_zero i) hL hderiv (C.esT i) x hx
theorem yF0
    {T' T : ℝ} (H : axa 3 T' T)
    (P : auG)
    {l r : ℝ} (h0 : (0 : ℝ) ∈ Icc l r) (hJ : Icc l r ⊆ Ioo T' T)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ cover : axo F.w9 F.base T' T A R ρ a b N,
        ∀ i, ∀ t ∈ Icc l r, ∀ x ∈ Metric.closedBall 0 ρ, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j ((F.w9 t).c7 (cover.chart i)) x‖ ≤ B := by
  have hR : 0 < R := lt_trans (by positivity : 0 < 2 * ρ) hρR
  induction m with
  | zero =>
      refine ⟨b, hb, Filter.Eventually.of_forall ?_⟩
      intro k
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      let : TopologicalSpace C.carrier := C.topologicalSpace
      let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      let : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      dsimp only
      intro cover i t ht x hx j hj
      have hj0 : j = 0 := by omega
      subst j
      rw [norm_iteratedFDeriv_zero]
      exact cover.p5S hb i (hJ ht)
        (Metric.closedBall_subset_closedBall (by linarith) hx)
  | succ q ih =>
      obtain ⟨B, hB, jG⟩ := ih
      let D : ℝ := max B 1
      have hD : 1 ≤ D := le_max_right _ _
      choose K hK kq using fun s =>
        H.yEF
          P isCompact_Icc hJ (A + R) (by positivity) s
      obtain ⟨C, hC, aoC⟩ := aaI.c0V
        3 q K (fun s => (hK s).le) ha hb D hD
      obtain ⟨Z, hZ, oC⟩ :=
        H.yFZ P
          (R := R) (a := a) (b := b) (N := N) hA hρ (by linarith) (q + 1)
      let E : ℝ := max Z 1 * Real.exp ((C + C) * (|T'| + |T|))
      have hE : 0 ≤ E := by dsimp [E]; positivity
      refine ⟨max B E, le_max_of_le_left hB, ?_⟩
      filter_upwards [jG, oC, (eventually_all_finite (Set.finite_Iic (q + 1))).mpr
        (fun s _ => kq s)] with k hk hk0 chw
      let S := H.sequence.carrier k
      let F := H.sequence.flow k
      let : TopologicalSpace S.carrier := S.topologicalSpace
      let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S.carrier := S.chartedSpace
      let : IsManifold (𝓡 3) ∞ S.carrier := S.isManifold
      dsimp only at hk hk0 chw ⊢
      intro cover i t ht x hx j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · apply le_trans _ (le_max_right B E)
        have hx2 : x ∈ Metric.closedBall 0 (2 * ρ) :=
          Metric.closedBall_subset_closedBall (by linarith) hx
        have hxR : x ∈ Metric.ball 0 R := Metric.closedBall_subset_ball hρR hx2
        have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (cover.chart i) (Metric.ball 0 R) := by
          simpa only [cover.source i] using (cover.chart i).contMDiffOn
        have hi : ∀ y ∈ Metric.ball 0 R,
            (mfderiv (𝓡 3) (𝓡 3) (cover.chart i) y).IsInvertible := by
          intro y hy
          exact ⟨((cover.chart i).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
            ((cover.source i).symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
        have hdiff : ∀ s ∈ Icc l r, DifferentiableAt ℝ
            (fun u => iteratedFDeriv ℝ (q + 1)
              ((F.w9 u).c7 (cover.chart i)) x) s := by
          intro s hs
          have aox := aaI.cl0
            (F.flow.cux isOpen_Ioo Metric.isOpen_ball he)
            isOpen_Ioo Metric.isOpen_ball (q + 1)
          exact ((aox.contDiffAt (x := (s, x))
            ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hJ hs, hxR⟩)).comp s
              (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hbound : ∀ s ∈ Icc l r,
            ‖deriv (fun u => iteratedFDeriv ℝ (q + 1)
              ((F.w9 u).c7 (cover.chart i)) x) s‖ ≤
              C + C * ‖iteratedFDeriv ℝ (q + 1)
                ((F.w9 s).c7 (cover.chart i)) x‖ := by
          intro s hs
          have h := aoC F.flow isOpen_Ioo Metric.isOpen_ball he hi (hJ hs) hxR
            (fun v => (cover.coefficients i s (hJ hs) x hx2 v).1)
            (fun v => (cover.coefficients i s (hJ hs) x hx2 v).2)
            (fun d hd => chw d hd s hs _ (cover.mdL hA.le hR.le i hxR))
            (fun d hd hdq => (hk cover i s hs x hx d hdq).trans
              ((le_max_left B 1).trans (by
                simpa only [pow_one] using pow_le_pow_right₀ hD hd)))
          simpa only [anZ.w9, mul_add, mul_one] using h
        have a85 := aaI.fgB
          (convex_Icc l r) h0 hdiff hC hC (hk0 cover i x hx) hbound ht
        apply a85.trans
        apply mul_le_mul_of_nonneg_left _ (le_trans (by norm_num) (le_max_right Z 1))
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hC)
        rw [abs_le]
        constructor
        · linarith [(hJ ht).1, neg_abs_le T', abs_nonneg T]
        · linarith [(hJ ht).2, le_abs_self T, abs_nonneg T']
      · exact (hk cover i t ht x hx j (by omega)).trans (le_max_left B E)
theorem yF1
    {T' T : ℝ} (H : axa 3 T' T)
    (P : auG)
    {I : Set ℝ} (bF6 : IsCompact I) (hI : I ⊆ Ioo T' T)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let C := H.sequence.carrier k
      let F := H.sequence.flow k
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
      ∀ cover : axo F.w9 F.base T' T A R ρ a b N,
        ∀ i, ∀ t ∈ I, ∀ x ∈ Metric.closedBall 0 ρ,
          ‖iteratedFDeriv ℝ m (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
            (F.w9 z.1).c7 (cover.chart i) z.2) (t, x)‖ ≤ B := by
  classical
  let : ∀ k, TopologicalSpace (H.sequence.carrier k).carrier :=
    fun k => (H.sequence.carrier k).topologicalSpace
  let : ∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (H.sequence.carrier k).carrier :=
    fun k => (H.sequence.carrier k).chartedSpace
  let : ∀ k, IsManifold (𝓡 3) ∞ (H.sequence.carrier k).carrier :=
    fun k => (H.sequence.carrier k).isManifold
  let Cover := fun k => axo (H.sequence.flow k).w9
    (H.sequence.flow k).base T' T A R ρ a b N
  let α := (k : ℕ) × (Cover k × Fin (N + 1))
  let L : Filter α := Filter.comap Sigma.fst atTop
  let E := EuclideanSpace ℝ (Fin 3)
  let f : α → ℝ × E → aaT 3 := fun w z =>
    ((H.sequence.flow w.1).w9 z.1).c7 (w.2.1.chart w.2.2) z.2
  let S : α → Set (ℝ × E) := fun _ => I ×ˢ Metric.closedBall 0 ρ
  have hxR {x : E} (hx : x ∈ Metric.closedBall 0 ρ) : x ∈ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by linarith) hx
  have he (w : α) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (w.2.1.chart w.2.2)
      (Metric.ball 0 R) := by
    simpa only [w.2.1.source w.2.2] using (w.2.1.chart w.2.2).contMDiffOn
  have hi (w : α) (x : E) (hx : x ∈ Metric.ball 0 R) :
      (mfderiv (𝓡 3) (𝓡 3) (w.2.1.chart w.2.2) x).IsInvertible :=
    ⟨((w.2.1.chart w.2.2).isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      ((w.2.1.source w.2.2).symm ▸ hx)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have hf (w : α) : ContDiffOn ℝ ∞ (f w) (Ioo T' T ×ˢ Metric.ball 0 R) :=
    (H.sequence.flow w.1).flow.cux
      isOpen_Ioo Metric.isOpen_ball (he w)
  have hrange (w : α) (z : ℝ × E) (hz : z ∈ Ioo T' T ×ˢ Metric.ball 0 R) :
      ah6 2 (f w) z ∈ boI 3 := by
    change ((aEy 3 (ah6 2 (f w) z)).1).IsInvertible
    rw [aRi]
    exact ((H.sequence.flow w.1).w9 z.1).aVi
      (hi w z.2 hz.2).injective
  have aoC (w : α) (z : ℝ × E) (hz : z ∈ Ioo T' T ×ˢ Metric.ball 0 R) :
      deriv (fun t => f w (t, z.2)) z.1 = a0J 3 (ah6 2 (f w) z) := by
    rw [a0J, Function.comp_apply, aRi]
    exact dRe (H.sequence.flow w.1).flow
      isOpen_Ioo Metric.isOpen_ball (he w) (hi w) hz.1 hz.2
  have hI0 : insert 0 I ⊆ Ioo T' T := insert_subset H.aTF hI
  obtain ⟨l, hl, hmin⟩ :=
    (bF6.insert 0).exists_isMinOn (insert_nonempty 0 I) continuousOn_id
  obtain ⟨r, hr, hmax⟩ :=
    (bF6.insert 0).exists_isMaxOn (insert_nonempty 0 I) continuousOn_id
  have h0 : (0 : ℝ) ∈ Icc l r := ⟨hmin (mem_insert 0 I), hmax (mem_insert 0 I)⟩
  have hIJ : I ⊆ Icc l r := fun t ht =>
    ⟨hmin (mem_insert_of_mem 0 ht), hmax (mem_insert_of_mem 0 ht)⟩
  have hJ : Icc l r ⊆ Ioo T' T := fun t ht =>
    ⟨(hI0 hl).1.trans_le ht.1, ht.2.trans_lt (hI0 hr).2⟩
  have hall (q : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in L, ∀ z ∈ S w, ∀ j ≤ q,
      ‖iteratedFDeriv ℝ j (fun x => f w (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ :=
      H.yF0
        P h0 hJ (N := N) hA hρ hρR ha hb q
    refine ⟨B, hB, eventually_comap.mpr ?_⟩
    filter_upwards [hbound] with k hk w hw z hz j hj
    subst k
    exact hk w.2.1 w.2.2 z.1 (hIJ hz.1) z.2 hz.2 j hj
  have ag1 (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in L, ∀ z ∈ S w,
      ‖iteratedFDeriv ℝ j (fun x => f w (z.1, x)) z.2‖ ≤ B := by
    obtain ⟨B, hB, hbound⟩ := hall j
    exact ⟨B, hB, hbound.mono (fun w hw z hz => hw z hz j le_rfl)⟩
  have hcompact (j : ℕ) : ∃ K : Set (Jet E (aaT 3) (2 + j)),
      IsCompact K ∧ K ⊆ (aR2 2 j) ⁻¹' boI 3 ∧
      ∀ᶠ w in L, MapsTo (ah6 (2 + j) (f w)) (S w) K := by
    obtain ⟨B, hB, hbound⟩ := hall (2 + j)
    obtain ⟨K, hK, hKU, agg⟩ := da7 3 j ha B
    refine ⟨K, hK, hKU, hbound.mono ?_⟩
    intro w hw z hz
    apply agg
    · exact (pi_norm_le_iff_of_nonneg hB).mpr (fun d => hw z hz d (by omega))
    · intro v
      exact (w.2.1.coefficients w.2.2 z.1 (hI hz.1) z.2
        (Metric.closedBall_subset_closedBall (by linarith) hz.2) v).1
  obtain ⟨B, hB, hbound⟩ := eqP L
    (bAv 3) (bIO 3)
    f (fun _ => Ioo T' T) (fun _ => Metric.ball 0 R) S hf
    (fun _ => isOpen_Ioo) (fun _ => Metric.isOpen_ball)
    (fun _ _ hz => ⟨hI hz.1, hxR hz.2⟩) hrange aoC ag1 hcompact m
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_comap.mp hbound] with k hk
  dsimp only
  intro cover i t ht x hx
  exact hk ⟨k, cover, i⟩ rfl (t, x) ⟨ht, hx⟩
theorem mdx
    {T' T S' S : ℝ} (H : axa 3 T' T)
    (P : auG) (hS : S' < 0 ∧ 0 < S)
    {I : Set ℝ} (bF6 : Qi I) (hI : I ⊆ Ioo T' T)
    {A R ρ a b : ℝ} {N : ℕ} (hA : 0 < A) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ cover : axo (H.sequence.flow k).w9
          (H.sequence.flow k).base S' S A R ρ a b N,
        ∀ i, ∀ t ∈ I, ∀ x ∈ Metric.closedBall 0 ρ,
          ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin 3) =>
            ((H.sequence.flow k).w9 z.1).c7
              (cover.chart i) z.2) (t, x)‖ ≤ B := by
  obtain ⟨a', b', ha', hb', hext⟩ :=
    H.mdM hS (N := N) hA hρ hρR ha hb
  obtain ⟨B, hB, qO⟩ :=
    H.yF1
      P bF6 hI (N := N) hA hρ hρR ha' hb'.le m
  refine ⟨B, hB, ?_⟩
  filter_upwards [hext, qO] with k mdN mdO
  intro cover
  obtain ⟨wide, lC⟩ := mdN cover
  simpa only [lC] using mdO wide
end PoincareMT.axa
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
theorem yMc
    {n : ℕ} {s' s : ℝ}
    (aEf : axa n s' s)
    (axL : bvE.{0})
    {J : ℕ → Set ℝ}
    (aeN : ∀ k, bY n (aEf.sequence.carrier k).carrier (J k))
    (d7 : ∀ k, (aeN k).metric = (aEf.sequence.flow k).flow.metric)
    {W : Set ℝ} (hW : IsOpen W) (cKv : W.OrdConnected) (hzero : (0 : ℝ) ∈ W)
    (htime : ∀ a b : ℝ, Icc a b ⊆ W → ∀ᶠ k in atTop, Icc a b ⊆ J k)
    (kq : ∀ a b : ℝ, Icc a b ⊆ W →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
        ∀ t ∈ Icc a b, ∀ x : (aEf.sequence.carrier k).carrier,
          ((aeN k).connection t).iQ x ≤ C)
    {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k →
      axo (aEf.sequence.flow k).flow.metric
        (aEf.sequence.flow k).base s' s ((j : ℝ) + 1)
        (R j) (ρ j) (a j) (b j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, 2 * ρ j < R j)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ∀ i : ℕ,
      let raw := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
        ((aEf.sequence.flow k).flow.metric z.1).c7
          ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
            ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
              Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
      a2s
          (W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (ρ (Nat.unpair i).1)) raw ∧
      (∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
        K ⊆ W ×ˢ ball 0 (ρ (Nat.unpair i).1) → ∀ d : ℕ, ∃ B : ℝ,
          ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B) ∧
      (∀ t ∈ W, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
        ∀ x ∈ ball 0 (ρ (Nat.unpair i).1), ∀ v,
          c * ‖v‖ ^ 2 ≤ raw k (t, x) v v) := by
  classical
  have ko (I : Set ℝ) (hI : IsCompact I) (hIW : I ⊆ W) :
      ∃ l r : ℝ, (l < 0 ∧ 0 < r) ∧ Icc l r ⊆ W ∧ I ⊆ Ioo l r := by
    obtain ⟨m, hm⟩ := (hI.insert 0).exists_isLeast (insert_nonempty 0 I)
    obtain ⟨M, hM⟩ := (hI.insert 0).exists_isGreatest (insert_nonempty 0 I)
    have hmW : m ∈ W := by
      rcases hm.1 with rfl | hmI
      · exact hzero
      · exact hIW hmI
    have hMW : M ∈ W := by
      rcases hM.1 with rfl | hMI
      · exact hzero
      · exact hIW hMI
    obtain ⟨l, l', _, hlh, hlW⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds hmW)
    obtain ⟨r', r, _, hrh, hrW⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hW.mem_nhds hMW)
    have hl : m ∈ Ioo l l' := Icc_mem_nhds_iff.mp hlh
    have hr : M ∈ Ioo r' r := Icc_mem_nhds_iff.mp hrh
    refine ⟨l, r, ⟨hl.1.trans_le (hm.2 (mem_insert 0 I)),
      (hM.2 (mem_insert 0 I)).trans_lt hr.2⟩,
      cKv.out (hlW ⟨le_rfl, (hl.1.trans hl.2).le⟩)
        (hrW ⟨(hr.1.trans hr.2).le, le_rfl⟩), ?_⟩
    intro t ht
    exact ⟨hl.1.trans_le (hm.2 (mem_insert_of_mem 0 ht)),
      (hM.2 (mem_insert_of_mem 0 ht)).trans_lt hr.2⟩
  have aMf {l r : ℝ} (hlr : l < 0 ∧ 0 < r) (hIW : Icc l r ⊆ W) :
      ∃ (q : ℕ) (hsub : ∀ k, Ioo l r ⊆ J (k + q)),
        ∃ H : axa n l r,
          H.sequence = eyR aEf.sequence.carrier aeN
            (fun k => (aEf.sequence.flow k).base) q hsub (hlr.1.trans hlr.2) := by
    obtain ⟨C, hC, hbound⟩ := kq l r hIW
    apply yMD aEf aeN
      (fun k => congrFun (d7 k) 0) hlr (htime l r hIW)
    exact ⟨C, hC, hbound.mono (fun k hk t ht x => hk t ⟨ht.1.le, ht.2.le⟩ x)⟩
  have mfP {l r : ℝ} (q : ℕ)
      (hsub : ∀ k, Ioo l r ⊆ J (k + q)) (hlr : l < r) (k : ℕ) :
      ((eyR aEf.sequence.carrier aeN
        (fun k => (aEf.sequence.flow k).base) q hsub hlr).flow k).w9 =
        (aEf.sequence.flow (k + q)).flow.metric := d7 (k + q)
  have unshift (q : ℕ) (P : ℕ → Prop)
      (hP : ∀ᶠ k in atTop, P (k + q)) : ∀ᶠ k in atTop, P k := by
    have hmap : ∀ᶠ k in Filter.map (fun k : ℕ => k + q) atTop, P k :=
      Filter.eventually_map.mpr hP
    simpa only [Filter.map_add_atTop_eq_nat] using hmap
  intro i
  let j := (Nat.unpair i).1
  let index (l : ℕ) : Fin (N l + 1) :=
    ⟨(Nat.unpair i).2 % (N l + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let b5Y := fun k l (hlk : l ≤ k) (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
    ((aEf.sequence.flow k).flow.metric z.1).c7
      ((cover k l hlk).chart (index l)) z.2
  let raw := fun k => b5Y k (min j k) (min_le_right _ _)
  have z8 (k : ℕ) (hk : j ≤ k) : raw k = b5Y k j hk := by
    funext z
    simp only [raw, min_eq_left hk]
  change a2s (W ×ˢ ball 0 (ρ j)) raw ∧
    (∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
      K ⊆ W ×ˢ ball 0 (ρ j) → ∀ d : ℕ, ∃ B : ℝ,
        ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B) ∧
    (∀ t ∈ W, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ x ∈ ball 0 (ρ j), ∀ v, c * ‖v‖ ^ 2 ≤ raw k (t, x) v v)
  refine ⟨?_, ?_, ?_⟩
  · intro K hK hKW
    have hIW : Prod.fst '' K ⊆ W := by
      rintro t ⟨z, hz, rfl⟩
      exact (hKW hz).1
    obtain ⟨l, r, hlr, iDd, mfQ⟩ :=
      ko (Prod.fst '' K) (hK.image continuous_fst) hIW
    obtain ⟨q, hsub, H, hH⟩ := aMf hlr iDd
    have hsmooth := H.gDI
      (S' := s') (S := s) (A := (j : ℝ) + 1) (R := R j) (ρ := ρ j)
      (a := a j) (b := b j) (N := N j)
    rw [hH] at hsmooth
    apply unshift q
    filter_upwards [(Filter.tendsto_add_atTop_nat q).eventually
      (eventually_ge_atTop j)] with k hk
    refine ⟨Ioo l r ×ˢ ball 0 (R j), isOpen_Ioo.prod isOpen_ball, ?_, ?_⟩
    · intro z hz
      exact ⟨mfQ (mem_image_of_mem Prod.fst hz),
        ball_subset_ball (show ρ j ≤ R j by linarith [hρ j, hρR j]) (hKW hz).2⟩
    · have p71 := hsmooth k
      rw [mfP] at p71
      rw [z8 (k + q) hk]
      exact p71 (cover (k + q) j hk) (index j)
  · intro K hK hKW d
    have hIW : Prod.fst '' K ⊆ W := by
      rintro t ⟨z, hz, rfl⟩
      exact (hKW hz).1
    obtain ⟨l, r, hlr, iDd, mfQ⟩ :=
      ko (Prod.fst '' K) (hK.image continuous_fst) hIW
    obtain ⟨q, hsub, H, hH⟩ := aMf hlr iDd
    obtain ⟨B, _, hbound⟩ := H.lHt
      axL aEf.aTF (hK.image continuous_fst) mfQ (N := N j)
      (show 0 < (j : ℝ) + 1 by positivity) (hρ j) (hρR j) (ha j) (hb j) d
    rw [hH] at hbound
    refine ⟨B, unshift q _ ?_⟩
    filter_upwards [hbound, (Filter.tendsto_add_atTop_nat q).eventually
      (eventually_ge_atTop j)] with k hk hkj z hz
    rw [mfP] at hk
    have h := hk (cover (k + q) j hkj) (index j) z.1
      (mem_image_of_mem Prod.fst hz) z.2 (ball_subset_closedBall (hKW hz).2)
    rw [z8 (k + q) hkj]
    exact h
  · intro t ht
    obtain ⟨l, r, hlr, iDd, eO7⟩ :=
      ko {t} isCompact_singleton (singleton_subset_iff.mpr ht)
    obtain ⟨q, hsub, H, hH⟩ := aMf hlr iDd
    obtain ⟨c, _, hc, _, hbound⟩ := H.gDH
      aEf.aTF (N := N j) (show 0 < (j : ℝ) + 1 by positivity)
      (hρ j) (hρR j) (ha j) (hb j)
    rw [hH] at hbound
    refine ⟨c, hc, unshift q _ ?_⟩
    filter_upwards [hbound, (Filter.tendsto_add_atTop_nat q).eventually
      (eventually_ge_atTop j)] with k hk hkj x hx v
    rw [mfP] at hk
    have hx' : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ j) :=
      closedBall_subset_closedBall (by linarith [hρ j]) (ball_subset_closedBall hx)
    have h := (hk (cover (k + q) j hkj) (index j) t (eO7 (mem_singleton t)) x hx' v).1
    rw [z8 (k + q) hkj]
    exact h
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
  {g : ℝ → RiemannianMetric n M} {p : M}
  {T' T A R ρ a b : ℝ} {N : ℕ}
theorem yMj
    (C : axo g p T' T A R ρ a b N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1))
    (x : Metric.ball (0 : Qa ℝ (Fin n)) 1) :
    C.a6I i x ∈ (g 0).ball p (A + ρ / 2) := by
  let : Bundle.RiemannianBundle
      (Qe (𝓡 n) : M → Type _) :=
    ⟨(g 0).toRiemannianMetric⟩
  have clC := axo.b1f hρ x
  have hxR := Metric.ball_subset_ball hρR clC
  have bS1 : (g 0).edist p (C.centre i) < ENNReal.ofReal A :=
    C.cRo i
  have hA : 0 < A :=
    ENNReal.ofReal_pos.mp (zero_le.trans_lt bS1)
  have iJ : (g 0).edist (C.centre i) (C.a6I i x) <
      ENNReal.ofReal (ρ / 2) := by
    rw [axo.a6I, C.fNR i _ hxR]
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).mpr
      (mem_ball_zero_iff.mp clC)
  change (g 0).edist p (C.a6I i x) < ENNReal.ofReal (A + ρ / 2)
  rw [ENNReal.ofReal_add hA.le (half_pos hρ).le]
  have adp : (g 0).edist p (C.a6I i x) ≤
      (g 0).edist p (C.centre i) +
        (g 0).edist (C.centre i) (C.a6I i x) :=
    Manifold.riemannianEDist_triangle
  exact adp.trans_lt (ENNReal.add_lt_add bS1 iJ)
local instance :
    Nonempty (Metric.ball (0 : Qa ℝ (Fin n)) 1) :=
  ⟨⟨0, by simp⟩⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl bY.bZx
  bY.bZy
theorem lDX
    (P : aXn.{u})
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        Qi (univ : Set M) →
        au4 (K.flow.metric 0) univ ≤ D →
        ∀ x : M, (K.flow.connection 0).aF x ≤ L := by
  obtain ⟨L, hL, hbound⟩ := cBs.lDB
    P.eR5 aaS (D + 1) (by linarith)
  refine ⟨L, hL, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc aiA hcompact hdiam x
  have hx := jKO (K.flow.metric 0) hcompact
    (hdiam.trans_lt (by linarith : D < D + 1)) p x
  have hb := hbound
    (cBs.eu9 K p kappa aaS hnc aiA)
    (equivShrink M x)
    ((cBs.lDC K p kappa aaS hnc aiA
      0 (D + 1) x).mpr hx)
  change (K.flow.shrink.connection 0).aF (equivShrink M x) ≤ L at hb
  simpa only [K.flow.dw6, Equiv.symm_apply_apply] using hb
section aCt
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
theorem pcB
    (P : aXn.{u}) (K : oz 3 M)
    (hcompact : Qi (univ : Set M)) (p : M)
    {r : ℝ} (hr : 0 < r) (hdiam : au4 (K.flow.metric 0) univ < r) :
    m7 (K.flow.metric 0) univ ≤
      ENNReal.ofReal (RiemannianMetric.axf 3 * r ^ (3 : ℕ)) :=
  P.fSR.jJ0 le_rfl p hr
    (fun x _ => jKO (K.flow.metric 0) hcompact hdiam p x)
end aCt
theorem wa8
    (P : aXn.{u})
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 0 ≤ D) :
    ∃ d v V : ℝ, 0 < d ∧ 0 < v ∧ 0 < V ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        Qi (univ : Set M) →
        au4 (K.flow.metric 0) univ ≤ D →
        d < au4 (K.flow.metric 0) univ ∧
          ENNReal.ofReal v < m7 (K.flow.metric 0) univ ∧
          m7 (K.flow.metric 0) univ < ENNReal.ofReal V := by
  obtain ⟨L, hL, hscalar⟩ := lDX P aaS hD
  let A : ℝ := max L 1
  have lDY : 1 ≤ A := le_max_right _ _
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one lDY
  let r : ℝ := A⁻¹
  have hr : 0 < r := inv_pos.mpr hA
  let b : ℝ := kappa * r ^ (3 : ℕ)
  have hb : 0 < b := mul_pos aaS (pow_pos hr 3)
  let omega : ℝ := RiemannianMetric.axf 3
  have a5f : 0 < omega := RiemannianMetric.bzK 3
  let d : ℝ := min 1 (b / (16 * (omega + 1)))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hb (by positivity))
  have lDZ : d ≤ 1 := min_le_left _ _
  have hdb : d * (16 * (omega + 1)) ≤ b :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨d, b / 2, omega * (D + 1) ^ (3 : ℕ) + 1, hd, by positivity,
    by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc aiA hcompact hdiam
  have ahv (x : M) : (K.flow.connection 0).aF x ≤ A :=
    (hscalar K p hnc aiA hcompact hdiam x).trans (le_max_left _ _)
  have wa9 : ENNReal.ofReal b ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r) := by
    apply hnc r hr 0 le_rfl p r hr le_rfl
    intro s hs x _
    rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ x from
      Real.sqrt_nonneg _)]
    have hnorm := (P.bmQ M K s 0 hs.2 le_rfl x).trans (ahv x)
    change (K.flow.connection s).iQ x ≤ (A⁻¹)⁻¹ ^ 2
    rw [inv_inv]
    nlinarith
  have hvol : ENNReal.ofReal b ≤ m7 (K.flow.metric 0) univ :=
    wa9.trans (MeasureTheory.measure_mono (subset_univ _))
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have cQ : au4 (K.flow.metric 0) univ < 2 * d := by
      have hle := le_of_not_gt h
      linarith
    have j4 := pcB P K hcompact p
      (show 0 < 2 * d by positivity) cQ
    have hreal : b ≤ omega * (2 * d) ^ (3 : ℕ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hvol.trans j4)
    have bav : d ^ (3 : ℕ) ≤ d := by nlinarith [sq_nonneg d, sq_nonneg (1 - d)]
    have hmul := mul_le_mul_of_nonneg_left bav a5f.le
    nlinarith
  · exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr (by linarith) |>.trans_le hvol
  · apply (pcB P K hcompact p
      (show 0 < D + 1 by linarith) (hdiam.trans_lt (by linarith : D < D + 1))).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change omega * (D + 1) ^ (3 : ℕ) < omega * (D + 1) ^ (3 : ℕ) + 1
    linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9 bY.bsl
open a0P
theorem wbN
    (P : aXn.{u})
    {kappa epsilon C : ℝ} (aaS : 0 < kappa)
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
    [Qg M] [Ql M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qk M]
    (K : oz 3 M) (p : M)
    (hnc : aBl K.flow kappa)
    (hcompact : Qi (univ : Set M))
    (hno : aRm K)
    (ach : ¬ ∃ N : amh K 0 epsilon, N.center = p)
    (hcap : ¬ cbF K epsilon C p) :
    ∃ B : awl kappa,
      Qi (univ : Set B.carrier.carrier) ∧
      aRm B.flow ∧
      au4 (B.flow.flow.metric 0) univ =
        Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ ∧
      (¬ ∃ N : amh B.flow 0 epsilon, N.center = B.base) ∧
      ¬ cbF B.flow epsilon C B.base := by
  let L : oz 3 M := {
    K with kappa := kappa, aqS := aaS, asd := hnc }
  obtain ⟨N⟩ := P.normalization M L p 0 le_rfl
  have htarget : aBl N.target.flow kappa := by
    have hk : N.target.kappa = kappa := N.dTi
    rw [← hk]
    exact N.target.asd
  let B := N.target.toSmallBased p aaS htarget N.bk0
  refine ⟨B, N.target.toSmallBased_isCompact p aaS htarget
    N.bk0 hcompact,
    N.target.toSmallBased_noEmbeddedTrivialNormalProjectivePlane p aaS htarget
      N.bk0 hno, ?_, ?_, ?_⟩
  · change au4 (N.target.flow.shrink.metric 0) univ = _
    rw [bY.jKQ, N.jKU, N.baS]
  · intro h
    obtain ⟨A, hA⟩ := N.target.inw p aaS htarget
      N.bk0 h
    let A' := N.gCB le_rfl A hA
    exact ach ⟨{ A' with }, rfl⟩
  · intro h
    have ht := pcX N.target p aaS htarget
      N.bk0 h
    obtain ⟨A, hε, hC, hp, ad6⟩ := pcY N ht
    apply hcap
    refine ⟨A, hε, hC, hp, ?_⟩
    intro x hx aj8
    obtain ⟨Q, hQ⟩ := ad6 x hx aj8
    exact ⟨{ Q with }, hQ⟩
theorem wbO
    (P : aXn.{u})
    {kappa epsilon C : ℝ} (aaS : 0 < kappa)
    (hbad : ¬ ∃ D : ℝ, 0 < D ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
        [Qg M] [Ql M] [T2Space M] [T3Space M]
        [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa → Qi (univ : Set M) →
        aRm K →
        D < Real.sqrt ((K.flow.connection 0).aF p) *
          au4 (K.flow.metric 0) univ →
        (∃ N : amh K 0 epsilon, N.center = p) ∨
        cbF K epsilon C p) :
    ∃ S : ami kappa,
      (∀ k, Qi (univ : Set (S.term k).carrier.carrier)) ∧
      (∀ k, aRm (S.term k).flow) ∧
      Tendsto (fun k => au4 ((S.term k).flow.flow.metric 0) univ) atTop atTop ∧
      (∀ k, ¬ ∃ N : amh (S.term k).flow 0 epsilon,
        N.center = (S.term k).base) ∧
      (∀ k, ¬ cbF (S.term k).flow epsilon C (S.term k).base) := by
  classical
  have cQ (D : ℝ) (hD : 0 < D) : ∃ B : awl kappa,
      Qi (univ : Set B.carrier.carrier) ∧
      aRm B.flow ∧
      D < au4 (B.flow.flow.metric 0) univ ∧
      (¬ ∃ N : amh B.flow 0 epsilon, N.center = B.base) ∧
      ¬ cbF B.flow epsilon C B.base := by
    by_contra h
    apply hbad
    refine ⟨D, hD, ?_⟩
    intro M _ _ _ _ _ _ _ _ _ K p hnc hcompact hno hdiam
    by_contra hnone
    rw [not_or] at hnone
    obtain ⟨B, hB, inG, jg, ach, hcap⟩ :=
      wbN P aaS K p hnc
        hcompact hno hnone.1 hnone.2
    exact h ⟨B, hB, inG, jg ▸ hdiam, ach, hcap⟩
  choose B hcompact hno hdiam ach hcap using
    (fun k : ℕ => cQ ((k : ℝ) + 1) (by positivity))
  let S : ami kappa := ⟨aaS, B⟩
  refine ⟨S, hcompact, hno, ?_, ach, hcap⟩
  apply tendsto_atTop_mono (fun k : ℕ =>
    (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith).trans (hdiam k).le)
  exact tendsto_natCast_atTop_atTop
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.cbG
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M] {K : oz 3 M}
theorem lEj (P : cbG.{u})
    (C : ais K)
    {t epsilon D : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (q : aZ)
    (hD : RiemannianMetric.axf 3 *
      b1P (epsilon / 2) ^ (3 : ℕ) < D) :
    m7 (K.flow.metric t)
      (interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q))) <
      ENNReal.ofReal D * ENNReal.ofReal
        (aem (K.flow.metric t) (K.flow.connection t)
          (interior (C.au5 (4 * C.aEA (t := t) (epsilon := epsilon) q))) ^
            (-3 / 2 : ℝ)) := by
  rw [C.fSu ht
    (C.eu5 (mul_pos (by norm_num) (C.b6t ht hε q)))
    (C.cover (q, 0))]
  have hball := C.lCE ht q
    (mul_pos (by norm_num) (C.b6t ht hε q))
    (C.lEl ht hε q)
  apply (P.imH C ht (C.cover (q, 0))
    (dS8 (half_pos hε)) hball).trans_lt
  have jg := Real.rpow_pos_of_pos (C.cbB ht (C.cover (q, 0)))
    (-3 / 2 : ℝ)
  apply ENNReal.mul_lt_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
    ENNReal.ofReal_ne_top
  exact (ENNReal.ofReal_lt_ofReal_iff ((mul_pos
    (RiemannianMetric.bzK 3)
    (pow_pos (dS8 (half_pos hε)) 3)).trans hD)).mpr hD
end PoincareMT.cbG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.cbG
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M}
  (P : cbG.{u}) (C : ais K)
  {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
  (q : aZ)
  (a : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ)
  (ha : ∀ (x : aZ) (v w : Qe (𝓡 2) x),
    (K.flow.connection t).aF (C.cover (q, 0)) *
      (C.sphere.metric t).inner (a x)
        (mfderiv (𝓡 2) (𝓡 2) a x v) (mfderiv (𝓡 2) (𝓡 2) a x w) =
          2 * (Poincare.Geometry.Riemannian.akh.ady 2).inner x v w)
noncomputable def lCF {kappa D : ℝ} (aaS : 0 < kappa)
    (hnc : aBl K.flow kappa)
    (hD : 3 < D ∧ b1P epsilon < D ∧
      RiemannianMetric.axf 3 * b1P epsilon ^ (3 : ℕ) < D ∧
      kappa⁻¹ < D) : nJ (K.flow.metric t) := by
  let L := C.aEA (t := t) (epsilon := epsilon) q
  have hL : 0 < L := C.b6t ht hε q
  have kF : epsilon < 1 / 2 := by linarith
  have aNG : 0 < D := by linarith [hD.1]
  let E := C.cmS ht hε kF q a ha (2 * L) (by change L ≤ 2 * L; linarith)
  let B := C.cmS ht hε kF q a ha L le_rfl
  have hE : E.adU.carrier = C.cover '' (univ ×ˢ Ioo L (3 * L)) := by
    dsimp only [E]
    rw [C.d99]
    congr 3 <;> dsimp [L, ais.aEA] <;> ring
  have hB : B.adU.carrier = C.cover '' (univ ×ˢ Ioo 0 (2 * L)) := by
    dsimp only [B]
    rw [C.d99]
    congr 3 <;> dsimp [L, ais.aEA] <;> ring
  have wD : E.adU.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
      C.cover '' (univ ×ˢ Ioo L (3 * L / 2)) := by
    dsimp only [E]
    rw [C.imO _ _ _ _ _ _ _ _ le_rfl (by
      have hi := inv_pos.mpr hε
      linarith)]
    congr 3 <;> dsimp [L, ais.aEA] <;> ring
  have fq : frontier (C.au5 L) ⊆ interior (C.au5 (3 * L)) :=
    ((frontier_subset_iff_isClosed.mpr (C.do9 L).isClosed).trans
      (C.lCG hL))
  refine {
    epsilon := epsilon
    epsilon_pos := hε
    aBZ := cQ
    aan := D
    axN := aNG
    carrier := interior (C.au5 (3 * L))
    rO := isOpen_interior
    vQ := C.au5 L
    aCB := C.do9 L
    core := interior (C.au5 L)
    aA1 := C.eu5 hL
    ar6 := rfl
    puncture := C.puncture
    aqJ := .bcw
    aIN := ?_
    connection := K.flow.connection t
    j9 := E.adU
    afa := rfl
    aoh := ?_
    baK := E.bPO
    al8 := ?_
    aa4 := frontier (C.au5 L)
    tZ := B.adU
    aA0 := rfl
    aEz := ?_
    bq1 := B.bPO
    ar5 := ?_
    a87 := ?_
    aUy := ?_
    aoY := fq
    aFw := rfl
    bdR := fun x hx =>
      C.jJV hL isOpen_interior hx (fq hx)
    ahx := fun x _ => C.cbB ht x
    aPT := C.pam ht hε q hD.2.1
    aKj := ?_
    aUB := P.lCH C ht hε q hD.2.2.1
    ajj := fun y => (K.flow.connection t).aF y ^ (-1 / 2 : ℝ)
    aOC := fun y _ => C.cSq ht y
    a28 := fun y _ => C.jJY ht y
    aZP := fun _ hy => C.pan ht hε cQ q hy
    boL := fun y _ => C.jJZ ht y
    bkV := ?_
    aND := ?_
    aUC := ?_ }
  · simpa only [C.imD] using C.jJX (mul_pos (by norm_num) hL)
  · rw [hE]
    exact C.pao hL
  · rw [hE]
    exact C.paq hL
  · rw [hB]
    exact C.pau hL
  · rw [C.fSt hL.le]
    exact (C.imP ht hε kF q a ha L le_rfl).symm
  · rw [hE]
    exact (C.pav hL).symm
  · rw [wD]
    exact C.paw hL
  · refine ⟨1, by linarith [hD.1], fun x _ y _ => ?_⟩
    rw [one_mul, C.aMm ht y x]
  · exact ⟨kappa, (inv_lt_comm₀ aNG aaS).mpr hD.2.2.2,
      fun y _ => P.imG C hnc ht y⟩
  · refine ⟨0, aNG, fun x _ => ?_⟩
    rw [C.jJ2 ht x, zero_mul]
  · exact ⟨2, by linarith [hD.1], fun x _ => P.eR9 C ht x⟩
noncomputable def c1W : nJ (K.flow.metric t) :=
  P.lCF C ht hε cQ q a ha P.boU.choose_spec.1
    (P.boU.choose_spec.2 K
      (K.dDh C.fjR))
    (P.fSv hε)
@[simp] theorem v6Y :
    (P.c1W C ht hε cQ q a ha).core =
      interior (C.au5 (C.aEA (t := t) (epsilon := epsilon) q)) := rfl
@[simp] theorem lCz :
    (P.c1W C ht hε cQ q a ha).carrier =
      interior (C.au5 (3 * C.aEA (t := t) (epsilon := epsilon) q)) := rfl
theorem lCA :
    (P.c1W C ht hε cQ q a ha).j9.carrier =
      C.cover '' (univ ×ˢ Ioo (C.aEA (t := t) (epsilon := epsilon) q)
        (3 * C.aEA (t := t) (epsilon := epsilon) q)) := by
  change (C.cmS ht hε (by linarith) q a ha
    (2 * C.aEA (t := t) (epsilon := epsilon) q) (by
      change C.aEA (t := t) (epsilon := epsilon) q ≤ _
      have hL := C.b6t ht hε q
      linarith)).adU.carrier = _
  rw [C.d99]
  congr 3 <;> dsimp [ais.aEA] <;> ring
end PoincareMT.cbG
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M}
theorem jKV
    (C : ais K)
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon) (kF : epsilon < 1 / 2)
    (p x : M)
    (hx : x ∉ interior (C.au5
      (epsilon⁻¹ / Real.sqrt ((K.flow.connection t).aF p)))) :
    ∃ N : amh K t epsilon, N.center = x := by
  obtain ⟨q, rfl⟩ := C.a5J x
  rw [C.c1X, not_lt] at hx
  by_cases hq : 0 ≤ q.2
  · apply C.lCy ht hε kF q
    rw [C.aMm ht (C.cover q) p]
    simpa only [abs_of_nonneg hq] using hx
  · have heq : C.cover (a0N q) = C.cover q :=
      ((C.bTA q (a0N q)).mpr (Or.inr rfl)).symm
    rw [← heq]
    apply C.lCy ht hε kF
      (a0N q)
    rw [C.aMm ht (C.cover (a0N q)) p]
    simpa only [a0N, abs_of_neg (lt_of_not_ge hq)] using hx
theorem wga
    (C : ais K)
    (P : aJL.{u})
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 200) :
    ∃ A : nJ (K.flow.metric t),
      A.epsilon = epsilon ∧ A.aan = bXt P epsilon ∧
      A.connection = K.flow.connection t ∧
      ∀ x : M, x ∈ A.core ∨
        ∃ N : amh K t epsilon, N.center = x := by
  classical
  let q : aZ := Classical.arbitrary _
  obtain ⟨_, a, ha⟩ := C.eR8 ht (q, 0)
  refine ⟨C.c1W P ht hε cQ q a ha, rfl, rfl, rfl, ?_⟩
  intro x
  by_cases hx : x ∈ (C.c1W P ht hε cQ q a ha).core
  · exact Or.inl hx
  · exact Or.inr (C.jKV ht hε
      (by linarith) (C.cover (q, 0)) x hx)
end PoincareMT.ais
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem im4
    (P : a6Q.{u}) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        ¬ aWx K →
        ∀ x ∈ (K.flow.metric 0).ball p
          (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ)),
          (K.flow.connection 0).aF x <
            C * (K.flow.connection 0).aF p := by
  obtain ⟨kappa, aaS, aUG⟩ := P.boU
  obtain ⟨C, hC, hbound⟩ := pb0 P aaS hD
  refine ⟨C + 1, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq x hx
  let L : oz 3 M := {
    K with
    kappa := kappa
    aqS := aaS
    asd := aUG K aLq
  }
  obtain ⟨N⟩ := P.normalization M L p 0 le_rfl
  have jg : N.scale = (K.flow.connection 0).aF p := N.baS
  have hR : 0 < (K.flow.connection 0).aF p := jg ▸ N.iO
  have htarget : aBl N.target.flow kappa := by
    have hk : N.target.kappa = kappa := N.dTi
    rw [← hk]
    exact N.target.asd
  have aoK : (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ) =
      (Real.sqrt ((K.flow.connection 0).aF p))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow]
  have gC0 :=
    (ENNReal.lt_ofReal_iff_toReal_lt ((K.flow.metric 0).edist_ne_top p x)).mp hx
  rw [aoK] at gC0
  have yT : 0 < Real.sqrt ((K.flow.connection 0).aF p) :=
    Real.sqrt_pos.mpr hR
  have hxnorm : x ∈ (N.target.flow.metric 0).ball p D := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt
      ((N.target.flow.metric 0).edist_ne_top p x)).mpr
    rw [N.toReal_edist_zero, jg]
    change Real.sqrt ((K.flow.connection 0).aF p) *
      ((K.flow.metric 0).edist p x).toReal < D
    calc
      _ < Real.sqrt ((K.flow.connection 0).aF p) *
          (D * (Real.sqrt ((K.flow.connection 0).aF p))⁻¹) :=
        mul_lt_mul_of_pos_left gC0 yT
      _ = D := by field_simp
  have hscalar := hbound N.target p htarget N.bk0 x hxnorm
  rw [N.scalar_eq 0 le_rfl x, zero_div, zero_add] at hscalar
  have akj : (K.flow.connection 0).aF x ≤
      C * (K.flow.connection 0).aF p := by
    simpa only [L, jg] using (div_le_iff₀ N.iO).mp hscalar
  calc
    _ ≤ C * (K.flow.connection 0).aF p := akj
    _ < (C + 1) * (K.flow.connection 0).aF p := by nlinarith
theorem v9M
    (P : a6Q.{u}) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        ¬ aWx K →
        ∀ x ∈ (K.flow.metric 0).ball p
          (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ)),
          (K.flow.connection 0).iQ x <
            C * (K.flow.connection 0).aF p := by
  obtain ⟨C, hC, hbound⟩ := im4 P hD
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq x hx
  exact (P.bmQ M K 0 0 le_rfl le_rfl x).trans_lt
    (hbound K p aLq x hx)
theorem v9N
    (P : a6Q.{u}) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 1 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        ¬ aWx K →
        ∀ x ∈ (K.flow.metric 0).ball p
          (D * (K.flow.connection 0).aF p ^ (-1 / 2 : ℝ)),
        ∀ a b : Qe (𝓡 3) x,
          |(K.flow.connection 0).oH x a b| <
            C * (K.flow.connection 0).aF p := by
  obtain ⟨C, hC, hbound⟩ := v9M P hD
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p aLq x hx a b
  exact ((K.flow.connection 0).dMz x a b).trans_lt
    (hbound K p aLq x hx)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
open RiemannianMetric
theorem v9K
    (P : a6Q.{u})
    {kappa : ℝ} (aaS : 0 < kappa) :
    ∃ v : ℝ, 0 < v ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        ENNReal.ofReal v < m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball p 1) := by
  obtain ⟨C, hC, hscalar⟩ := pb0 P aaS
    (show (0 : ℝ) < 1 by norm_num)
  let r : ℝ := (C + 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r ≤ 1 := (inv_le_one₀ (by linarith : 0 < C + 1)).mpr (by linarith)
  have hCr : C ≤ r⁻¹ ^ 2 := by
    dsimp [r]
    rw [inv_inv]
    nlinarith [sq_nonneg C]
  have hv : 0 < kappa * r ^ 3 := mul_pos aaS (pow_pos hr 3)
  refine ⟨kappa * r ^ 3 / 2, by positivity, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc aiA
  have cQ : ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (K.flow.metric 0) ((K.flow.metric 0).ball p r) := by
    apply hnc r hr 0 le_rfl p r hr le_rfl
    intro t ht q hq
    rw [abs_of_nonneg (show 0 ≤ (K.flow.connection t).iQ q from
      Real.sqrt_nonneg _)]
    apply (P.bmQ M K t 0 ht.2 le_rfl q).trans
    apply (hscalar K p hnc aiA q ?_).trans hCr
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hr1)
  have hball : (K.flow.metric 0).ball p r ⊆ (K.flow.metric 0).ball p 1 := by
    intro q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hr1)
  have hstrict : ENNReal.ofReal (kappa * r ^ 3 / 2) <
      ENNReal.ofReal (kappa * r ^ 3) :=
    (ENNReal.ofReal_lt_ofReal_iff hv).mpr (by linarith)
  exact hstrict.trans_le (cQ.trans (MeasureTheory.measure_mono hball))
theorem v9L
    (P : a6Q.{u})
    {kappa D : ℝ} (aaS : 0 < kappa) (hD : 1 < D) :
    ∃ v V : ℝ, 0 < v ∧ 0 < V ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M]
        [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
        [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
        (K : oz 3 M) (p : M),
        aBl K.flow kappa →
        (K.flow.connection 0).aF p = 1 →
        ENNReal.ofReal v < m7 (K.flow.metric 0)
          ((K.flow.metric 0).ball p D) ∧
        m7 (K.flow.metric 0) ((K.flow.metric 0).ball p D) <
          ENNReal.ofReal V := by
  obtain ⟨v, hv, jG⟩ := v9K P aaS
  have aNG : 0 < D := lt_trans zero_lt_one hD
  have oq : 0 < axf 3 * D ^ 3 :=
    mul_pos (bzK 3) (pow_pos aNG 3)
  refine ⟨v, axf 3 * D ^ 3 + 1, hv, by linarith, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K p hnc aiA
  constructor
  · apply (jG K p hnc aiA).trans_le
    apply MeasureTheory.measure_mono
    intro q hq
    exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hD.le)
  · have m5 (x : M) (a : Qe (𝓡 3) x) :
        0 ≤ (K.flow.connection 0).e4 x a a :=
      ((K.flow.connection 0).aH9
        (P.acO 3 M (K.flow.metric 0) (K.flow.connection 0)) x
        (K.au2 0 le_rfl x) a).1
    have j4 := (K.flow.metric 0).gqz
      (K.flow.connection 0) (by norm_num) (K.complete 0 le_rfl) m5 p aNG
    have hreal := (div_le_iff₀ (pow_pos aNG 3)).mp j4
    rw [auP,
      ← ENNReal.ofReal_toReal ((K.flow.metric 0).b44
        (K.complete 0 le_rfl) p D)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith :
      0 < axf 3 * D ^ 3 + 1)).mpr
    linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
namespace ais
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qk M]
  {K : oz 3 M}
theorem v6x (C : ais K)
    (P : aJL.{u})
    {t epsilon : ℝ} (ht : t ≤ 0) (hε : 0 < epsilon)
    (cQ : epsilon ≤ 1 / 200) :
    Nonempty (do6 K t epsilon (bXt P epsilon)) := by
  classical
  let q : aZ := Classical.arbitrary _
  obtain ⟨hR, a, ha⟩ := C.eR8 ht (q, 0)
  let cap := C.c1W P ht hε cQ q a ha
  let iG := C.fSr ht hε cQ q a ha cap
    (C.lCz P ht hε cQ q a ha)
    (C.lCA P ht hε cQ q a ha)
  refine ⟨aFB.jJT K ht iG
    rfl rfl le_rfl ?_ rfl⟩
  intro x hx
  exact C.o96 ht hε (by linarith)
    (C.cover (q, 0)) x hx
end ais
theorem v6t
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ {M : Type u} [Qb M]
            [Qc (Qa ℝ (Fin 3)) M]
            [Qd (𝓡 3) ∞ M] [Qg M] [Ql M]
            [T2Space M] [T3Space M] [SecondCountableTopology M]
            [Qk M],
            ∀ K : oz 3 M,
              ais K →
              Nonempty (do6 K 0 epsilon C₀) := by
  refine ⟨1 / 200, by norm_num, le_rfl, ?_⟩
  intro epsilon hε cQ
  refine ⟨bXt P epsilon, fSs P hε, ?_⟩
  intro M _ _ _ _ _ _ _ _ _ K C
  exact C.v6x P le_rfl hε cQ
end PoincareMT
end
section
noncomputable section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology Manifold ContDiff
namespace PoincareMT.axo
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
local instance (k : ℕ) : Qb (S.carrier k).carrier :=
  (S.carrier k).topologicalSpace
local instance (k : ℕ) : Qc (Qa ℝ (Fin n)) (S.carrier k).carrier :=
  (S.carrier k).chartedSpace
local instance (k : ℕ) : Qd (𝓡 n) ∞ (S.carrier k).carrier :=
  (S.carrier k).isManifold
local instance : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
variable {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → axo ((S.flow k).flow.metric)
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
theorem znb
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (i : ℕ)
    (z8 : ∀ K : Set (ℝ × Qa ℝ (Fin n)), Qi K →
      K ⊆ Ioo T' T ×ˢ ball 0 (ρ (Nat.unpair i).1) → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.flow k).flow.metric z.1).c7
            ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
              ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
                Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2) z‖ ≤ B) :
    ∀ K : Set (ℝ × Qa ℝ (Fin n)), Qi K →
      K ⊆ Ioo T' T ×ˢ ball 0 1 → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.flow k).flow.metric z.1).c7
            (adN.aeT (fun _ : ℕ => ball 0 1)
              (fun _ => isOpen_ball) (i := i) (blw cover k i)) z.2) z‖ ≤ B := by
  let j := (Nat.unpair i).1
  let L : (ℝ × Qa ℝ (Fin n)) →L[ℝ] (ℝ × Qa ℝ (Fin n)) :=
    (ContinuousLinearMap.fst ℝ ℝ (Qa ℝ (Fin n))).prod
      ((ρ j / 2) • ContinuousLinearMap.snd ℝ ℝ (Qa ℝ (Fin n)))
  let b5Y := fun k j (hjk : j ≤ k) (z : ℝ × Qa ℝ (Fin n)) =>
    ((S.flow k).flow.metric z.1).c7
      ((cover k j hjk).chart
        ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
  let raw := fun k => b5Y k (min j k) (min_le_right _ _)
  have agz (k : ℕ) (hk : j ≤ k) : raw k = b5Y k j hk := by
    funext z
    simp only [raw, min_eq_left hk]
  have hmap : MapsTo L (Ioo T' T ×ˢ ball 0 1) (Ioo T' T ×ˢ ball 0 (ρ j)) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    exact (ball_subset_ball (half_le_self (hρ j).le))
      (b1f (hρ j) ⟨z.2, hz.2⟩)
  have heq (k : ℕ) (hk : j ≤ k) : EqOn
      (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.flow k).flow.metric z.1).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (blw cover k i)) z.2)
      (fun z => (ρ j / 2) ^ 2 • raw k (L z)) (Ioo T' T ×ˢ ball 0 1) := by
    intro z hz
    rw [j4l cover k i hk]
    rw [agz k hk]
    ext v w
    exact fgA (cover k j hk) (hρ j) (hρR j) _ z.1 hz.2 v w
  have hsmooth (k : ℕ) (hk : j ≤ k) (z : ℝ × Qa ℝ (Fin n))
      (hz : z ∈ Ioo T' T ×ˢ ball 0 1) : ContDiffAt ℝ ∞ (raw k) (L z) := by
    rw [agz k hk]
    apply (S.flow k).flow.smooth.cbK isOpen_Ioo
    · apply (cover k j hk).chart _ |>.contMDiffOn.contMDiffAt
      apply (cover k j hk).chart _ |>.open_source.mem_nhds
      rw [(cover k j hk).source]
      exact (ball_subset_ball (hρR j)) (b1f (hρ j) ⟨z.2, hz.2⟩)
    · exact hz.1
  intro K hK hKU m
  obtain ⟨B, hB⟩ := z8 (L '' K) (hK.image L.continuous)
    (image_subset_iff.mpr fun z hz => hmap (hKU hz)) m
  refine ⟨‖(ρ j / 2) ^ 2‖ * (B * ∏ _ : Fin m, ‖L‖), ?_⟩
  filter_upwards [hB, eventually_ge_atTop j] with k hkB hk z hz
  rw [baA (isOpen_Ioo.prod isOpen_ball) (heq k hk) m (hKU hz)]
  have hcomp : ContDiffAt ℝ ∞ (raw k ∘ L) z :=
    (hsmooth k hk z (hKU hz)).comp z L.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ m (fun z => (ρ j / 2) ^ 2 • (raw k ∘ L) z) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := m) (a := (ρ j / 2) ^ 2)
      (hcomp.of_le (by exact_mod_cast le_top))]
  let : IsBoundedSMul ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
  apply (ContinuousMultilinearMap.opNorm_smul_le _ _).trans
  rw [dyJ L
      (hsmooth k hk z (hKU hz)) m]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact ((iteratedFDeriv ℝ m (raw k) (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => L)).trans
      (mul_le_mul_of_nonneg_right (hkB (L z) (mem_image_of_mem L hz))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
end PoincareMT.axo
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
open Poincare.Analysis.acI.aq7
namespace PoincareMT.bY.aAD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
  (e : Qh (Qa ℝ (Fin n)) M)
  (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
  (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
include he hei
theorem lGH {φ : l9 n → ℝ}
    (hφ : Qw ℝ ∞ φ) {z : l9 n} (hz : z ∈ domain J e) :
    (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1) =
      (∑ i, ∑ j, principal F e i j z *
        Canonical.wW j (Canonical.wW i φ) z) +
      ∑ i, drift F e i z * Canonical.wW i φ z := by
  rw [pg7 F e he hei hφ hz]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pg8 F e he hei hz.1 j i]
theorem pg9
    {φ : l9 n → ℝ} (hφ : Qw ℝ ∞ φ)
    {z : l9 n} (hz : z ∈ domain J e) :
    (Canonical.dDB (principal F e) (drift F e)).adjoint φ z =
      -Canonical.ait φ z -
        (F.connection (-z.2)).laplacian (fun y => φ (e.symm y, z.2)) (e z.1) := by
  rw [Canonical.lGI (cyL e)
    (fkz F e he hei) (fTs F e he hei)
    hφ.contDiffOn hz, lGH F e he hei hφ hz]
  ring
end PoincareMT.bY.aAD
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Analysis.acI.aq7
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Elliptic.aXR
namespace PoincareMT.bY.cbL
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem gDC (F : bY n M J)
    {φ : M × ℝ → ℝ} {z : M × ℝ} (hz : z ∉ tsupport φ) :
    bmW F φ z = 0 := by
  have heq := notMem_tsupport_iff_eventuallyEq.mp hz
  have ht : (fun τ => φ (z.1, τ)) =ᶠ[𝓝 z.2] (fun _ => (0 : ℝ)) :=
    heq.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto z.2)
  have hx : (fun x => φ (x, z.2)) =ᶠ[𝓝 z.1] (fun _ => (0 : ℝ)) :=
    heq.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto z.1)
  rw [bmW, ht.deriv_eq,
    (F.connection (-z.2)).dML
      (notMem_tsupport_iff_eventuallyEq.mpr hx)]
  simp
theorem wlG (F : bY n M J) (φ : M × ℝ → ℝ) :
    tsupport (bmW F φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hφ
  exact hz (gDC F hφ)
private theorem wlH
    {f : l9 n → ℝ} {V : Set (l9 n)} (hV : IsOpen V)
    (hf : Qm ℝ ∞ f V) {z : l9 n} (hz : z ∈ V) (i j : Fin n) :
    aeK i (aeK j (fun y => f (y, z.2))) z.1 =
      Canonical.wW i (Canonical.wW j f) z := by
  have hd : Qm ℝ ∞ (Canonical.wW j f) V :=
    (hf.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have heq : aeK j (fun y => f (y, z.2)) =ᶠ[𝓝 z.1]
      (fun y => Canonical.wW j f (y, z.2)) := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto z.1)
      (hV.mem_nhds hz)] with y hy
    exact aAD.evq
      ((hf.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)) j
  change fderiv ℝ (aeK j (fun y => f (y, z.2))) z.1
      (EuclideanSpace.single i 1) = _
  rw [heq.fderiv_eq]
  exact aAD.evq
    ((hd.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) i
private theorem wlI {f : l9 n → ℝ} {z : l9 n}
    (hf : Qr ℝ f z) :
    Canonical.ait f z = deriv (fun τ => f (z.1, τ)) z.2 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  exact hd.deriv.symm
private theorem wlJ
    (F : bY n M J)
    (e : Qh (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {φ : M × ℝ → ℝ}
    (hφ : Qo ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ) :
    Qm ℝ ∞ (fun z : l9 n => bmW F φ (e z.1, z.2))
      (aAD.domain J e) := by
  let ψ : l9 n → ℝ := fun z => φ (e z.1, z.2)
  let V := aAD.domain J e
  have hV : IsOpen V := aAD.cyL e
  have hψ : Qm ℝ ∞ ψ V := by
    intro z hz
    have hmap : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ))
        ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : l9 n => (e y.1, y.2)) z :=
      ((he.contMDiffAt (e.open_source.mem_nhds hz.1)).comp z
        contMDiffAt_fst).prodMk contMDiffAt_snd
    have h := (hφ (e z.1, z.2)).comp z hmap
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt.contDiffWithinAt
  have hd (i : Fin n) : Qm ℝ ∞ (Canonical.wW i ψ) V :=
    (hψ.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have hdd (i j : Fin n) :
      Qm ℝ ∞ (Canonical.wW i (Canonical.wW j ψ)) V :=
    ((hd j).fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have htime : Qm ℝ ∞ (Canonical.ait ψ) V :=
    (hψ.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have hop : Qm ℝ ∞ (fun z => Canonical.ait ψ z +
      ((∑ i, ∑ j, aAD.principal F e i j z *
        Canonical.wW i (Canonical.wW j ψ) z) +
      ∑ i, aAD.drift F e i z * Canonical.wW i ψ z)) V :=
    htime.add ((ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ =>
      (aAD.fkz F e he hei i j).mul (hdd i j)))).add
      (ContDiffOn.sum (fun i _ =>
        (aAD.fTs F e he hei i).mul (hd i))))
  apply hop.congr
  intro z hz
  symm
  have hs : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ (x, z.2)) :=
    hφ.comp (contMDiff_id.prodMk contMDiff_const)
  have hL := aO.Dirichlet.kSK
    (F.connection (-z.2)) e he hei isOpen_univ hs.contMDiffOn hz.1 (mem_univ _)
  rw [wlI ((hψ.contDiffAt (hV.mem_nhds hz)).differentiableAt
    (by simp))]
  change deriv (fun τ => φ (e z.1, τ)) z.2 + _ = bmW F φ (e z.1, z.2)
  rw [bmW, ← hL]
  congr 1
  unfold a3V
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← aAD.pgY F e he hei hz.1 i j]
    congr 1
    exact (wlH hV hψ hz i j).symm
  · apply Finset.sum_congr rfl
    intro i _
    rw [← aAD.pgZ F e he hei hz i]
    congr 1
    exact (aAD.evq
      ((hψ.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)) i).symm
theorem pgV (F : bY n M J)
    {φ : M × ℝ → ℝ}
    (hφ : Qo ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ) :
    Qf ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (bmW F φ)
      (univ ×ˢ ((fun τ : ℝ => -τ) ⁻¹' interior J)) := by
  intro z hz
  let e := (chartAt (Qa ℝ (Fin n)) z.1).symm
  have he : Qf (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  have hp : z.1 ∈ e.target := mem_chart_source _ z.1
  have hx : (e.symm z.1, z.2) ∈ aAD.domain J e :=
    ⟨e.map_target hp, hz.2⟩
  have jU := (wlJ F e he hei hφ).contDiffAt
    ((aAD.cyL e).mem_nhds hx)
  have hmap : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, l9 n) ∞ (fun y : M × ℝ => (e.symm y.1, y.2)) z :=
    ((hei.contMDiffAt (e.open_target.mem_nhds hp)).comp z
      contMDiffAt_fst).prodMk_space contMDiffAt_snd
  apply ((jU.contMDiffAt.comp z hmap).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(continuous_fst.tendsto z) (e.open_target.mem_nhds hp)] with y hy
  change bmW F φ y = bmW F φ (e (e.symm y.1), y.2)
  rw [e.right_inv hy]
theorem wlK (F : bY n M J)
    {φ : M × ℝ → ℝ}
    (hφ : Qo ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hs : tsupport φ ⊆ univ ×ˢ ((fun τ : ℝ => -τ) ⁻¹' interior J)) :
    Qo ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (bmW F φ) := by
  intro z
  by_cases hz : z ∈ univ ×ˢ ((fun τ : ℝ => -τ) ⁻¹' interior J)
  · exact (pgV F hφ).contMDiffAt
      ((isOpen_univ.prod (isOpen_interior.preimage continuous_neg)).mem_nhds hz)
  · have hzs : z ∉ tsupport (bmW F φ) :=
      fun h => hz (hs (wlG F φ h))
    exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hzs)
end PoincareMT.bY.cbL
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local notation "Q" => EuclideanSpace ℝ (Fin n)
noncomputable def dO8 (p : M) (z : Q × Q) : Qq (𝓡 n) M :=
  ⟨(chartAt Q p).symm z.1, (mfderiv (𝓡 n) (𝓡 n) (chartAt Q p).symm z.1) z.2⟩
set_option backward.isDefEq.respectTransparency false in
theorem gsq (p : M) :
    Qf (𝓘(ℝ, Q × Q)) ((𝓡 n).prod (𝓡 n)) ∞
      (dO8 (n := n) p) ((chartAt Q p).target ×ˢ Set.univ) := by
  have hc : Qf (𝓡 n) (𝓡 n) ∞ (chartAt Q p).symm (chartAt Q p).target :=
    contMDiffOn_chart_symm
  have ht := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (chartAt Q p).open_target.uniqueMDiffOn
  have oq : Qo (𝓘(ℝ, Q × Q)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : Q × Q ↦ (⟨z.1, z.2⟩ : Qq (𝓡 n) Q)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 n) (n := ∞)) using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have h := ht.comp oq.contMDiffOn
    (fun z (hz : z ∈ (chartAt Q p).target ×ˢ Set.univ) ↦ hz.1)
  apply h.congr
  intro z hz
  change (⟨(chartAt Q p).symm z.1,
      (mfderiv (𝓡 n) (𝓡 n) (chartAt Q p).symm z.1) z.2⟩ : Qq (𝓡 n) M) =
    ⟨(chartAt Q p).symm z.1,
      (mfderivWithin (𝓡 n) (𝓡 n) (chartAt Q p).symm (chartAt Q p).target z.1) z.2⟩
  rw [mfderivWithin_of_isOpen (chartAt Q p).open_target hz.1]
end PoincareMT.aaE.Variation.Geometry
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem uZL
    (P02 : bLV.{u})
    (G53 : esr.{u})
    (bWT : eOq.{u})
    {g₀ : k5} (D : ayb.{u} g₀)
    (L : bIG D.flow)
    (P : dBn D.flow L)
    (ag7 : b5R.{u} (Classical.choose bWT).quotient)
    (aoN : aLi.{u})
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (c0F : eOr.{u})
    (G40 : d7E.{u})
    {K : aO9 D}
    (C : aRf D K)
    (hC : eOs G40 D C)
    (mK : dBo D.flow Set.univ)
    (hscalar : esu D.flow Set.univ) :
    Nonempty (dBl D P.witness P.aNP) := by
  obtain ⟨inputs⟩ := uZM c0F P02 G53 D L P K C
  exact uZN P02 bWT D L P ag7 aoN ari
    aPI bAs c0F G40 C hC mK hscalar inputs
theorem uZO
    {M : Type u} [Qb M] [Qg M] [Ql M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M]
    {N : aPs (M := M)}
    (G : b5S N) :
    esu G.certificate.flow Set.univ := by
  intro t _ ht x
  exact (G.certificate.amQ t ht).2.1 x (Set.mem_univ x)
theorem uZP
    (P02 : bLV.{u})
    (G53 : esr.{u})
    (G54 : dBp.{u})
    (G55 : eOt.{u})
    (G56 : jzz.{u})
    (bWT : eOq.{u})
    (ag7 : b5R.{u} (Classical.choose bWT).quotient)
    (aoN : aLi.{u})
    (ari : a1z ag7.toaVC aoN)
    (aPI : bR3.{u})
    (bAs : daU ag7.toaVC aPI ari)
    (c0F : eOr.{u})
    (G40 : d7E.{u})
    {M : Type u} [Qb M] [Qg M] [Ql M]
    [Qc (Qa ℝ (Fin 3)) M]
    [Qd (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [CompactSpace M] [SimplyConnectedSpace M]
    {N : aPs (M := M)}
    (G : b5S N)
    (L : bIG G.certificate.flow)
    {K : aO9 (cHZ G)}
    (C : aRf (cHZ G) K)
    (hC : eOs G40 (cHZ G) C)
    (mK : dBo G.certificate.flow Set.univ) :
    Nonempty (jzA N G) := by
  obtain ⟨P, _hP⟩ := uZQ G56 G54 G55 G L
  obtain ⟨Q⟩ := uZL P02 G53 bWT
    (cHZ G) L P ag7 aoN ari aPI bAs c0F G40 C hC
    mK (uZO G)
  exact ⟨uZR G L P Q⟩
end PoincareMT
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
theorem jLZ
    {n : ℕ} {T' T δ : ℝ} (S : auw n T' T)
    {R ρ a b : ℕ → ℝ} {N : ℕ → ℕ}
    (azl : ∀ j, 0 < ρ j ∧ 2 * ρ j < R j ∧ 0 < a j ∧ 0 < b j)
    (cover : ∀ k j, j ≤ k → axo (S.flow k).flow.metric
      (S.flow k).base T' T ((j : ℝ) + 1) (R j) (ρ j) (a j) (b j) (N j))
    (lHu : ∀ j (I : Set ℝ), IsCompact I → I ⊆ Iio δ →
      ∃ s c : ℝ, I ⊆ Ioo s δ ∧ 0 < c ∧
        (∀ᶠ k in atTop, ∀ hjk : j ≤ k, ∀ i,
          ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
            ((S.flow k).flow.metric z.1).c7
              ((cover k j hjk).chart i) z.2) (Ioo s δ ×ˢ Metric.ball 0 (R j)) ∧
          ∀ t ∈ Ioo s δ, ∀ x ∈ Metric.closedBall 0 (2 * ρ j), ∀ v,
            c * ‖v‖ ^ 2 ≤ ((S.flow k).flow.metric t).c7
              ((cover k j hjk).chart i) x v v) ∧
        ∀ d : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ hjk : j ≤ k, ∀ i,
          ∀ t ∈ I, ∀ x ∈ Metric.closedBall 0 (ρ j),
            ‖iteratedFDeriv ℝ d (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
              ((S.flow k).flow.metric z.1).c7
                ((cover k j hjk).chart i) z.2) (t, x)‖ ≤ B) :
    ∀ i : ℕ,
      let raw := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
        ((S.flow k).flow.metric z.1).c7
          ((cover k (min (Nat.unpair i).1 k) (min_le_right _ _)).chart
            ⟨(Nat.unpair i).2 % (N (min (Nat.unpair i).1 k) + 1),
              Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
      a2s (Iio δ ×ˢ Metric.ball 0 (ρ (Nat.unpair i).1)) raw ∧
      (∀ K : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact K →
        K ⊆ Iio δ ×ˢ Metric.ball 0 (ρ (Nat.unpair i).1) → ∀ d : ℕ, ∃ B : ℝ,
          ∀ᶠ k in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B) ∧
      (∀ t ∈ Iio δ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
        ∀ x ∈ Metric.ball 0 (ρ (Nat.unpair i).1), ∀ v,
          c * ‖v‖ ^ 2 ≤ raw k (t, x) v v) := by
  intro i
  let j := (Nat.unpair i).1
  let l : Fin (N j + 1) :=
    ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  let b5Y := fun k j (hk : j ≤ k) (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
    ((S.flow k).flow.metric z.1).c7
      ((cover k j hk).chart
        ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) z.2
  let raw := fun k => b5Y k (min j k) (min_le_right _ _)
  change a2s (Iio δ ×ˢ Metric.ball 0 (ρ j)) raw ∧ _
  have agz (k : ℕ) (hk : j ≤ k) : raw k =
      fun z => ((S.flow k).flow.metric z.1).c7
        ((cover k j hk).chart l) z.2 := by
    funext z
    change b5Y k (min j k) (min_le_right _ _) z = b5Y k j hk z
    simp only [min_eq_left hk]
  refine ⟨?_, ?_, ?_⟩
  · intro K hK hKΩ
    have hKI : Prod.fst '' K ⊆ Iio δ := by
      rintro t ⟨z, hz, rfl⟩
      exact (hKΩ hz).1
    obtain ⟨s, c, htime, hc, hsmooth, _⟩ :=
      lHu j _ (hK.image continuous_fst) hKI
    filter_upwards [hsmooth, eventually_ge_atTop j] with k hk hkj
    refine ⟨Ioo s δ ×ˢ Metric.ball 0 (R j), isOpen_Ioo.prod Metric.isOpen_ball, ?_, ?_⟩
    · intro z hz
      exact ⟨htime (mem_image_of_mem Prod.fst hz),
        Metric.ball_subset_ball (by linarith [(azl j).1, (azl j).2.1])
          (hKΩ hz).2⟩
    · rw [agz k hkj]
      exact (hk hkj l).1
  · intro K hK hKΩ d
    have hKI : Prod.fst '' K ⊆ Iio δ := by
      rintro t ⟨z, hz, rfl⟩
      exact (hKΩ hz).1
    obtain ⟨s, c, htime, hc, hsmooth, qO⟩ :=
      lHu j _ (hK.image continuous_fst) hKI
    obtain ⟨B, hbound⟩ := qO d
    refine ⟨B, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop j] with k hk hkj
    intro z hz
    change ‖iteratedFDeriv ℝ d (raw k) z‖ ≤ B
    rw [agz k hkj]
    exact hk hkj l z.1 (mem_image_of_mem Prod.fst hz) z.2
      (Metric.ball_subset_closedBall (hKΩ hz).2)
  · intro t ht
    obtain ⟨s, c, htime, hc, hbound, _⟩ :=
      lHu j _ isCompact_singleton (singleton_subset_iff.mpr ht)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop j] with k hk hkj
    intro x hx v
    change c * ‖v‖ ^ 2 ≤ raw k (t, x) v v
    rw [agz k hkj]
    exact (hk hkj l).2 t (htime (mem_singleton t)) x
      (Metric.closedBall_subset_closedBall (by linarith [(azl j).1])
        (Metric.ball_subset_closedBall hx)) v
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.bqh
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {circumference : ℝ} {C : a37 circumference}
def aHO (P : bqh C n M)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ)
    (q : P.Point) : Qe (𝓡 (n + 1)) q :=
  (P.split q).symm
    (PoincareMT.aaE.Variation.Geometry.aaf p v q.1, r • C.frame q.2)
theorem bor (P : bqh C n M)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ) (q : P.Point) :
    P.split q (P.aHO p v r q) =
      (PoincareMT.aaE.Variation.Geometry.aaf p v q.1, r • C.frame q.2) :=
  (P.split q).apply_symm_apply _
theorem c9p (P : bqh C n M)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ) :
    Qf (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (fun q : P.Point =>
        (⟨q, P.aHO p v r q⟩ : Qq (𝓡 (n + 1)) P.Point))
      {q : P.Point | q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source} := by
  let := P.chartedSpace
  have hfst : Qo (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hsnd : Qo (𝓡 (n + 1)) (𝓡 1) ∞ (Prod.snd : P.Point → C.Point) :=
    contMDiff_snd.comp P.aI7
  have hsplit (z : P.Point) (V : Qe ((𝓡 n).prod (𝓡 1)) z) :
      P.split z (mfderiv (M' := P.Point) ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1))
        (id : M × C.Point → P.Point) z V) = (V.1, V.2) := by
    apply Prod.ext
    · rw [P.bmo]
      have h := mfderiv_comp_apply (f := (id : M × C.Point → P.Point))
        (g := (Prod.fst : P.Point → M)) z
        (hfst.mdifferentiableAt (by simp))
        (P.bvg.mdifferentiableAt (by simp)) V
      simpa +instances only [Function.comp_def, id_eq, mfderiv_fst,
        ContinuousLinearMap.coe_fst'] using! h.symm
    · rw [P.cG2]
      have h := mfderiv_comp_apply (f := (id : M × C.Point → P.Point))
        (g := (Prod.snd : P.Point → C.Point)) z
        (hsnd.mdifferentiableAt (by simp))
        (P.bvg.mdifferentiableAt (by simp)) V
      simpa +instances only [Function.comp_def, id_eq, mfderiv_snd,
        ContinuousLinearMap.coe_snd'] using! h.symm
  intro q hq
  let X := PoincareMT.aaE.Variation.Geometry.aaf p v
  have hX : Qn (𝓡 n) (𝓡 n).tangent ∞ (T% X) q.1 :=
    (PoincareMT.aaE.Variation.Geometry.biP p v).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hq)
  have agL : Qn (𝓡 1) (𝓡 1).tangent ∞
      (fun z : C.Point => (⟨z, r • C.frame z⟩ : Qq (𝓡 1) C.Point)) q.2 :=
    ((d47 C).jpd q.2).const_smul_section (a := r)
  have hprod : Qn ((𝓡 n).prod (𝓡 1)) ((𝓡 n).prod (𝓡 1)).tangent ∞
      (fun z : M × C.Point =>
        (⟨z, (X z.1, r • C.frame z.2)⟩ :
          Qq ((𝓡 n).prod (𝓡 1)) (M × C.Point))) q :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp q
      ((hX.comp q contMDiffAt_fst).prodMk (agL.comp q contMDiffAt_snd))
  have h := ((P.bvg.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp
    q hprod).comp q (P.aI7 q)
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [] with z
  dsimp only [Function.comp_apply, id_eq, tangentMap]
  rw [TotalSpace.mk_inj]
  apply (P.split z).injective
  erw [hsplit]
  exact P.bor p v r z
theorem dy7 (P : bqh C n M)
    (p : M) (q : P.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (V : Qe (𝓡 (n + 1)) q) :
    ∃ (v : Qa ℝ (Fin n)) (r : ℝ), P.aHO p v r q = V := by
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hq
  have hnonzero : C.frame q.2 ≠ 0 := by
    intro he
    have hu := (d47 C).gq3 q.2
    simp only [he, map_zero] at hu
    norm_num at hu
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one
    (by simp [TangentSpace] : Module.finrank ℝ (TangentSpace (𝓡 1) q.2) = 1)
    hnonzero (P.split q V).2
  refine ⟨L (P.split q V).1, r, ?_⟩
  apply (P.split q).injective
  rw [P.bor, hr]
  apply Prod.ext
  · have hi : (mfderiv (𝓡 n) (𝓡 n)
        (chartAt (Qa ℝ (Fin n)) p) q.1).IsInvertible := ⟨L, rfl⟩
    exact hi.inverse_apply_self (P.split q V).1
  · rfl
end PoincareMT.oY.bqh
end
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem mln (p : M) (v : Qe (𝓡 n) p)
    (q : M) (hq : q ∈ (chartAt E p).source) :
    FiberBundle.extend E v q = aaf p v q := by
  have hbase : q ∈ (trivializationAt E (Qe (𝓡 n) : M → Type _) p).baseSet := hq
  rw [← eXc p q hbase v]
  dsimp only [aO4]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n)
      (mem_chart_source E p),
    mfderiv_extChartAt_self, ContinuousLinearMap.comp_id,
    TangentBundle.symmL_trivializationAt hq]
  have he : (extChartAt (𝓡 n) p) = (chartAt E p).toPartialEquiv := by
    ext x <;> simp
  rw [he]
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  have h := aUn p v ((chartAt E p) q) ((chartAt E p).map_source hq)
  convert! h.symm using 1
  rw [(chartAt E p).left_inv hq]
set_option backward.isDefEq.respectTransparency false in
theorem qfE (p : M) (v : Qe (𝓡 n) p) :
    FiberBundle.extend («E» := Qe (𝓡 n)) (x := p) E v =ᶠ[𝓝 p]
      aaf p v := by
  filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
  exact mln p v q hq
theorem ccs (p : M) (v : Qe (𝓡 n) p) :
    aaf p v p = v := by
  rw [← mln p v p (mem_chart_source E p),
    FiberBundle.extend_apply_self]
theorem iFu {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v : Qe (𝓡 n) p) :
    D.connection (FiberBundle.extend E v) p X = D.connection (aaf p v) p X := by
  have hv := ((biP p v).contMDiffAt
    ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))).mdifferentiableAt (by simp)
  exact congrArg (fun L ↦ L X)
    (D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) E v) hv (by simp)
      (qfE p v))
theorem qfD {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (p : M) (X : Qe (𝓡 n) p) (v : Fin k → Qe (𝓡 n) p) :
    D.j7 T p (Fin.cons X v) =
      mvfderiv (𝓡 n) (fun q ↦ T q (fun i ↦ aaf p (v i) q)) p X -
        ∑ i, T p (Function.update v i (D.connection (aaf p (v i)) p X)) := by
  classical
  have heq : (fun q ↦ T q (fun i ↦ FiberBundle.extend E (v i) q)) =ᶠ[𝓝 p]
      (fun q ↦ T q (fun i ↦ aaf p (v i) q)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    simp only [mln p _ q hq]
  change mvfderiv (𝓡 n) (fun q ↦ T q (fun i ↦ FiberBundle.extend E (v i) q)) p X -
      ∑ i, T p (Function.update v i (D.connection (FiberBundle.extend E (v i)) p X)) = _
  simp only [iFu]
  rw [mvfderiv, mvfderiv, heq.mfderiv_eq]
  rfl
theorem qfF {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) (p : M) (U V : Qe (𝓡 n) p) :
    D.k8 f p U V = D.axg f (aaf p U) (aaf p V) p := by
  have heq : (fun q ↦ mvfderiv (𝓡 n) f q (FiberBundle.extend E V q)) =ᶠ[𝓝 p]
      (fun q ↦ mvfderiv (𝓡 n) f q (aaf p V q)) := by
    filter_upwards [qfE p V] with q hq
    rw [hq]
  have hd : mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) f q (FiberBundle.extend E V q)) p =
      mvfderiv (𝓡 n) (fun q ↦ mvfderiv (𝓡 n) f q (aaf p V q)) p := by
    rw [mvfderiv, mvfderiv, heq.mfderiv_eq]
    rfl
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self, ccs,
    iFu, hd]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (dy6 ep9 iFz qfB)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (cP9)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem kWS (g : RiemannianMetric n M) (p : M) (u v : E) :
    Qf (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ g.inner x (aaf p u x) (aaf p v x))
      (chartAt E p).source := by
  have heval := g.contMDiff.contMDiffOn.clm_bundle_apply₂
    (biP p u) (biP p v)
  intro x hx
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval x hx)).2
theorem iFs {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y u v w : E) (hy : y ∈ (chartAt E p).target) :
    fderiv ℝ (aqy F T p) (s, y) (0, w) u v =
      mvfderiv (𝓡 n)
        (fun x ↦ (F.metric (T - s ^ 2)).inner x
          (aaf p u x) (aaf p v x)) ((chartAt E p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) := by
  let f : M → ℝ := fun x ↦ (F.metric (T - s ^ 2)).inner x
    (aaf p u x) (aaf p v x)
  have hf : Qt (𝓡 n) (𝓘(ℝ, ℝ)) f ((chartAt E p).symm y) :=
    ((kWS (F.metric (T - s ^ 2)) p u v).contMDiffAt
      ((chartAt E p).open_source.mem_nhds ((chartAt E p).map_target hy))).mdifferentiableAt
      (by simp)
  have hchain := fcA p f y w hy hf
  rw [aUn p w y hy] at hchain
  have heq : (fun z : E ↦ f ((chartAt E p).symm z)) =ᶠ[𝓝 y]
      (fun z ↦ aqy F T p (s, z) u v) := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    dsimp [f]
    rw [aUn p u z hz, aUn p v z hz]
    rfl
  rw [heq.fderiv_eq] at hchain
  have hG : Qr ℝ (aqy F T p) (s, y) :=
    ((bGy F T b hb ko p).contDiffAt
    ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)).differentiableAt
    (by simp)
  have sO := hG.hasFDerivAt.comp y
    ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
  have heval := (sO.clm_apply (hasFDerivAt_const u y)).clm_apply
    (hasFDerivAt_const v y)
  have jU : fderiv ℝ (fun z ↦ aqy F T p (s, z) u v) y w =
      fderiv ℝ (aqy F T p) (s, y) (0, w) u v := by
    simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) heval.fderiv
  exact jU.symm.trans hchain.symm
theorem gMC {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y u v : E) (hy : y ∈ (chartAt E p).target) :
    fderiv ℝ (aqy F T p) (s, y) (1, 0) u v =
      4 * s * (F.connection (T - s ^ 2)).e4 ((chartAt E p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y u)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v) := by
  have hG : Qr ℝ (aqy F T p) (s, y) :=
    ((bGy F T b hb ko p).contDiffAt
    ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)).differentiableAt
    (by simp)
  have sO := hG.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have heval := (sO.clm_apply (hasDerivAt_const s u)).clm_apply (hasDerivAt_const s v)
  have d7 := y60 F T b hb ko p s hs y u v
  simpa using heval.unique d7
set_option backward.isDefEq.respectTransparency false in
theorem qfs {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y w : E) (hy : y ∈ (chartAt E p).target) :
    fderiv ℝ (a3n F T p) (s, y) (0, w) =
      mvfderiv (𝓡 n) (fun x ↦ (F.connection (T - s ^ 2)).aF x)
        ((chartAt E p).symm y) (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) := by
  have hf : Qo (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x : M ↦ (F.connection (T - s ^ 2)).aF x) := by
    have hbase : Qo (𝓡 n) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
        (fun x : M ↦ (s, x)) := contMDiff_const.prodMk contMDiff_id
    have y61 : Qf (𝓡 n) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
        (fun x : M ↦ (s, x)) Set.univ := hbase.contMDiffOn
    have h := (eXA F jo T b hb ko).comp
      y61 (fun x _ ↦ ⟨hs, Set.mem_univ x⟩)
    exact contMDiffOn_univ.mp h
  have hchain := fcA p
    (fun x ↦ (F.connection (T - s ^ 2)).aF x) y w hy
    ((hf _).mdifferentiableAt (by simp))
  rw [aUn p w y hy] at hchain
  have hR : Qr ℝ (a3n F T p) (s, y) :=
    ((dGm F jo T b hb ko p).contDiffAt
    ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)).differentiableAt
    (by simp)
  have sO := hR.hasFDerivAt.comp y
    ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))
  have jU : fderiv ℝ (fun z ↦ a3n F T p (s, z)) y w =
      fderiv ℝ (a3n F T p) (s, y) (0, w) := by
    simpa [Function.comp_def] using congrArg (fun L : E →L[ℝ] ℝ ↦ L w) sO.fderiv
  exact jU.symm.trans hchain.symm
set_option backward.isDefEq.respectTransparency false in
theorem qft {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y v w : E) (hy : y ∈ (chartAt E p).target) :
    (F.metric (T - s ^ 2)).inner ((chartAt E p).symm y)
        ((mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y)
          (aWu (aqy F T p) (a3n F T p)
            (s, (y, v))).2 +
          (F.connection (T - s ^ 2)).connection (aaf p v) ((chartAt E p).symm y)
            (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v))
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) -
      2 * s ^ 2 * mvfderiv (𝓡 n) (fun x ↦ (F.connection (T - s ^ 2)).aF x)
        ((chartAt E p).symm y) (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) +
      4 * s * (F.connection (T - s ^ 2)).e4 ((chartAt E p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y v)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) = 0 := by
  have zW := mkr
    (aqy F T p) (a3n F T p) (s, y)
    (fun a ha ↦ bUs F T p (s, y) hy a ha) v w
  rw [gMC F T b hb ko p s hs y v w hy,
    qfs F jo T b hb ko p s hs y w hy] at zW
  have euG := y4M
    (F.connection (T - s ^ 2)) p v w ((chartAt E p).symm y) ((chartAt E p).map_target hy)
  rw [aUn p v y hy, aUn p w y hy] at euG
  rw [← iFs F T b hb ko p s hs y v w v hy,
    ← iFs F T b hb ko p s hs y v v w hy] at euG
  change (F.metric (T - s ^ 2)).inner ((chartAt E p).symm y)
    ((mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y)
      (aWu (aqy F T p) (a3n F T p)
        (s, (y, v))).2)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm y w) = _ at zW
  rw [map_add, ContinuousLinearMap.add_apply]
  linarith
end PoincareMT.xT
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle Topology NNReal RealInnerProductSpace
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
variable {E : Type*} [Qj E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem c1v
    {A V : Type*} [Qj A] [Qp ℝ A]
    [Qj V] [Qp ℝ V]
    (G : A → E →L[ℝ] E →L[ℝ] V) (z : A) (hG : Qr ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v) (d : A) (v w : E) :
    fderiv ℝ G z d v w = fderiv ℝ G z d w v := by
  have fO := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
    (hasFDerivAt_const w z)
  have kJ := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).clm_apply
    (hasFDerivAt_const v z)
  have heq : (fun q ↦ G q v w) =ᶠ[𝓝 z] (fun q ↦ G q w v) :=
    hsym.mono fun _ h ↦ h v w
  have h := (fO.congr_of_eventuallyEq heq.symm).unique kJ
  simpa using congrArg (fun L : A →L[ℝ] V ↦ L d) h
noncomputable def c3D
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w : E) : E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((fderiv ℝ G z (0, v)) w + (fderiv ℝ G z (0, w)) v -
    (((ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)).comp
        ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ E))))
noncomputable def aGl
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E) : E →L[ℝ] E :=
  InnerProductSpace.continuousLinearMapOfBilin (G z)
noncomputable def bly
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
  (z : ℝ × E) (v w : E) : E :=
  Ring.inverse (aGl G z)
    ((InnerProductSpace.toDual ℝ E).symm (c3D G z v w))
theorem gMS
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w u : E) :
    c3D G z v w u = (1 / 2 : ℝ) *
      (fderiv ℝ G z (0, v) w u + fderiv ℝ G z (0, w) v u -
        fderiv ℝ G z (0, u) v w) := rfl
theorem f2c
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v)
    (v w u : E) :
    G z (bly G z v w) u =
      (1 / 2 : ℝ) * (fderiv ℝ G z (0, v) w u +
        fderiv ℝ G z (0, w) v u - fderiv ℝ G z (0, u) v w) := by
  unfold bly aGl
  let A := InnerProductSpace.continuousLinearMapOfBilin (G z)
  let q := (InnerProductSpace.toDual ℝ E).symm (c3D G z v w)
  have hunit : IsUnit A := dkt (G z) hpos
  have hleft := congrArg (fun L : E →L[ℝ] E ↦ L q) (Ring.mul_inverse_cancel A hunit)
  have bxs : A (Ring.inverse A q) = q := by
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] using hleft
  have hpair : ∀ x y : E, inner ℝ (A x) y = G z x y := by
    intro x y
    exact InnerProductSpace.continuousLinearMapOfBilin_apply (G z) x y
  rw [← hpair]
  change inner ℝ (A (Ring.inverse A q)) u = _
  rw [bxs]
  exact InnerProductSpace.toDual_symm_apply
theorem zbi
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (v v' w : E) :
    bly G z (v + v') w =
      bly G z v w + bly G z v' w := by
  have hp : ((0, v + v') : ℝ × E) = (0, v) + (0, v') := by simp
  have hc : c3D G z (v + v') w =
      c3D G z v w + c3D G z v' w := by
    ext u
    simp only [ContinuousLinearMap.add_apply, gMS, hp, map_add]
    ring
  simp only [bly, hc, map_add]
theorem zbj
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (r : ℝ) (v w : E) :
    bly G z (r • v) w = r • bly G z v w := by
  have hp : ((0, r • v) : ℝ × E) = r • (0, v) := by simp
  have hc : c3D G z (r • v) w =
      r • c3D G z v w := by
    ext u
    simp only [ContinuousLinearMap.smul_apply, gMS, hp, map_smul,
      smul_eq_mul]
    ring
  simp only [bly, hc, map_smul]
theorem zbk
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (v w w' : E) :
    bly G z v (w + w') =
      bly G z v w + bly G z v w' := by
  have hp : ((0, w + w') : ℝ × E) = (0, w) + (0, w') := by simp
  have hc : c3D G z v (w + w') =
      c3D G z v w + c3D G z v w' := by
    ext u
    simp only [ContinuousLinearMap.add_apply, gMS, hp, map_add]
    ring
  simp only [bly, hc, map_add]
theorem zbl
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (r : ℝ) (v w : E) :
    bly G z v (r • w) = r • bly G z v w := by
  have hp : ((0, r • w) : ℝ × E) = r • (0, w) := by simp
  have hc : c3D G z v (r • w) =
      r • c3D G z v w := by
    ext u
    simp only [ContinuousLinearMap.smul_apply, gMS, hp, map_smul,
      smul_eq_mul]
    ring
  simp only [bly, hc, map_smul]
noncomputable def cif
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E) :
    E →L[ℝ] E →L[ℝ] E :=
  let L : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ (bly G z)
    (zbi G z) (zbj G z)
    (zbk G z) (fun r v w ↦ zbl G z r v w)
  ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap.comp
    L).toContinuousLinearMap
@[simp] theorem qgS
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E) (v w : E) :
    cif G z v w = bly G z v w := rfl
noncomputable def dVZ
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
  (z : ℝ × E) (a : E) : E →L[ℝ] E :=
  -cif G z a -
    (1 / 2 : ℝ) •
      (Ring.inverse (aGl G z)).comp
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
          (fderiv ℝ G z (1, 0)))
theorem mma
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v)
    (a v w : E) :
    G z (dVZ G z a v) w =
      -G z (bly G z a v) w -
        (1 / 2 : ℝ) * fderiv ℝ G z (1, 0) v w := by
  simp only [dVZ, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_sub, map_neg, map_smul, smul_eq_mul,
    qgS]
  let A := aGl G z
  let q := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ G z (1, 0) v)
  have hunit : IsUnit A := dkt (G z) hpos
  have hInv := congrArg (fun L : E →L[ℝ] E ↦ L q) (Ring.mul_inverse_cancel A hunit)
  have hpair := InnerProductSpace.continuousLinearMapOfBilin_apply
    (G z) (Ring.inverse A q) w
  have iFJ : A (Ring.inverse A q) = q := by
    simpa [ContinuousLinearMap.mul_apply] using hInv
  have aT8 : inner ℝ (A (Ring.inverse A q)) w =
      G z (Ring.inverse A q) w := by
    change inner ℝ ((InnerProductSpace.continuousLinearMapOfBilin (G z))
      (Ring.inverse A q)) w = G z (Ring.inverse A q) w
    exact hpair
  have g6N : G z (Ring.inverse A q) w =
      (fderiv ℝ G z (1, 0)) v w := by
    rw [← aT8, iFJ]
    exact InnerProductSpace.toDual_symm_apply
  have zbm : G z (Ring.inverse (aGl G z)
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
        ((fderiv ℝ G z (1, 0)) v))) w =
      (fderiv ℝ G z (1, 0)) v w := by
    simpa [A, q] using g6N
  rw [zbm]
theorem qgZ
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (hG : Qr ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (a v w : E) :
    fderiv ℝ G z (1, a) v w +
      G z (dVZ G z a v) w +
      G z v (dVZ G z a w) = 0 := by
  have hsplit : ((1 : ℝ), a) = (1, (0 : E)) + (0, a) := by simp
  have hpoint := hsym.self_of_nhds
  rw [hsplit, map_add, add_apply, add_apply,
    hpoint v (dVZ G z a w),
    mma G z hpos a v w,
    mma G z hpos a w v,
    c1v G z hG hsym (1, 0) w v,
    f2c G z hpos a v w,
    f2c G z hpos a w v,
    c1v G z hG hsym (0, a) w v]
  ring
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "P" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) (𝓡 n)
set_option backward.isDefEq.respectTransparency false in
theorem eem (γ : ℝ → M)
    (Y : ∀ s, Qe (𝓡 n) (γ s)) (U K : Set ℝ)
    (hU : IsOpen U) (hKU : K ⊆ U) (hK : Qi K)
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hY : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨γ s, Y s⟩ : Qq (𝓡 n) M)) U) :
    Nonempty (agB (n := n) K γ Y) := by
  classical
  let W : ℝ → Set ℝ := fun t ↦ U ∩ γ ⁻¹' (chartAt V (γ t)).source
  have hW (t : ℝ) : IsOpen (W t) :=
    hγ.continuousOn.isOpen_inter_preimage hU (chartAt V (γ t)).open_source
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover W (fun t ht ↦
    (hW t).mem_nhds ⟨hKU ht, mem_chart_source V (γ t)⟩)
  have asK : K ⊆ ⋃ i : S, W i := by
    intro s hs
    obtain ⟨t, htS, ht⟩ := Set.mem_iUnion₂.mp (hcover hs)
    exact Set.mem_iUnion.mpr ⟨⟨t, htS⟩, ht⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ))
    hK.isClosed (fun i : S ↦ W i) (fun i ↦ hW i) asK
  let v : S → ℝ → V := fun i s ↦
    (bGz (γ i) (⟨γ s, Y s⟩ : Qq (𝓡 n) M)).2
  have hv (i : S) : Qm ℝ ∞ (v i) (W i) := by
    have hc := (cP9 (γ i)).comp
      (hY.mono (show W i ⊆ U from Set.inter_subset_left)) (fun s hs ↦ hs.2)
    exact hc.contDiffOn.snd
  let X : S → ℝ → (x : M) → Qe (𝓡 n) x :=
    fun i s ↦ aaf (γ i) (v i s)
  let D : Set (ℝ × M) := ⋂ i : S,
    ((tsupport (ρ i))ᶜ ×ˢ Set.univ) ∪ (W i ×ˢ (chartAt V (γ i)).source)
  have hD : IsOpen D := isOpen_iInter_of_finite fun i ↦
    ((isClosed_tsupport (ρ i)).isOpen_compl.prod isOpen_univ).union
      ((hW i).prod (chartAt V (γ i)).open_source)
  have r7 : ∀ s ∈ K, (s, γ s) ∈ D := by
    intro s hs
    apply Set.mem_iInter.mpr
    intro i
    by_cases hi : s ∈ tsupport (ρ i)
    · exact Or.inr ⟨hρ i hi, (hρ i hi).2⟩
    · exact Or.inl ⟨hi, Set.mem_univ _⟩
  let H : ℝ → (x : M) → Qe (𝓡 n) x :=
    fun s x ↦ ∑ i : S, ρ i s • X i s x
  have hH : Qf P ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × M ↦ (⟨z.2, H z.1 z.2⟩ : Qq (𝓡 n) M)) D :=
    j2N (fun i s ↦ ρ i s)
      (fun i ↦ (ρ i).contMDiff.contDiff) (fun i ↦ W i)
      (fun i ↦ (chartAt V (γ i)).source) (fun i ↦ hW i)
      (fun i ↦ (chartAt V (γ i)).open_source) X
      (fun i ↦ dy6 (γ i) (v i) (W i) (hv i))
  refine ⟨{
    extension := H
    domain := D
    acq := hD
    arY := r7
    smooth := hH
    agrees := ?_ }⟩
  intro s hs
  have hsum : ∑ i : S, ρ i s = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hs
  calc
    H s (γ s) = ∑ i : S, ρ i s • Y s := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ρ i s = 0
      · simp [hi]
      · have hsi : s ∈ W i := hρ i (subset_tsupport (ρ i) (Function.mem_support.mpr hi))
        have hvalue : X i s (γ s) = Y s :=
          bms (γ i) (γ s) (Y s) hsi.2
        rw [hvalue]
    _ = (∑ i : S, ρ i s) • Y s := (Finset.sum_smul ..).symm
    _ = Y s := by rw [hsum, one_smul]
end PoincareMT.aaE.Variation.Geometry
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
local instance yWE : Qj (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWF : Qp ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance yWG :
    Qj (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance yWH :
    Qp ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem deD {α : ℝ → M} {x : M} {s : ℝ}
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qt (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    oX x (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (α s) =
      jV (n := n) α s := by
  unfold oX
  rw [dGf hx hα]
  exact Bundle.Trivialization.symmL_continuousLinearMapAt
    (trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x) hx _
set_option maxHeartbeats 1000000 in
theorem mh7 {J I : Set ℝ}
    (F : bY n M J) (T : ℝ) (hI : IsOpen I) {α : ℝ → M}
    (E : agB I α (acy (n := n) α I))
    {x : M} {s : ℝ} (hs : s ∈ I)
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qt (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (ht : T - s ^ 2 ∈ interior J)
    {w : ℝ → Qa ℝ (Fin n)} {k : Qa ℝ (Fin n)}
    (hw : Qz w k s) :
    Qz (fun r ↦ (F.metric (T - r ^ 2)).inner (α r)
        (E.extension r (α r)) (oX x (w r) (α r)))
      ((F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α I) I E s) (oX x (w s) (α s)) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α I s) (oX x (w s) (α s)) +
        aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s))
          (w s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
            (deriv ((extChartAt (𝓡 n) x) ∘ α) s) / 2 +
        ac9 F T x (s, extChartAt (𝓡 n) x (α s))
          (deriv ((extChartAt (𝓡 n) x) ∘ α) s) k) s := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x
  let c := fun r ↦ e.continuousLinearMapAt ℝ (α r) (E.extension r (α r))
  let G := fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x (α r))
  let P := fun r ↦ G r (c r)
  have hud : Qr ℝ ((extChartAt (𝓡 n) x) ∘ α) s :=
    ((((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hx).mdifferentiableAt
      (by simp)).comp s hα)).differentiableAt
  have hdom : (s, extChartAt (𝓡 n) x (α s)) ∈ aVU F T x := by
    refine ⟨cUd ht, (extChartAt (𝓡 n) x).map_source ?_⟩
    simpa only [extChartAt_source] using hx
  have cth := (((bhO F T x) _ hdom).contDiffAt
    ((aTO F T x).mem_nhds hdom)).differentiableAt (by simp)
  have hG : Qr ℝ G s :=
    cth.comp (f := fun r : ℝ ↦ (r, extChartAt (𝓡 n) x (α r))) s
      (differentiableAt_id.prodMk hud)
  have hc : Qr ℝ c s := by
    have jU := (iD5 E hx
      (E.arY s hs)).mdifferentiableAt (by simp)
    exact (jU.comp (f := fun r : ℝ ↦ (r, α r)) s
      (mdifferentiableAt_id.prodMk hα)).differentiableAt
  have hP : Qr ℝ P s := hG.clm_apply hc
  have iJ : ∀ᶠ r in 𝓝 s, α r ∈ (chartAt (Qa ℝ (Fin n)) x).source :=
    hα.continuousAt.preimage_mem_nhds
      ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hx)
  have hpair (r : ℝ) (hr : α r ∈ (chartAt (Qa ℝ (Fin n)) x).source)
      (z : Qa ℝ (Fin n)) : P r z =
      (F.metric (T - r ^ 2)).inner (α r) (E.extension r (α r)) (oX x z (α r)) := by
    dsimp only [P, G]
    rw [a5H F T hr]
    exact congrArg (fun v : Qe (𝓡 n) (α r) ↦
      (F.metric (T - r ^ 2)).inner (α r) v (oX x z (α r)))
        (e.symmL_continuousLinearMapAt hr _)
  have nT := iD6 F T hI E hs hx hα ht (w s)
  have mh8 := nT.congr_of_eventuallyEq
    (show (fun r ↦ P r (w s)) =ᶠ[𝓝 s] _ from iJ.mono (fun r hr ↦ hpair r hr (w s)))
  have h := mh6 hP hw mh8
  have hcs : c s = deriv ((extChartAt (𝓡 n) x) ∘ α) s := by
    dsimp only [c]
    rw [E.agrees s hs]
    simp only [acy, mfderivWithin_of_mem_nhds (hI.mem_nhds hs)]
    exact (dGf hx hα).symm
  have hPk : P s k = ac9 F T x (s, extChartAt (𝓡 n) x (α s))
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s) k := by
    dsimp only [P, G]
    rw [hcs]
  rw [hPk] at h
  exact h.congr_of_eventuallyEq
    (iJ.mono (fun r hr ↦ (hpair r hr (w r)).symm))
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem miJ
    (g : RiemannianMetric n M) {C : Set ℝ} {α : ℝ → M}
    {Y : ∀ r, Qe (𝓡 n) (α r)}
    (E : agB C α Y) {s : ℝ} {y : M}
    (hE : (s, y) ∈ E.domain) (W : ∀ x : M, Qe (𝓡 n) x)
    (hW : Qn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x (W x)) y) :
    Qn ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M ↦ g.inner z.2 (E.extension z.1 z.2) (W z.2)) (s, y) := by
  have d7 : Qn ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk'
        (E := fun p : M ↦ Qe (𝓡 n) p →L[ℝ] Qe (𝓡 n) p →L[ℝ] ℝ)
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        z.2 (g.inner z.2)) (s, y) :=
    g.contMDiff.contMDiffAt.comp (s, y)
      (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
        (Prod.snd : ℝ × M → M) (s, y) from contMDiffAt_snd)
  have aaL := (E.smooth (s, y) hE).contMDiffAt (E.acq.mem_nhds hE)
  have af3 := hW.comp (s, y)
    (show ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓡 n) ∞
      (Prod.snd : ℝ × M → M) (s, y) from contMDiffAt_snd)
  have h : Qn ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) z.2
        (g.inner z.2 (E.extension z.1 z.2) (W z.2))) (s, y) := by
    apply ContMDiffAt.clm_bundle_apply₂
      (F₁ := Qa ℝ (Fin n)) (F₂ := Qa ℝ (Fin n))
    · exact d7
    · exact aaL
    · exact af3
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
    using (Bundle.contMDiffAt_totalSpace.mp h).2
set_option maxHeartbeats 1000000 in
theorem iEz {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ r, Qe (𝓡 n) (α r)}
    (E : agB C α Y) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qt (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (W : ∀ x : M, Qe (𝓡 n) x)
    (hW : Qn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x (W x)) (α s)) :
    Qz (fun r ↦ (F.metric (time s)).inner (α r)
        (E.extension r (α r)) (W (α r)))
      ((F.metric (time s)).inner (α s)
          (ajM F time α Y C E s) (W (α s)) +
        (F.metric (time s)).inner (α s) (Y s)
          ((F.connection (time s)).connection W (α s)
            (acy (n := n) α C s))) s := by
  let g := F.metric (time s)
  let D := F.connection (time s)
  have abx : acy (n := n) α C s = jV (n := n) α s := by
    unfold acy jV
    rw [mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα]
  have hEs := (deA E (E.arY s hs)).mdifferentiableAt
    (by simp)
  have oD : mvfderiv (𝓡 n)
      (fun x ↦ g.inner x (E.extension s x) (W x)) (α s) (jV (n := n) α s) =
      g.inner (α s) (D.connection (E.extension s) (α s) (jV (n := n) α s))
        (W (α s)) + g.inner (α s) (E.extension s (α s))
          (D.connection W (α s) (jV (n := n) α s)) := by
    letI : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have h := D.a7t.mvfderiv_inner_eq
      (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s))
      hEs (hW.mdifferentiableAt (by simp))
    change mvfderiv (𝓡 n) (fun x ↦ g.inner x (E.extension s x) (W x)) (α s)
        (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s) (α s)) =
      g.inner (α s) (D.connection (E.extension s) (α s)
        (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s) (α s)))
        (W (α s)) + g.inner (α s) (E.extension s (α s))
        (D.connection W (α s)
          (FiberBundle.extend (Qa ℝ (Fin n)) (jV (n := n) α s) (α s))) at h
    simpa only [FiberBundle.extend_apply_self] using h
  let : Qj (Qe (𝓡 n) (α s)) :=
    inferInstanceAs (Qj (Qa ℝ (Fin n)))
  let : Qp ℝ (Qe (𝓡 n) (α s)) :=
    inferInstanceAs (Qp ℝ (Qa ℝ (Fin n)))
  have htime : Qz (fun r ↦ g.inner (α s) (E.extension r (α s)) (W (α s)))
      (g.inner (α s) (deriv (fun r ↦ E.extension r (α s)) s) (W (α s))) s :=
    ((g.inner (α s)).flip (W (α s))).hasFDerivAt.comp_hasDerivAt s
      (dVR E (E.arY s hs)).hasDerivAt
  have h := f1p _
    ((miJ g E (E.arY s hs) W hW).mdifferentiableAt
      (by simp)) hα
  rw [htime.deriv, oD, ← abx, E.agrees s hs] at h
  convert h using 1
  simp only [ajM, map_add, ContinuousLinearMap.add_apply]
  ring
set_option maxHeartbeats 1000000 in
theorem dp5 {J C : Set ℝ}
    (F : bY n M J) (time : ℝ → ℝ) {α : ℝ → M}
    {Y : ∀ r, Qe (𝓡 n) (α r)}
    (E₁ E₂ : agB C α Y) {s : ℝ} (hs : s ∈ C)
    (hC : UniqueDiffWithinAt ℝ C s)
    (hα : Qt (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ajM F time α Y C E₁ s =
      ajM F time α Y C E₂ s := by
  let g := F.metric (time s)
  let v := ajM F time α Y C E₁ s -
    ajM F time α Y C E₂ s
  let W := FiberBundle.extend (Qa ℝ (Fin n)) v
  have hW : Qn (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) x (W x)) (α s) :=
    FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
  have h₁ := iEz F time E₁ hs hC hα W hW
  have h₂ := iEz F time E₂ hs hC hα W hW
  have h₁' := h₁.hasDerivWithinAt.congr_of_mem
    (show ∀ r ∈ C, g.inner (α r) (E₂.extension r (α r)) (W (α r)) =
        g.inner (α r) (E₁.extension r (α r)) (W (α r)) from by
      intro r hr
      rw [E₁.agrees r hr, E₂.agrees r hr]) hs
  have heq := (h₁'.derivWithin hC).symm.trans (h₂.hasDerivWithinAt.derivWithin hC)
  have fKW : W (α s) = v := FiberBundle.extend_apply_self _ _
  rw [fKW] at heq
  have hz : g.inner (α s) v v = 0 := by
    calc
      _ = g.inner (α s) (ajM F time α Y C E₁ s) v -
          g.inner (α s) (ajM F time α Y C E₂ s) v :=
        congrArg (fun L : Qe (𝓡 n) (α s) →L[ℝ] ℝ ↦ L v)
          ((g.inner (α s)).map_sub _ _)
      _ = 0 := by dsimp only [g]; linarith
  by_contra hne
  exact (ne_of_gt (g.pos (α s) v (sub_ne_zero.mpr hne))) hz
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qd (𝓡 n) ∞ M]
  {P : Type v} [Qj P] [Qp ℝ P]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def eeq (p : M) (W : Set ℝ) (ρ : ℝ → ℝ)
    (B : ℝ → P →L[ℝ] E) (f : ℝ × P → M) (z : ℝ × P) : M := by
  classical
  exact if z.1 ∈ W ∧ f z ∈ (chartAt E p).source then
    (chartAt E p).symm ((chartAt E p) (f z) + ρ z.1 • B z.1 z.2) else f z
theorem iFy (p : M) (W : Set ℝ) (ρ : ℝ → ℝ)
    (B : ℝ → P →L[ℝ] E) (f : ℝ × P → M) (z : ℝ × P)
    (hzero : ρ z.1 = 0 ∨ B z.1 z.2 = 0) :
    eeq p W ρ B f z = f z := by
  classical
  unfold eeq
  split_ifs with h
  · have hinc : ρ z.1 • B z.1 z.2 = 0 := by
      rcases hzero with hzero | hzero <;> simp only [hzero, zero_smul, smul_zero]
    rw [hinc, add_zero, (chartAt E p).left_inv h.2]
  · rfl
theorem qfw (p : M) (W : Set ℝ) (ρ : ℝ → ℝ)
    (B : ℝ → P →L[ℝ] E) (f : ℝ × P → M) (s : ℝ) :
    eeq p W ρ B f (s, 0) = f (s, 0) :=
  iFy p W ρ B f (s, 0) (Or.inr (map_zero (B s)))
theorem qfx
    (p : M) (W : Set ℝ) (hW : IsOpen W) (ρ : ℝ → ℝ)
    (hρ : Qw ℝ ∞ ρ) (hρW : tsupport ρ ⊆ W)
    (B : ℝ → P →L[ℝ] E) (hB : Qm ℝ ∞ B W)
    (f : ℝ × P → M) (U : Set (ℝ × P)) (hU : IsOpen U)
    (hf : Qf (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞ f U)
    (K : Set ℝ) (hK : ∀ s ∈ K, (s, (0 : P)) ∈ U)
    (lC : ∀ s ∈ K ∩ tsupport ρ, f (s, 0) ∈ (chartAt E p).source) :
    ∃ V : Set (ℝ × P), IsOpen V ∧ V ⊆ U ∧
      (∀ s ∈ K, (s, (0 : P)) ∈ V) ∧
      Qf (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞
        (eeq p W ρ B f) V := by
  classical
  let e := chartAt E p
  let U0 := (U ∩ (W ×ˢ Set.univ)) ∩ f ⁻¹' e.source
  have hU0 : IsOpen U0 :=
    (hf.mono Set.inter_subset_left).continuousOn.isOpen_inter_preimage
      (hU.inter (hW.prod isOpen_univ)) e.open_source
  have hf0 : Qf (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞ f U0 :=
    hf.mono (Set.inter_subset_left.trans Set.inter_subset_left)
  let k : ℝ × P → E := fun z ↦ e (f z) + ρ z.1 • B z.1 z.2
  have hc : Qm ℝ ∞ (fun z : ℝ × P ↦ e (f z)) U0 :=
    (contMDiffOn_chart.comp hf0 (fun z hz ↦ hz.2)).contDiffOn
  have hBp : Qm ℝ ∞ (fun z : ℝ × P ↦ B z.1 z.2) U0 :=
    (hB.comp contDiffOn_fst (fun z hz ↦ hz.1.2.1)).clm_apply contDiffOn_snd
  have hk : Qm ℝ ∞ k U0 :=
    hc.add (((hρ.comp contDiff_fst).contDiffOn).smul hBp)
  let V0 := U ∩ ((tsupport ρ)ᶜ ×ˢ Set.univ)
  let V1 := U0 ∩ k ⁻¹' e.target
  have hV0 : IsOpen V0 := hU.inter ((isClosed_tsupport ρ).isOpen_compl.prod isOpen_univ)
  have hV1 : IsOpen V1 := hk.continuousOn.isOpen_inter_preimage hU0 e.open_target
  have hg0 : Qf (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞
      (eeq p W ρ B f) V0 := by
    apply (hf.mono Set.inter_subset_left).congr
    intro z hz
    exact iFy p W ρ B f z
      (Or.inl (image_eq_zero_of_notMem_tsupport hz.2.1))
  have hg1 : Qf (𝓘(ℝ, ℝ × P)) (𝓡 n) ∞
      (eeq p W ρ B f) V1 := by
    have hcomp := (contMDiffOn_chart_symm (I := 𝓡 n) (x := p)).comp
      (hk.mono Set.inter_subset_left).contMDiffOn (fun z hz ↦ hz.2)
    apply hcomp.congr
    intro z hz
    exact if_pos (show z.1 ∈ W ∧ f z ∈ e.source from ⟨hz.1.1.2.1, hz.1.2⟩)
  refine ⟨V0 ∪ V1, hV0.union hV1, ?_, ?_, hg0.union_of_isOpen hg1 hV0 hV1⟩
  · intro z hz
    rcases hz with hz | hz
    · exact hz.1
    · exact hz.1.1.1
  · intro s hs
    by_cases hsupport : s ∈ tsupport ρ
    · apply Or.inr
      have hsc := lC s ⟨hs, hsupport⟩
      refine ⟨⟨⟨hK s hs, hρW hsupport, Set.mem_univ _⟩, hsc⟩, ?_⟩
      change k (s, 0) ∈ e.target
      simpa only [k, map_zero, smul_zero, add_zero] using e.map_source hsc
    · exact Or.inl ⟨hK s hs, hsupport, Set.mem_univ _⟩
end PoincareMT.aaE.Variation.Geometry
end
section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oz
open aaE aaE.aun
variable {M : Type*} [MetricSpace M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qg M] [Ql M] [SecondCountableTopology M] [Qk M]
set_option maxHeartbeats 800000 in
theorem miT (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (paths : ℕ → adA K.flow 0 0 τ)
    (hanti : Antitone (fun k => ag4 K.flow 0 0 τ (paths k).curve))
    (hmin : Tendsto (fun k => ag4 K.flow 0 0 τ (paths k).curve)
      atTop (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)))
    (γ : ℝ → M) (hγ : Qv γ) (hγ0 : γ 0 = p)
    (hlim : Qx (fun k s => (paths k).curve (s ^ 2)) γ atTop
      (Icc 0 (Real.sqrt τ))) :
    Qf (𝓘(ℝ, ℝ)) (𝓡 2) ∞ γ (Ioo 0 (Real.sqrt τ)) := by
  letI : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  intro s hs
  obtain ⟨m, t, x, Q, j, ht, hta, htb, hQ, _, hjs, hsj, _⟩ :=
    f0h
      (fun x : M => (chartAt (Qa ℝ (Fin 2)) x).source)
      (fun x => (chartAt (Qa ℝ (Fin 2)) x).open_source)
      (fun y => ⟨y, mem_chart_source _ y⟩) hs γ hγ
  obtain ⟨w, hw, hsum⟩ := K.j3u p hτ paths
    hanti hmin γ hγ hlim t ht hta htb x Q hQ
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source :=
    fun r hr => (hQ i).2.2 (interior_subset ((hQ i).2.1 (mem_image_of_mem γ hr)))
  have hsum' : (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      2 * Real.sqrt τ * K.aZ9 (γ 0) τ := by
    simpa only [a9q, hγ0] using hsum
  have hlocal : deB K.flow 0 (x j) (t j.castSucc) (t j.succ) γ (w j) := by
    intro ξ hξ hξa hξb bQm v hv
    exact K.gMb hτ t ht hta htb γ hγ.continuousOn x hsrc w hw hsum'
      j ξ hξ hξa hξb bQm v hv
  have hreg := K.mlY (hjs.trans hsj) (x j) γ hγ.continuousOn
    (hsrc j) (w j) (hw j) hlocal
  exact ((hreg s ⟨hjs.le, hsj.le⟩).contMDiffAt
    (Icc_mem_nhds hjs hsj)).contMDiffWithinAt
set_option maxHeartbeats 800000 in
theorem zae (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ)
    (paths : ℕ → adA K.flow 0 0 τ)
    (hanti : Antitone (fun k => ag4 K.flow 0 0 τ (paths k).curve))
    (hmin : Tendsto (fun k => ag4 K.flow 0 0 τ (paths k).curve)
      atTop (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)))
    (γ : ℝ → M) (hγ : Qv γ) (hγ0 : γ 0 = p)
    (hlim : Qx (fun k s => (paths k).curve (s ^ 2)) γ atTop
      (Icc 0 (Real.sqrt τ))) :
    Qf (𝓘(ℝ, ℝ)) (𝓡 2) ∞ γ (Icc 0 (Real.sqrt τ)) := by
  letI : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  obtain ⟨m, t, x, Q, _, ht, hta, htb, hQ, _⟩ :=
    foY
      (fun x : M => (chartAt (Qa ℝ (Fin 2)) x).source)
      (fun x => (chartAt (Qa ℝ (Fin 2)) x).open_source)
      (fun y => ⟨y, mem_chart_source _ y⟩) (Real.sqrt_nonneg τ) γ hγ
      (fun k s => (paths k).curve (s ^ 2)) hlim
  obtain ⟨w, hw, hsum⟩ := K.j3u p hτ paths
    hanti hmin γ hγ hlim t ht hta htb x Q hQ
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source :=
    fun r hr => (hQ i).2.2 (interior_subset ((hQ i).2.1 (mem_image_of_mem γ hr)))
  have hsum' : (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      2 * Real.sqrt τ * K.aZ9 (γ 0) τ := by
    simpa only [a9q, hγ0] using hsum
  have hlocal (j : Fin m) (hj : t j.castSucc < t j.succ) :
      Qf (𝓘(ℝ, ℝ)) (𝓡 2) ∞ γ (Icc (t j.castSucc) (t j.succ)) := by
    apply K.mlY hj (x j) γ hγ.continuousOn (hsrc j) (w j) (hw j)
    intro ξ hξ hξa hξb bQm v hv
    exact K.gMb hτ t ht hta htb γ hγ.continuousOn x hsrc w hw hsum'
      j ξ hξ hξa hξb bQm v hv
  have htpos : t 0 < t (Fin.last m) := by rw [hta, htb]; positivity
  have hleft : ContMDiffWithinAt (𝓘(ℝ, ℝ)) (𝓡 2) ∞ γ (Icc 0 (Real.sqrt τ)) 0 := by
    obtain ⟨j, hja, hjb⟩ := zbD t ht htpos
    rw [hta] at hja hjb
    have hj : t j.castSucc < t j.succ := by simpa only [hja] using hjb
    have hreg := hlocal j hj
    rw [hja] at hreg
    apply (hreg 0 ⟨le_rfl, hjb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hjb)] with r hr hrd
    exact ⟨hr.1, hrd.le⟩
  have hright : ContMDiffWithinAt (𝓘(ℝ, ℝ)) (𝓡 2) ∞ γ
      (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) := by
    obtain ⟨j, hjb, hja⟩ := zbE t ht htpos
    rw [htb] at hjb hja
    have hj : t j.castSucc < t j.succ := by simpa only [hjb] using hja
    have hreg := hlocal j hj
    rw [hjb] at hreg
    apply (hreg (Real.sqrt τ) ⟨hja.le, le_rfl⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds hja)] with r hr har
    exact ⟨har.le, hr.2⟩
  have hinterior := K.miT p hτ paths hanti hmin γ hγ hγ0 hlim
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · simpa only [← h] using hleft
  rcases hs.2.eq_or_lt with heq | hlt
  · simpa only [heq] using hright
  exact ((hinterior s ⟨h, hlt⟩).contMDiffAt
    (isOpen_Ioo.mem_nhds ⟨h, hlt⟩)).contMDiffWithinAt
end PoincareMT.oz
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.oz
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 2)) M] [Qd (𝓡 2) ∞ M]
  [Qg M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qk M]
theorem zaX (K : oz 2 M)
    {α : ℝ → M} {s : ℝ} (hs : s ≠ 0)
    (hα : Qt 𝓘(ℝ, ℝ) (𝓡 2) α s) :
    Qz (fun r => (K.flow.connection (-(r ^ 2))).aF (α r))
      (-2 * s * ((K.flow.connection (-(s ^ 2))).laplacian
        (K.flow.connection (-(s ^ 2))).aF (α s) +
          (K.flow.connection (-(s ^ 2))).aF (α s) ^ 2) +
        mvfderiv (𝓡 2) (K.flow.connection (-(s ^ 2))).aF (α s)
          (jV α s)) s := by
  have ht : -(s ^ 2) ∈ interior (Iic (0 : ℝ)) := by
    rw [interior_Iic]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hs)
  have lB : Qz (fun r : ℝ => -(r ^ 2)) (-2 * s) s := by
    have hsq : Qz (fun r : ℝ => r ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    simpa only [neg_mul, one_mul] using hsq.const_mul (-1)
  have zj9 : Qn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun r : ℝ => -(r ^ 2)) s :=
    contMDiff_iff_contDiff.mpr ((contDiff_id.pow 2).neg) s
  have aaL := (K.flow.mnf ht (α s)).comp
    (s, α s) ((zj9.comp (s, α s) contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hchain := aaE.Variation.Geometry.f1p
    (fun z : ℝ × M => (K.flow.connection (-(z.1 ^ 2))).aF z.2)
    (aaL.mdifferentiableAt (by simp)) hα
  have htime := (K.flow.gDa ht (α s)).comp s lB
  dsimp only [Function.comp_def, Prod.fst, Prod.snd] at htime hchain
  rw [htime.deriv] at hchain
  exact hchain.congr_deriv (by ring)
end PoincareMT.oz
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aJa
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {a b : ℝ}
def aHO (C : aJa n M a b)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ)
    (q : C.Point) : Qe (𝓡 (n + 1)) q :=
  C.horizontal q (PoincareMT.aaE.Variation.Geometry.aaf p v q.1) +
    r • C.ajt q
theorem bor (C : aJa n M a b)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ) (q : C.Point) :
    C.split q (C.aHO p v r q) =
      (PoincareMT.aaE.Variation.Geometry.aaf p v q.1, r) := by
  simp [aHO, horizontal, ajt]
theorem zoV (C : aJa n M a b)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ) (q : C.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    C.aHO p v r q =
      VectorField.mpullback (𝓡 (n + 1))
        𝓘(ℝ, Qa ℝ (Fin n) × ℝ)
        (fun z : C.Point =>
          ((chartAt (Qa ℝ (Fin n)) p) z.1, (z.2 : ℝ)))
        (fun _ => (v, r)) q := by
  let := C.chartedSpace
  let E := Qa ℝ (Fin n)
  let psi : C.Point → E × ℝ := fun z => ((chartAt E p) z.1, (z.2 : ℝ))
  have hc : Qn (𝓡 n) (𝓡 n) ∞ (chartAt E p) q.1 :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hq)
  have aad : Qn (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ∞ psi q :=
    (hc.comp q (C.bT9 q)).prodMk_space (C.iGf q)
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hq
  let D : Qe (𝓡 (n + 1)) q ≃L[ℝ] E × ℝ :=
    (C.split q).trans (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  have hD : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) psi q =
      D.toContinuousLinearMap := by
    ext V
    apply Prod.ext
    · have hfst : Qt 𝓘(ℝ, E × ℝ) (𝓡 n)
          (Prod.fst : E × ℝ → E) (psi q) :=
        differentiableAt_fst.mdifferentiableAt
      have h := mfderiv_comp_apply (f := psi) (g := (Prod.fst : E × ℝ → E))
        q hfst (aad.mdifferentiableAt (by simp)) V
      have hsp := mfderiv_comp_apply (f := fun z : C.Point => z.1)
        (g := chartAt E p) q (hc.mdifferentiableAt (by simp))
        (C.bT9.mdifferentiableAt (by simp)) V
      have hfst' : (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) psi q V).1 =
          mfderiv (𝓡 (n + 1)) (𝓡 n) (fun z : C.Point => (chartAt E p) z.1) q V := by
        simpa +instances only [mfderiv_eq_fderiv, fderiv_fst,
          ContinuousLinearMap.coe_fst', Function.comp_def, psi] using! h.symm
      rw [hfst']
      change _ = mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q.1 (C.split q V).1
      rw [C.bmo]
      exact hsp
    · have hsnd : Qt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ)
          (Prod.snd : E × ℝ → ℝ) (psi q) :=
        differentiableAt_snd.mdifferentiableAt
      have h := mfderiv_comp_apply (f := psi) (g := (Prod.snd : E × ℝ → ℝ))
        q hsnd (aad.mdifferentiableAt (by simp)) V
      change (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) psi q V).2 = (C.split q V).2
      rw [C.gsB]
      simpa +instances only [mfderiv_eq_fderiv, fderiv_snd,
        ContinuousLinearMap.coe_snd', Function.comp_def, psi] using! h.symm
  change C.aHO p v r q =
    (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) psi q).inverse (v, r)
  rw [hD, ContinuousLinearMap.inverse_equiv]
  apply D.injective
  erw [D.apply_symm_apply]
  change (L (C.split q (C.aHO p v r q)).1,
    (C.split q (C.aHO p v r q)).2) = (v, r)
  rw [C.bor]
  have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q.1).IsInvertible := ⟨L, rfl⟩
  change ((mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q.1)
    ((mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q.1).inverse v), r) = (v, r)
  rw [hi.self_apply_inverse]
theorem c9p (C : aJa n M a b)
    (p : M) (v : Qa ℝ (Fin n)) (r : ℝ) :
    Qf (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (fun q : C.Point =>
        (⟨q, C.aHO p v r q⟩ : Qq (𝓡 (n + 1)) C.Point))
      {q : C.Point | q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source} := by
  let := C.chartedSpace
  intro q hq
  let B := PoincareMT.aaE.Variation.Geometry.aaf p v
  have hB : Qn (𝓡 n) (𝓡 n).tangent ∞ (T% B) q.1 :=
    (PoincareMT.aaE.Variation.Geometry.biP p v).contMDiffAt
      ((chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hq)
  have hzero : Qo ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent ∞
      (fun z : a97 M a b =>
        (⟨z.2, 0⟩ : Qq 𝓘(ℝ, ℝ) (aQq a b))) :=
    (contMDiff_zeroSection ℝ (Qe 𝓘(ℝ, ℝ) : aQq a b → Type _)).comp
      contMDiff_snd
  have hprod : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ))
      ((𝓡 n).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z : a97 M a b =>
        (⟨z, (B z.1, 0)⟩ : Qq ((𝓡 n).prod 𝓘(ℝ, ℝ))
          (a97 M a b))) q :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp q
      ((hB.comp q contMDiffAt_fst).prodMk (hzero q))
  have h := ((C.bvg.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp
    q hprod).comp q (C.aI7 q)
  have hH : Qn (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (fun z : C.Point =>
        (⟨z, C.horizontal z (B z.1)⟩ : Qq (𝓡 (n + 1)) C.Point)) q := by
    apply h.congr_of_eventuallyEq
    filter_upwards [] with z
    dsimp only [Function.comp_apply, id_eq, tangentMap]
    rw [TotalSpace.mk_inj]
    apply (C.split z).injective
    erw [C.gLZ]
    exact (C.split z).apply_symm_apply (B z.1, 0)
  exact (hH.add_section ((C.b1a q).const_smul_section (a := r))).contMDiffWithinAt
theorem eyO (C : aJa n M a b)
    (p : M) (v w : Qa ℝ (Fin n)) (r s : ℝ) (q : C.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    VectorField.mlieBracket (𝓡 (n + 1))
      (C.aHO p v r) (C.aHO p w s) q = 0 := by
  let := C.chartedSpace
  let E := Qa ℝ (Fin n)
  let psi : C.Point → E × ℝ := fun z => ((chartAt E p) z.1, (z.2 : ℝ))
  have hc : Qn (𝓡 n) (𝓡 n) ∞ (chartAt E p) q.1 :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds hq)
  have aad : Qn (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) ∞ psi q :=
    (hc.comp q (C.bT9 q)).prodMk_space (C.iGf q)
  have horder : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  let : Qd (𝓡 (n + 1)) (minSmoothness ℝ 2) C.Point :=
    IsManifold.of_le (n := ∞) horder
  have hconst (u : E × ℝ) : Qo 𝓘(ℝ, E × ℝ) (𝓘(ℝ, E × ℝ)).tangent ∞
      (fun z : E × ℝ => (⟨z, u⟩ : Qq 𝓘(ℝ, E × ℝ) (E × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have h := VectorField.mpullback_mlieBracket
    ((hconst (v, r) (psi q)).mdifferentiableAt (by simp))
    ((hconst (w, s) (psi q)).mdifferentiableAt (by simp)) aad horder
  have hz : VectorField.mlieBracket 𝓘(ℝ, E × ℝ)
      (fun _ : E × ℝ => (v, r)) (fun _ : E × ℝ => (w, s)) = 0 := by
    change VectorField.mlieBracketWithin 𝓘(ℝ, E × ℝ)
      (fun _ : E × ℝ => (v, r)) (fun _ : E × ℝ => (w, s)) univ = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    ext z <;> simp [VectorField.lieBracketWithin]
  have iJ : ∀ᶠ z : C.Point in 𝓝 q, z.1 ∈ (chartAt E p).source :=
    C.bT9.continuous.continuousAt
      ((chartAt E p).open_source.mem_nhds hq)
  have heq (u : E) (t : ℝ) : C.aHO p u t =ᶠ[𝓝 q]
      VectorField.mpullback (𝓡 (n + 1)) 𝓘(ℝ, E × ℝ) psi (fun _ => (u, t)) := by
    filter_upwards [iJ] with z hz
    exact C.zoV p u t z hz
  rw [(heq v r).mlieBracket_vectorField_eq (heq w s), ← h, hz,
    VectorField.mpullback_zero]
  rfl
end PoincareMT.oY.aJa
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {C : l5.{u}}
  (O : adG F) {Q a : ℝ} {U : Set C.carrier}
local notation "birth" => O.H + a / Q
theorem lX2
    (e : rJ F C O.H Q (Icc a 0) U)
    (hU : IsOpen U) (ha : a < 0)
    (hT : birth ∈ F.lG) [Nonempty (F.slice birth).carrier]
    (i : Fin (F.event birth hT).w6)
    {A eta azj aIQ c T D : ℝ}
    (hA : F.n5.s9.radius + 5 < A) (hD : 0 ≤ D)
    (a4a : 1 / 2 < azj) (exd : azj < aIQ) (er0 : aIQ < 1)
    (apU : 2 * T * D < c / (2 * (1 - (2 * azj - 1)))) (lYU : -a ≤ T)
    (x : C.carrier) (hx : x ∈ U)
    (bqO : e.forward a ⟨le_rfl, ha.le⟩ x ∈ ((F.event birth hT).caps i).carrier)
    (hscalar : ∀ s (hs : s ∈ Icc a 0),
      (F.connection (O.H + s / Q)).aF (e.forward s hs x) ≤ D * Q)
    (hbound : ∀ (J : Set ℝ) (V : Set (F.slice birth).carrier)
      (d : rJ F (F.slice birth) birth
        ((F.parameters.h birth)⁻¹ ^ 2) J V)
      (initial : asT F birth hT i A),
      atT F O.anT A eta d initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ aIQ →
      ∀ z ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h birth) ^ 2) ≤
          (F.connection (birth + s / ((F.parameters.h birth)⁻¹ ^ 2))).aF
            (d.forward s hs (initial.chart z)))
    (aSc : bJn F O birth hT i A eta aIQ) :
    -a < azj * (Q * (F.parameters.h birth) ^ 2) := by
  have hQ : 0 < Q := e.iO
  have htH : birth < O.H := by linarith only [div_neg_of_neg_of_pos ha hQ]
  have lB : Q * (O.H - birth) = -a := by
    field_simp [hQ.ne']
    ring
  have hh : 0 < F.parameters.h birth :=
    F.parameters.h_pos birth (F.ao7 (F.aiI hT))
  obtain ⟨f, based, scalar⟩ :=
    xA6 e hU ha (F.parameters.h birth) hh x hx hscalar
  have aby := xA7 O hT i hA htH hQ hD
    a4a exd er0 apU (by rw [lB]; exact lYU)
    (e.forward a ⟨le_rfl, ha.le⟩ '' U) f based (e.forward a ⟨le_rfl, ha.le⟩ x)
    (mem_image_of_mem _ hx) bqO scalar hbound aSc
  simpa only [lB] using aby
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.dpH
theorem wCt (F : kW.{u})
    (anT : anL F.n5)
    (hshape : F.vO = Ici 0 ∨
      ∃ T : ℝ, 1 / 16 < T ∧ F.vO = Ico 0 T ∧
        ∃ L : aRq F T, L.start = 0) :
    ∃ O : adG F,
      1 / 16 < O.H ∧ O.H ≤ 1 / 8 ∧ O.anT = anT ∧
      (O.H < 1 / 8 → F.vO = Ico 0 O.H ∧
        ∃ L : aRq F O.H, L.start = 0) ∧
      (F.vO = Ico 0 O.H →
        ∃ L : aRq F O.H, L.start = 0) := by
  rcases hshape with hJ | ⟨T, hT, hJ, L, hL⟩
  · let O : adG F := {
      H := 1 / 8
      bMv := by norm_num
      adn := by rw [hJ]; exact fun _ ht => ht.1
      anT := anT }
    refine ⟨O, by norm_num [O], le_rfl, rfl, ?_, ?_⟩
    · intro hlt
      exact (lt_irrefl _ hlt).elim
    · intro h
      have ht : O.H ∈ F.vO := hJ ▸ (show 0 ≤ O.H by norm_num [O])
      rw [h] at ht
      exact (lt_irrefl _ ht.2).elim
  · let O : adG F := {
      H := min T (1 / 8)
      bMv := lt_min (lt_trans (by norm_num) hT) (by norm_num)
      adn := by
        intro t ht
        rw [hJ]
        exact ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      anT := anT }
    have abC (h : F.vO = Ico 0 O.H) :
        ∃ next : aRq F O.H, next.start = 0 := by
      have hTeq : T = O.H := by
        refine le_antisymm ?_ (min_le_left _ _)
        by_contra hn
        have ht : O.H ∈ F.vO :=
          hJ ▸ ⟨O.bMv.le, lt_of_not_ge hn⟩
        rw [h] at ht
        exact lt_irrefl _ ht.2
      exact (congrArg (fun U : ℝ => ∃ next : aRq F U,
        next.start = 0) hTeq).mp ⟨L, hL⟩
    refine ⟨O, lt_min hT (by norm_num), min_le_right _ _, rfl, ?_, abC⟩
    intro hlt
    have hTH : T < (1 / 8 : ℝ) :=
      (min_lt_iff.mp hlt).resolve_right (lt_irrefl _)
    have hdomain : F.vO = Ico 0 O.H := by
      change F.vO = Ico 0 (min T (1 / 8))
      rw [min_eq_left hTH.le]
      exact hJ
    exact ⟨hdomain, abC hdomain⟩
variable {M : Type u} [Qb M] [Qg M] [Ql M]
  [Qc (Qa ℝ (Fin 3)) M] [Qd (𝓡 3) ∞ M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
theorem wCu (S : afB.{u})
    (N : aKm S) (C : a0R S N)
    (I : aPs (M := M))
    (hRP : dnf (M := M))
    (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t)
    (j8 : ∀ j t, t ∈ auk j → 0 ≤ t →
      delta t ≤ (auj.schedule S N C).Delta j) :
    ∃ F : kW.{u},
      F.n5 = S.setup.n5 ∧
      F.aj5 = S.constants ∧
      F.parameters = (auj.schedule S N C).parameters delta hmono hpos ∧
      F.slice = (fun _ => carrier M) ∧ F.lG = ∅ ∧
      ayj F ∧ ai7 F ∧
      (F.vO = Ici 0 ∨ ∃ T : ℝ, 1 / 16 < T ∧ F.vO = Ico 0 T ∧
        ∃ L : aRq F T, L.start = 0) ∧
      (∃ e : Qs (𝓡 3) (𝓡 3) M (F.slice 0).carrier ∞,
        ∀ x v w, (F.metric 0).inner (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x w) =
            I.metric.inner x v w) ∧
      ∃ O : adG F, 1 / 16 < O.H ∧ O.H ≤ 1 / 8 ∧
        HEq O.anT S.setup.anT ∧
        apF (auj.aFf S N C 0) F O ∧
        dcK (auj.aFf S N C 0) F O
          (auj.cnb S N C 0) (auj.canonical S N C 0) ∧
        cBJ F (abg O)
          (auj.cnb S N C 0).bv7 ∧
        (O.H < 1 / 8 → F.vO = Ico 0 O.H ∧
          ∃ L : aRq F O.H, L.start = 0) ∧
        (F.vO = Ico 0 O.H →
          ∃ L : aRq F O.H, L.start = 0) := by
  obtain ⟨F, hstd, hK, hP, sO, hS, hAd, b5o, hshape, oC,
      O0, hH0, wCv, aFd⟩ := wCw S N C I hRP delta hmono hpos j8
  obtain ⟨O, hstart, j6, wCx, cW, abC⟩ :=
    wCt F O0.anT hshape
  have hprefix : apF (auj.aFf S N C 0) F O :=
    aFd.pna O (by norm_num [wO, hH0]) b5o
  have hdelta : ∀ t, 0 ≤ t → F.parameters.delta t = delta t := by
    intro t _
    rw [hP]
    rfl
  have bk3 : ∀ j t, t ∈ auk j → 0 ≤ t →
      F.parameters.r t = (auj.schedule S N C).r j ∧
      F.parameters.kappa t = (auj.schedule S N C).kappa j ∧
      F.parameters.h t = S.setup.selector.h (delta t * F.parameters.r t) (delta t) := by
    intro j t ht _
    rw [hP]
    exact ⟨byd.lJ5 _ _ _ _ ht,
      byd.lJ6 _ _ _ _ ht, rfl⟩
  have policy : aIo F (abg O) := by
    constructor
    · intro t _ht hs
      exact (Set.notMem_empty t (hS ▸ hs)).elim
    · intro t _ht hs
      exact (Set.notMem_empty t (hS ▸ hs)).elim
  obtain ⟨bXG, aUG⟩ := auj.pnj S N C
    0 F O delta hdelta bk3 j8 hprefix b5o policy
    (by norm_num [auj.bv6, wO]; linarith only [hstart])
    (by norm_num [auj.bv6, wO]; linarith only [j6])
  exact ⟨F, hstd, hK, hP, sO, hS, hAd, b5o, hshape, oC,
    O, hstart, j6, wCx.heq.trans wCv, hprefix, bXG, aUG, cW, abC⟩
end PoincareMT.dpH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M04
end PoincareMT.M04
open PoincareMT.aaH
namespace PoincareMT.Proofs.wI
open M04
theorem pZq
    (F : kW.{u}) {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (s t : Icc a b) (hst : s.1 ≤ t.1) (x : (F.slice s.1).carrier)
    (hpos : auT F s.1 x) :
    auT F t.1
      ((F.am3 a b hab hI hfree).transport s t x) := by
  let slab := F.am3 a b hab hI hfree
  let : CompactSpace (F.slice a).carrier :=
    isCompact_univ_iff.mp (F.aLV a (hI ⟨le_rfl, hab.le⟩))
  let z := (slab.identify s).symm x
  have hstart : ∀ y ∈ connectedComponent z, ∀ u v : Qe (𝓡 3) y,
      aO.afl (slab.flow.metric s.1) y u v →
        0 < (slab.flow.connection s.1).oH y u v := by
    apply (jSY (slab.flow.connection s.1)
      (F.connection s.1) (slab.identify s)
      (fun y u v => (slab.amg s y u v).symm) z).mpr
    simpa only [z, Diffeomorph.apply_symm_apply, auT] using hpos
  obtain ⟨c, hc, hbound⟩ := pZt
    slab.flow s.2 z hstart
  have yP : ∀ y ∈ connectedComponent z, ∀ u v : Qe (𝓡 3) y,
      aO.afl (slab.flow.metric t.1) y u v →
        0 < (slab.flow.connection t.1).oH y u v := by
    intro y hy u v hpair
    have h := hbound t.1 t.2 hst y hy u v
    simp only [aj1, hpair.1, hpair.2.1, hpair.2.2,
      zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one] at h
    simpa only [aO.oH, hpair.1, hpair.2.1, hpair.2.2,
      one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using hc.trans_le h
  exact (jSY (slab.flow.connection t.1)
    (F.connection t.1) (slab.identify t)
    (fun y u v => (slab.amg t y u v).symm) z).mp yP
theorem pZr
    (F : kW.{u}) {T : ℝ} (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (v : Ico (F.event T hT).kQ T)
    (x : (F.slice (F.event T hT).kQ).carrier)
    (hpos : auT F v.1 ((F.event T hT).abr v x)) :
    ∀ q ∈ (F.event T hT).acu ∩ connectedComponent x,
      auT F T ((F.event T hT).abT.map q) := by
  let event := F.event T hT
  have htm : event.kQ ∈ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
      ⟨event.ayz, event.ag9.le⟩
  let : CompactSpace (F.slice event.kQ).carrier :=
    isCompact_univ_iff.mp (F.aLV event.kQ htm)
  let : LocallyConnectedSpace (F.slice event.kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  have hstart : ∀ y ∈ connectedComponent x, ∀ u w : Qe (𝓡 3) y,
      aO.afl (event.aiO.metric v.1) y u w →
        0 < (event.aiO.connection v.1).oH y u w :=
    (jSY (event.aiO.connection v.1)
      (F.connection v.1) (event.abr v)
      (fun y u w => (event.bhk v y u w).symm) x).mpr hpos
  obtain ⟨c, hc, hbound⟩ := pZt
    event.aiO v.2 x hstart
  have yP : ∀ q ∈ connectedComponent x, q ∈ event.aBF →
      ∀ u w : Qe (𝓡 3) (event.aaA.map q),
        aO.afl event.ani (event.aaA.map q) u w →
          0 < event.aZZ.oH (event.aaA.map q) u w := by
    intro q hq hreg
    apply ykP event hreg hc
    filter_upwards [Ico_mem_nhdsLT v.2.2] with t ht
    exact hbound t ⟨v.2.1.trans ht.1, ht.2⟩ ht.1 q hq
  intro q hq
  exact ykY event (F.connection T)
    isClopen_connectedComponent yP hq
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin c : ℝ} {U : Set C.carrier}
theorem pOJ
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin 1 (Icc c 0) U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : Qe (𝓡 3) x)
    {a b K : ℝ} (ha : a ∈ Icc c 0) (hb : b ∈ Icc c 0) (hab : a ≤ b)
    (hRm : ∀ t (ht : t ∈ Icc a b),
      (F.connection (origin + t / 1)).iQ
        (e.forward t (e.aJd.out ha hb ht) x) ≤ K) :
    Real.exp (-(6 * K) * (b - a)) * bec e x v a ≤
        bec e x v b ∧
      bec e x v b ≤
        Real.exp ((6 * K) * (b - a)) * bec e x v a := by
  let events : Set ℝ := (fun t : ℝ => origin + t / 1) ⁻¹' F.lG
  have htime : Icc (origin + a / 1) (origin + b / 1) ⊆ F.vO :=
    F.aJc.out (e.afN (mem_image_of_mem _ ha))
      (e.afN (mem_image_of_mem _ hb))
  have hfinite : (events ∩ Ioc a b).Finite := by
    have hf := F.chl isCompact_Icc htime
    have hinj : Function.Injective (fun t : ℝ => origin + t / 1) := by
      intro s t h
      simpa only [div_one, add_left_cancel_iff] using h
    apply (hf.preimage hinj.injOn).subset
    intro t ht
    refine ⟨ht.1, ?_⟩
    simp only [mem_Icc, div_one]
    constructor <;> linarith [ht.2.1, ht.2.2]
  let Q (t : ℝ) : Prop :=
    Real.exp (-(6 * K) * (t - a)) * bec e x v a ≤
      bec e x v t ∧
    bec e x v t ≤
      Real.exp ((6 * K) * (t - a)) * bec e x v a
  have xg (k s t : ℝ) : Real.exp (k * (t - a)) =
      Real.exp (k * (t - s)) * Real.exp (k * (s - a)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply gJy hab hfinite Q (by simp [Q])
  · intro s hs t ht hst hfree hQs
    rcases hst.eq_or_lt with rfl | hst
    · exact hQs
    have hsI := e.aJd.out ha hb hs
    have htI := e.aJd.out ha hb ht
    have aar : Disjoint F.lG (Ioc (origin + s / 1) (origin + t / 1)) := by
      apply Set.disjoint_left.mpr
      intro z hz hzt
      have hp : z - origin ∈ Ioc s t := by
        simp only [div_one] at hzt
        constructor <;> linarith [hzt.1, hzt.2]
      apply Set.disjoint_left.mp hfree _ hp
      simpa only [events, mem_preimage, div_one, add_sub_cancel] using hz
    have hbounds := ymd e hU hx v hsI htI hst aar
      (fun z hz => hRm z ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩)
    constructor
    · calc
        _ = Real.exp (-(6 * K) * (t - s)) *
            (Real.exp (-(6 * K) * (s - a)) * bec e x v a) := by
              rw [xg (-(6 * K)) s t, mul_assoc]
        _ ≤ Real.exp (-(6 * K) * (t - s)) * bec e x v s :=
          mul_le_mul_of_nonneg_left hQs.1 (Real.exp_pos _).le
        _ ≤ _ := hbounds.1
    · calc
        _ ≤ Real.exp ((6 * K) * (t - s)) * bec e x v s := hbounds.2
        _ ≤ Real.exp ((6 * K) * (t - s)) *
            (Real.exp ((6 * K) * (s - a)) * bec e x v a) :=
          mul_le_mul_of_nonneg_left hQs.2 (Real.exp_pos _).le
        _ = _ := by rw [xg (6 * K) s t]; ring
  · intro t ht aeP
    have abE := ymv P ab5 e hU hx v
      (show t ∈ Ioc c 0 from ⟨ha.1.trans_lt ht.2.1, ht.2.2.trans hb.2⟩) ht.1
    have hneg : Qv (fun s : ℝ => Real.exp (-(6 * K) * (s - a)) *
        bec e x v a) := by fun_prop
    have hpos : Qv (fun s : ℝ => Real.exp ((6 * K) * (s - a)) *
        bec e x v a) := by fun_prop
    constructor
    · apply le_of_tendsto_of_tendsto
        (hneg.continuousAt.mono_left nhdsWithin_le_nhds) abE
      filter_upwards [Ico_mem_nhdsLT ht.2.1] with s hs
      exact (aeP s hs).1
    · apply le_of_tendsto_of_tendsto abE
        (hpos.continuousAt.mono_left nhdsWithin_le_nhds)
      filter_upwards [Ico_mem_nhdsLT ht.2.1] with s hs
      exact (aeP s hs).2
theorem ymw
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin 1 (Icc c 0) U) (hU : IsOpen U)
    {x : C.carrier} (hx : x ∈ U) (v : Qe (𝓡 3) x)
    {K s : ℝ} (hs : s ∈ Icc c 0)
    (tO : 6 * K * (-s) ≤ 1 / 2)
    (hRm : ∀ t (ht : t ∈ Icc c 0),
      (F.connection (origin + t / 1)).iQ (e.forward t ht x) ≤ K) :
    bec e x v 0 / 2 ≤ bec e x v s ∧
      bec e x v s ≤ 2 * bec e x v 0 := by
  have hzero : 0 ∈ Icc c 0 := ⟨hs.1.trans hs.2, le_rfl⟩
  have hbounds := pOJ P ab5 e hU hx v hs hzero hs.2
    (fun t ht => hRm t ⟨hs.1.trans ht.1, ht.2⟩)
  have hn (t : ℝ) (ht : t ∈ Icc c 0) : 0 ≤ bec e x v t := by
    rw [gHX e x v t ht]
    by_cases hv : mfderiv (𝓡 3) (𝓡 3) (e.forward t ht) x v = 0
    · simp [hv]
    · exact ((F.metric (origin + t / 1)).pos _ _ hv).le
  have aoK : 6 * K * (0 - s) ≤ 1 / 2 := by
    simpa only [zero_sub] using tO
  have hexp : Real.exp (6 * K * (0 - s)) ≤ 2 := by
    apply (Real.exp_le_exp.mpr aoK).trans
    have h := Real.exp_bound_div_one_sub_of_interval (x := (1 : ℝ) / 2)
      (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  have hcancel : Real.exp (6 * K * (0 - s)) *
      Real.exp (-(6 * K) * (0 - s)) = 1 := by
    rw [← Real.exp_add]
    rw [show 6 * K * (0 - s) + -(6 * K) * (0 - s) = 0 by ring, Real.exp_zero]
  have wL := mul_le_mul_of_nonneg_left hbounds.1
    (Real.exp_pos (6 * K * (0 - s))).le
  rw [← mul_assoc, hcancel, one_mul] at wL
  constructor
  · have h := hbounds.2.trans (mul_le_mul_of_nonneg_right hexp (hn s hs))
    linarith
  · exact wL.trans (mul_le_mul_of_nonneg_right hexp (hn 0 hzero))
theorem gHY
    (P : aqZ.{u}) (ab5 : ai7 F)
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U) (hU : IsOpen U)
    (hbase : ∀ h y, y ∈ U → HEq (e.forward 0 h y) y)
    {x : (F.slice origin).carrier} (hx : x ∈ U) (v : Qe (𝓡 3) x)
    {K s : ℝ} (hs : s ∈ Icc c 0)
    (tO : 6 * K * (-s) ≤ 1 / 2)
    (hRm : ∀ t (ht : t ∈ Icc c 0),
      (F.connection (origin + t / 1)).iQ (e.forward t ht x) ≤ K) :
    (F.metric origin).inner x v v ≤
        2 * (F.metric (origin + s / 1)).inner (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ∧
      (F.metric (origin + s / 1)).inner (e.forward s hs x)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
          (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
        2 * (F.metric origin).inner x v v := by
  classical
  have hzero : 0 ∈ Icc c 0 := ⟨hs.1.trans hs.2, le_rfl⟩
  have aro : bec e x v 0 = (F.metric origin).inner x v v := by
    simp only [bec, dif_pos hzero]
    rw [fXA hU e hzero (hbase hzero) hx v v, one_mul]
  have h := ymw P ab5 e hU hx v hs tO hRm
  rw [aro, gHX e x v s hs] at h
  exact ⟨by linarith [h.1], h.2⟩
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance : Qj (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qp ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance : Qj (afh 3) := Prod.normedAddCommGroup
noncomputable local instance : Qp ℝ (afh 3) := Prod.normedSpace
noncomputable local instance : Qj (byL 3) := Prod.normedAddCommGroup
noncomputable local instance : Qp ℝ (byL 3) := Prod.normedSpace
theorem yqX :
    ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 4 ∧
      ∀ {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta),
      0 < beta * epsilon → beta * epsilon ≤ adu → I.aBI < 1 →
      ∀ t ∈ Icc (-I.aBI) (0 : ℝ),
        (1 / 4 : ℝ) < (I.aWE.connection t).aF I.center ∧
          |(I.aWE.connection t).laplacian
            (I.aWE.connection t).aF I.center| < (1 / 100 : ℝ) := by
  obtain ⟨delta, hdelta, aby⟩ := ypm
  obtain ⟨C, hC, yJ⟩ := yqY
  let adu := min (1 / 4) (delta / C)
  have aqQ : 0 < adu := lt_min (by norm_num) (div_pos hdelta hC)
  refine ⟨adu, aqQ, min_le_left _ _, ?_⟩
  intro epsilon beta I hpos cQ a1V t ht
  have aiw : beta * epsilon ≤ 1 / 4 := cQ.trans (min_le_left _ _)
  have kF : beta * epsilon < 1 / 2 := lt_of_le_of_lt aiw (by norm_num)
  have aCV : 4 ≤ ⌊(beta * epsilon)⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hpos).mpr
    norm_num only [Nat.cast_ofNat]
    nlinarith only [aiw]
  have htime : t ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨q, hq⟩ := I.aG7.brd
  let z : e8 := (q, 0)
  have hz : z.2 ∈ Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹ := by
    exact ⟨neg_lt_zero.mpr (inv_pos.mpr hpos), inv_pos.mpr hpos⟩
  let N := I.c2T hpos kF
  let A := I.dFN z
  let U := aL0 N 0
  have hU : IsOpen U := bjo N 0
  have hzero : (0 : E) ∈ U := bmU N hz
  have hA : Qf (𝓡 3) (𝓡 3) ∞ A U :=
    fun p hp => (a9g N q 0 hp).contMDiffWithinAt
  have hi (p : E) (hp : p ∈ U) : (mfderiv (𝓡 3) (𝓡 3) A p).IsInvertible :=
    chv N q 0 hp
  have hA0 : A 0 = I.center := by
    change I.aG7.coordinate (aw9 q 0 0) = I.center
    rw [dTs]
    exact hq
  let B := oP (I.aWE.metric t) I.aG7.coordinate
  have hB : acF (beta * epsilon) t B := by
    obtain ⟨hs, bound, hbound, qO⟩ := I.fXS
    exact ⟨hs t ht, bound, hbound, qO t ht⟩
  have iJ : ‖a6Y (amj B z.1 z.2) 0 -
      a6Y (apG t) 0‖ ≤ delta := by
    apply (yJ hpos htime hB aCV z hz).trans
    have he := (le_div_iff₀ hC).mp (cQ.trans (min_le_right _ _))
    nlinarith only [he]
  obtain ⟨_, hscalar, ab7⟩ := aby t htime _ iJ
  have hcoeff : (I.aWE.metric t).c7 A =ᶠ[𝓝 (0 : E)]
      amj B z.1 z.2 := by
    filter_upwards [hU.mem_nhds hzero] with p hp
    exact I.iBu hpos kF z t hp
  have hS := fUN
    (I.aWE.metric t) (I.aWE.connection t) hU hA hi hzero
  rw [(maC hcoeff).self_of_nhds, hA0] at hS
  have hL := yqZ
    (I.aWE.metric t) (I.aWE.connection t) hU hA hi hzero
  rw [p06 hcoeff, hA0] at hL
  exact ⟨by simpa only [a6Y, hS] using hscalar,
    by simpa only [hL] using ab7⟩
theorem yqy :
    ∃ adu : ℝ, 0 < adu ∧ adu ≤ 1 / 4 ∧
      ∀ {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta),
      0 < beta * epsilon → beta * epsilon ≤ adu → I.aBI < 1 →
      (1 / 4 : ℝ) < (I.aWE.connection (-I.aBI)).aF I.center ∧
        (I.aWE.connection (-I.aBI)).aF I.center < 1 ∧
        1 < I.aNh.b9.scale ^ 2 ∧ I.aNh.b9.scale ^ 2 < 4 ∧
        1 < I.cJZ := by
  obtain ⟨adu, aqQ, aiw, aby⟩ := yqX.{u}
  refine ⟨adu, aqQ, aiw, ?_⟩
  intro epsilon beta I hpos cQ a1V
  have ay2 : ∀ t ∈ Ioo (-I.aBI) (0 : ℝ),
      0 < (I.aWE.connection t).laplacian
        (I.aWE.connection t).aF I.center +
          2 * (I.aWE.connection t).z6 I.center := by
    intro t ht
    obtain ⟨hR, hL⟩ := aby I hpos cQ a1V t ⟨ht.1.le, ht.2.le⟩
    have htrace := (I.aWE.connection t).ibx I.center
    have hLlo := (abs_lt.mp hL).1
    norm_num only [Nat.cast_ofNat] at htrace
    nlinarith [sq_nonneg ((I.aWE.connection t).aF I.center - 1 / 4)]
  have hq := (aby I hpos cQ a1V (-I.aBI)
    ⟨le_rfl, by linarith [I.dqI]⟩).1
  have hqpos : 0 < (I.aWE.connection (-I.aBI)).aF I.center :=
    lt_trans (by norm_num) hq
  have ewG := I.p07 ay2
  refine ⟨hq, ewG, ?_, ?_, I.yq0 ay2⟩
  · rw [I.jYY]
    simpa only [inv_one] using inv_strictAnti₀ hqpos ewG
  · rw [I.jYY]
    have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 4) hq
    norm_num at h ⊢
    exact h
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
structure edx (A : E → aaT 3) (U : Set E) : Prop where
  smooth : Qm ℝ ∞ A U
  symmetric : ∀ x ∈ U, ∀ v w, A x v w = A x w v
  positive : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v
  invertible : ∀ x ∈ U, (A x).IsInvertible
theorem edx.smul {A : E → aaT 3} {U : Set E}
    (h : edx A U) {r : ℝ} (hr : 0 < r) :
    edx (fun x => r • A x) U := by
  refine ⟨h.smooth.const_smul r, ?_, ?_, ?_⟩
  · intro x hx v w
    change r * A x v w = r * A x w v
    rw [h.symmetric x hx v w]
  · intro x hx v hv
    exact mul_pos hr (h.positive x hx v hv)
  · intro x hx
    have hA := h.invertible x hx
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := r⁻¹ • (A x).inverse)
    · ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        hA.self_apply_inverse, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
        ContinuousLinearMap.id_apply]
    · ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        hA.inverse_apply_self, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        ContinuousLinearMap.id_apply]
theorem p0L
    {M : Type*} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : E → M} {A : E → aaT 3} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x ∈ U, Qn (𝓡 3) (𝓡 3) ∞ f x)
    (hi : ∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) f x).IsInvertible)
    {a : ℝ} (ha : 0 < a) (he : ∀ x ∈ U, A x = a • g.c7 f x) :
    edx A U := by
  let gA := aEY g a ha
  have hcoeff (x : E) (hx : x ∈ U) : A x = gA.c7 f x := by
    rw [he x hx]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply (gA.aii (hf x hx)).congr_of_eventuallyEq
    exact eventually_of_mem (hU.mem_nhds hx) hcoeff
  · intro x hx v w
    rw [hcoeff x hx]
    exact gA.symm (f x) _ _
  · intro x hx v hv
    rw [hcoeff x hx]
    apply gA.pos (f x)
    intro hzero
    apply hv
    apply (hi x hx).injective
    rw [map_zero]
    exact hzero
  · intro x hx
    rw [hcoeff x hx]
    exact gA.aVi (hi x hx).injective
end M45
namespace a1Y
open M36 M45 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {epsilon beta : ℝ} (I : a1Y.{u} epsilon beta)
def dVt (z : e8) (t : ℝ) : E → aaT 3 :=
  amj (oP (I.aWE.metric t)
    I.aG7.coordinate) z.1 z.2
def dd9 (z : e8) (tau : ℝ) : E → aaT 3 :=
  amj (fun y v w => I.aNh.b9.scale⁻¹ ^ 2 *
    oP (I.cu9.metric
      (-I.aBI + tau * I.aNh.b9.scale ^ 2))
      I.aNh.b9.cO y v w)
    (I.c3o z).1 (I.c3o z).2
def gKs (z : e8) (t : ℝ) : E → aaT 3 :=
  amj (oP (I.cu9.metric t)
    (I.identify ∘ I.aG7.coordinate)) z.1 z.2
theorem yqa (hpos : 0 < beta * epsilon)
    (cQ : beta * epsilon < 1 / 2) (z : e8) (t : ℝ) :
    edx (I.dVt z t)
      (aL0 (I.c2T hpos cQ) z.2) := by
  apply p0L (I.aWE.metric t)
    (f := I.dFN z) (bjo _ _)
    (fun p hp => a9g (I.c2T hpos cQ) z.1 z.2 hp)
    (fun p hp => chv (I.c2T hpos cQ) z.1 z.2 hp)
    (a := 1) (by norm_num)
  intro p hp
  simpa only [dVt, one_smul] using
    (I.iBu hpos cQ z t hp).symm
theorem p0F (z : e8) (tau : ℝ) :
    edx (I.dd9 z tau)
      (aL0 I.aNh.b9 (I.c3o z).2) := by
  apply p0L
    (I.cu9.metric (-I.aBI + tau * I.aNh.b9.scale ^ 2))
    (f := I.gKt z) (bjo _ _)
    (fun p hp => a9g I.aNh.b9 _ _ hp)
    (fun p hp => chv I.aNh.b9 _ _ hp)
    (a := I.aNh.b9.scale⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr I.aNh.b9.iO))
  intro p hp
  exact I.p0H z tau hp
theorem p0I (hpos : 0 < beta * epsilon)
    (cQ : beta * epsilon < 1 / 2) (z : e8) (t : ℝ) {p : E}
    (hp : p ∈ aL0 (I.c2T hpos cQ) z.2) :
    I.gKs z t p =
      (I.cu9.metric t).c7 (I.identify ∘ I.dFN z) p := by
  apply (iBv (I.cu9.metric t)
    (I.identify ∘ I.aG7.coordinate) z.1 z.2 p ?_).symm
  have hpoint : aw9 z.1 z.2 p ∈
      univ ×ˢ Ioo (-(beta * epsilon)⁻¹) (beta * epsilon)⁻¹ := ⟨mem_univ _, hp⟩
  have hmem : I.aG7.coordinate (aw9 z.1 z.2 p) ∈
      I.aG7.carrier :=
    chI (I.c2T hpos cQ) z.1 z.2 hp
  exact (I.dE6.contMDiffAt (I.aG7.rO.mem_nhds hmem)).comp _
    (I.aG7.av5.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hpoint))
end a1Y
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M45
theorem yrV (F : kW.{u})
    (hunique : cIT 3 (F.slice 0).carrier)
    (G : bY 3 (F.slice 0).carrier (Icc 0 (1 / 16 : ℝ)))
    (hG : G.metric 0 = F.metric 0)
    (hRm : ∀ t ∈ Icc 0 (1 / 16 : ℝ), ∀ x : (F.slice 0).carrier,
      (G.connection t).iQ x ≤ 2)
    {t : ℝ} (ht : 0 < t) (htF : t ∈ F.vO) (htB : t ≤ 1 / 16)
    (hfree : Disjoint F.lG (Ioc 0 t)) (x : (F.slice t).carrier) :
    (F.connection t).iQ x ≤ 2 := by
  let S := F.am3 0 t ht
    (F.aJc.out F.zero_mem htF) hfree
  let tt : Icc 0 t := ⟨t, ht.le, le_rfl⟩
  have heq := yrO F hunique G hG htB S tt ((S.identify tt).symm x)
  have hbound := hRm t ⟨ht.le, htB⟩ ((S.identify tt).symm x)
  simpa only [Diffeomorph.apply_symm_apply] using heq.trans_le hbound
theorem yrW (F : kW.{u})
    (hbound : ∀ t : ℝ, 0 < t → t ∈ F.vO → t ≤ 1 / 16 →
      Disjoint F.lG (Ioc 0 t) →
        ∀ x : (F.slice t).carrier, (F.connection t).iQ x ≤ 2) :
    Disjoint F.lG (Icc 0 (1 / 16 : ℝ)) := by
  classical
  let : Nonempty (F.slice 0).carrier := F.daV
  apply Set.disjoint_left.mpr
  intro T hT htB
  have hprefix : Icc 0 T ⊆ F.vO :=
    F.aJc.out F.zero_mem (F.aiI hT)
  have hfinite := F.chl isCompact_Icc hprefix
  obtain ⟨b, hb, aFM⟩ := Set.exists_min_image
    (F.lG ∩ Icc 0 T) (fun s : ℝ => s) hfinite
    ⟨T, hT, htB.1, le_rfl⟩
  have hbpos : 0 < b := lt_of_le_of_ne hb.2.1 (by
    intro h
    exact F.cAv (h ▸ hb.1))
  have hbF : b ∈ F.vO := F.aiI hb.1
  have hJ : Icc 0 b ⊆ F.vO := F.aJc.out F.zero_mem hbF
  have hfree : Disjoint F.lG (Ioo 0 b) := by
    apply Set.disjoint_left.mpr
    intro s hs hsb
    exact (not_lt_of_ge (aFM s ⟨hs, hsb.1.le, hsb.2.le.trans hb.2.2⟩)) hsb.2
  obtain ⟨t, ht, x, hx⟩ := F.cSO 0 b F.zero_mem (Or.inl rfl)
    hbpos (Ico_subset_Icc_self.trans hJ) hfree (Or.inl hb.1) 2 0 hbpos
  have htpos : 0 < t := by simpa only [max_self] using ht.1
  have htF : t ∈ F.vO := hJ ⟨htpos.le, ht.2.le⟩
  have yrX : t ≤ 1 / 16 := ht.2.le.trans (hb.2.2.trans htB.2)
  have aGM : Disjoint F.lG (Ioc 0 t) := by
    apply Set.disjoint_left.mpr
    intro s hs hst
    exact Set.disjoint_left.mp hfree hs ⟨hst.1, hst.2.trans_lt ht.2⟩
  exact (not_lt_of_ge (hbound t htpos htF yrX aGM x)) hx
theorem yoQ
    (h03 : ∀ (M : Type u) [Qb M] [T2Space M]
      [SecondCountableTopology M]
      [Qc (Qa ℝ (Fin 3)) M]
      [Qd (𝓡 3) ∞ M] [CompactSpace M], a6O 3 M) :
    maI.{u} := by
  intro epsilon kappa _hepsilon _hle _hkappa seed F
  let : CompactSpace (F.slice 0).carrier :=
    isCompact_univ_iff.mp (F.aLV 0 F.zero_mem)
  obtain ⟨G, hG, _hD, hRm, z9⟩ := seed F.pnr
  change G.metric 0 = F.metric 0 at hG
  have hunique := (h03 (F.slice 0).carrier).2.1
  have hbound (t : ℝ) := yrV F hunique G hG hRm (t := t)
  have hfree := yrW F
    (fun t ht htF htB hfree x => hbound t ht htF htB hfree x)
  refine ⟨hfree, ?_⟩
  intro t htF htB x
  have ht0 : 0 ≤ t := F.ao7 htF
  have aGM : Disjoint F.lG (Ioc 0 t) :=
    hfree.mono_right (show Ioc 0 t ⊆ Icc 0 (1 / 16 : ℝ) from
      fun _ hs => ⟨hs.1.le, hs.2.trans htB⟩)
  have kq : (F.connection t).iQ x ≤ 2 := by
    by_cases aBR : t = 0
    · subst t
      exact (F.cJt x).1.trans (by norm_num)
    · exact hbound t (lt_of_le_of_ne ht0 (Ne.symm aBR)) htF htB aGM x
  refine ⟨kq, yrQ (F.connection t) x kq, ?_⟩
  intro r hr byH
  by_cases aBR : t = 0
  · subst t
    have h := z9 0 (by norm_num) x r hr byH
    simpa only [hG] using h
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm aBR)
    let S := F.am3 0 t htpos
      (F.aJc.out F.zero_mem htF) aGM
    let tt : Icc 0 t := ⟨t, ht0, le_rfl⟩
    have aeF := yrP F hunique G hG htB S tt
      ((S.identify tt).symm x) r
    have h := z9 t ⟨ht0, htB⟩ ((S.identify tt).symm x) r hr byH
    simpa only [Diffeomorph.apply_symm_apply] using h.trans_eq aeF.symm
end PoincareMT.M45
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S) (P : kD.{0})
  (E0 : aHV g0) {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
theorem w0q (m : ℕ) {C : ℝ}
    (hbound : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).aah m x ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : cZ) :
    ((L.fl9 P E0 hS hSF hB kL).connection t).aah m x ≤ C := by
  let H := L.fl9 P E0 hS hSF hB kL
  have hold (s : ℝ) (hs : s ∈ Ico 0 S) :
      (H.connection s).aah m x ≤ C := by
    have heq := congrArg (fun data : Σ g : RiemannianMetric 3 cZ,
      aO g => data.2.aah m x)
      (L.lP3 P E0 hS hSF hB kL hs.2)
    exact heq.le.trans (hbound s hs x)
  rcases ht.2.eq_or_lt with heq | hlt
  · subst t
    have hc : Qu (fun s => (H.connection s).aah m x)
        (Icc 0 S) := by
      apply (H.ptO m).comp
        (continuous_id.prodMk continuous_const).continuousOn
      exact fun _ hs => ⟨hs, mem_univ x⟩
    have hleft : Tendsto (fun s : ℝ => s) (𝓝[<] S) (𝓝[Icc 0 S] S) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ico_mem_nhdsLT hS] with s hs
      exact ⟨hs.1, hs.2.le⟩
    apply le_of_tendsto ((hc S ⟨hS.le, le_rfl⟩).tendsto.comp hleft)
    filter_upwards [Ico_mem_nhdsLT hS] with s hs
    exact hold s hs
  · exact hold t ⟨ht.1, hlt⟩
theorem wZI {t : ℝ} (ht : t ∈ Icc 0 S)
    (x : cZ) :
    ((L.fl9 P E0 hS hSF hB kL).connection t).iQ x ≤ B := by
  have h := L.w0q P E0 hS hSF hB kL 0
    (C := B) (fun s hs y => by
      rw [aO.aXU]
      exact kL s hs y) ht x
  simpa only [aO.aXU] using h
end PoincareMT.nD.byP
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI aaI.Bootstrap
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
theorem isQ :
    Qm ℝ ∞ G.aHv (Ioo 0 A.time ×ˢ univ) := by
  apply G.smooth.congr
  intro p hp
  exact G.ebL hp.1 p.2
theorem lP4 (t : ℝ) :
    Qw ℝ ∞ (fun x => G.aHv (t, x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases ht : t ∈ Ioo 0 A.time
  · have h := (G.smooth.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
        (contDiffAt_const.prodMk contDiffAt_id)
    simpa only [aHv, ht, if_true, Function.comp_def, id_eq] using h
  · simpa only [aHv, ht, if_false] using
      g0.metric.afL x
set_option synthInstance.maxHeartbeats 400000 in
theorem isR (m : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 A.time)
    (x : cZ) :
    ah6 m G.aHv (t, x) = ah6 m G.coefficients (t, x) := by
  funext j
  exact G.eUb j ht x
set_option synthInstance.maxHeartbeats 400000 in
theorem isS (P : kD.{0})
    (t : ℝ) (x : cZ) :
    ah6 2 G.aHv (t, x) ∈ boI 3 := by
  by_cases ht : t ∈ Ioo 0 A.time
  · rw [G.isR 2 ht]
    exact G.dp4 P ht x
  · change ((aEy 3 (ah6 2 G.aHv (t, x))).1).IsInvertible
    rw [aRi]
    change (G.aHv (t, x)).IsInvertible
    simp only [aHv, ht, if_false]
    convert! g0.metric.akx x
set_option synthInstance.maxHeartbeats 400000 in
theorem isT (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ioo 0 A.time) (x : cZ) :
    deriv (fun s => G.aHv (s, x)) t =
      a0J 3 (ah6 2 G.aHv (t, x)) := by
  have heq : (fun s => G.aHv (s, x)) =ᶠ[𝓝 t]
      (fun s => G.coefficients (s, x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact G.ebL hs x
  rw [heq.deriv_eq, G.isR 2 ht]
  exact G.ebM P ht x
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem isU (P : kD.{0}) :
    Qm ℝ ∞ G.aHv (Ico 0 A.time ×ˢ univ) :=
  lN0
    (bAv 3) (bIO 3)
    G.isQ (G.isV P)
    (fun p _ => G.isS P p.1 p.2)
    (fun p hp => G.isT P hp.1 p.2)
set_option synthInstance.maxHeartbeats 400000 in
theorem lP5 (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    HasDerivWithinAt (fun s => G.aHv (s, x))
      (a0J 3 (ah6 2 G.aHv (t, x))) (Ico 0 A.time) t :=
  lN1
    (p := (t, x))
    (bAv 3) (bIO 3)
    G.isQ (G.isV P)
    (fun p _ => G.isS P p.1 p.2)
    (fun p hp => G.isT P hp.1 p.2) ⟨ht, mem_univ x⟩
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bGf
open aaI
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qc cZ (aCD k)]
  [∀ k, Qd (𝓡 3) ∞ (aCD k)]
  {A : brk aEB aCD}
  (G : bGf A) (aVS : aO aEB)
theorem lQH (t : ℝ) (x u v : cZ) :
    G.aHv (t, x) u v = G.aHv (t, x) v u := by
  by_cases ht : t ∈ Ioo 0 A.time
  · simpa only [G.ebL ht] using G.itk ht x u v
  · simp only [aHv, ht, if_false]
    convert! aEB.symm x u v
theorem lQI (P : kD.{0})
    (t : ℝ) (x v : cZ) (hv : v ≠ 0) :
    0 < G.aHv (t, x) v v := by
  by_cases ht : t ∈ Ioo 0 A.time
  · simpa only [G.ebL ht] using G.itl P ht x v hv
  · simp only [aHv, ht, if_false]
    convert! aEB.pos x v hv
noncomputable def cTc (P : kD.{0}) (t : ℝ) :
    Σ g : RiemannianMetric 3 cZ, aO g :=
  if t ∈ Ioo 0 A.time then
    let g := RiemannianMetric.cyF
      (fun x => G.aHv (t, x)) (G.lP4 t)
      (G.lQH t) (G.lQI P t)
    ⟨g, g.a6k⟩
  else ⟨aEB, aVS⟩
noncomputable def adP (P : kD.{0}) (t : ℝ) :
    RiemannianMetric 3 cZ := (G.cTc aVS P t).1
noncomputable def dED (P : kD.{0}) (t : ℝ) :
    aO (G.adP aVS P t) := (G.cTc aVS P t).2
theorem ebN (P : kD.{0}) (t : ℝ) :
    (G.adP aVS P t).jd = fun x => G.aHv (t, x) := by
  by_cases ht : t ∈ Ioo 0 A.time
  · simp only [adP, cTc, ht, if_true]
    rfl
  · simp only [adP, cTc, ht, if_false, aHv]
theorem isW (P : kD.{0}) :
    G.adP aVS P 0 = aEB := by
  simp [adP, cTc]
theorem lQp (P : kD.{0}) :
    HEq (G.dED aVS P 0) aVS := by
  have hpair : G.cTc aVS P 0 = ⟨aEB, aVS⟩ := by
    simp [cTc]
  exact (Sigma.mk.inj_iff.mp hpair).2
theorem lQo (P : kD.{0}) :
    RiemannianMetric.ahF (G.adP aVS P) (Ico 0 A.time) := by
  apply RiemannianMetric.evC (fun _ _ => rfl)
    (G.adP aVS P) G.aHv
  · have hmap : Qo (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × cZ) ∞
        (fun p : ℝ × cZ => (p.1, p.2)) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact (G.isU P).contMDiffOn.comp hmap.contMDiffOn
      (fun _ hp => hp)
  · intro t _ht x u v
    exact congrArg (fun B => B x u v) (G.ebN aVS P t)
end PoincareMT.nD.bGf
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem wTi
    {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U] :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g)
      (g' : RiemannianMetric n U) (D' : aO g') (p : U) (x : V n)
      {C : ℝ}, 0 ≤ C →
      ‖bXM U hU g D p x‖ ≤ C →
      ‖bXM U hU g' D' p x‖ ≤ C →
      norm (E := FA n) (CovariantDerivative.difference D.connection D'.connection
        ((extChartAt (𝓡 n) p).symm x)) ≤ (n : ℝ) ^ 3 * (2 * C) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D g' D' p x C hC hb0 hb1
  let r := (extChartAt (𝓡 n) p).symm
  let A : FA n := CovariantDerivative.difference D.connection D'.connection (r x)
  have kN {g0 : RiemannianMetric n U} (D0 : aO g0)
      (hb : ‖bXM U hU g0 D0 p x‖ ≤ C)
      (i j l : Fin n) :
      |EuclideanSpace.proj l (D0.connection (fun _ : U => EuclideanSpace.single j 1)
        (r x) (EuclideanSpace.single i 1))| ≤ C := by
    have hg : ‖(bXM U hU g0 D0 p x).1.2‖ ≤ C :=
      (norm_snd_le _).trans ((norm_fst_le _).trans hb)
    have hi := (pi_norm_le_iff_of_nonneg hC).mp hg i
    have hj := (pi_norm_le_iff_of_nonneg hC).mp hi j
    simpa only [Real.norm_eq_abs, bXM, r] using
      (pi_norm_le_iff_of_nonneg hC).mp hj l
  have hag (i j l : Fin n) : |ag A i j l| ≤ 2 * C := by
    have hY := (gFK (𝓡 n) (cBV hU)
      (EuclideanSpace.single j (1 : ℝ))).mdifferentiableAt (x := r x) (by simp)
    have hh := IsCovariantDerivativeOn.difference_apply
      D.connection.isCovariantDerivativeOnUniv D'.connection.isCovariantDerivativeOnUniv
      (mem_univ (r x)) hY
    have hv : A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
        D.connection (fun _ : U => EuclideanSpace.single j 1) (r x) (EuclideanSpace.single i 1) -
          D'.connection (fun _ : U => EuclideanSpace.single j 1) (r x)
            (EuclideanSpace.single i 1) :=
      congrArg (fun L => L (EuclideanSpace.single i 1)) hh
    dsimp only [ag]
    rw [hv, map_sub]
    have ht := norm_sub_le
      (EuclideanSpace.proj l (D.connection (fun _ : U => EuclideanSpace.single j 1)
        (r x) (EuclideanSpace.single i 1)))
      (EuclideanSpace.proj l (D'.connection (fun _ : U => EuclideanSpace.single j 1)
        (r x) (EuclideanSpace.single i 1)))
    simp only [Real.norm_eq_abs] at ht
    exact ht.trans (by linarith [kN D hb0 i j l, kN D' hb1 i j l])
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have hv (j i : Fin n) : ‖A (e j) (e i)‖ ≤ n * (2 * C) := by
    simpa only [Fintype.card_fin] using
      PiLp.ptY (A (e j) (e i)) (fun l => hag i j l)
  have h1 (j : Fin n) : ‖A (e j)‖ ≤ n * (n * (2 * C)) := by
    simpa only [Fintype.card_fin] using (A (e j)).eTX (hv j)
  have h2 : ‖A‖ ≤ n * (n * (n * (2 * C))) := by
    simpa only [Fintype.card_fin] using A.eTX h1
  convert h2 using 1
  ring
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
noncomputable def b6Q {n : ℕ} {J : Set ℝ} (F : bY n (V n) J) :
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 n) (n := ∞)
    bY n (univ : Set (V n)) J :=
  F.cQ6 univ isOpen_univ Subtype.val
    (Poincare.bHw (𝓡 n) univ isOpen_univ ∞)
theorem gFT {n : ℕ} {J : Set ℝ} (F : bY n (V n) J) :
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (x : (univ : Set (V n))),
      ((b6Q F).metric t).inner x = (F.metric t).inner (x : V n) := by
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 n) (n := ∞)
  intro t x
  ext u v
  change (F.metric t).inner (x : V n)
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : ↑(univ : Set (V n)) → V n) x u)
    (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : ↑(univ : Set (V n)) → V n) x v) = _
  erw [eT1 isOpen_univ x]
  rfl
theorem wTV {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {J J' : Set ℝ} (F : bY n (V n) J) (F' : bY n (V n) J') :
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (x : (univ : Set (V n))),
      b6O qH qA qS
        ((b6Q F).connection t) ((b6Q F').connection t) x =
      b6O qH qA qS (F.connection t) (F'.connection t) (x : V n) := by
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 n) (n := ∞)
  intro t x
  let hf := Poincare.bHw (𝓡 n) (univ : Set (V n)) isOpen_univ ∞
  have hA : CovariantDerivative.difference ((b6Q F).connection t).connection
      ((b6Q F').connection t).connection x =
      CovariantDerivative.difference (F.connection t).connection (F'.connection t).connection
        (x : V n) := by
    ext u v
    have hh := ptL univ isOpen_univ Subtype.val hf
      F F' t x u v
    erw [eT1 isOpen_univ x, ContinuousLinearMap.inverse_id] at hh
    exact hh
  have hR {I : Set ℝ} (G : bY n (V n) I) :
      bcE ((b6Q G).connection t) x =
        bcE (G.connection t) (x : V n) := by
    ext u v w
    have hh := ptN univ isOpen_univ Subtype.val hf G t x u v w
    erw [eT1 isOpen_univ x, ContinuousLinearMap.inverse_id] at hh
    exact (cuT ((b6Q G).connection t) x u v w).trans
      (hh.trans (cuT (G.connection t) (x : V n) u v w).symm)
  dsimp only [b6O]
  rw [gFT F t x, gFT F' t x, hA, hR F, hR F']
theorem lOM {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {J J' : Set ℝ} (F : bY n (V n) J) (F' : bY n (V n) J') :
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI :=
      (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 n) (n := ∞)
    ∀ (p : (univ : Set (V n))) (t : ℝ) (x : V n),
      bP1 univ isOpen_univ qH qA qS
        (b6Q F) (b6Q F') p t x =
        b6O qH qA qS (F.connection t) (F'.connection t) x := by
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 n) (n := ∞)
  intro p t x
  exact (lOA univ isOpen_univ qH qA qS
    (b6Q F) (b6Q F') p t ⟨x, mem_univ x⟩).trans
      (wTV qH qA qS F F' t ⟨x, mem_univ x⟩)
theorem lON {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
    {J J' : Set ℝ} (F : bY n (V n) J) (F' : bY n (V n) J')
    {t : ℝ} (ht : t ∈ J ∩ J') :
    Qv (b6O qH qA qS (F.connection t) (F'.connection t)) := by
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V n))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 n) (n := ∞)
  let p : (univ : Set (V n)) := ⟨0, mem_univ 0⟩
  have hc := continuousOn_univ.mp (fVp univ isOpen_univ
    qH qA qS (b6Q F) (b6Q F') p ht)
  have heq := funext (lOM qH qA qS F F' p t)
  rwa [heq] at hc
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
theorem wQV
    {n dH dA dS : ℕ}
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (g0 : RiemannianMetric n U) (D0 : aO g0)
        (g1 : RiemannianMetric n U) (D1 : aO g1) (p : U) (x : V n), x ∈ U →
        let B0 := g0.c7 (extChartAt (𝓡 n) p).symm
        let B1 := g1.c7 (extChartAt (𝓡 n) p).symm
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
        (∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
        (∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
        ∀ (d : Fin dS × Fin n → ℝ) (H : FH n) (A : FA n) (S : FS n) (ε : ℝ), 0 < ε →
          (∑ alpha : Fin dA, 2 * qA A alpha *
            qA (gFP U hU qS
              g0 D0 g1 D1 p x d H A S) alpha) ≤
            ε * (∑ beta, d beta ^ 2) + (C / ε + C) *
              ((∑ j, qH H j ^ 2) + (∑ j, qA A j ^ 2) + (∑ j, qS S j ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := wTI qH qA qS ha M
  refine ⟨C, hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g0 D0 g1 D1 p x hx B0 B1 hj0 hj1 he0 he1 d H A S ε hε
  let J0 := ah6 3 (fun z : ℝ × V n => B0 z.2) (0, x)
  let J1 := ah6 3 (fun z : ℝ × V n => B1 z.2) (0, x)
  have hM : 0 ≤ M := (norm_nonneg (iteratedFDeriv ℝ 0 B0 x)).trans (hj0 0 (by omega))
  have hJ0 : ‖J0‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    exact hj0 j (by omega)
  have hJ1 : ‖J1‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    exact hj1 j (by omega)
  have hh := hbound J0 J1 hJ0 hJ1 he0 he1 d H A S ε hε
  dsimp only [J0, J1, B0, B1] at hh
  rw [wSR U hU qS
    g0 D0 g1 D1 p x hx] at hh
  exact hh
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
variable {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
  (qH : FH n ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA n ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS n ≃L[ℝ] Qa ℝ (Fin dS))
  {φ : V n → ℝ} (hφ : Qv φ) (hφc : HasCompactSupport φ)
  (hφU : tsupport φ ⊆ U)
include hφ hφc hφU
theorem lNL :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {t : ℝ}, t ∈ J ∩ J' → Integrable (fun x : V n => φ x ^ 2 *
        bP1 U hU qH qA qS F F' p t x) (volume : Measure (V n)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t ht
  have hwc : HasCompactSupport (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwU : tsupport (fun x => φ x ^ 2) ⊆ U := by
    simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ)).trans hφU
  exact ewo (μ := volume) hU (hφ.pow 2).continuousOn hwc hwU
    (fVp U hU qH qA qS F F' p ht)
theorem irO :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J') (p : U)
      {t : ℝ}, t ∈ J ∩ J' →
      let r := (extChartAt (𝓡 n) p).symm
      let H : V n → FH n := fun x => (F.metric t).inner (r x) - (F'.metric t).inner (r x)
      let A : V n → FA n := fun x => CovariantDerivative.difference
        (F.connection t).connection (F'.connection t).connection (r x)
      let S : V n → FS n := fun x => bcE (F.connection t) (r x) -
        bcE (F'.connection t) (r x)
      (∫ x, φ x ^ 2 * bP1 U hU qH qA qS F F' p t x) =
        (∑ i, ∫ x, (φ x * qH (H x) i) ^ 2) +
        (∑ i, ∫ x, (φ x * qA (A x) i) ^ 2) +
        (∑ i, ∫ x, (φ x * qS (S x) i) ^ 2) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  intro J J' F F' p t ht r H A S
  obtain ⟨hH, hA, hS⟩ := fVj U hU qH qA qS
    F F' (fun s x => bcE (F.connection s) x)
    (fun s x => bcE (F'.connection s) x)
    (fun s x u v w => cuT (F.connection s) x u v w)
    (fun s x u v w => cuT (F'.connection s) x u v w) p
  have sO : ContinuousOn (fun x : V n => (t, x)) U :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmap : MapsTo (fun x : V n => (t, x)) U ((J ∩ J') ×ˢ U) := fun _ hx => ⟨ht, hx⟩
  have hcH : ContinuousOn (fun x => qH (H x)) U := by
    intro x hx
    exact (hH.continuousOn (t, x) ⟨ht, hx⟩).comp (sO x hx) hmap
  have hcA : ContinuousOn (fun x => qA (A x)) U := by
    intro x hx
    exact (hA.continuousOn (t, x) ⟨ht, hx⟩).comp (sO x hx) hmap
  have hcS : ContinuousOn (fun x => qS (S x)) U := by
    intro x hx
    exact (hS.continuousOn (t, x) ⟨ht, hx⟩).comp (sO x hx) hmap
  have hwc : HasCompactSupport (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwU : tsupport (fun x => φ x ^ 2) ⊆ U := by
    simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ)).trans hφU
  have hi {d : ℕ} (f : V n → EuclideanSpace ℝ (Fin d)) (hf : ContinuousOn f U) :
      Integrable (fun x : V n => φ x ^ 2 * ∑ i, f x i ^ 2) (volume : Measure (V n)) := by
    apply ewo (μ := volume) hU (hφ.pow 2).continuousOn hwc hwU
    exact continuousOn_finsetSum _ (fun i _ =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
        hf).pow 2)
  have he {d : ℕ} (f : V n → EuclideanSpace ℝ (Fin d)) (hf : ContinuousOn f U) :
      (∫ x, φ x ^ 2 * ∑ i, f x i ^ 2) = ∑ i, ∫ x, (φ x * f x i) ^ 2 :=
    wQM Finset.univ hU hφ.continuousOn hφc hφU (fun i _ =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn hf)
  change (∫ x, φ x ^ 2 * ((∑ i, qH (H x) i ^ 2) +
    (∑ i, qA (A x) i ^ 2) + (∑ i, qS (S x) i ^ 2))) = _
  simp_rw [mul_add]
  have hadd := integral_add ((hi _ hcH).add (hi _ hcA)) (hi _ hcS)
  simp only [Pi.add_apply] at hadd
  rw [hadd,
    integral_add (hi _ hcH) (hi _ hcA), he _ hcH, he _ hcA, he _ hcS]
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qc E₃ M] [Qd (𝓡 3) ∞ M]
  [T3Space M] [Qg M] [Ql M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wNN
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) {K : Set C.limit.rS.carrier}
    (hK : IsCompact K) (eta : ℝ) (jh : 0 < eta) :
    letI := C.limit.carrier.topologicalSpace
    letI := C.limit.carrier.chartedSpace
    letI := C.limit.carrier.isManifold
    let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
      fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧ ∀ x ∈ K,
      let z := (C.embedding k).aaF 0 (h0 k) x
      let Q := (G).scalar (p (C.subsequence k))
      ‖((G).scalar z / Q,
          aje ((G).metric z.1) ((G).connection z.1) z.2 / Q ^ (3 / 2 : ℝ),
          (((G).connection z.1).laplacian ((G).connection z.1).aF z.2 +
            2 * ((G).connection z.1).z6 z.2) / Q ^ 2) -
        ((C.limit.flow.connection 0).aF x,
          aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) x,
          (C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF x +
            2 * (C.limit.flow.connection 0).z6 x)‖ < eta := by
  classical
  let := C.limit.carrier.topologicalSpace
  let := C.limit.carrier.chartedSpace
  let := C.limit.carrier.isManifold
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  let V (k : ℕ) (x : C.limit.rS.carrier) : ℝ × ℝ × ℝ :=
    let z := (C.embedding k).aaF 0 (h0 k) x
    let Q := (G).scalar (p (C.subsequence k))
    ((G).scalar z / Q,
      aje ((G).metric z.1) ((G).connection z.1) z.2 / Q ^ (3 / 2 : ℝ),
      (((G).connection z.1).laplacian ((G).connection z.1).aF z.2 +
        2 * ((G).connection z.1).z6 z.2) / Q ^ 2)
  let W (x : C.limit.rS.carrier) : ℝ × ℝ × ℝ :=
    ((C.limit.flow.connection 0).aF x,
      aje (C.limit.flow.metric 0) (C.limit.flow.connection 0) x,
      (C.limit.flow.connection 0).laplacian (C.limit.flow.connection 0).aF x +
        2 * (C.limit.flow.connection 0).z6 x)
  change ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧ ∀ x ∈ K, ‖V k x - W x‖ < eta
  have hlocal (q : C.limit.rS.carrier) :
      ∃ U : Set C.limit.rS.carrier, U ∈ 𝓝 q ∧
        ∀ᶠ k : ℕ in atTop, ∀ x ∈ U, ‖V k x - W x‖ < eta := by
    let c := extChartAt (𝓡 3) q
    obtain ⟨H, hH, hqH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) q) (mem_extChartAt_target (I := 𝓡 3) q)
    let U := c.source ∩ c ⁻¹' H
    have hU : U ∈ 𝓝 q := inter_mem
      (extChartAt_source_mem_nhds (I := 𝓡 3) q)
      ((continuousAt_extChartAt (I := 𝓡 3) q).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hqH))
    refine ⟨U, hU, ?_⟩
    filter_upwards [wNK
      R p mo aG4 C hJ q hH hHt eta jh] with k hk x hx
    have hcx : c.symm (c x) = x := c.left_inv hx.1
    have hsource := wNO (C.embedding k)
      (C.exhaustion.ak0 k) q (h0 k) (c x) ⟨hHt hx.2, hk.1 ⟨c x, hx.2, rfl⟩⟩
    have abE := (prK
      C.limit q 0 (c x) (hHt hx.2)).2
    have zL := hk.2 (c x) hx.2
    rw [hsource, abE] at zL
    change ‖V k (c.symm (c x)) - W (c.symm (c x))‖ < eta at zL
    rwa [hcx] at zL
  choose U hU hbound using hlocal
  obtain ⟨s, _, hcover⟩ := hK.elim_nhds_subcover U (fun q _ => hU q)
  obtain ⟨j, hj⟩ := C.aoZ hK
  filter_upwards [s.eventually_all.mpr (fun q _ => hbound q), eventually_ge_atTop j]
    with k hk hjk
  refine ⟨hj.trans (C.exhaustion.avu hjk), ?_⟩
  intro x hx
  obtain ⟨q, hqs, hxq⟩ : ∃ q ∈ s, x ∈ U q := by
    simpa only [mem_iUnion, exists_prop] using hcover hx
  exact hk q hqs x hxq
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
open aDt
theorem pwC
    {g : RiemannianMetric 3 cZ} (e : ahQ g)
    {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS 3 ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    (s : ℝ) (hs : -3 < s) {K : Set cZ} (hK : IsCompact K)
    (hKU : K ⊆ aoG e) :
    letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
      (I := 𝓡 3) (n := ∞)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY 3 cZ J) (F' : bY 3 cZ J')
      (p : aoG e) (t : ℝ) (x : cZ), x ∈ K →
      let jQq := bP1 (aoG e) (aj6 e)
        qH qA qS (bhG e F s hs) (bhG e F' s hs) p t x
      let lP0 := b6O qH qA qS
        (F.connection t) (F'.connection t) (amH e s x)
      jQq ≤ C * lP0 ∧ lP0 ≤ C * jQq := by
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  obtain ⟨M, hM, hnorm⟩ := wZm e s hs hK hKU
  obtain ⟨Df, hDf, yI⟩ := lOU qH qA qS
    (show 0 ≤ M by linarith)
  obtain ⟨Dr, hDr, ano⟩ := wUs qH qA qS
    (show 0 ≤ M by linarith)
  refine ⟨max Df Dr, hDf.trans (le_max_left _ _), ?_⟩
  intro J J' F F' p t x hx jQq lP0
  let xU : aoG e := ⟨x, hKU hx⟩
  let f : aoG e → cZ := fun y => amH e s y
  let hf := isP e hs
  let F0 := bhG e F s hs
  let F1 := bhG e F' s hs
  let L : V 3 →L[ℝ] V 3 := mfderiv (𝓡 3) (𝓡 3) (amH e s) x
  have hdf : mfderiv (𝓡 3) (𝓡 3) f xU = L :=
    lOW (aj6 e) (𝓡 3)
      (((dcW e hs x (hKU hx)).contMDiffAt
        ((aj6 e).mem_nhds (hKU hx))).mdifferentiableAt (by simp))
  have hLi : L.IsInvertible := fU6 e hs (hKU hx)
  obtain ⟨hL, lP1⟩ := hnorm x hx
  let H : FH 3 := (F0.metric t).inner xU - (F1.metric t).inner xU
  let H' : FH 3 := (F.metric t).inner (amH e s x) -
    (F'.metric t).inner (amH e s x)
  let A : FA 3 := CovariantDerivative.difference (F0.connection t).connection
    (F1.connection t).connection xU
  let A' : FA 3 := CovariantDerivative.difference (F.connection t).connection
    (F'.connection t).connection (amH e s x)
  let S : FS 3 := bcE (F0.connection t) xU -
    bcE (F1.connection t) xU
  let S' : FS 3 := bcE (F.connection t) (amH e s x) -
    bcE (F'.connection t) (amH e s x)
  have hH : ∀ u v, H u v = H' (L u) (L v) := by
    intro u v
    change ((bhG e F s hs).metric t).inner xU u v -
      ((bhG e F' s hs).metric t).inner xU u v = _
    rw [ewv e F s hs t xU, ewv e F' s hs t xU]
    rfl
  have hA : ∀ u v, A u v = L.inverse (A' (L u) (L v)) := by
    intro u v
    have hh := ptL (aoG e)
      (aj6 e) f hf F F' t xU u v
    erw [hdf] at hh
    exact hh
  have hR {I : Set ℝ} (G : bY 3 cZ I) (u v w : V 3) :
      bcE ((bhG e G s hs).connection t) xU u v w =
        L.inverse (bcE (G.connection t) (amH e s x)
          (L u) (L v) (L w)) := by
    have hh := ptN (aoG e)
      (aj6 e) f hf G t xU u v w
    erw [hdf] at hh
    exact (cuT ((bhG e G s hs).connection t) xU u v w).trans
      (hh.trans (congrArg L.inverse
        (cuT (G.connection t) (amH e s x)
          (L u) (L v) (L w)).symm))
  have hS : ∀ u v w, S u v w = L.inverse (S' (L u) (L v) (L w)) := by
    intro u v w
    change bcE (F0.connection t) xU u v w -
      bcE (F1.connection t) xU u v w =
        L.inverse (bcE (F.connection t) (amH e s x)
          (L u) (L v) (L w) - bcE (F'.connection t)
            (amH e s x) (L u) (L v) (L w))
    rw [hR F, hR F', map_sub]
  have hfwd := yI L hL lP1 H H' A A' S S' hH hA hS
  have hrev := ano L hLi hL lP1 H H' A A' S S' hH hA hS
  have hd : jQq = b6O qH qA qS
      (F0.connection t) (F1.connection t) xU :=
    lOA (aoG e) (aj6 e)
      qH qA qS F0 F1 p t xU
  rw [hd]
  constructor
  · exact hfwd.trans (mul_le_mul_of_nonneg_right (le_max_left Df Dr)
      (fVA qH qA qS (F.connection t) (F'.connection t)
        (amH e s x)))
  · exact hrev.trans (mul_le_mul_of_nonneg_right (le_max_right Df Dr)
      (fVA qH qA qS (F0.connection t) (F1.connection t) xU))
end PoincareMT.nD
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
private theorem pqs {f : E → E} {p : E}
    (hf : ContDiffAt ℝ ∞ f p) (v : E) :
    (fderiv ℝ (fun q => (f q, fderiv ℝ f q q)) p v).1 = fderiv ℝ f p v := by
  have hv : Qr ℝ (fun q => fderiv ℝ f q q) p :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_id).differentiableAt (by simp)
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.prodMk hv.hasFDerivAt).fderiv]
  rfl
namespace aZ3
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta R : ℝ}
  {Q : azy g₀ S g tip scale eta}
theorem wJq (D : aZ3 Q R)
    {p : E} (hp : p ∈ ball 0 R) (v : E) :
    (bXJ D.phase (p, v) 1).2.1 = fderiv ℝ D.aMl p v := by
  simp only [bXJ, phase, one_smul]
  exact pqs
    (D.fUT.contDiffAt (isOpen_ball.mem_nhds hp)) v
end aZ3
theorem wJr
    (g₀ : k5) (L : E ≃L[ℝ] E) (p v : E) :
    (bXJ (cuP g₀ L) (p, v) 1).2.1 =
      fderiv ℝ (bTQ g₀ L) p v := by
  simp only [bXJ, cuP, one_smul]
  exact pqs (iq1 g₀ L).contDiffAt v
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wJs
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {K : Set E} (hK : Qi K)
    (hKR : K ⊆ ball 0 (R / 2)) :
    Qx (fun n => (D n).aMl) (bTQ g₀ L) atTop K ∧
      Qx (fun n => fderiv ℝ (D n).aMl)
        (fderiv ℝ (bTQ g₀ L)) atTop K := by
  have aRK := wJt g₀ S g tip scale eta Q D
    jh L hL hK (isCompact_closedBall (0 : E) 1) hKR
  have feo : UniformContinuous (fun z : (E × E) × (E × E) => z.1.1) :=
    uniformContinuous_fst.comp uniformContinuous_fst
  have wJu : UniformContinuous (fun z : (E × E) × (E × E) => z.2.1) :=
    uniformContinuous_fst.comp uniformContinuous_snd
  have hvalue := ((feo.comp_tendstoUniformlyOn aRK).comp
    (fun p : E => ((p, (0 : E)), (1 : ℝ)))).mono
      (fun _ hp => ⟨⟨hp, by simp⟩, by simp⟩ : K ⊆
        (fun p : E => ((p, (0 : E)), (1 : ℝ))) ⁻¹'
          ((K ×ˢ closedBall 0 1) ×ˢ Icc (0 : ℝ) 1))
  have hdir := ((wJu.comp_tendstoUniformlyOn aRK).comp
    (fun z : E × E => (z, (1 : ℝ)))).mono
      (fun _ hz => ⟨hz, by simp⟩ : K ×ˢ closedBall (0 : E) 1 ⊆
        (fun z : E × E => (z, (1 : ℝ))) ⁻¹'
          ((K ×ˢ closedBall 0 1) ×ˢ Icc (0 : ℝ) 1))
  constructor
  · simpa only [Function.comp_def, bXJ, aZ3.phase,
      cuP, one_smul] using hvalue
  · apply TendstoUniformlyOn.wGN
    rw [Metric.tendstoUniformlyOn_iff] at hdir ⊢
    intro epsilon hepsilon
    filter_upwards [hdir epsilon hepsilon] with n hn
    intro z hz
    have hp : z.1 ∈ ball (0 : E) R :=
      (ball_subset_ball (by linarith [(D 0).radius_pos])) (hKR hz.1)
    simpa only [Function.comp_apply, (D n).wJq hp z.2,
      wJr g₀ L z.1 z.2] using hn z hz
theorem pqu
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {K : Set E} (hK : Qi K)
    (hKR : K ⊆ ball 0 (R / 2)) :
    Qx
      (fun n => fderiv ℝ (bPW g₀ L ∘ (D n).aMl))
      (fun _ => ContinuousLinearMap.id ℝ E) atTop K := by
  obtain ⟨hzero, hone⟩ :=
    wJs g₀ S g tip scale eta Q D jh L hL hK hKR
  have hder := poW hK isOpen_univ
    (fun x _ => ((iq1 g₀ L).of_le (by simp)).contDiffAt (x := x))
    ((fUU g₀ L).of_le (by simp)).contDiffOn
    (fun _ _ => mem_univ _)
    (Eventually.of_forall fun n x hx =>
      ((D n).fUT.contDiffAt (isOpen_ball.mem_nhds
        ((ball_subset_ball (by linarith [(D 0).radius_pos])) (hKR hx)))).differentiableAt (by simp))
    hzero hone
  have heq : bPW g₀ L ∘ bTQ g₀ L = id :=
    funext (lL9 g₀ L)
  have hid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
    funext fun _ => fderiv_id
  simpa only [heq, hid] using hder
theorem wJv
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) {K : Set E} (hK : Qi K) (hconv : Convex ℝ K)
    (hKR : K ⊆ ball 0 (R / 2)) :
    ∀ᶠ n in atTop, InjOn (D n).map K := by
  have hder := pqu
    g₀ S g tip scale eta Q D jh L hL hK hKR
  have hinj := TendstoUniformlyOn.wGY hconv
    (fun n x hx =>
      ((fUU g₀ L).differentiable (by simp) _).comp x
        (((D n).fUT.contDiffAt (isOpen_ball.mem_nhds
          ((ball_subset_ball (by linarith [(D 0).radius_pos])) (hKR hx)))).differentiableAt
            (by simp))) hder
  filter_upwards [hinj] with n hn
  intro x hx y hy hxy
  apply hn hx hy
  exact congrArg (fun z => bPW g₀ L ((Q n).inverse z)) hxy
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afbT :
    Qj (aaI.aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbU :
    Qp ℝ (aaI.aaT 3) :=
  ContinuousLinearMap.toNormedSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale B : ℝ} {U : Set C.carrier}
set_option maxHeartbeats 800000 in
theorem wKK
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 B) U) (hU : IsOpen U)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U)
    (r0 : ℝ) (hr0 : r0 ∈ Ico 0 B) :
    Qm ℝ ∞ (brf e f r0 hr0)
        (Ico origin (origin + B / scale) ×ˢ f.source) ∧
      ∀ t ∈ Ico origin (origin + B / scale), ∀ x ∈ f.source,
        HasDerivWithinAt (fun s => brf e f r0 hr0 (s, x))
          (aaI.a5C 3 (aaI.aax
            (fun y => brf e f r0 hr0 (t, y)) x))
          (Ico origin (origin + B / scale)) t := by
  let J := Ico origin (origin + B / scale)
  have hlocal (t : ℝ) (ht : t ∈ J) :
      ∃ K : Set ℝ, K ∈ 𝓝 t ∧ t ∈ K ∧
        Qm ℝ ∞ (brf e f r0 hr0) ((J ∩ K) ×ˢ f.source) ∧
        ∀ s ∈ J ∩ K, ∀ y ∈ f.source,
          HasDerivWithinAt (fun r => brf e f r0 hr0 (r, y))
            (aaI.a5C 3 (aaI.aax
              (fun z => brf e f r0 hr0 (s, z)) y)) (J ∩ K) s := by
    have hs := (pqP e B t).mpr ht
    simpa only [eTL e] using
      wKL P ab5 e hU f hmap r0 hr0 _ hs
  refine ⟨?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨K, hK, htK, hsmooth, _⟩ := hlocal t ht
    apply (hsmooth (t, x) ⟨⟨ht, htK⟩, hx⟩).mono_of_mem_nhdsWithin
    have hKn : {p : ℝ × E | p.1 ∈ K} ∈ 𝓝 (t, x) :=
      continuous_fst.continuousAt.preimage_mem_nhds hK
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hKn] with p hp hpK
    exact ⟨⟨hp.1, hpK⟩, hp.2⟩
  · intro t ht x hx
    obtain ⟨K, hK, htK, _, aoC⟩ := hlocal t ht
    apply (hasDerivWithinAt_inter hK).mp
    exact aoC t ⟨ht, htK⟩ x hx
theorem wKM
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 B) U) (hU : IsOpen U) (hB : 0 < B)
    (f : PartialDiffeomorph (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U) :
    ∃ G : bY 3 (⟨f.source, f.open_source⟩ : Opens E)
        (Ico origin (origin + B / scale)),
      ∀ t, ∀ (x : (⟨f.source, f.open_source⟩ : Opens E))
        (v w : Qe (𝓡 3) x),
        (G.metric t).inner x v w =
          brf e f 0 ⟨le_rfl, hB⟩ (t, x) v w := by
  have hzero : (0 : ℝ) ∈ Ico 0 B := ⟨le_rfl, hB⟩
  have htime : origin < origin + B / scale := by linarith [div_pos hB e.iO]
  obtain ⟨hsmooth, aoC⟩ := wKK P ab5 e hU f hmap 0 hzero
  exact wKN (⟨f.source, f.open_source⟩ : Opens E)
    ordConnected_Ico (Ico_infinite htime).nontrivial (brf e f 0 hzero)
    (wKO e f.open_source f.contMDiffOn
      (fun _ hx => hmap (f.map_source hx)) 0 hzero)
    (fun t x _ v w => wKP e f 0 hzero t x v w)
    (fun t _ hx v hv => wKQ e hU f hmap 0 hzero t hx v hv)
    hsmooth aoC
end PoincareMT.rH
end
section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wMe
    (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) :
    aCh (fun n p => (D n).phase (p, 0))
      (fun p => cuP g₀ L (p, 0)) atTop univ := by
  have hz : aCh (fun _ : ℕ => fun _ : E => (0 : E))
      (fun _ => 0) atTop univ :=
    aCh.constant isOpen_univ contDiffOn_const
  simpa only [aZ3.lME, lMF,
    ContinuousLinearEquiv.coe_coe] using
    hz.prodMk hL.wGR
theorem wMf
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) (j : ℕ) {K : Set E} (hK : Qi K)
    (hKR : K ⊆ ball 0 (R / 2)) :
    Qx
      (fun n (z : E × ℝ) => iteratedFDeriv ℝ j (fun p => (D n).phase (p, z.2)) z.1)
      (fun z : E × ℝ => iteratedFDeriv ℝ j
        (fun p => cuP g₀ L (p, z.2)) z.1) atTop (K ×ˢ Icc (0 : ℝ) 1) := by
  have hR := (D 0).radius_pos
  have cQ : ball (0 : E) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hsmul {p : E} {t : ℝ} (hp : p ∈ ball 0 (R / 2)) (ht : t ∈ Ioo (-2 : ℝ) 2) :
      t • p ∈ ball 0 R := by
    have hpR : ‖p‖ < R / 2 := by simpa only [mem_ball, dist_zero_right] using hp
    have htR : |t| < 2 := abs_lt.mpr ht
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖p‖ ≤ 2 * ‖p‖ := mul_le_mul_of_nonneg_right htR.le (norm_nonneg p)
      _ < 2 * (R / 2) := mul_lt_mul_of_pos_left hpR (by norm_num)
      _ = R := by ring
  apply wGq j
    (U := ball 0 (R / 2)) (I := Ioo (-2 : ℝ) 2) isOpen_ball isOpen_Ioo zero_le_one
    (by intro t ht; constructor <;> linarith [ht.1, ht.2]) hK hKR
    (lMH g₀ L).contDiffOn
  · exact Eventually.of_forall fun n => (D n).lMD.mono (fun _ hz => hsmul hz.1 hz.2)
  · exact Eventually.of_forall fun n p hp t ht =>
      (D n).pq6 (cQ hp) (hsmul hp ht)
  · exact Eventually.of_forall fun n p hp t ht => (D n).pq7 (hsmul hp ht)
  · exact fun p _ t _ => pq8 g₀ L p t
  · exact wLW g₀ S g tip scale eta Q jh
  · exact (wMe
      g₀ S g tip scale eta Q D L hL).mono isOpen_ball (subset_univ _)
theorem wJD
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap)) :
    aCh (fun n => (D n).aMl)
      (bTQ g₀ L) atTop (ball 0 (R / 2)) := by
  have cQ : ball (0 : E) (R / 2) ⊆ ball 0 R :=
    ball_subset_ball (by linarith [(D 0).radius_pos])
  have hs (n : ℕ) : Qm ℝ ∞ (fun p => (D n).phase (p, 1)) (ball 0 (R / 2)) :=
    (D n).lMD.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun p hp => by simpa only [mem_ofPred_eq, one_smul] using cQ hp)
  have zW : aCh (fun n p => (D n).phase (p, 1))
      (fun p => cuP g₀ L (p, 1)) atTop (ball 0 (R / 2)) := {
    isOpen := isOpen_ball
    smooth := ((lMH g₀ L).comp
      (contDiff_id.prodMk contDiff_const)).contDiffOn
    bMy K _ hK := Eventually.of_forall fun n x hx =>
      (hs n).contDiffAt (isOpen_ball.mem_nhds (hK hx))
    aX1 j K hK hKR := by
      have nQ := wMf
        g₀ S g tip scale eta Q D jh L hL j hK hKR
      exact (nQ.comp (fun p : E => (p, (1 : ℝ)))).mono (fun _ hp => ⟨hp, by simp⟩) }
  have r8 := zW.ev6 isOpen_univ
    (contDiff_fst (𝕜 := ℝ) (n := ∞)).contDiffOn (fun _ _ => mem_univ _)
  simpa only [Function.comp_def, aZ3.phase, cuP, one_smul]
    using r8
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ContinuousMap
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
theorem ppP
    {M : Type*} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {f : aZ → M} (hf : Qo (𝓡 2) (𝓡 3) ∞ f)
    (hmem : ∀ z, f z ∈ N.carrier) :
    Qo (𝓡 2) IC ∞ (N.dD ∘ f) :=
  fun z => (dEf N (hmem z)).comp z (hf z)
def ppQ
    {M : Type*} [Qb M] [Qc E M] [Qd (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {f : aZ → M} (hf : Qo (𝓡 2) (𝓡 3) ∞ f)
    (hmem : ∀ z, f z ∈ N.carrier) : C(aZ, aZ) :=
  ⟨fun z => (N.dD (f z)).1,
    (ppP N hf hmem).fst.continuous⟩
theorem wHZ {k : ℝ} (hk : 0 < k) :
    ∃ oB : ℝ, 0 < oB ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
        [IsManifold (𝓡 3) ∞ M] [T2Space M]
        {g : RiemannianMetric 3 M} (N : d9 g), N.epsilon ≤ oB →
      ∀ (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f)
        (hmem : ∀ z, f z ∈ N.carrier),
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) f z)) →
      (∀ z, ∀ u v : TangentSpace (𝓡 2) z,
        let Df := mfderiv (𝓡 2) (𝓡 3) f z
        let h := aZW N
        0 < h.inner (f z) (Df u) (Df u) * h.inner (f z) (Df v) (Df v) -
          (h.inner (f z) (Df u) (Df v)) ^ 2 →
          k < (cnj N).oH (f z) (Df u) (Df v)) →
      IsLocalHomeomorph (ppQ N hf hmem) := by
  obtain ⟨oB, aQs, hbound⟩ := wHW hk
  refine ⟨oB, aQs, ?_⟩
  intro M _ _ _ _ g N cQ f hf hmem ajq jG
  let H := N.dD ∘ f
  have hH : ContMDiff (𝓡 2) IC ∞ H := ppP N hf hmem
  apply Poincare.wHC hH.fst
  intro z
  let L0 : E2 →L[ℝ] E2 × ℝ := mfderiv (𝓡 2) IC H z
  let L : E2 →L[ℝ] E := aqK.symm.toContinuousLinearMap.comp L0
  have hz : (H z).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 (f z) (hmem z)).2
  have hzero := bmU N hz
  have jU := cSZ N (N.aa3 (f z) (hmem z))
  have kL : N.cO ∘ H = f := funext (fun w => bk7 N (hmem w))
  have hcomp : mfderiv (𝓡 2) (𝓡 3) f z =
      (mfderiv IC (𝓡 3) N.cO (H z)).comp L0 := by
    have h := mfderiv_comp z (jU.mdifferentiableAt (by simp))
      ((hH z).mdifferentiableAt (by simp))
    rw [kL] at h
    exact h
  have hL0 : Function.Injective L0 := by
    intro a c hac
    apply ajq z
    rw [hcomp]
    exact congrArg (mfderiv IC (𝓡 3) N.cO (H z)) hac
  have hL : Function.Injective L := aqK.symm.injective.comp hL0
  have r8 : mfderiv (𝓡 2) (𝓡 2) (fun w => (H w).1) z =
      aDs.comp L := by
    change mfderiv (𝓡 2) (𝓡 2) (Prod.fst ∘ H) z = _
    rw [mfderiv_comp z mdifferentiableAt_fst ((hH z).mdifferentiableAt (by simp)), mfderiv_fst]
    ext v
    change (L0 v).1 = (aqK (aqK.symm (L0 v))).1
    rw [aqK.apply_symm_apply]
  have hinj : Function.Injective (aDs.comp L) := by
    by_contra hP
    obtain ⟨⟨a, ha⟩, u, hu, hh, c, hc⟩ := wHQ L hL hP
    let lift := aku N (H z).1 (H z).2
    let A : E →L[ℝ] TangentSpace (𝓡 3) (f z) := mfderiv (𝓡 3) (𝓡 3) lift 0
    have hpoint : lift 0 = f z := by
      change aku N (H z).1 (H z).2 0 = f z
      rw [cJg]
      exact bk7 N (hmem z)
    have hA (v : E) : A v =
        mfderiv IC (𝓡 3) N.cO (H z) (aqK v) := by
      change mfderiv (𝓡 3) (𝓡 3) (aku N (H z).1 (H z).2) 0 v = _
      rw [dpN N (H z).1 (H z).2 hzero,
        dTs, map_zero,
        ← aVm (H z).1, gEU]
      rfl
    have hAL (v : E2) : A (L v) = mfderiv (𝓡 2) (𝓡 3) f z v := by
      rw [hA, hcomp]
      change mfderiv IC (𝓡 3) N.cO (H z)
        (aqK (aqK.symm (L0 v))) = _
      rw [aqK.apply_symm_apply]
      rfl
    have ha' : A (e 2) = mfderiv (𝓡 2) (𝓡 3) f z a := by rw [← ha]; exact hAL a
    have hc' : A u = mfderiv (𝓡 2) (𝓡 3) f z c := by rw [← hc]; exact hAL c
    have hax := hbound N cQ (H z) hz u hu hh
    change 0 < (aZW N).inner (lift 0) (A (e 2)) (A (e 2)) *
        (aZW N).inner (lift 0) (A u) (A u) -
          ((aZW N).inner (lift 0) (A (e 2)) (A u)) ^ 2 ∧
        |(cnj N).oH (lift 0) (A (e 2)) (A u)| < k at hax
    rw [hpoint, ha', hc'] at hax
    have hlo := jG z a c hax.1
    exact (not_lt_of_ge hlo.le) ((le_abs_self _).trans_lt hax.2)
  have aTm : Function.Injective (mfderiv (𝓡 2) (𝓡 2) (fun w => (H w).1) z) :=
    r8 ▸ hinj
  let wH0 : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) (fun w => (H w).1) z
  exact ⟨aTm,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := wH0.toLinearMap) rfl).mp aTm⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
noncomputable local instance ae9f : Qj (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9g : Qp ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9h : Qj (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance ae9i : Qp ℝ (afh 3) :=
  Prod.normedSpace
noncomputable def cbT (sigma : aZ → E)
    (z x : aZ) : E2 →L[ℝ] E :=
  fderiv ℝ (sigma ∘ (chartAt E2 z).symm) ((chartAt E2 z) x)
theorem wH6 {sigma : aZ → E}
    (oO : Qo (𝓡 2) (𝓡 3) ∞ sigma) (z : aZ)
    {x : aZ} (hx : x ∈ (chartAt E2 z).source) :
    ContinuousAt (cbT sigma z) x := by
  have hs : Qw ℝ ∞ (sigma ∘ (chartAt E2 z).symm) :=
    contMDiff_iff_contDiff.mp (oO.comp (M36.iqP z))
  exact ((hs.contDiffAt.fderiv_right (m := ∞) (by simp)).continuousAt).comp
    ((chartAt E2 z).continuousOn.continuousAt ((chartAt E2 z).open_source.mem_nhds hx))
def dpQ (sigma : aZ → E) (k : ℝ) :
    Set (aZ × afh 3) :=
  {p | ∃ z : aZ, p.1 ∈ (chartAt E2 z).source ∧
    p.2 ∈ cS1 k
      (cbT sigma z p.1 (b 0))
      (cbT sigma z p.1 (b 1))}
theorem wH7 {sigma : aZ → E}
    (oO : Qo (𝓡 2) (𝓡 3) ∞ sigma) (k : ℝ) :
    IsOpen (dpQ sigma k) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, J⟩ ⟨z, hx, hJ⟩
  have hD := (wH6 oO z hx).comp
    (continuousAt_fst (p := (x, J)))
  have hu := hD.clm_apply (continuousAt_const (y := b 0))
  have hv := hD.clm_apply (continuousAt_const (y := b 1))
  let G (p : aZ × afh 3) := bAU
    (cbT sigma z p.1 (b 0))
    (cbT sigma z p.1 (b 1)) p.2
  have hG : ContinuousAt G (x, J) := by
    dsimp [G, bAU]
    fun_prop
  have hR := lLP continuousAt_snd hJ.1 hu hv hu hv
  have aby : 0 < aY3 J
      (cbT sigma z x (b 0))
      (cbT sigma z x (b 1))
      (cbT sigma z x (b 0))
      (cbT sigma z x (b 1)) - k * G (x, J) :=
    sub_pos.mpr hJ.2.2
  filter_upwards [continuousAt_fst.eventually ((chartAt E2 z).open_source.mem_nhds hx),
    continuousAt_snd.eventually ((ebl 3).mem_nhds hJ.1),
    hG.eventually (lt_mem_nhds hJ.2.1),
    (hR.sub (continuousAt_const.mul hG)).eventually (lt_mem_nhds aby)]
      with p hp hI a99 a6x
  exact ⟨z, hp, hI, a99, sub_pos.mp a6x⟩
theorem wH8 {sigma : aZ → E}
    (oO : Qo (𝓡 2) (𝓡 3) ∞ sigma) (k : ℝ)
    {X : Type*} [Qb X] {K : Set X} (hK : Qi K)
    (J : X → aZ → afh 3)
    (hJ : Qu (fun p : X × aZ => J p.1 p.2) (K ×ˢ univ))
    (aby : ∀ t ∈ K, ∀ z, (z, J t z) ∈ dpQ sigma k) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ K, ∀ z, ∀ J' : afh 3,
      ‖J' - J t z‖ ≤ delta → (z, J') ∈ dpQ sigma k := by
  let L := (fun p : X × aZ => (p.2, J p.1 p.2)) '' (K ×ˢ univ)
  have hL : Qi L := (hK.prod isCompact_univ).image_of_continuousOn
    (continuousOn_snd.prodMk hJ)
  have hsub : L ⊆ dpQ sigma k := by
    rintro _ ⟨⟨t, z⟩, ht, rfl⟩
    exact aby t ht.1 z
  obtain ⟨delta, hdelta, lU⟩ :=
    hL.exists_cthickening_subset_open (wH7 oO k) hsub
  refine ⟨delta, hdelta, ?_⟩
  intro t ht z J' iJ
  apply lU
  apply Metric.mem_cthickening_of_dist_le (z, J') (z, J t z) delta L
    (show (z, J t z) ∈ L from ⟨(t, z), ⟨ht, mem_univ z⟩, rfl⟩)
  simpa only [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)] using iJ
theorem ppR {sigma : aZ → E}
    (oO : Qo (𝓡 2) (𝓡 3) ∞ sigma) (z : aZ)
    {x : aZ} (hx : x ∈ (chartAt E2 z).source) :
    cbT sigma z x =
      (mfderiv (𝓡 2) (𝓡 3) sigma x).comp
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 z).symm ((chartAt E2 z) x)) := by
  rw [cbT, ← mfderiv_eq_fderiv,
    mfderiv_comp _ ((oO _).mdifferentiableAt (by simp))
      (((M36.iqP z) _).mdifferentiableAt (by simp))]
  rw [(chartAt E2 z).left_inv hx]
theorem wHT {sigma : aZ → E}
    (oO : Qo (𝓡 2) (𝓡 3) ∞ sigma) (z : aZ)
    {x : aZ} (hx : x ∈ (chartAt E2 z).source)
    (v : Qe (𝓡 2) x) :
    mfderiv (𝓡 2) (𝓡 3) sigma x v ∈ Submodule.span ℝ
      ({cbT sigma z x (b 0),
        cbT sigma z x (b 1)} : Set E) := by
  have hi : (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 z).symm ((chartAt E2 z) x)).IsInvertible := by
    convert! isInvertible_mfderivWithin_extChartAt_symm
      (I := 𝓡 2) ((extChartAt (𝓡 2) z).map_source (by simpa using hx)) using 1
    simp
  obtain ⟨w, hw⟩ := hi.surjective v
  apply wHR
  refine ⟨w, ?_⟩
  rw [ppR oO z hx]
  change mfderiv (𝓡 2) (𝓡 3) sigma x
    (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 z).symm ((chartAt E2 z) x) w) = _
  rw [hw]
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qg M] [Ql M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tkr
    (D : aO g)
    (e : Qh E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V K : Set E} (hV : IsOpen V) (hVc : Qi (closure V))
    (hVs : closure V ⊆ e.source) (hK : Qi K) (hKV : K ⊆ V)
    (k m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set M} (S : Poincare.Manifold.auB n Ω),
      e '' V ⊆ Ω → ∀ {t : ℝ} (hat : a ≤ t), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m
        (fun z => aOk (av1 D S k t (ha.trans_le hat)) (e z)) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := tkt
    D e he hei hV hVc hVs hK hKV k m ha
  refine ⟨C, hC, ?_⟩
  intro Ω S hVΩ t hat x hx
  exact tko D S e he k m t (ha.trans_le hat)
    (hVs (subset_closure (hKV hx))) (hVΩ (mem_image_of_mem e (hKV hx))) hC.le
    (fun f => hbound S hVΩ hat f x hx)
theorem n8i
    (D : aO g)
    (e : Qh E M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {V K : Set E} (hV : IsOpen V) (hVc : Qi (closure V))
    (hVs : closure V ⊆ e.source) (hK : Qi K) (hKV : K ⊆ V)
    (k m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Set M} (S : Poincare.Manifold.auB n Ω),
      e '' V ⊆ Ω → ∀ {t : ℝ} (hat : a ≤ t), ∀ j ≤ m, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j
        (fun z => aOk (av1 D S k t (ha.trans_le hat)) (e z)) x‖ ≤ C := by
  choose C hC hbound using fun j : ℕ =>
    tkr D e he hei hV hVc hVs hK hKV k j ha
  refine ⟨1 + ∑ j ∈ Finset.range (m + 1), C j, ?_, ?_⟩
  · have hs : 0 ≤ ∑ j ∈ Finset.range (m + 1), C j :=
      Finset.sum_nonneg (fun j _ => (hC j).le)
    positivity
  · intro Ω S hVΩ t hat j hj x hx
    apply (hbound j S hVΩ hat x hx).trans
    exact (Finset.single_le_sum (fun i _ => (hC i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
        (le_add_of_nonneg_left zero_le_one)
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
open Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qg M] [Ql M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem tiL
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (φ : aep D Ω) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    EqOn ((D.laplacian)^[j] (fun x =>
      av1 D S 0 t ht (toDomainL2 D Ω (φ : aeI D Ω)) x - φ x))
      (fun x => (-1 : ℝ) ^ j *
        (av1 D S j t ht (toDomainL2 D Ω (φ : aeI D Ω)) x -
          ((aep.crN)^[j] φ) x)) Ω := by
  induction j with
  | zero => intro x hx; simp
  | succ j ih =>
    intro x hx
    rw [Function.iterate_succ_apply',
      D.aUf
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, S.isOpen.mem_nhds hx, ih⟩),
      D.beZ,
      fES D S.isOpen (fbT D S j t ht _)
        (((aep.crN)^[j] φ).smooth.contMDiffOn) hx,
      jmB D S j t ht _ x hx]
    change (-1 : ℝ)^j * (-av1 D S (j+1) t ht _ x -
      D.laplacian ((aep.crN)^[j] φ) x) =
      (-1 : ℝ)^(j+1) * (av1 D S (j+1) t ht _ x -
        ((aep.crN)^[j+1] φ) x)
    simp only [Function.iterate_succ_apply', aep.n7R, pow_succ]
    ring
theorem tiG
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (φ : aep D Ω) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    MemLp ((D.laplacian)^[j] (fun x =>
      av1 D S 0 t ht (toDomainL2 D Ω (φ : aeI D Ω)) x - φ x))
        2 (g.e6.restrict Ω) ∧
    (eLpNorm ((D.laplacian)^[j] (fun x =>
      av1 D S 0 t ht (toDomainL2 D Ω (φ : aeI D Ω)) x - φ x))
        2 (g.e6.restrict Ω)).toReal ≤
      t * (eLpNorm ((D.laplacian)^[j + 1] (φ : M → ℝ)) 2 g.e6).toReal := by
  let hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let ψ := (aep.crN)^[j] φ
  let f := toDomainL2 D Ω (φ : aeI D Ω)
  let w := toDomainL2 D Ω (ψ : aeI D Ω)
  let v := bEY D Ω hn S.isOpen S.isCompact_closure t.toNNReal w - w
  have tiM : (w : M → ℝ) =ᵐ[g.e6.restrict Ω] ψ := by
    apply (toDomainL2_ae (ψ : aeI D Ω)).trans
    rw [toL2_coe]
    exact ae_restrict_of_ae ψ.memLp.coeFn_toLp
  have hae : ((D.laplacian)^[j] (fun x => av1 D S 0 t ht f x - φ x))
      =ᵐ[g.e6.restrict Ω] (fun x => (-1 : ℝ)^j * v x) := by
    have an1 := eo1 D S j t ht f
    rw [tiK hn S.isOpen S.isCompact_closure
      φ j ht] at an1
    filter_upwards [ae_restrict_mem S.isOpen.measurableSet, an1, tiM,
      Lp.coeFn_sub (bEY D Ω hn S.isOpen S.isCompact_closure t.toNNReal w) w]
      with x hx tiN hφx hvx
    rw [tiL D S φ j ht hx]
    change (-1 : ℝ)^j * (av1 D S j t ht f x - ψ x) =
      (-1 : ℝ)^j * v x
    change v x = bEY D Ω hn S.isOpen S.isCompact_closure t.toNNReal w x - w x at hvx
    rw [tiN, hvx, hφx]
  refine ⟨(memLp_congr_ae hae).mpr ((Lp.memLp v).const_mul _), ?_⟩
  have heq : eLpNorm (fun x => (-1 : ℝ)^j * v x) 2 (g.e6.restrict Ω) =
      eLpNorm (v : M → ℝ) 2 (g.e6.restrict Ω) := by
    apply eLpNorm_congr_norm_ae
    filter_upwards [] with x
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [eLpNorm_congr_ae hae, heq, ← Lp.norm_def]
  have h := tiJ hn S.isOpen S.isCompact_closure ψ t.toNNReal
  rw [Real.coe_toNNReal _ ht.le] at h
  apply h.trans_eq
  congr 1
  rw [show ψ.crN = (aep.crN)^[j + 1] φ from
    (Function.iterate_succ_apply' _ _ _).symm,
    aep.tiI S.isOpen]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
theorem nVD [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) {T : ℝ} (hT : 2 ≤ T)
    (p8 : ∀ x, φ (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = φ x)
    (ai3 : ∀ b : M, ∀ x : aW, 0 < x 0 → φ x ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0)
    (hfinite : IntegrableOn (fun t => ∫ θ in 0..T,
      agl g φ (ahY t θ)) (Ioi 0)) :
    ∃ a C κ : ℝ, 0 < a ∧ 0 < C ∧ 0 < κ ∧ ∀ t ≥ a, ∀ θ : ℝ,
      agl g φ (ahY t θ) ≤ C * Real.exp (-κ * t) := by
  obtain ⟨k, e, he, _, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨a, κ, ha, hκ, avF⟩ :=
    sRc D he hi hφ hT p8 ai3 hfinite
  obtain ⟨C, hC, hp, _⟩ := nVB D hφ hT p8 ai3 hfinite
  obtain ⟨b, hb⟩ := eventually_atTop.mp hp
  let E := fun t => ∫ θ in 0..T, agl g φ (ahY t θ)
  let F := fun t => ∫ r in Ioi t, E r
  have hFn (s : ℝ) : 0 ≤ F s := by
    apply integral_nonneg
    intro r
    exact intervalIntegral.integral_nonneg (by linarith)
      (fun θ _ => ckr g φ _)
  have hFap := hFn (a + 1)
  refine ⟨max b (a + 3), C * (F (a + 1) + 1) * Real.exp (κ * (a + 2)), κ,
    lt_of_lt_of_le (by linarith) (le_max_right _ _), by positivity, hκ, ?_⟩
  intro t ht θ
  have ht' : a + 1 ≤ t - 1 := by linarith [le_max_right b (a + 3)]
  have hd := avF (a + 1) (by linarith) (t - 1) ht'
  change F (t - 1) ≤ F (a + 1) * Real.exp (-κ * (t - 1 - (a + 1))) at hd
  calc
    _ ≤ C * F (t - 1) := hb t ((le_max_left _ _).trans ht) θ
    _ ≤ C * ((F (a + 1) + 1) * Real.exp (-κ * (t - 1 - (a + 1)))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    _ = _ := by
      rw [show -κ * (t - 1 - (a + 1)) = κ * (a + 2) + -κ * t by ring, Real.exp_add]
      ring
private theorem sRj {k : ℕ}
    {u : aW → Qa ℝ (Fin k)} (hu : Qw ℝ ∞ u)
    {T a C κ : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hbound : ∀ t ≥ a, ∀ θ ∈ Icc 0 T, ∀ i : Fin 2,
      ‖be3 u i (ahY t θ)‖ ≤ C * Real.exp (-κ * t)) :
    ∃ z : Qa ℝ (Fin k), ∀ ε > 0, ∃ b : ℝ, ∀ t ≥ b, ∀ θ ∈ Icc 0 T,
      ‖u (ahY t θ) - z‖ < ε := by
  let f := fun t => u (ahY t 0)
  let f' := fun t => be3 u 0 (ahY t 0)
  have hd (t : ℝ) : Qz f (f' t) t :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (g9A t 0)
  have hc : Qv f' := (dxQ hu 0).continuous.comp
    (show Continuous (fun t => ahY t 0) by unfold ahY; fun_prop)
  have hi : IntegrableOn f' (Ioi a) := by
    apply ((exp_neg_integrableOn_Ioi a hκ).const_mul C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t ht.le 0 ⟨le_rfl, hT⟩ 0
  have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hd t) hi
  refine ⟨limUnder atTop f, ?_⟩
  intro ε hε
  have he : Tendsto (fun t : ℝ => (C * T) * Real.exp (-κ * t)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul (C * T)
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using hh
  have hb := hlim.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hb' := he.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hb.and hb')
  refine ⟨max a b, ?_⟩
  intro t ht θ hθ
  have hta := (le_max_left _ _).trans ht
  have htb := hb t ((le_max_right _ _).trans ht)
  have hdθ (r : ℝ) : Qz (fun s => u (ahY t s))
      (be3 u 1 (ahY t r)) r :=
    (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (gnj t r)
  have hangle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r (_ : r ∈ Icc 0 T) => (hdθ r).hasDerivWithinAt)
    (fun r hr => hbound t hta r hr 1) (convex_Icc (0 : ℝ) T) ⟨le_rfl, hT⟩ hθ
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ.1] at hangle
  have kMI : ‖u (ahY t θ) - f t‖ ≤
      (C * T) * Real.exp (-κ * t) := by
    exact (hangle.trans (mul_le_mul_of_nonneg_left hθ.2 (by positivity))).trans_eq (by ring)
  have hrad : ‖f t - limUnder atTop f‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using htb.1
  exact (norm_sub_le_norm_sub_add_norm_sub
    (u (ahY t θ)) (f t) (limUnder atTop f)).trans_lt
    (by linarith only [kMI, hrad, htb.2])
theorem sRk [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g)
    {φ : aW → M} (hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ φ) {T : ℝ} (hT : 2 ≤ T)
    (p8 : ∀ x, φ (x + T • EuclideanSpace.basisFun (Fin 2) ℝ 1) = φ x)
    (ai3 : ∀ b : M, ∀ x : aW, 0 < x 0 → φ x ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) x = 0)
    (hfinite : IntegrableOn (fun t => ∫ θ in 0..T,
      agl g φ (ahY t θ)) (Ioi 0)) :
    ∃ p : M, ∀ V ∈ 𝓝 p, ∀ᶠ t in atTop, ∀ θ ∈ Icc 0 T,
      φ (ahY t θ) ∈ V := by
  obtain ⟨k, e, he, hemb, _⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  obtain ⟨A, hA, j4⟩ := gmM g e (he.of_le (by simp))
  obtain ⟨a, C, κ, _, hC, hκ, avF⟩ :=
    nVD D hφ hT p8 ai3 hfinite
  have hU : ContDiff ℝ ∞ (e ∘ φ) := contMDiff_iff_contDiff.mp (he.comp hφ)
  have hbound (t : ℝ) (ht : a ≤ t) (θ : ℝ) (i : Fin 2) :
      ‖be3 (e ∘ φ) i (ahY t θ)‖ ≤
        Real.sqrt (A * C) * Real.exp (-(κ / 2) * t) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hh := (j4 φ (hφ.of_le (by simp)) (ahY t θ) i).trans
      (mul_le_mul_of_nonneg_left (avF t ht θ) hA)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hC.le),
      pow_two (Real.exp (-(κ / 2) * t)), ← Real.exp_add]
    rw [show -(κ / 2) * t + -(κ / 2) * t = -κ * t by ring]
    exact hh.trans_eq (by ring)
  obtain ⟨z, hz⟩ := sRj hU (by linarith : 0 ≤ T)
    (Real.sqrt_nonneg _) (half_pos hκ) (fun t ht θ _ i => hbound t ht θ i)
  have hlim : Tendsto (fun t => e (φ (ahY t 0))) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b, hb⟩ := hz ε hε
    exact eventually_atTop.mpr ⟨b, fun t ht => by
      simpa only [dist_eq_norm, Function.comp_def] using hb t ht 0 ⟨le_rfl, by linarith⟩⟩
  obtain ⟨p, hp⟩ := hemb.isClosed_range.mem_of_tendsto hlim
    (Eventually.of_forall fun t => mem_range_self (φ (ahY t 0)))
  refine ⟨p, ?_⟩
  intro V hV
  rw [hemb.isEmbedding.isInducing.nhds_eq_comap] at hV
  obtain ⟨W, hW, hWV⟩ := mem_comap.mp hV
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨b, hb⟩ := hz ε hε
  refine eventually_atTop.mpr ⟨b, fun t ht θ hθ => hWV (hεW ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, hp]
  exact hb t ht θ hθ
theorem sRl [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {φ : aW → M}
    (hφ : ContMDiffOn (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    (ai3 : ∀ b : M, ∀ z ∈ Metric.ball (0 : aW) 1 \ {0},
      φ z ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0)
    (hfinite : IntegrableOn (agl g φ) (Metric.ball (0 : aW) 1 \ {0})) :
    ∃ p : M, ContinuousOn (Function.update φ 0 p) (Metric.ball (0 : aW) 1) := by
  classical
  obtain ⟨p, hp⟩ := sRk D (jij hφ)
    (by linarith [Real.pi_gt_three] : 2 ≤ 2 * Real.pi)
    (fun x => congrArg φ (kMy x))
    (nVt g hφ ai3) (nVu g hφ hfinite)
  have hlim : Tendsto φ (𝓝[≠] (0 : aW)) (𝓝 p) := by
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hp V hV)
    let δ := Real.exp (-(max b 1 + 2))
    have hδ : 0 < δ := Real.exp_pos _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : aW) hδ),
      self_mem_nhdsWithin] with z hz hne
    have hn : ‖z‖ < δ := mem_ball_zero_iff.mp hz
    have hzn : z ≠ 0 := hne
    have hlog : Real.log ‖z‖ < -(max b 1 + 2) :=
      (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hzn)).mpr hn
    have ht : b ≤ -Real.log ‖z‖ - 2 := by linarith [le_max_left b 1]
    have hs : ‖z‖ ≤ Real.exp (-2) := hn.le.trans (Real.exp_le_exp.mpr (by
      linarith [le_max_right b 1]))
    obtain ⟨θ, hθ, he⟩ := nVv hzn hs
    have hh := hb (-Real.log ‖z‖ - 2) ht θ hθ
    change φ z ∈ V
    simpa only [Function.comp_def, he] using hh
  refine ⟨p, fun z hz => ?_⟩
  by_cases hne : z = 0
  · subst z
    exact (continuousAt_update_same.mpr hlim).continuousWithinAt
  · apply ((continuousAt_update_of_ne hne).mpr ?_).continuousWithinAt
    exact (hφ.contMDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
      ⟨hz, hne⟩)).continuousAt
theorem sRm [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {φ : aW → M}
    (hφ : ContMDiffOn (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    (ai3 : ∀ b : M, ∀ z ∈ Metric.ball (0 : aW) 1 \ {0},
      φ z ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0)
    (hfinite : IntegrableOn (agl g φ) (Metric.ball (0 : aW) 1 \ {0})) :
    ∃ r C κ : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧ 0 < κ ∧
      ∀ z ∈ Metric.ball (0 : aW) r \ {0},
        agl g φ z ≤ C * ‖z‖ ^ (κ - 2) := by
  obtain ⟨a, C, κ, ha, hC, hκ, avF⟩ :=
    nVD D (jij hφ)
      (by linarith [Real.pi_gt_three] : 2 ≤ 2 * Real.pi)
      (fun x => congrArg φ (kMy x))
      (nVt g hφ ai3) (nVu g hφ hfinite)
  refine ⟨Real.exp (-(a + 3)), C * Real.exp (2 * κ), κ, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith), by positivity, hκ, ?_⟩
  intro z hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  have hn : ‖z‖ < Real.exp (-(a + 3)) := mem_ball_zero_iff.mp hz.1
  have hlog := (Real.log_lt_iff_lt_exp hzn).mpr hn
  have ht : a ≤ -Real.log ‖z‖ - 2 := by linarith only [hlog]
  have hs : ‖z‖ ≤ Real.exp (-2) := hn.le.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨θ, _, he⟩ := nVv hz.2 hs
  have hE := nVs g hφ
    (x := ahY (-Real.log ‖z‖ - 2) θ)
    (by rw [c7P]; linarith only [ha, ht])
  rw [c7P, he,
    show -(-Real.log ‖z‖ - 2 + 2) = Real.log ‖z‖ by ring, Real.exp_log hzn] at hE
  have hd := avF (-Real.log ‖z‖ - 2) ht θ
  rw [hE] at hd
  have hexp : C * Real.exp (-κ * (-Real.log ‖z‖ - 2)) =
      (C * Real.exp (2 * κ)) * ‖z‖ ^ κ := by
    rw [Real.rpow_def_of_pos hzn,
      show -κ * (-Real.log ‖z‖ - 2) = 2 * κ + Real.log ‖z‖ * κ by ring,
      Real.exp_add]
    ring
  rw [hexp] at hd
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hzn)).mpr (by simpa only [mul_comm] using hd)
  exact hdiv.trans_eq (by rw [Real.rpow_sub hzn, Real.rpow_two]; ring)
private theorem sRn {k : ℕ}
    {u : aW → Qa ℝ (Fin k)} {B κ r : ℝ}
    (hB : 0 ≤ B) (hκ : 0 < κ)
    (hbound : ∀ z ∈ Metric.ball (0 : aW) r \ {0}, ∀ i : Fin 2,
      ‖fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 ≤
        B * ‖z‖ ^ (κ - 2)) :
    ∃ q : ℝ, 2 < q ∧ ∀ i : Fin 2,
      MemLp (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : aW) r)) := by
  let d := min κ 1
  let q := 2 + d / 2
  have hd : 0 < d := lt_min hκ zero_lt_one
  have hq : 2 < q := by dsimp only [q]; linarith only [hd]
  have hexp : -2 < (κ - 2) * (q / 2) := by
    have hdκ : d ≤ κ := min_le_left _ _
    have hmul : 0 ≤ κ * d := mul_nonneg hκ.le hd.le
    dsimp only [q]
    nlinarith only [hdκ, hd, hmul]
  refine ⟨q, hq, fun i => ?_⟩
  let V := fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hm : AEStronglyMeasurable V volume :=
    (measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable
  have hint : IntegrableOn (fun z => ‖V z‖ ^ q) (Metric.ball (0 : aW) r) := by
    apply integrableOn_ball_of_norm_le_rpow (C := B ^ (q / 2))
      (α := -((κ - 2) * (q / 2))) (by simp) (by simpa using neg_lt_neg hexp)
      ?_ ((Real.continuous_rpow_const (show 0 ≤ q by linarith only [hq])).comp_aestronglyMeasurable
        hm.norm)
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne (0 : aW))] with z hz hne
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
    have hh := Real.rpow_le_rpow (sq_nonneg ‖V z‖) (hbound z ⟨hz, hne⟩ i)
      (show 0 ≤ q / 2 by linarith only [hq])
    have he : (‖V z‖ ^ 2) ^ (q / 2) = ‖V z‖ ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    rw [he, Real.mul_rpow hB (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _)] at hh
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      neg_neg] using hh
  apply (integrable_norm_rpow_iff hm.restrict
    (ENNReal.ofReal_pos.mpr (by linarith only [hq])).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (show 0 ≤ q by linarith only [hq])]
  exact hint
theorem sRp [CompactSpace M] [T2Space M]
    {g : RiemannianMetric n M} (D : _root_.PoincareMT.aO g) {φ : aW → M}
    (hφ : ContMDiffOn (𝓡 2) (𝓡 n) ∞ φ (Metric.ball (0 : aW) 1 \ {0}))
    (ai3 : ∀ b : M, ∀ z ∈ Metric.ball (0 : aW) 1 \ {0},
      φ z ∈ (extChartAt (𝓡 n) b).source →
      let u := extChartAt (𝓡 n) b ∘ φ
      let Γ := abq.aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, ah8.aco Γ u
        (fun y => fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) z = 0)
    (hfinite : IntegrableOn (agl g φ) (Metric.ball (0 : aW) 1 \ {0})) :
    ∃ (p : M) (r q B κ : ℝ), 0 < r ∧ r < 1 ∧ 2 < q ∧ 0 < B ∧ 0 < κ ∧
      let ψ := Function.update φ 0 p
      let u := extChartAt (𝓡 n) p ∘ ψ
      ContinuousOn ψ (Metric.ball (0 : aW) 1) ∧
      MapsTo ψ (Metric.closedBall (0 : aW) r) (extChartAt (𝓡 n) p).source ∧
      ContinuousOn u (Metric.closedBall (0 : aW) r) ∧
      MemLp u (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : aW) r)) ∧
      (∀ i : Fin 2, MemLp
        (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : aW) r))) ∧
      ∀ z ∈ Metric.ball (0 : aW) r \ {0}, ∀ i : Fin 2,
        ‖fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 ≤
          B * ‖z‖ ^ (κ - 2) := by
  classical
  obtain ⟨p, hp⟩ := sRl D hφ ai3 hfinite
  obtain ⟨r₀, C, κ, hr₀, _, hC, hκ, aoK⟩ :=
    sRm D hφ ai3 hfinite
  let ψ := Function.update φ 0 p
  let u := extChartAt (𝓡 n) p ∘ ψ
  have hψ : ContinuousAt ψ 0 := hp.continuousAt (Metric.ball_mem_nhds _ zero_lt_one)
  have lC : ψ ⁻¹' (extChartAt (𝓡 n) p).source ∈ 𝓝 (0 : aW) :=
    hψ.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds
      (by simpa only [ψ, Function.update_self] using mem_extChartAt_source (I := 𝓡 n) p))
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp lC
  let r := min s (min r₀ 1) / 2
  have hr : 0 < r := half_pos (lt_min hs (lt_min hr₀ zero_lt_one))
  have hrs : r ≤ s := (half_le_self (le_of_lt (lt_min hs (lt_min hr₀ zero_lt_one)))).trans
    (min_le_left _ _)
  have hrr : r < r₀ := (half_lt_self (lt_min hs (lt_min hr₀ zero_lt_one))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 : r < 1 := (half_lt_self (lt_min hs (lt_min hr₀ zero_lt_one))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hmap : MapsTo ψ (Metric.closedBall (0 : aW) r)
      (extChartAt (𝓡 n) p).source :=
    fun _ hz => hsub (Metric.closedBall_subset_closedBall hrs hz)
  have huc : ContinuousOn u (Metric.closedBall (0 : aW) r) :=
    (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := p)).continuousOn.comp
      (hp.mono (Metric.closedBall_subset_ball hr1))
      (by simpa only [extChartAt_source] using hmap)
  let K := u '' Metric.closedBall (0 : aW) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn huc
  have hKt : K ⊆ (extChartAt (𝓡 n) p).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt (𝓡 n) p).map_source (hmap hz)
  obtain ⟨a, _, ha, _, _, _, d7⟩ := cOI g p hK hKt
  let B := 2 * C / a
  have hB : 0 < B := by positivity
  have hbound : ∀ z ∈ Metric.ball (0 : aW) r \ {0}, ∀ i : Fin 2,
      ‖fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 ≤
        B * ‖z‖ ^ (κ - 2) := by
    intro z hz i
    have hz1 : z ∈ Metric.ball (0 : aW) 1 \ {0} :=
      ⟨Metric.ball_subset_ball hr1.le hz.1, hz.2⟩
    have he : ψ =ᶠ[𝓝 z] φ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz.2] with y hy
      exact Function.update_of_ne hy p φ
    have hψs : ContMDiffAt (𝓡 2) (𝓡 n) ∞ ψ z :=
      (hφ.contMDiffAt
        ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz1)).congr_of_eventuallyEq he
    have hzK : u z ∈ K := mem_image_of_mem _ (Metric.ball_subset_closedBall hz.1)
    let G := g.c7 (extChartAt (𝓡 n) p).symm
    let v := fun j => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ j)
    have hnonneg (j : Fin 2) : 0 ≤ G (u z) (v j) (v j) :=
      (mul_nonneg ha.le (sq_nonneg _)).trans (d7 _ hzK _)
    have hsum : a * ‖v i‖ ^ 2 ≤ ∑ j : Fin 2, G (u z) (v j) (v j) :=
      (d7 _ hzK _).trans (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i))
    have zQ := enP g p
      (hψs.mdifferentiableAt (by simp)) (hmap (Metric.ball_subset_closedBall hz.1))
    rw [fEp g he] at zQ
    change agl g φ z = (1 / 2 : ℝ) * ∑ j : Fin 2, G (u z) (v j) (v j)
      at zQ
    have sRq := aoK z ⟨Metric.ball_subset_ball hrr.le hz.1, hz.2⟩
    have hb : a * ‖v i‖ ^ 2 ≤ 2 * C * ‖z‖ ^ (κ - 2) := by
      linarith only [hsum, zQ, sRq]
    have hd := (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hb)
    exact hd.trans_eq (by dsimp only [B]; ring)
  obtain ⟨q, hq, eIQ⟩ := sRn hB.le hκ hbound
  refine ⟨p, r, q, B, κ, hr, hr1, hq, hB, hκ, hp, hmap, huc, ?_, eIQ, hbound⟩
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : aW) r).bddAbove_image huc.norm
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : aW) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply MemLp.of_bound ((huc.mono Metric.ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) A
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact hA (mem_image_of_mem _ (Metric.ball_subset_closedBall hz))
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.q6
theorem sM3
    {E : Type*} [Qj E] [Qp ℝ E] [FiniteDimensional ℝ E]
    (f : ℕ → aW → E) (hf : ∀ j, Qw ℝ 1 (f j))
    (bVS : Equicontinuous (fun j z => (f j z, fderiv ℝ (f j) z)))
    (hbound : ∀ z, ∃ C : ℝ, ∀ j, ‖(f j z, fderiv ℝ (f j) z)‖ ≤ C) :
    ∃ (u : aW → E) (k : ℕ → ℕ), Qw ℝ 1 u ∧ StrictMono k ∧
      Qy (fun j => f (k j)) u atTop ∧
    Qy (fun j => fderiv ℝ (f (k j))) (fderiv ℝ u) atTop := by
  let : T2Space (UniformOnFun aW (E × (aW →L[ℝ] E))
      {K | Qi K}) := UniformOnFun.t2Space_of_covering (by
    apply eq_univ_iff_forall.mpr
    intro z
    exact mem_sUnion.mpr ⟨{z}, isCompact_singleton, mem_singleton z⟩)
  let J : ℕ → C(aW, E × (aW →L[ℝ] E)) := fun j =>
    ⟨fun z => (f j z, fderiv ℝ (f j) z),
      (hf j).continuous.prodMk ((hf j).continuous_fderiv (by norm_num))⟩
  have fEd : Equicontinuous (fun v : range J => (v.1 : aW → _)) := by
    have hJ : (fun v : range J => (fun z => J v.2.choose z)) =
        (fun v : range J => (v.1 : aW → _)) := by
      funext v z
      exact congrArg (fun w : C(aW, E × (aW →L[ℝ] E)) => w z)
        v.2.choose_spec
    rw [← hJ]
    exact bVS.comp fun v : range J => v.2.choose
  have hc : Qi (closure (range J)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ContinuousMap.toFun) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => fEd.equicontinuousOn K) (by
        intro K _ z _
        obtain ⟨C, hC⟩ := hbound z
        refine ⟨Metric.closedBall 0 C, isCompact_closedBall _ _, ?_⟩
        rintro _ ⟨j, rfl⟩
        simpa only [mem_closedBall_zero_iff, J, ContinuousMap.coe_mk] using hC j)
  obtain ⟨v, _, k, hk, hlim⟩ := hc.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  have ht := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  let u : aW → E := fun z => (v z).1
  let V : aW → aW →L[ℝ] E := fun z => (v z).2
  have hu : Qy (fun j => f (k j)) u atTop :=
    uniformContinuous_fst.comp_tendstoLocallyUniformly ht
  have hV : Qy (fun j => fderiv ℝ (f (k j))) V atTop :=
    uniformContinuous_snd.comp_tendstoLocallyUniformly ht
  have hdu (z) : HasFDerivAt u (V z) z :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      (tendstoLocallyUniformlyOn_univ.mpr hV)
      (fun j x _ => ((hf (k j)).differentiable_one x).hasFDerivAt)
      (fun x _ => hu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)) (mem_univ z)
  have hVu : V = fderiv ℝ u := funext fun z => (hdu z).fderiv.symm
  refine ⟨u, k, contDiff_one_iff_hasFDerivAt.mpr
    ⟨V, continuous_snd.comp v.continuous, hdu⟩, hk, hu, ?_⟩
  rwa [← hVu]
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Elliptic.Iteration
open Poincare.Analysis.Elliptic.aXR
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "L" => a3V (fun _ : Plane => (1 : Matrix (Fin 2) (Fin 2) ℝ))
  (fun _ : Fin 2 => fun _ : Plane => (0 : ℝ))
theorem nTp {O : Set Plane} {u v p q : Plane → ℝ} {i : Fin 2}
    (hw : aaK i p u O)
    (huv : u =ᵐ[volume.restrict O] v) (hpq : p =ᵐ[volume.restrict O] q) :
    aaK i q v O := by
  intro φ hφ hφc hφO
  calc
    _ = ∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      apply integral_congr_ae
      filter_upwards [huv] with x hx using congrArg
        (fun t => t * fderiv ℝ φ x (EuclideanSpace.single i 1)) hx.symm
    _ = -(∫ x in O, p x * φ x) := hw φ hφ hφc hφO
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hpq] with x hx using congrArg (fun t => t * φ x) hx
theorem dMO {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hu : Qm ℝ ∞ u O) (i : Fin 2) :
    Qm ℝ ∞ (aeK i u) O :=
  (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
theorem nTq {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hu : Qm ℝ ∞ u O) (hz : EqOn (L u) (fun _ => 0) O) (i : Fin 2) :
    EqOn (L (aeK i u)) (fun _ => 0) O := by
  intro x hx
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  let V := Metric.ball x (r / 2)
  have hV : IsOpen V := Metric.isOpen_ball
  have hxV : x ∈ V := Metric.mem_ball_self (half_pos hr)
  have hVc : Qi (closure V) := by
    simpa only [V, closure_ball x (half_pos hr).ne'] using isCompact_closedBall x (r / 2)
  have hVO : closure V ⊆ O := Metric.closure_ball_subset_closedBall.trans
    ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrO)
  obtain ⟨v, hv, hvu⟩ := kLc hO hVc hVO hu
  have ae3 : v =ᶠ[𝓝 x] u := by
    filter_upwards [hV.mem_nhds hxV] with y hy using hvu hy
  have hpartial : aeK i v =ᶠ[𝓝 x] aeK i u := by
    filter_upwards [ae3.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) hy
  have hLv : EqOn (L v) (L u) V := kLd
    (b := fun _ : Fin 2 => fun _ : Plane => (0 : ℝ)) hV (fun _ _ => rfl)
    (fun _ _ _ => rfl) hvu
  have bZW : L v =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact (hLv hy).trans (hz (hVO (subset_closure hy)))
  rw [← g8T _ _ hpartial,
    sKn hv i]
  change fderiv ℝ (L v) x (EuclideanSpace.single i 1) = 0
  rw [bZW.fderiv_eq]
  simp
theorem sKo {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hu : Qm ℝ ∞ u O) : Qm ℝ ∞ (L u) O := by
  have heq : L u = fun x => aeK 0 (aeK 0 u) x +
      aeK 1 (aeK 1 u) x := by
    ext x
    simp [a3V, Matrix.one_apply, Fin.sum_univ_two]
  rw [heq]
  exact (dMO hO (dMO hO hu 0) 0).add
    (dMO hO (dMO hO hu 1) 1)
private theorem nTr {O : Set Plane} (hO : IsOpen O)
    {f φ : Plane → ℝ} (hf : Qu f O) (hφ : Qw ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφO : tsupport φ ⊆ O) :
    IntegrableOn (fun x => f x * φ x) O := by
  have hcont : Qv (fun x => φ x * f x) :=
    (hφ.continuous.continuousOn.mul hf).continuous_of_tsupport_subset hO
      (tsupport_mul_subset_left.trans hφO)
  simpa only [mul_comm] using
    (hcont.integrable_of_hasCompactSupport hφc.mul_right).integrableOn (s := O)
theorem sKp {O : Set Plane} (hO : IsOpen O) {u : Plane → ℝ}
    (hu : Qm ℝ ∞ u O)
    (heq : ∀ φ : Plane → ℝ, Qw ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i : Fin 2, aeK i u x * aeK i φ x) = 0) :
    EqOn (L u) (fun _ => 0) O := by
  have hcont := (sKo hO hu).continuousOn
  have sKq : ∀ᵐ x ∂volume, x ∈ O → L u x = 0 := by
    apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hO.measurableSet)
    intro φ hφ hφc hφO
    have hp (i) := dMO hO hu i
    have hpp (i j) := dMO hO (hp i) j
    have hint (i) : IntegrableOn (fun x => aeK i u x * aeK i φ x) O :=
      nTr hO (hp i).continuousOn (aF7 hφ i)
        (eIl hφc i) ((eIm i φ).trans hφO)
    have hint' (i) : IntegrableOn
        (fun x => aeK i (aeK i u) x * φ x) O :=
      nTr hO (hpp i i).continuousOn hφ hφc hφO
    have he := heq φ hφ hφc hφO
    simp only [Fin.sum_univ_two] at he
    rw [integral_add (hint 0) (hint 1)] at he
    have hzero : ∀ x, x ∉ O → φ x • L u x = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφO ht)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have zF (x : Plane) : φ x • L u x =
        aeK 0 (aeK 0 u) x * φ x +
          aeK 1 (aeK 1 u) x * φ x := by
      simp [a3V, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul,
        mul_add, mul_comm]
    simp_rw [zF]
    rw [integral_add (hint' 0) (hint' 1)]
    have h0 := Poincare.Analysis.Elliptic.fDN hO (hp 0)
      (EuclideanSpace.single 0 1) hφ hφc hφO
    have h1 := Poincare.Analysis.Elliptic.fDN hO (hp 1)
      (EuclideanSpace.single 1 1) hφ hφc hφO
    change (∫ x in O, aeK 0 u x * aeK 0 φ x) =
      -(∫ x in O, aeK 0 (aeK 0 u) x * φ x) at h0
    change (∫ x in O, aeK 1 u x * aeK 1 φ x) =
      -(∫ x in O, aeK 1 (aeK 1 u) x * φ x) at h1
    linarith
  have hae : L u =ᵐ[volume.restrict O] fun _ => 0 :=
    (ae_restrict_iff' hO.measurableSet).mpr sKq
  exact Measure.eqOn_open_of_ae_eq hae hO hcont continuousOn_const
private theorem nTs {O V : Set Plane}
    (hV : IsOpen V) (hVc : Qi (closure V)) (hVO : closure V ⊆ O)
    {f : Plane → ℝ} (hf : Qu f O) : MemLp f 2 (volume.restrict V) := by
  have hfm : AEStronglyMeasurable f (volume.restrict V) :=
    (hf.mono (subset_closure.trans hVO)).aestronglyMeasurable hV.measurableSet
  apply (memLp_two_iff_integrable_sq hfm).mpr
  exact ((hf.mono hVO).pow 2).integrableOn_compact hVc |>.mono_set subset_closure
theorem sKr {O V : Set Plane}
    (hO : IsOpen O) (hV : IsOpen V) (hVc : Qi (closure V))
    (hVO : closure V ⊆ O) {u : Plane → ℝ} {p : Fin 2 → Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (p i) u O)
    (heq : bBZ O p (fun _ => 0)) :
    ∃ U : Plane → ℝ, Qm ℝ ∞ U O ∧ U =ᵐ[volume.restrict O] u ∧
      (∀ i, aeK i U =ᵐ[volume.restrict V] p i) ∧ EqOn (L U) (fun _ => 0) V := by
  obtain ⟨U, hU, hUu⟩ := Poincare.Analysis.Elliptic.jhb
    (by norm_num : 0 < 2) hO (fun _ : Plane => (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ => 0) u p (fun _ _ => contDiffOn_const) (fun _ _ => Matrix.PosDef.one)
    contDiffOn_const
    (fun _ _ hKO => hu.mono_measure (Measure.restrict_mono hKO le_rfl))
    (fun i _ _ hKO => (hp i).mono_measure (Measure.restrict_mono hKO le_rfl)) hw (by
      intro φ hφ hφc hφO
      simpa [Matrix.one_apply, aeK] using heq φ hφ hφc hφO)
  have hsub : V ⊆ O := subset_closure.trans hVO
  have sKs := hUu.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have oR (i : Fin 2) : aeK i U =ᵐ[volume.restrict V] p i := by
    have hwV := nTp ((hw i).restrict hV hsub) sKs.symm (Filter.EventuallyEq.rfl)
    have alR : aaK i (aeK i U) U V :=
      fun _ hφ hφc hφV => Poincare.Analysis.Elliptic.fDN
        hV (hU.mono hsub) (EuclideanSpace.single i 1) hφ hφc hφV
    exact aaK.ae_eq hV alR hwV
      ((nTs hV hVc hVO
        (dMO hO hU i).continuousOn).locallyIntegrable (by norm_num))
      (((hp i).mono_measure (Measure.restrict_mono hsub le_rfl)).locallyIntegrable (by norm_num))
  refine ⟨U, hU, hUu, oR, ?_⟩
  apply sKp hV (hU.mono hsub)
  intro φ hφ hφc hφV
  have he := ((heq.restrict hsub).kLe (fun i => (oR i).symm)) φ hφ hφc hφV
  simpa only [zero_mul, integral_zero, aeK] using he
theorem sKt {O V : Set Plane}
    (hO : IsOpen O) (hV : IsOpen V) (hVc : Qi (closure V))
    (hVO : closure V ⊆ O) {u : Plane → ℝ} {p : Fin 2 → Plane → ℝ}
    {H : Fin 2 → Fin 2 → Plane → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (p i) u O)
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict V))
    (hwH : ∀ i j, aaK j (H i j) (p i) V)
    (heq : bBZ O p (fun _ => 0)) :
    ∃ U : Plane → ℝ, Qm ℝ ∞ U O ∧ EqOn (L U) (fun _ => 0) V ∧
      ∀ i j, aeK j (aeK i U) =ᵐ[volume.restrict V] H i j := by
  obtain ⟨U, hU, _, oR, hzero⟩ := sKr hO hV hVc hVO hu hp hw heq
  refine ⟨U, hU, hzero, ?_⟩
  intro i j
  have sKu := nTp (hwH i j) (oR i).symm (Filter.EventuallyEq.rfl)
  have alR : aaK j (aeK j (aeK i U))
      (aeK i U) V :=
    fun _ hφ hφc hφV => Poincare.Analysis.Elliptic.fDN hV
      ((dMO hO hU i).mono (subset_closure.trans hVO))
      (EuclideanSpace.single j 1) hφ hφc hφV
  exact aaK.ae_eq hV alR sKu
    ((nTs hV hVc hVO
      (dMO hO (dMO hO hU i) j).continuousOn
        ).locallyIntegrable (by norm_num))
    ((hH i j).locallyIntegrable (by norm_num))
theorem sKl :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Plane → ℝ} {p : Fin 2 → Plane → ℝ}
      {H : Fin 2 → Fin 2 → Plane → ℝ},
      MemLp u 2 (volume.restrict (Metric.ball 0 1)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 1))) →
      (∀ i, aaK i (p i) u (Metric.ball 0 1)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 (1 / 2)))) →
      (∀ i j, aaK j (H i j) (p i) (Metric.ball 0 (1 / 2))) →
      bBZ (Metric.ball 0 1) p (fun _ => 0) →
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
        (∫ x in Metric.ball 0 r, ∑ i : Fin 2, ∑ j : Fin 2, H i j x ^ 2) ≤
          C * r ^ 2 * ∫ x in Metric.ball 0 (1 / 2),
            ∑ i : Fin 2, ∑ j : Fin 2, H i j x ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := sKv
  refine ⟨4 * C, by positivity, ?_⟩
  intro u p H hu hp hw hH hwH heq r hr hr1
  have hVc : Qi (closure (Metric.ball (0 : Plane) (1 / 2))) := by
    rw [closure_ball (0 : Plane) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact isCompact_closedBall (0 : Plane) (1 / 2 : ℝ)
  have hVO : closure (Metric.ball (0 : Plane) (1 / 2)) ⊆ Metric.ball 0 1 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨U, hU, hzero, cqT⟩ := sKt Metric.isOpen_ball Metric.isOpen_ball
    hVc hVO hu hp hw hH hwH heq
  have hUs : Qm ℝ ∞ U (Metric.ball 0 (1 / 2)) :=
    hU.mono (Metric.ball_subset_ball (by norm_num))
  have cQ : Metric.ball (0 : Plane) r ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by linarith)
  have xO (i j : Fin 2) :
      (∫ x in Metric.ball 0 r, H i j x ^ 2) ≤
        4 * C * r ^ 2 * ∫ x in Metric.ball 0 (1 / 2), H i j x ^ 2 := by
    have hps := dMO Metric.isOpen_ball hUs i
    have hph := nTq Metric.isOpen_ball hUs hzero i
    have sKw := dMO Metric.isOpen_ball hps j
    have sKx := nTq Metric.isOpen_ball hps hph j
    have hpm := (hH i j).ae_eq (cqT i j).symm
    have hb := hbound 0 (by norm_num : (0 : ℝ) < 1 / 2) hr (by linarith)
      sKw sKx hpm
    have hsq : (fun x => aeK j (aeK i U) x ^ 2)
        =ᵐ[volume.restrict (Metric.ball 0 (1 / 2))] fun x => H i j x ^ 2 := by
      filter_upwards [cqT i j] with x hx using congrArg (fun t : ℝ => t ^ 2) hx
    have sKy := hsq.filter_mono (ae_mono (Measure.restrict_mono cQ le_rfl))
    rw [integral_congr_ae sKy, integral_congr_ae hsq] at hb
    convert hb using 1
    ring
  have hi (i j : Fin 2) := (hH i j).integrable_sq
  have his (i j : Fin 2) :=
    ((hH i j).mono_measure (Measure.restrict_mono cQ le_rfl)).integrable_sq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => his i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j _ => his i j),
    integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => xO i j
end PoincareMT.q6
end
end
section
noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [MetricSpace M] [T3Space M] [Qk M]
  [Qc (Qa ℝ (Fin n)) M] [Qd (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem sEr
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    (q : M)
    (hpos : ∀ u v, g.inner q u u = 1 → g.inner q v v = 1 →
      g.inner q u v = 0 → 0 < D.oH q u v)
    (p : M) :
    ∃ r > 0, ∃ δ > 0, ∀ {ray : ℝ → M}, a3Q ray → ray 0 = p →
      ∀ {curve : ℝ → M} {a b : ℝ}, g.og curve (Icc a b) →
        (∀ t ∈ Icc a b, (g.edist (curve t) q).toReal ≤ r) →
        (∀ t ∈ Icc a b, g.inner (curve t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1) = 1) →
        ConcaveOn ℝ (Icc a b)
          (fun t => 1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aiH ray (curve t)) + δ * t ^ 2) := by
  obtain ⟨η, hη, hη1, L, _, r, hr, hsupport⟩ :=
    g.sEw
      D hcomplete hsec q hpos
  let B := dist p q + r
  let δ := Real.exp (-B) * η / 2
  have hδ : 0 < δ := div_pos (mul_pos (Real.exp_pos _) hη) (by norm_num)
  refine ⟨r, hr, δ, hδ, ?_⟩
  intro ray acX aUc curve a b aak hball oM
  have afe : Qu curve (Icc a b) := fun t ht =>
    (aak.contMDiffAt ht).continuousAt.continuousWithinAt
  have akM (T : ℝ) (hT : 0 ≤ T) (abo : L + dist p q ≤ T) :
      ConcaveOn ℝ (Icc a b)
        (fun t => 1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aQY ray T (curve t)) + δ * t ^ 2) := by
    have hTp : dist (ray T) p = T := by
      rw [← aUc, acX hT le_rfl, sub_zero, abs_of_nonneg hT]
    have acH : L ≤ (g.edist (ray T) q).toReal := by
      have hh := dist_triangle (ray T) q p
      rw [hTp, dist_comm q p] at hh
      rw [← hdist]
      linarith
    have hc : Qu (fun t => 1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aQY ray T (curve t)))
        (Icc a b) := by
      have hd : Qu (fun t => dist (ray T) (curve t) - T) (Icc a b) :=
        ((continuous_const.dist continuous_id).comp_continuousOn afe).sub continuousOn_const
      exact continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hd.neg)
    have hh : ConcaveOn ℝ (Icc a b)
        (fun t => (1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aQY ray T (curve t))) - (-δ) * t ^ 2) := by
      apply Poincare.Analysis.g7S hc
      intro t ht ε hε
      have aTf : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨U, f, hU, htU, hf, ayF, arJ, _, agQ⟩ :=
        hsupport (curve t) (hball t aTf) (ray T) acH
      let f₀ : M → ℝ := fun y => -T + f y
      let F : M → ℝ := fun y => 1 - Real.exp (-f₀ y)
      have hft : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (curve t) :=
        hf.contMDiffAt (hU.mem_nhds htU)
      have hf₀ : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₀ U := contMDiffOn_const.add hf
      have sEx : Qn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₀ (curve t) :=
        hf₀.contMDiffAt (hU.mem_nhds htU)
      have hF : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ F U := by
        intro y hy
        exact (contMDiffAt_const.sub
          ((Real.contDiff_exp.contMDiff.contMDiffAt).comp y
            ((hf₀.contMDiffAt (hU.mem_nhds hy)).neg))).contMDiffWithinAt
      have hu : ContDiffAt ℝ 2 (F ∘ curve) t :=
        (((hF.contMDiffAt (hU.mem_nhds htU)).comp t
          (Conjugate.Realization.aVh aak aTf)).contDiffAt).of_le
            (by decide)
      refine ⟨F ∘ curve, hu, ?_, ?_, ?_⟩
      · change 1 - Real.exp (-(-T + f (curve t))) =
          1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aQY ray T (curve t))
        rw [ayF, ← hdist]
        simp only [_root_.Poincare.Riemannian.ayY.aQY, sub_eq_add_neg, add_comm]
      · have iJ : ∀ᶠ s in 𝓝 t, curve s ∈ U :=
          (aak.contMDiffAt aTf).continuousAt.preimage_mem_nhds (hU.mem_nhds htU)
        filter_upwards [iJ] with s hs
        have hvalue : _root_.Poincare.Riemannian.ayY.aQY ray T (curve s) ≤ f₀ (curve s) := by
          have hm := arJ (curve s) hs
          rw [← hdist] at hm
          dsimp [_root_.Poincare.Riemannian.ayY.aQY, f₀]
          linarith
        exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hvalue)) 1
      · rw [(D.dMC hU hF aak aTf htU).deriv]
        let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1
        have hdf : mvfderiv (𝓡 n) f₀ (curve t) = mvfderiv (𝓡 n) f (curve t) := by
          dsimp only [f₀]
          rw [mvfderiv_fun_add mdifferentiableAt_const (hft.mdifferentiableAt (by simp)),
            mvfderiv_const, zero_add]
        have aDS : D.k8 f₀ (curve t) w w ≤
            -η * (g.inner (curve t) w w - (mvfderiv (𝓡 n) f₀ (curve t) w) ^ 2) := by
          rw [D.e82 hft, hdf]
          exact agQ w
        have hbound := D.sEy sEx w hη1 aDS
        have hw : g.inner (curve t) w w = 1 := oM t aTf
        rw [hw, mul_one] at hbound
        have hvalue : f₀ (curve t) ≤ B := by
          have htri := dist_triangle (ray T) p (curve t)
          rw [hTp] at htri
          have jgj := dist_triangle p q (curve t)
          have lZ : dist q (curve t) ≤ r := by
            rw [dist_comm, hdist]
            exact hball t aTf
          dsimp only [f₀, B]
          rw [ayF, ← hdist]
          linarith
        have he := Real.exp_le_exp.mpr (neg_le_neg hvalue)
        have abH := mul_le_mul_of_nonneg_right (neg_le_neg he) hη.le
        have o8 : -Real.exp (-B) * η = 2 * (-δ) := by dsimp only [δ]; ring
        apply hbound.trans
        exact abH.trans (by rw [o8]; linarith)
    simpa only [neg_mul, sub_neg_eq_add] using hh
  have abE (s : ℝ) : Tendsto
      (fun T => 1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aQY ray T (curve s)) + δ * s ^ 2) atTop
      (𝓝 (1 - Real.exp (-_root_.Poincare.Riemannian.ayY.aiH ray (curve s)) + δ * s ^ 2)) :=
    (tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp
      (_root_.Poincare.Riemannian.ayY.ckk acX (curve s)).neg)).add_const _
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy α β hα hβ hsum
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto ((abE x).const_mul α |>.add ((abE y).const_mul β))
    (abE (α * x + β * y))
  filter_upwards [eventually_ge_atTop (max 0 (L + dist p q))] with T hT
  have hh := (akM T ((le_max_left _ _).trans hT) ((le_max_right _ _).trans hT)).2
    hx hy hα hβ hsum
  simpa only [smul_eq_mul] using hh
end PoincareMT.RiemannianMetric
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
private theorem n4q
    {X Y : Type*} [Qb X] [Qb Y]
    (F : Qh X Y) {K : Set X} (hK : K ⊆ F.source) :
    interior (F '' K) = F '' interior K := by
  have himage : F '' K ⊆ F.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact F.map_source (hK hz)
  have hrel : F.IsImage K (F '' K) := by
    intro z hz
    constructor
    · rintro ⟨w, hw, heq⟩
      exact F.injOn (hK hw) hz heq ▸ hw
    · exact mem_image_of_mem F
  simpa only [inter_eq_right.mpr (interior_subset.trans hK),
    inter_eq_right.mpr (interior_subset.trans himage)] using hrel.interior.image_eq.symm
private theorem n4r
    {X Y : Type*} [Qb X] [Qb Y]
    (F : Qh X Y) {K : Set X} (hK : K ⊆ F.source)
    (l7 : closure (interior K) = K) {q : Y} (hq : q ∈ F '' K) :
    q ∈ closure (interior (F '' K)) := by
  rw [n4q F hK]
  have hsource : closure (interior K) ⊆ F.source := by rw [l7]; exact hK
  have h := (F.continuousOn.mono hsource).image_closure
  rw [l7] at h
  exact h hq
private theorem n4s
    {X Y : Type*} [Qb X] [Qb Y]
    (F : Qh X Y) {A B : Set X}
    (hA : A ⊆ F.source) (hB : B ⊆ F.source) (hdisjoint : Disjoint A (interior B)) :
    Disjoint (F '' A) (interior (F '' B)) := by
  rw [n4q F hB]
  apply disjoint_left.mpr
  rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
  have hab := F.injOn (hA ha) (hB (interior_subset hb)) (haz.trans hbz.symm)
  exact disjoint_left.mp hdisjoint (hab ▸ ha) hb
theorem n4t
    {A B : Set Plane} {q d : Plane} (l f g : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hf : Function.Surjective f)
    (hd : d ≠ 0) (hlq : l q = 0) (hfq : f q = 0)
    (hld : l.linear d = 0) (hfd : f.linear d = 0)
    (hA : ∀ᶠ z in 𝓝 q, z ∈ A ↔ l z ≤ 0)
    (hB : ∀ᶠ z in 𝓝 q, z ∈ B ↔ f z ≤ 0 ∧ g z ≤ 0)
    (l7 : q ∈ closure (interior B)) (hdisjoint : Disjoint A (interior B)) :
    (∃ c : ℝ, c < 0 ∧ l = c • f) ∧
      (∀ᶠ z in 𝓝 q, z ∈ A ↔ 0 ≤ f z) ∧
      ∀ᶠ z in 𝓝 q, z ∈ A ∪ B ↔ 0 ≤ f z ∨ g z ≤ 0 := by
  obtain ⟨c, hc, he⟩ := fFZ f l hf hl hd hfq hlq hfd hld
  have a9Y : c < 0 := by
    by_contra hn
    have hcpos : 0 < c := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hc)
    have hnot : ∀ᶠ z in 𝓝 q, z ∉ interior B := by
      filter_upwards [hA, hB] with z hzA hzB hz
      have hfz := ((hzB.mp (interior_subset hz)).1)
      have hlz : l z ≤ 0 := by
        rw [he]
        exact mul_nonpos_of_nonneg_of_nonpos hcpos.le hfz
      exact disjoint_left.mp hdisjoint (hzA.mpr hlz) hz
    exact (mem_closure_iff_frequently.mp l7) hnot
  have hcap : ∀ᶠ z in 𝓝 q, z ∈ A ↔ 0 ≤ f z := by
    filter_upwards [hA] with z hz
    rw [hz, he]
    change c * f z ≤ 0 ↔ 0 ≤ f z
    constructor <;> intro h <;> nlinarith
  refine ⟨⟨c, a9Y, he⟩, hcap, ?_⟩
  filter_upwards [hcap, hB] with z hzA hzB
  rw [mem_union, hzA, hzB]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · rcases le_total 0 (f z) with hfz | hfz
      · exact Or.inl hfz
      · exact Or.inr ⟨hfz, h⟩
namespace afO.aNz
variable {S : Type*} [Qb S] [T2Space S]
  [Qc Plane S] [Qd (𝓡 2) ∞ S]
  {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {a b trim : ℝ} {terminal : Bool}
  {G : D.aE6 e R (chartAt Plane (chart R)).symm a b}
  (E : D.aNz P region chart caps e R G terminal trim)
theorem n4u {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let q := chartAt Plane (chart R) (D.ahk e terminal trim) + r • E.direction
    ∃ l : Plane →ᵃ[ℝ] ℝ, Function.Surjective l ∧ l q = 0 ∧ l.linear E.direction = 0 ∧
      ∀ᶠ z in 𝓝 q,
        z ∈ chartAt Plane (chart R) '' ((caps (D.afi e terminal)).face E.ab0).carrier ↔
          l z ≤ 0 := by
  let v := decide (E.aZt = 1)
  let t := if v then 1 - r else r
  have ht : t ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [t]
    split <;> constructor <;> linarith [hr.1, hr.2]
  let C := caps (D.afi e terminal)
  have hpoint : chartAt Plane (chart R) (D.ahk e terminal trim) + r • E.direction =
      (1 - t) • C.aC0 E.ab0 (C.scale, 0) +
        t • C.aC0 E.ab0 (0, C.scale) := by
    rw [← E.gpf, E.direction_eq]
    exact C.jlI E.ab0 v r
  obtain ⟨l, hl, hlq, hld, hcap⟩ := C.n4v E.ab0 ht
  rw [← hpoint] at hlq hcap
  refine ⟨l, hl, hlq, ?_, ?_⟩
  · rw [E.direction_eq]
    unfold aeO.aqm.bsH
    split
    · have hrev : C.aC0 E.ab0 (C.scale, 0) -
          C.aC0 E.ab0 (0, C.scale) =
        -(C.aC0 E.ab0 (0, C.scale) -
          C.aC0 E.ab0 (C.scale, 0)) := by abel
      rw [hrev, map_neg, hld, neg_zero]
    · exact hld
  · simpa only [E.ab0_region] using hcap
end afO.aNz
namespace afO.aE6.azF
variable {S : Type*} [Qb S]
  [Qc Plane S] [Qd (𝓡 2) ∞ S]
  {D : afO (M := S)} {e : D.ajr} {R : D.regions}
  {C : Qh Plane S} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
theorem gpe (right : Bool) :
    Function.Surjective (B.aLQ right) := by
  apply (AffineMap.linear_surjective_iff _).mp
  apply LinearMap.surjective
  intro hz
  apply B.faces.taq right
  ext v
  have h := congrArg (fun L : Plane →ₗ[ℝ] ℝ => L (G.frame.symm (m8 v))) hz
  change (B.faces.cYX right).linear
    (m8.symm (G.frame (G.frame.symm (m8 v)))) = 0 at h
  simpa only [G.frame.apply_symm_apply, m8.symm_apply_apply,
    LinearMap.zero_apply] using h
theorem gpn : B.faces.carrier ⊆ C.target := by
  intro q hq
  exact (B.faces.dys hq).1.1
theorem jlw (right : Bool) :
    (B.aLQ right).linear
      (G.frame.symm (if right then (ub, wb) else (ua, wa))) = 0 := by
  rw [B.eJT, G.frame.apply_symm_apply]
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
theorem jlu (hab : a ≤ b) :
    let q := C.symm ((D.edge e.1 e.2).map a) + ra • G.frame.symm (ua, wa)
    B.aLQ false q = 0 ∧ B.aVv false q = 0 := by
  constructor
  · change B.faces.cYX false (m8.symm (G.frame _)) = 0
    rw [B.ho9 hab]
    exact B.faces.tat
  · change B.faces.crG B.faces.agr (m8.symm (G.frame _)) = 0
    rw [B.ho9 hab]
    exact B.faces.n4w B.faces.agr
theorem n3C (hab : a ≤ b) :
    let q := C.symm ((D.edge e.1 e.2).map b) + rb • G.frame.symm (ub, wb)
    B.aLQ true q = 0 ∧ B.aVv true q = 0 := by
  constructor
  · change B.faces.cYX true (m8.symm (G.frame _)) = 0
    rw [B.hp5 hab]
    exact B.faces.tav
  · change B.faces.crG B.faces.agp (m8.symm (G.frame _)) = 0
    rw [B.hp5 hab]
    have hi : B.faces.agp.succ = Fin.last B.faces.interface.count := by
      apply Fin.ext
      change B.faces.interface.count - 1 + 1 = B.faces.interface.count
      have hp := B.faces.interface.count_pos
      omega
    simpa only [hi, ajc.cPi] using
      B.faces.n4x B.faces.agp
end afO.aE6.azF
namespace afO.aGE.aPD
variable {S : Type*} [Qb S] [T2Space S]
  [Qc Plane S] [Qd (𝓡 2) ∞ S]
  {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
  {e : D.ajr} {R : D.regions} {cut : D.ajr → Bool → ℝ}
  {Q : D.aGE e R (chartAt Plane (chart R)).symm
    (cut e false) (1 - cut e true)}
  (L : D.aNz P region chart caps e R (Q.piece Q.asn) false (cut e false))
  (E : D.aNz P region chart caps e R (Q.piece Q.asR) true (cut e true))
  (K : Q.aPD L.direction E.direction)
  {δ r : ℝ}
theorem taw
    (B : (Q.piece Q.asn).azF (K.atz Q.asn) δ r r)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hdisjoint : Disjoint ((caps (D.afi e false)).face L.ab0).carrier
      (interior B.faces.carrier)) :
    ∀ᶠ z in 𝓝 (chartAt Plane (chart R) (D.ahk e false (cut e false)) + r • L.direction),
      z ∈ chartAt Plane (chart R) ''
        (((caps (D.afi e false)).face L.ab0).carrier ∪ B.faces.carrier) ↔
          0 ≤ B.aLQ false z ∨ B.aVv false z ≤ 0 := by
  obtain ⟨l, hl, hlq, hld, hcap⟩ := L.n4u hr
  have sW := B.n4y (Q.aAR Q.asn).le
  have hzero := B.jlu (Q.aAR Q.asn).le
  have hker := B.jlw false
  simp only [Prod.eta, Bool.false_eq_true, ↓reduceIte, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, Q.ceY, Q.aJ7, K.first] at sW hzero hker
  have kQY : ((caps (D.afi e false)).face L.ab0).carrier ⊆
      (chartAt Plane (chart R)).source := by
    rw [(caps _).aCZ L.ab0]
    rintro _ ⟨z, hz, rfl⟩
    have h := (caps _).eoP L.ab0
      (((caps _).coordinates L.ab0).map_source ((caps _).aVt L.ab0 hz))
    simpa only [L.ab0_region] using h
  have l7 := n4r (chartAt Plane (chart R))
    B.gpn B.faces.cPj
    ((sW.self_of_nhds).mpr ⟨hzero.1.le, hzero.2.le⟩)
  have hsep := n4s (chartAt Plane (chart R))
    kQY B.gpn hdisjoint
  have akj := n4t l
    (B.aLQ false) (B.aVv false) hl
    (B.gpe false) L.fF0 hlq hzero.1
    hld hker hcap sW l7 hsep
  filter_upwards [akj.2.2] with z hz
  simpa only [image_union] using hz
theorem tax
    (B : (Q.piece Q.asR).azF (K.atz Q.asR) δ r r)
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hdisjoint : Disjoint ((caps (D.afi e true)).face E.ab0).carrier
      (interior B.faces.carrier)) :
    ∀ᶠ z in 𝓝 (chartAt Plane (chart R) (D.ahk e true (cut e true)) + r • E.direction),
      z ∈ chartAt Plane (chart R) ''
        (((caps (D.afi e true)).face E.ab0).carrier ∪ B.faces.carrier) ↔
          0 ≤ B.aLQ true z ∨ B.aVv true z ≤ 0 := by
  obtain ⟨l, hl, hlq, hld, hcap⟩ := E.n4u hr
  have sW := B.n4z (Q.aAR Q.asR).le
  have hzero := B.n3C (Q.aAR Q.asR).le
  have hker := B.jlw true
  simp only [Prod.eta, ↓reduceIte, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.symm_symm, Q.b9r, Q.aId, K.last] at sW hzero hker
  have kQY : ((caps (D.afi e true)).face E.ab0).carrier ⊆
      (chartAt Plane (chart R)).source := by
    rw [(caps _).aCZ E.ab0]
    rintro _ ⟨z, hz, rfl⟩
    have h := (caps _).eoP E.ab0
      (((caps _).coordinates E.ab0).map_source ((caps _).aVt E.ab0 hz))
    simpa only [E.ab0_region] using h
  have l7 := n4r (chartAt Plane (chart R))
    B.gpn B.faces.cPj
    ((sW.self_of_nhds).mpr ⟨hzero.1.le, hzero.2.le⟩)
  have hsep := n4s (chartAt Plane (chart R))
    kQY B.gpn hdisjoint
  have akj := n4t l
    (B.aLQ true) (B.aVv true) hl
    (B.gpe true) E.fF0 hlq hzero.1
    hld hker hcap sW l7 hsep
  filter_upwards [akj.2.2] with z hz
  simpa only [image_union] using hz
end afO.aGE.aPD
namespace awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qc Plane S] [Qd (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem kQt (p : T.decomposition.vertices) (s : Bool × Bool)
    (a : T.decomposition.aoB) (i : Fin (T.graphs a).count) :
    Disjoint ((T.caps p).face s).carrier (interior (T.bands a i).faces.carrier) := by
  have hunion :
      (⋃ j : Fin (T.bands a i).faces.interface.count × Bool,
        T.a7z (.inr (.inl ⟨⟨a, i⟩, j⟩)) ''
          (T.refinement.mesh (.inr (.inl ⟨⟨a, i⟩, j⟩))).tobzA.support) =
        (T.bands a i).faces.carrier := by
    change (⋃ j, _) = ⋃ j, ((T.bands a i).faces.face j).carrier
    apply iUnion_congr
    intro j
    rw [(T.refinement.subdivision (.inr (.inl ⟨⟨a, i⟩, j⟩))).support]
    exact ((T.bands a i).faces.aLP j).symm
  apply disjoint_left.mpr
  intro q hq sW
  have hn := hoh
    T.refinement.mesh T.a7z T.refinement.face
    (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.bmb
    (fun j : Fin (T.bands a i).faces.interface.count × Bool =>
      (Sum.inr (Sum.inl ⟨⟨a, i⟩, j⟩) : T.Parent)) (.inl (p, s))
    (by intro j; simp) (hunion.symm ▸ sW)
  apply hn
  rw [(T.refinement.subdivision (.inl (p, s))).support]
  exact (T.caps p).aCZ s ▸ hq
theorem s98 (a : T.decomposition.aoB)
    (hr : T.length < 1) :
    let B := T.bands a (T.graphs a).asn
    ∀ᶠ z in 𝓝 (chartAt Plane (T.chart a.1.1 : S)
      (T.decomposition.ahk a.1.2 false (T.cut a.1.2 false)) +
        T.length • (T.aRS a).direction),
      z ∈ chartAt Plane (T.chart a.1.1 : S) ''
        (((T.caps (T.decomposition.afi a.1.2 false)).face (T.aRS a).ab0).carrier ∪
          B.faces.carrier) ↔
            0 ≤ B.aLQ false z ∨ B.aVv false z ≤ 0 := by
  exact (T.chains a).taw (T.aRS a) (T.aRT a)
    (T.bands a (T.graphs a).asn) ⟨T.length_pos, hr⟩
    (T.kQt _ _ _ _)
theorem s99 (a : T.decomposition.aoB)
    (hr : T.length < 1) :
    let B := T.bands a (T.graphs a).asR
    ∀ᶠ z in 𝓝 (chartAt Plane (T.chart a.1.1 : S)
      (T.decomposition.ahk a.1.2 true (T.cut a.1.2 true)) +
        T.length • (T.aRT a).direction),
      z ∈ chartAt Plane (T.chart a.1.1 : S) ''
        (((T.caps (T.decomposition.afi a.1.2 true)).face (T.aRT a).ab0).carrier ∪
          B.faces.carrier) ↔
            0 ≤ B.aLQ true z ∨ B.aVv true z ≤ 0 := by
  exact (T.chains a).tax (T.aRS a) (T.aRT a)
    (T.bands a (T.graphs a).asR) ⟨T.length_pos, hr⟩
    (T.kQt _ _ _ _)
end awe
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem kRy
    (b c : Ja (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1) :
    b.coord 2 = (b.coord 2 (c 2)) • c.coord 2 := by
  apply AffineMap.ext_on c.tot
  rintro z ⟨i, rfl⟩
  have hb0 : b.coord 2 (c 0) = 0 := by rw [← h0]; exact b.coord_apply_ne (by decide)
  have hb1 : b.coord 2 (c 1) = 0 := by rw [← h1]; exact b.coord_apply_ne (by decide)
  fin_cases i <;> simp [hb0, hb1, Fin.ext_iff]
theorem td6
    (b c : Ja (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1) :
    b.coord 2 (c 2) ≠ 0 := by
  intro hzero
  have h := congrArg (fun l : Plane →ᵃ[ℝ] ℝ => l (b 2))
    (kRy b c h0 h1)
  simp [hzero] at h
theorem td7
    (b c : Ja (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (kH : 0 < b.coord 2 (c 2)) :
    (interior (convexHull ℝ (range b)) ∩ interior (convexHull ℝ (range c))).Nonempty := by
  let q := AffineMap.lineMap (c 0) (c 1) (1 / 2 : ℝ)
  let path : ℝ → Plane := AffineMap.lineMap q (c 2)
  have hq (i : Fin 3) : c.coord i q = if i = 2 then 0 else 1 / 2 := by
    fin_cases i <;> norm_num [q, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring, AffineBasis.coord_apply, Fin.ext_iff]
  have hbq (i : Fin 3) : b.coord i q = if i = 2 then 0 else 1 / 2 := by
    fin_cases i <;> norm_num [q, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring, ← h0, ← h1, AffineBasis.coord_apply, Fin.ext_iff]
  have abf : Qv path := by
    change Continuous (fun t : ℝ => AffineMap.lineMap q (c 2) t)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hp0 : path 0 = q := AffineMap.lineMap_apply_zero _ _
  have gpL : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b.coord 0 (path t) :=
    ((continuous_barycentric_coord b 0).comp abf).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num [Function.comp_apply, hp0, hbq, Fin.ext_iff]))
  have c8y : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < b.coord 1 (path t) :=
    ((continuous_barycentric_coord b 1).comp abf).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num [Function.comp_apply, hp0, hbq, Fin.ext_iff]))
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds (by norm_num)
  have ae3 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ t < 1 ∧ 0 < b.coord 0 (path t) ∧ 0 < b.coord 1 (path t) := by
    filter_upwards [gpL.filter_mono nhdsWithin_le_nhds,
      c8y.filter_mono nhdsWithin_le_nhds,
      hlt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht0 ht1 bLf htpos
    exact ⟨htpos, bLf, ht0, ht1⟩
  obtain ⟨t, htpos, bLf, ht0, ht1⟩ := ae3.exists
  refine ⟨path t, ?_, ?_⟩
  · rw [b.interior_convexHull]
    intro i
    fin_cases i
    · exact ht0
    · exact ht1
    · simpa [path, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hbq]
        using mul_pos htpos kH
  · rw [c.interior_convexHull]
    intro i
    fin_cases i <;> simp only [path, AffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring, hq, AffineBasis.coord_apply] <;>
      norm_num [Fin.ext_iff] <;> linarith
theorem fGc
    (b c : Ja (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (hdisjoint : Disjoint (interior (convexHull ℝ (range b)))
      (interior (convexHull ℝ (range c)))) : b.coord 2 (c 2) < 0 := by
  have atw : b.coord 2 (c 2) ≤ 0 := by
    by_contra h
    obtain ⟨z, hzb, hzc⟩ := td7 b c h0 h1 (lt_of_not_ge h)
    exact disjoint_left.mp hdisjoint hzb hzc
  exact lt_of_le_of_ne atw (td6 b c h0 h1)
theorem td8
    (a b c : Ja (Fin 3) ℝ Plane)
    (hab0 : a 0 = b 0) (hab1 : a 1 = b 1)
    (hac0 : a 0 = c 0) (n6g : a 1 = c 1)
    (hab : Disjoint (interior (convexHull ℝ (range a)))
      (interior (convexHull ℝ (range b))))
    (hac : Disjoint (interior (convexHull ℝ (range a)))
      (interior (convexHull ℝ (range c))))
    (hbc : Disjoint (interior (convexHull ℝ (range b)))
      (interior (convexHull ℝ (range c)))) : False := by
  have h1 := fGc a b hab0 hab1 hab
  have h2 := fGc a c hac0 n6g hac
  have h3 := fGc b c (hab0.symm.trans hac0)
    (hab1.symm.trans n6g) hbc
  have heq := congrArg (fun l : Plane →ᵃ[ℝ] ℝ => l (c 2))
    (kRy a b hab0 hab1)
  change a.coord 2 (c 2) = a.coord 2 (b 2) * b.coord 2 (c 2) at heq
  nlinarith
theorem cYZ (M : vE) (t : M.Triangle)
    {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) :
    ∃ c : Ja (Fin 3) ℝ Plane,
      c 0 = M.position a ∧ c 1 = M.position b ∧
      range c = range (acE M t) := by
  obtain ⟨i, hi⟩ : M.position a ∈ range (acE M t) := by
    rw [aJD]
    exact ⟨a, ha, rfl⟩
  obtain ⟨j, hj⟩ : M.position b ∈ range (acE M t) := by
    rw [aJD]
    exact ⟨b, hb, rfl⟩
  have hij : i ≠ j := by
    intro heq
    exact hab (M.be9 (hi.symm.trans (heq ▸ hj)))
  have hperm : ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by
    have h : ∀ i j : Fin 3, i ≠ j → ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
    exact h i j hij
  obtain ⟨e, he0, he1⟩ := hperm
  refine ⟨(acE M t).reindex e.symm, ?_, ?_, ?_⟩
  · simpa only [AffineBasis.reindex_apply, Equiv.symm_symm, he0] using hi
  · simpa only [AffineBasis.reindex_apply, Equiv.symm_symm, he1] using hj
  · simp only [AffineBasis.coe_reindex, Equiv.symm_symm, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ]
theorem td9 (M : vE) (t u : M.Triangle)
    (htu : t ≠ u) {a b : M.Vertex} (hab : a ≠ b)
    (hat : a ∈ t.1) (hbt : b ∈ t.1) (hau : a ∈ u.1) (hbu : b ∈ u.1) :
    convexHull ℝ (range (acE M t)) ∩
      convexHull ℝ (range (acE M u)) =
        segment ℝ (M.position a) (M.position b) := by
  rw [aJD, aJD, M.b0j t.1 t.2 u.1 u.2]
  have hle : (t.1 ∩ u.1).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (M.bkc t.1 t.2).le
  have hne : (t.1 ∩ u.1).card ≠ 3 := by
    intro h
    have ht : t.1 ∩ u.1 = t.1 := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by rw [M.bkc t.1 t.2, h])
    have hu : t.1 ∩ u.1 = u.1 := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_right (by rw [M.bkc u.1 u.2, h])
    exact htu (Subtype.ext (ht.symm.trans hu))
  have hsub : ({a, b} : Finset M.Vertex) ⊆ t.1 ∩ u.1 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hat, hau⟩
    · exact Finset.mem_inter.mpr ⟨hbt, hbu⟩
  have heq : ({a, b} : Finset M.Vertex) = t.1 ∩ u.1 :=
    Finset.eq_of_subset_of_card_le hsub (by simp only [Finset.card_pair hab]; omega)
  rw [← heq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, convexHull_pair]
theorem fGf (M : vE) (t u : M.Triangle)
    (htu : t ≠ u) {a b : M.Vertex} (hab : a ≠ b)
    (hat : a ∈ t.1) (hbt : b ∈ t.1) (hau : a ∈ u.1) (hbu : b ∈ u.1) :
    Disjoint (interior (convexHull ℝ (range (acE M t))))
      (interior (convexHull ℝ (range (acE M u)))) := by
  apply disjoint_left.mpr
  intro z hzt hzu
  have hz : z ∈ convexHull ℝ (range (acE M t)) ∩
      convexHull ℝ (range (acE M u)) :=
    ⟨interior_subset hzt, interior_subset hzu⟩
  rw [td9 M t u htu hab hat hbt hau hbu,
    segment_eq_image_lineMap] at hz
  obtain ⟨r, _, rfl⟩ := hz
  obtain ⟨c, hc0, hc1, dyv⟩ := cYZ M t hat hbt hab
  rw [← dyv, c.interior_convexHull] at hzt
  have hpos := hzt 2
  norm_num [← hc0, ← hc1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    AffineBasis.coord_apply, Fin.ext_iff] at hpos
theorem kRs (M : vE) {a b : M.Vertex} (hab : a ≠ b) :
    (Finset.univ.filter fun t : M.Triangle => a ∈ t.1 ∧ b ∈ t.1).card ≤ 2 := by
  by_contra h
  obtain ⟨t, u, v, ht, hu, hv, htu, htv, huv⟩ :=
    Finset.two_lt_card_iff.mp (lt_of_not_ge h)
  have ht' := (Finset.mem_filter.mp ht).2
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  obtain ⟨bt, ht9, n6h, hrt⟩ := cYZ M t ht'.1 ht'.2 hab
  obtain ⟨bu, hu5, teb, hru⟩ := cYZ M u hu'.1 hu'.2 hab
  obtain ⟨bv, tec, tef, hrv⟩ := cYZ M v hv'.1 hv'.2 hab
  apply td8 bt bu bv
    (ht9.trans hu5.symm) (n6h.trans teb.symm)
    (ht9.trans tec.symm) (n6h.trans tef.symm)
  · rw [hrt, hru]
    exact fGf M t u htu hab ht'.1 ht'.2 hu'.1 hu'.2
  · rw [hrt, hrv]
    exact fGf M t v htv hab ht'.1 ht'.2 hv'.1 hv'.2
  · rw [hru, hrv]
    exact fGf M u v huv hab hu'.1 hu'.2 hv'.1 hv'.2
theorem teg (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (aEo : q ∈ interior M.tobzA.support) :
    (Finset.univ.filter fun u : M.Triangle =>
      q ∈ convexHull ℝ (range (acE M u))).card = 2 := by
  obtain ⟨a, _, b, _, hab, _, _, bkd⟩ :=
    n5R M f t hq
  have hle : (Finset.univ.filter fun u : M.Triangle =>
      q ∈ convexHull ℝ (range (acE M u))).card ≤ 2 := by
    simpa only [bkd] using kRs M hab
  obtain ⟨u, hut, hqu⟩ := tdE M f t hq aEo
  have hqt : q ∈ convexHull ℝ (range (acE M t)) :=
    ((finite_range _).isClosed_convexHull ℝ).frontier_subset
      (eJX M f t hq).1
  have hgt : 1 < (Finset.univ.filter fun u : M.Triangle =>
      q ∈ convexHull ℝ (range (acE M u))).card :=
    Finset.one_lt_card.mpr ⟨t, by simp [hqt], u, by simp [hqu], hut.symm⟩
  omega
theorem teh (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (aEo : q ∈ interior M.tobzA.support) :
    (Finset.univ.filter fun u : M.Triangle => q ∈ bmd M f u).card = 2 := by
  simp only [n5O M f t hq]
  exact teg M f t hq aEo
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem n5u
    (g : RiemannianMetric 2 S) (F : Qh Plane S)
    (M : vE) (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle) {q : Plane}
    (hq : q ∈ bmd M f t)
    (aEo : q ∈ interior M.tobzA.support)
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) :
    afF g F (M.aQn f) (F q) = 2 * Real.pi := by
  rw [n5T g F M f t hq hF hFi hM,
    teh M f t hq aEo]
  norm_num
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qd (𝓡 2) ∞ S]
theorem hq5
    (g : RiemannianMetric 2 S) (F : Qh Plane S)
    (b : Ja (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source) (i : Fin 3) :
    afF g F ((vE.single b b.ind).ac7 lines)
      (F (b i)) = au8 g F b i := by
  classical
  let t : (vE.single b b.ind).Triangle :=
    ⟨Finset.univ, Finset.mem_singleton_self _⟩
  have hpres := jl1 g F (vE.single b b.ind)
    lines hF hFi (by simpa only [vE.bH4] using hb)
    t i (Finset.mem_univ i)
  change afF g F ((vE.single b b.ind).ac7 lines)
    (F (b i)) = afF g F (vE.single b b.ind) (F (b i)) at hpres
  rw [hpres, n5Q]
  have hB : a9Z b b.ind = b := by ext k; rfl
  rw [hB]
  have hinj : Function.Injective (F ∘ b) := by
    intro j k hjk
    exact b.ind.injective (F.injOn
      (hb (subset_convexHull ℝ _ (mem_range_self j)))
      (hb (subset_convexHull ℝ _ (mem_range_self k))) hjk)
  have heq (j : Fin 3) : F (b j) = F (b i) ↔ j = i :=
    ⟨fun h => hinj h, fun h => h ▸ rfl⟩
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
namespace aeO.aqm
variable {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem tbO (g : RiemannianMetric 2 S)
    (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ i : Bool, ∑ j : Bool,
      afF g (B.coordinates (i, j))
        ((vE.single (afS B.iO)
          (afS B.iO).ind).ac7 (lines (i, j))) p) =
      2 * Real.pi := by
  have h (i : Bool × Bool) := hq5 g (B.coordinates i)
    (afS B.iO) (lines i)
    (B.bLd i) (B.cYR i) (B.aVt i) 0
  simp only [B.hoe] at h
  simp_rw [h]
  exact B.s7q g
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
open Set
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem tdo (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (t : M.Triangle)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    {x : M.anq f} (hx : x ∈ s) :
    (∃ v ∈ t.1, (x : Plane) = M.position v) ∨
      (x : Plane) ∈ bmd M f t := by
  unfold vE.bme at hs
  unfold bmd
  split_ifs at hs ⊢ with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.fGi] at hs
    obtain ⟨i, rfl⟩ := vE.jma _ hs hx
    fin_cases i
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · right; exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · let o := Classical.choice hn
    unfold vE.dk0 at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.fGi] at hr
    obtain ⟨i, rfl⟩ := vE.jma _ hr hy
    fin_cases i
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · right
      change auZ (-f) _ _ ∈ _
      rw [auZ.neg]
      exact List.mem_cons_self
    · right
      change auZ (-f) _ _ ∈ _
      rw [auZ.neg]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · let o := Classical.choice hep
    rw [M.fGj] at hs
    obtain ⟨i, rfl⟩ := vE.jmb _ hs hx
    fin_cases i
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · right; exact List.mem_singleton_self _
  · let o := Classical.choice hen
    unfold vE.dk1 at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.fGj] at hr
    obtain ⟨i, rfl⟩ := vE.jmb _ hr hy
    fin_cases i
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · exact Or.inl ⟨_, M.bbU t _, rfl⟩
    · right
      change auZ (-f) _ _ ∈ _
      rw [auZ.neg]
      exact List.mem_singleton_self _
  · unfold vE.c8w at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have hr : r = Finset.univ := Finset.mem_singleton.mp hr
    subst r
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Or.inl ⟨_, M.bbU t i, rfl⟩
theorem kRh (M : vE)
    (f : Plane →ᵃ[ℝ] ℝ) (u : (M.aQn f).Triangle)
    (x : (M.aQn f).Vertex) (hx : x ∈ u.1) :
    ∃ t : M.Triangle,
      (∃ v ∈ t.1, (M.aQn f).position x = M.position v) ∨
        (M.aQn f).position x ∈ bmd M f t := by
  obtain ⟨t, ht⟩ := M.dkY f |>.mp u.2
  exact ⟨t, tdo M f t ht hx⟩
end PoincareMT.Topology.Surface
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem qxS
    {v : E3} (hv : ‖v‖ = 1) (b w : Real) (hw : 0 < w)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (Q : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y) :
    ∃ p ∈ Q.symm '' (agE hv b w hw.ne' A '' ah3 v),
      inner Real v p = b + w ∧
      (Hemisphere.Plane v).orthogonalProjectionOnto (Q p) = A 0 := by
  let z := Reverse.eAx hv A (0, b + w)
  have hz : z ∈ agE hv b w hw.ne' A '' ah3 v :=
    (Reverse.zPn hv b w hw.ne' A 0 (by simp) (b + w)).mpr rfl
  refine ⟨Q.symm z, mem_image_of_mem Q.symm hz, ?_, ?_⟩
  · rw [← hQ (Q.symm z), Q.apply_symm_apply]
    exact Reverse.zPo hv A (0, b + w)
  · rw [Q.apply_symm_apply]
    exact Reverse.zPp hv A (0, b + w)
theorem zPq
    {v : E3} (hv : ‖v‖ = 1) (b u w : Real) (hu : 0 < u) (hw : 0 < w)
    (A₁ A₂ : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (B₁ B₂ N₁ N₂ Q : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    (hN₁ : EqOn N₁ Q {y | b ≤ inner Real v y})
    (hN₂ : EqOn N₂ Q {y | b ≤ inner Real v y})
    (hΔ₁ : Q.symm '' (agE hv b u hu.ne' A₁ '' ah3 v) ⊆
      B₁ '' sphere (0 : E3) 1)
    (hΔ₂ : Q.symm '' (agE hv b w hw.ne' A₂ '' ah3 v) ⊆
      B₂ '' sphere (0 : E3) 1)
    (hp₁ : ∀ y ∈ (B₁.trans N₁) '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A₁ '' closedBall 0 1)
    (hp₂ : ∀ y ∈ (B₂.trans N₂) '' sphere (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A₂ '' closedBall 0 1)
    (fq : Disjoint (B₁ '' sphere (0 : E3) 1) (B₂ '' sphere (0 : E3) 1))
    (apm : Disjoint (A₁ '' closedBall (0 : Hemisphere.Plane v) 1) (A₂ '' closedBall 0 1)) :
    Disjoint (B₁ '' closedBall (0 : E3) 1) (B₂ '' closedBall (0 : E3) 1) := by
  obtain ⟨p, hp, hph, hpp⟩ := qxS hv b u hu A₁ Q hQ
  obtain ⟨q, hq, hqh, hqp⟩ := qxS hv b w hw A₂ Q hQ
  refine zGC B₁.toHomeomorph B₂.toHomeomorph
    fq (hΔ₁ hp) ?_ (hΔ₂ hq) ?_
  · intro hmem
    have r8 := qxT A₂ B₂ N₂ Q hN₂ hp₂ hmem
      (by rw [hph]; linarith)
    rw [hpp] at r8
    exact disjoint_left.mp apm (mem_image_of_mem A₁ (by simp)) r8
  · intro hmem
    have r8 := qxT A₁ B₁ N₁ Q hN₁ hp₁ hmem
      (by rw [hqh]; linarith)
    rw [hqp] at r8
    exact disjoint_left.mp apm r8 (mem_image_of_mem A₂ (by simp))
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
open Reverse
theorem zNq
    (B L : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (ake : L '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1)
    (g : E2 → E3) (hg : Qw Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    {C : Set E3} (hC : IsClosed C)
    (hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆
      g '' closedBall (0 : E2) 1) :
    ∃ (K W : Set E3), Qi K ∧ K ⊆ Cᶜ ∧ IsOpen W ∧
      C ∪ (g '' closedBall (0 : E2) 1) ⊆ W ∧
      ∃ F : Qs (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, F y = y) ∧ (∀ y ∈ W, F y = y) ∧
        F '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 ∧
        F '' ((B '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1)) =
          (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  obtain ⟨p, hp, _⟩ := hB (mem_image_of_mem g (mem_closedBall_self hrpos.le))
  obtain ⟨D, hDB, aUU⟩ := mu2
    B L g hg hgi hgd hrpos hB hL ⟨p, hp⟩
  obtain ⟨K, hK, hKC, j7T, F, arE, hFB⟩ :=
    qwN B D (hDB ▸ ake) g hg hgi hgd hr hB
      aUU hC.isOpen_compl (fun y hy hyC => hy.2 (hBC ⟨hy.1, hyC⟩)) ⟨p, hp⟩
  have hFL : F '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 :=
    hFB.trans hDB
  refine ⟨K, Kᶜ, hK, hKC, hK.isClosed.isOpen_compl, ?_, F, arE,
    (fun y hy => arE y hy), hFL, ?_⟩
  · rintro y (hy | hy) hyK
    · exact hKC hyK hy
    · exact disjoint_left.mp j7T hyK hy
  · have hFD : F '' (g '' ball (0 : E2) 1) = g '' ball (0 : E2) 1 := by
      calc
        _ = id '' (g '' ball (0 : E2) 1) := image_congr (fun y hy =>
          arE y (fun hyK => disjoint_left.mp j7T hyK
            (image_mono ball_subset_closedBall hy)))
        _ = _ := image_id _
    calc
      F '' ((B '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1)) =
          (F '' (B '' sphere (0 : E3) 1)) \ (F '' (g '' ball (0 : E2) 1)) :=
        image_sdiff F.injective _ _
      _ = (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
        rw [iI1 F B L hFL, hFD]
theorem zNr
    (B L : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : Qw Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    {V C : Set E3} (hV : IsOpen V) (hCV : g '' closedBall (0 : E2) r ⊆ V)
    (kH : (L '' closedBall (0 : E3) 1) ∩ V ⊆ B '' closedBall (0 : E3) 1)
    (hC : IsClosed C)
    (hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1)
    (hLC : (L '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1) :
    ∃ (K W : Set E3), Qi K ∧ K ⊆ Cᶜ ∧ IsOpen W ∧
      C ∪ (g '' closedBall (0 : E2) 1) ⊆ W ∧
      ∃ G : Qs (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, G y = y) ∧ (∀ y ∈ W, G y = y) ∧
        G '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 ∧
        G '' ((B '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1)) =
          (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  have cQ : g '' closedBall (0 : E2) 1 ⊆ g '' closedBall (0 : E2) r :=
    image_mono (closedBall_subset_closedBall hr.le)
  obtain ⟨p, hp, _⟩ := hL (mem_image_of_mem g (mem_closedBall_self hrpos.le))
  obtain ⟨m, hmi, hml, _, cou⟩ :=
    frs L g hg hgi hgd hrpos hL ⟨p, hp⟩
  obtain ⟨J, hJ, hJC, j7U, H, auH, fPf⟩ :=
    Rounding.qwO L m hmi hml V Cᶜ hV
      hC.isOpen_compl (cou.symm ▸ hCV) (by
        rw [cou]
        exact fun y hy hyC => hy.2 (cQ (hLC ⟨hy.1, hyC⟩)))
  have a5X : Disjoint J (g '' closedBall (0 : E2) r) := cou ▸ j7U
  have dso (y : E3) (hy : y ∈ g '' closedBall (0 : E2) r) : H y = y :=
    auH y (fun hyJ => disjoint_left.mp a5X hyJ hy)
  let L' := L.trans H
  have qwP : L' '' closedBall (0 : E3) 1 = H '' (L '' closedBall (0 : E3) 1) :=
    image_comp H L _
  have ake : L' '' closedBall (0 : E3) 1 ⊆ B '' closedBall (0 : E3) 1 := by
    rw [qwP]
    exact fPf.trans kH
  have zNs : g '' closedBall (0 : E2) r ⊆ L' '' sphere (0 : E3) 1 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hL hy
    refine ⟨x, hx, ?_⟩
    change H (L x) = y
    rw [hxy, dso y hy]
  obtain ⟨K, W, hK, hKC, hW, hCW, F, arE, hFW, hFB, _⟩ :=
    zNq B L' ake g hg hgi hgd hr
      hB zNs hC hBC
  have aNc (y : E3) (hy : y ∉ J) : H.symm y = y := by
    apply H.injective
    change H (H.symm y) = H y
    rw [H.apply_symm_apply, auH y hy]
  have qwQ : C ∪ (g '' closedBall (0 : E2) 1) ⊆ W ∩ Jᶜ := by
    intro y hy
    refine ⟨hCW hy, ?_⟩
    rcases hy with hy | hy
    · exact fun hyJ => hJC hyJ hy
    · exact fun hyJ => disjoint_left.mp a5X hyJ (cQ hy)
  let G := F.trans H.symm
  have hGW (y : E3) (hy : y ∈ W ∩ Jᶜ) : G y = y := by
    change H.symm (F y) = y
    rw [hFW y hy.1, aNc y hy.2]
  have hGB : G '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 := by
    change (H.symm ∘ F) '' (B '' closedBall (0 : E3) 1) = _
    rw [image_comp, hFB, qwP, image_image]
    simp only [H.symm_apply_apply, image_id']
  refine ⟨K ∪ J, W ∩ Jᶜ, hK.union hJ, union_subset hKC hJC,
    hW.inter hJ.isClosed.isOpen_compl, qwQ, G, ?_, hGW, hGB, ?_⟩
  · intro y hy
    change H.symm (F y) = y
    rw [arE y (fun hyK => hy (Or.inl hyK)),
      aNc y (fun hyJ => hy (Or.inr hyJ))]
  · have hGD : G '' (g '' ball (0 : E2) 1) = g '' ball (0 : E2) 1 := by
      calc
        _ = id '' (g '' ball (0 : E2) 1) := image_congr (fun y hy =>
          hGW y (qwQ (Or.inr (image_mono ball_subset_closedBall hy))))
        _ = _ := image_id _
    calc
      G '' ((B '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1)) =
          (G '' (B '' sphere (0 : E3) 1)) \ (G '' (g '' ball (0 : E2) 1)) :=
        image_sdiff G.injective _ _
      _ = (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
        rw [iI1 G B L hGB, hGD]
theorem zNt
    (B L : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : Qw Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    {X : Set E3} (bt7 : g '' closedBall (0 : E2) r ⊆ closure X)
    (hXB : X ⊆ (B '' closedBall (0 : E3) 1)ᶜ)
    (hXL : X ⊆ (L '' closedBall (0 : E3) 1)ᶜ)
    {C : Set E3} (hC : IsClosed C)
    (hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1)
    (hLC : (L '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1) :
    ∃ (K W : Set E3), Qi K ∧ K ⊆ Cᶜ ∧ IsOpen W ∧
      C ∪ (g '' closedBall (0 : E2) 1) ⊆ W ∧
      ∃ G : Qs (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, G y = y) ∧ (∀ y ∈ W, G y = y) ∧
        G '' (B '' closedBall (0 : E3) 1) = L '' closedBall (0 : E3) 1 ∧
        G '' ((B '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1)) =
          (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have cQ : g '' closedBall (0 : E2) s ⊆ g '' closedBall (0 : E2) r :=
    image_mono (closedBall_subset_closedBall hsr.le)
  obtain ⟨V, hV, hDV, kH⟩ := zNp B L
    g hg hgi hgd (zero_lt_one.trans hr) hsr hB hL (cQ.trans bt7) hXB hXL
  exact zNr B L g hg hgi hgd hs
    (cQ.trans hB) (cQ.trans hL) hV hDV kH hC hBC hLC
end Poincare.Manifold.kG.Saddle.af4
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
structure adw (v : E3) (g : S2 → E3) (B : Set Real) where
  chart : Qh E2 S2
  source : closedBall 0 1 ⊆ chart.source
  smooth : Qf (𝓡 2) (𝓡 2) ∞ chart chart.source
  bru : Qf (𝓡 2) (𝓡 2) ∞ chart.symm chart.target
  avY : ‖v‖ = 1
  center : Real
  scale : Real
  aIq : scale ≠ 0
  aBK : Qs 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
    (Hemisphere.Plane v) (Hemisphere.Plane v) ∞
  parametrization : E2 → E3
  da6 : Qw Real ∞ parametrization
  iJx : Injective parametrization
  iJy : ∀ x, Injective (fderiv Real parametrization x)
  bGJ : ∀ x ∈ closedBall 0 1, g (chart x) = parametrization x
  dWK : ∀ x ∈ sphere (0 : E2) 1, inner Real v (parametrization x) = center
  range_eq : parametrization '' closedBall (0 : E2) 1 =
    Poincare.Geometry.Euclidean.agE avY center scale aIq aBK ''
      ((fun p : S2 => aKu v p • (p : E3)) ''
        {p : S2 | 0 ≤ inner Real v (p : E3)})
  gN5 : ∀ x ∈ closedBall 0 1, inner Real v (parametrization x) ∉ B
namespace aAp
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zVt {x : E2} (hx : x ∈ sphere (0 : E2) 1) :
    inner Real v (S.aKt x) = c - S.a := by
  have hb : S.aWH '' sphere (0 : E2) 1 = S.ap9 '' sphere (0 : E2) 1 := by
    rw [S.aWH.bF5 S.eYE rfl, S.ez0,
      frontier_compl, bBe.dcV zero_lt_one S.ap9
        S.cDi S.gN9 S.gOb]
  have cv3 : S.aWH x ∈ S.ap9 '' sphere (0 : E2) 1 :=
    hb ▸ mem_image_of_mem _ hx
  have bRQ := cv3
  rw [S.eYC] at bRQ
  obtain ⟨q, hq⟩ := bRQ
  have ht : -S.a ∈ Ioo (-S.ε) S.ε := by
    constructor <;> linarith [S.a_pos, S.ε_pos, S.bgd]
  rw [← S.dsd x (sphere_subset_closedBall hx),
    S.cKX _ (image_mono sphere_subset_closedBall cv3),
    S.ccF, ← hq, S.eZe q (-S.a) ht]
  rfl
theorem zVu {x : E2} (hx : x ∈ sphere (0 : E2) 1) :
    inner Real v (S.aKs x) = c + S.a := by
  have hb : S.aWI '' sphere (0 : E2) 1 = S.apw '' sphere (0 : E2) 1 := by
    rw [S.aWI.bF5 S.eYF rfl, S.ez1,
      frontier_compl, bBe.dcV zero_lt_one S.apw
        S.cDj S.gOa S.gOc]
  have cv3 : S.aWI x ∈ S.apw '' sphere (0 : E2) 1 :=
    hb ▸ mem_image_of_mem _ hx
  have bRQ := cv3
  rw [S.eYD] at bRQ
  obtain ⟨q, hq⟩ := bRQ
  have ht : S.a ∈ Ioo (-S.ε) S.ε := by
    constructor <;> linarith [S.a_pos, S.ε_pos, S.bgd]
  rw [← S.dsf x (sphere_subset_closedBall hx),
    S.cKY _ (image_mono sphere_subset_closedBall cv3),
    S.ccF, ← hq, S.eZe q S.a ht]
end aAp
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem image_closedBall (D : adw v g B) :
    g '' (D.chart '' closedBall 0 1) = D.parametrization '' closedBall 0 1 := by
  rw [← image_comp]
  exact image_congr D.bGJ
private theorem qzW {C : Set S2}
    (D : adw v g B) (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (hC : C = (⋃ E ∈ L, E.chart '' ball 0 1)ᶜ)
    (hin : D.chart '' closedBall 0 1 ⊆ interior C) :
    (D :: L).Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) ∧
    C ∩ (D.chart '' ball 0 1)ᶜ = (⋃ E ∈ D :: L, E.chart '' ball 0 1)ᶜ := by
  refine ⟨List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
  · intro E hE
    have hdis : Disjoint (E.chart '' ball 0 1) (interior C) := by
      apply Set.disjoint_left.mpr
      intro p hp hpi
      have hpC := interior_subset hpi
      rw [hC] at hpC
      exact hpC (mem_iUnion_of_mem E (mem_iUnion_of_mem hE hp))
    have hclosed := hdis.closure_left isOpen_interior
    rw [bBe.cnm zero_lt_one E.chart E.source] at hclosed
    exact (hclosed.mono_right hin).symm
  · rw [hC]
    ext p
    simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, List.mem_cons]
    constructor
    · rintro ⟨hL, hD⟩ ⟨E, hE, hp⟩
      rcases hE with rfl | hE
      · exact hD hp
      · exact hL ⟨E, hE, hp⟩
    · intro h
      exact ⟨fun ⟨E, hE, hp⟩ => h ⟨E, Or.inr hE, hp⟩,
        fun hp => h ⟨D, Or.inl rfl, hp⟩⟩
end adw
namespace amr
variable {v : E3} {f g : S2 → E3} {B : Set Real}
theorem iJz (P : amr v f g)
    (adJ : P.a4M) (cLc : P.aIS B) :
    ∃ L : List (adw v g B),
      L.Pairwise (fun D E => Disjoint
        (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) ∧
      P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ := by
  induction P with
  | refl => exact ⟨[], by simp, by simp [core]⟩
  | minus S next ih =>
    obtain ⟨L, hpair, lP⟩ := ih adJ.2 cLc.2
    have hconn : IsPreconnected (S.aWH '' closedBall 0 1) :=
      ((isConnected_closedBall (by norm_num : (0 : Real) ≤ 1)).image S.aWH
        (S.aWH.continuousOn.mono S.eYE)).isPreconnected
    have ju : ∀ p ∈ S.aWH '' closedBall 0 1,
        inner Real v (S.ayM p) ∈ S.dGX := by
      rintro p ⟨x, hx, rfl⟩
      rw [S.dsd x hx]
      exact ⟨x, hx, rfl⟩
    rcases next.j8J adJ.1 hconn ju with
      ⟨hin, heq⟩ | hout
    · let D : adw v _ B := {
        chart := S.aWH
        source := S.eYE
        smooth := S.iHY
        bru := S.iH1
        avY := S.avY
        center := _
        scale := S.s
        aIq := S.s_pos.ne'
        aBK := S.A
        parametrization := S.aKt
        da6 := S.gOd
        iJx := S.iH3
        iJy := S.j6E
        bGJ := fun x hx =>
          (heq _ (mem_image_of_mem _ hx)).self_of_nhds.trans (S.dsd x hx)
        dWK := fun _ hx => S.zVt hx
        range_eq := S.frb
        gN5 := fun x _ hx => S.j8G (cLc.1 _ hx) x rfl }
      obtain ⟨aT8, cte⟩ := D.qzW L hpair lP hin
      refine ⟨D :: L, aT8, ?_⟩
      simpa only [D, core, S.f3s, compl_compl] using cte
    · refine ⟨L, hpair, ?_⟩
      rw [core, ← lP]
      apply inter_eq_left.mpr
      intro p hp
      have hn : p ∉ S.aWH '' ball 0 1 := fun hd =>
        Set.disjoint_left.mp hout (image_mono ball_subset_closedBall hd) hp
      simpa only [S.f3s, mem_compl_iff, not_not] using hn
  | plus S next ih =>
    obtain ⟨L, hpair, lP⟩ := ih adJ.2 cLc.2
    have hconn : IsPreconnected (S.aWI '' closedBall 0 1) :=
      ((isConnected_closedBall (by norm_num : (0 : Real) ≤ 1)).image S.aWI
        (S.aWI.continuousOn.mono S.eYF)).isPreconnected
    have ju : ∀ p ∈ S.aWI '' closedBall 0 1,
        inner Real v (S.ay8 p) ∈ S.dGW := by
      rintro p ⟨x, hx, rfl⟩
      rw [S.dsf x hx]
      exact ⟨x, hx, rfl⟩
    rcases next.j8J adJ.1 hconn ju with
      ⟨hin, heq⟩ | hout
    · let D : adw v _ B := {
        chart := S.aWI
        source := S.eYF
        smooth := S.iHZ
        bru := S.iH2
        avY := S.avY
        center := _
        scale := -S.s
        aIq := neg_ne_zero.mpr S.s_pos.ne'
        aBK := S.A
        parametrization := S.aKs
        da6 := S.gOe
        iJx := S.iH4
        iJy := S.j6F
        bGJ := fun x hx =>
          (heq _ (mem_image_of_mem _ hx)).self_of_nhds.trans (S.dsf x hx)
        dWK := fun _ hx => S.zVu hx
        range_eq := S.frc
        gN5 := fun x _ hx => S.j8H (cLc.1 _ hx) x rfl }
      obtain ⟨aT8, cte⟩ := D.qzW L hpair lP hin
      refine ⟨D :: L, aT8, ?_⟩
      simpa only [D, core, S.f3t, compl_compl] using cte
    · refine ⟨L, hpair, ?_⟩
      rw [core, ← lP]
      apply inter_eq_left.mpr
      intro p hp
      have hn : p ∉ S.aWI '' ball 0 1 := fun hd =>
        Set.disjoint_left.mp hout (image_mono ball_subset_closedBall hd) hp
      simpa only [S.f3t, mem_compl_iff, not_not] using hn
end amr
namespace beu
end beu
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
private theorem frG {t : Real} (ht : t ∈ Icc (-S.a) S.a) :
    t ∈ Ioo (-S.ε) S.ε := by
  constructor <;> linarith [ht.1, ht.2, S.bgd, S.a_pos]
theorem qzN (q : S1) :
    S.D (f (S.T (q, -S.a))) ∈ range S.ayM := by
  rw [S.ez2]
  apply Or.inl
  exact (S.j8C q
    (S.frG ⟨le_rfl, by linarith [S.a_pos]⟩)).mpr
    ⟨le_rfl, by linarith [S.s_pos]⟩
theorem qzO (q : S1) :
    S.D (f (S.T (q, S.a))) ∈ range S.ay8 := by
  rw [S.ez3]
  apply Or.inl
  exact (S.j8D q
    (S.frG ⟨by linarith [S.a_pos], le_rfl⟩)).mpr
    ⟨by linarith [S.s_pos], le_rfl⟩
theorem zU5 (q : S1) {t : Real}
    (hl : -S.a + S.s < t) (hu : t ≤ S.a) :
    S.D (f (S.T (q, t))) ∉ range S.ayM := by
  have ht : t ∈ Icc (-S.a) S.a := ⟨by linarith [S.s_pos], hu⟩
  intro hy
  by_cases he : t = S.a
  · subst t
    exact disjoint_left.mp S.gOf hy (S.qzO q)
  rw [S.ez2] at hy
  rcases hy with hcap | ⟨p, hp, heq⟩
  · exact (not_le_of_gt hl)
      ((S.j8C q (S.frG ht)).mp hcap).2
  · have heq' := S.ezZ.isEmbedding.injective heq
    exact S.qzj q
      ⟨by linarith [S.s_pos], lt_of_le_of_ne hu he⟩ (heq' ▸ hp)
theorem zU6 (q : S1) {t : Real}
    (hl : -S.a ≤ t) (hu : t < S.a - S.s) :
    S.D (f (S.T (q, t))) ∉ range S.ay8 := by
  have ht : t ∈ Icc (-S.a) S.a := ⟨hl, by linarith [S.s_pos]⟩
  intro hy
  by_cases he : t = -S.a
  · subst t
    exact disjoint_left.mp S.gOf (S.qzN q) hy
  rw [S.ez3] at hy
  rcases hy with hcap | ⟨p, hp, heq⟩
  · exact (not_le_of_gt hu)
      ((S.j8D q (S.frG ht)).mp hcap).1
  · have heq' := S.ezZ.isEmbedding.injective heq
    exact S.qzk q
      ⟨lt_of_le_of_ne hl (Ne.symm he), by linarith [S.s_pos]⟩ (heq' ▸ hp)
theorem qzA
    (B : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ayM)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ay8))
    (q : S1) {t : Real} (hl : -S.a + S.s < t) (hu : t ≤ S.a) :
    S.D (f (S.T (q, t))) ∉ B '' closedBall (0 : E3) 1 := by
  let p : Real → E3 := fun r => (c + r) • v + (S.γ q : E3)
  have hp : Continuous p := by fun_prop
  have hpr (r : Real) (hr : r ∈ Icc t S.a) : p r = S.D (f (S.T (q, r))) := by
    exact (S.cylinder q r (S.frG
      ⟨by linarith [hr.1, S.s_pos], hr.2⟩)).symm
  have hconn : IsPreconnected (p '' Icc t S.a) :=
    isPreconnected_Icc.image p hp.continuousOn
  have fq : Disjoint (p '' Icc t S.a) (B '' sphere (0 : E3) 1) := by
    apply disjoint_left.mpr
    rintro _ ⟨r, hr, rfl⟩ hy
    rw [hB, hpr r hr] at hy
    exact S.zU5 q (hl.trans_le hr.1) hr.2 hy
  have hpoint : ((p '' Icc t S.a) ∩ (B '' closedBall (0 : E3) 1)ᶜ).Nonempty := by
    refine ⟨p S.a, mem_image_of_mem p ⟨hu, le_rfl⟩, ?_⟩
    intro hy
    apply disjoint_left.mp kO hy
    rw [hpr S.a ⟨hu, le_rfl⟩]
    exact S.qzO q
  have hout := Reverse.qzP B.toHomeomorph hconn fq hpoint
  have hpt := hout (mem_image_of_mem p (show t ∈ Icc t S.a from ⟨le_rfl, hu⟩))
  rwa [hpr t ⟨le_rfl, hu⟩] at hpt
theorem qzB
    (B : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ay8)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ayM))
    (q : S1) {t : Real} (hl : -S.a ≤ t) (hu : t < S.a - S.s) :
    S.D (f (S.T (q, t))) ∉ B '' closedBall (0 : E3) 1 := by
  let p : Real → E3 := fun r => (c + r) • v + (S.γ q : E3)
  have hp : Continuous p := by fun_prop
  have hpr (r : Real) (hr : r ∈ Icc (-S.a) t) : p r = S.D (f (S.T (q, r))) := by
    exact (S.cylinder q r (S.frG
      ⟨hr.1, by linarith [hr.2, S.s_pos]⟩)).symm
  have hconn : IsPreconnected (p '' Icc (-S.a) t) :=
    isPreconnected_Icc.image p hp.continuousOn
  have fq : Disjoint (p '' Icc (-S.a) t) (B '' sphere (0 : E3) 1) := by
    apply disjoint_left.mpr
    rintro _ ⟨r, hr, rfl⟩ hy
    rw [hB, hpr r hr] at hy
    exact S.zU6 q hr.1 (hr.2.trans_lt hu) hy
  have hpoint : ((p '' Icc (-S.a) t) ∩ (B '' closedBall (0 : E3) 1)ᶜ).Nonempty := by
    refine ⟨p (-S.a), mem_image_of_mem p ⟨le_rfl, hl⟩, ?_⟩
    intro hy
    apply disjoint_left.mp kO hy
    rw [hpr (-S.a) ⟨le_rfl, hl⟩]
    exact S.qzN q
  have hout := Reverse.qzP B.toHomeomorph hconn fq hpoint
  have hpt := hout (mem_image_of_mem p (show t ∈ Icc (-S.a) t from ⟨hl, le_rfl⟩))
  rwa [hpr t ⟨hl, le_rfl⟩] at hpt
theorem zUk
    (B : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ayM)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ay8)) :
    (B '' closedBall (0 : E3) 1) ∩
        ((fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a))) ⊆
      S.aKt '' closedBall (0 : E2) 1 := by
  rintro _ ⟨hball, _, ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩
  by_cases htop : t ≤ -S.a + S.s
  · exact (S.j8C q (S.frG ht)).mpr
      ⟨ht.1, htop⟩
  · exact False.elim (S.qzA B hB kO q
      (lt_of_not_ge htop) ht.2 hball)
theorem zUm
    (B : Qs (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ay8)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ayM)) :
    (B '' closedBall (0 : E3) 1) ∩
        ((fun p => S.D (f p)) '' (S.T '' (univ ×ˢ Icc (-S.a) S.a))) ⊆
      S.aKs '' closedBall (0 : E2) 1 := by
  rintro _ ⟨hball, _, ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩, rfl⟩
  by_cases acR : S.a - S.s ≤ t
  · exact (S.j8D q (S.frG ht)).mpr
      ⟨acR, ht.2⟩
  · exact False.elim (S.qzB B hB kO q
      ht.1 (lt_of_not_ge acR) hball)
end Poincare.Manifold.kG.aAp
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.abu4
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qh X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qi F)
    (hFne : F.Nonempty) (j8 : Y ∩ frontier K = F)
    (g : V2 → X) (hg : Qu g D) (hgY : MapsTo g D Y)
    {S : Set (Set V2)} (hS : S.Finite)
    (am5 : ∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon V2 (n + 3),
      Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s)
    (hdisj : S.PairwiseDisjoint id) (hcover : D ∩ g ⁻¹' F = ⋃ s ∈ S, s)
    (hsub : ∀ s ∈ S, s ⊆ interior D) :
    (∃ (f : C(D, Y)) (rim : C(Q, F)),
      (∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (rim u : X)) ∧
      (∀ x : D, (f x : X) ∈ F ↔ (x : V2) ∈ Q) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) ∨
    ∃ g' : V2 → X, Qu g' D ∧ MapsTo g' D Y ∧
      EqOn g' g (frontier D) ∧ ∀ x ∈ D, g' x ∉ F := by
  classical
  induction hn : S.ncard using Nat.strong_induction_on generalizing S g with
  | h n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨s, f, rim, hs, lW, kZ, blA⟩ :=
        hK.abu5 hY hF hFne j8 g hg hgY
          hS hne am5 hdisj hcover hsub
      by_cases aag : FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) = 1
      · have abu6 : rim.Nullhomotopic :=
          dO.dYg rim (Path.Homotopic.Quotient.exact aag)
        obtain ⟨g', hg', e3R, nT, asK, hS', hdisj', hlt⟩ := blA abu6
        have pv7 : ∀ t ∈ S \ {s}, ∃ n : ℕ, ∃ p : Polygon V2 (n + 3),
            Function.Injective p ∧ p.vH ∧ p.boundary ℝ = t :=
          fun t ht => am5 t ht.1
        have hsub' : ∀ t ∈ S \ {s}, t ⊆ interior D := fun t ht => hsub t ht.1
        have hrec := ih (S \ {s}).ncard (hn ▸ hlt) g' hg' e3R
          hS' pv7 hdisj' asK hsub' rfl
        rcases hrec with adX | ⟨g'', hg'', abu7, cTx, kO⟩
        · exact Or.inl adX
        · exact Or.inr ⟨g'', hg'', abu7, fun x hx =>
            (cTx hx).trans (nT hx), kO⟩
      · exact Or.inl ⟨f, rim, lW, kZ, aag⟩
    · right
      refine ⟨g, hg, hgY, fun _ _ => rfl, ?_⟩
      intro x hx hxF
      have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hne
      simpa only [hempty, mem_empty_iff_false, iUnion_of_empty, iUnion_empty,
        mem_empty_iff_false] using hcover.subset ⟨hx, hxF⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
theorem j3.abvv
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qh X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (hF : Qi F)
    (hne : F.Nonempty) (j8 : Y ∩ frontier N = F)
    (gamma : C(Q, F)) (f : C(D, Y))
    (hf : ∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X)) :
    ∃ (g : V2 → X) (S : Set (Set V2)) (A B : C(I × Q, Y)),
      e5 e g D ∧ MapsTo g D Y ∧
      S.Finite ∧
      (∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon V2 (n + 3),
        Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s) ∧
      S.PairwiseDisjoint id ∧ D ∩ g ⁻¹' F = ⋃ s ∈ S, s ∧
      (∀ s ∈ S, s ⊆ interior D) ∧
      (∀ u : Q, (A (0, u) : X) = (gamma u : X)) ∧
      (∀ u : Q, A (1, u) = B (0, u)) ∧
      (∀ u : Q, (B (1, u) : X) = g u) ∧
      (∀ (t : I) (u : Q), 0 < (t : ℝ) → (A (t, u) : X) ∈ interior N) ∧
      (∀ (t : I) (u : Q), (B (t, u) : X) ∈ interior N) ∧
      ∀ x ∈ Q, g x ∈ interior N := by
  classical
  let : Nonempty X := ⟨hne.choose⟩
  obtain ⟨q, d, A, T, hq, hqY, cHJ, hA0, hA1, egD, hT0, hT1, aX6⟩ :=
    hN.abC8 hY hF hne j8 gamma f hf
  obtain ⟨_, _, _, _, _, _, oq, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  have cW : frontier K.space = Q := by
    rw [hKD, frontier_closedBall _ one_ne_zero]
  have hdim : Module.finrank ℝ V2 = 2 := by simp
  have hcv : Convex ℝ K.space := hKD.symm ▸ convex_closedBall (0 : V2) 1
  have abDf : (interior K.space).Nonempty := by
    rw [hKD]
    exact ⟨0, Metric.ball_subset_interior_closedBall (by simp)⟩
  have hnorm (u : Q) : (3 / 4 : ℝ) ≤ ‖(u : V2)‖ := by
    have hu : ‖(u : V2)‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using u.property
    rw [hu]
    norm_num
  have fq : ∀ x ∈ frontier K.space, q x ∉ F := by
    intro x hx hxF
    have hxQ := cW.subset hx
    have aEo := cHJ x (sphere_subset_closedBall hxQ) (hnorm ⟨x, hxQ⟩)
    exact ((j8.symm ▸ hxF).2).2 aEo
  obtain ⟨G, g, S, hGY, hG0, hG1, a7m, hg, hS, am5, hdisjoint, hcover, hinterior⟩ :=
    hN.abBV hY j8 K hK hdim hcv abDf q
      (hKD.symm ▸ hq) (hKD.symm ▸ hqY) fq
  have hgr (u : Q) : g u = q u := by
    let x : K.space := ⟨u, hKD.symm.subset (sphere_subset_closedBall u.property)⟩
    exact (hG1 x).symm.trans (a7m 1 x (cW.symm.subset u.property))
  have hgY : MapsTo g D Y := by
    intro x hx
    have hy := hGY (1, ⟨x, hKD.symm.subset hx⟩)
    rw [hG1] at hy
    exact hy
  let B : C(I × Q, Y) := T.comp
    ⟨fun z => (z.1, ⟨z.2, sphere_subset_closedBall z.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have hB1 (u : Q) : (B (1, u) : X) = g u :=
    (hT1 ⟨u, sphere_subset_closedBall u.property⟩).trans (hgr u).symm
  have dbr (t : I) (u : Q) : (B (t, u) : X) ∈ interior N :=
    aX6 t ⟨u, sphere_subset_closedBall u.property⟩ (hnorm u)
  refine ⟨g, S, A, B, hKD ▸ hg, hgY, hS, am5, hdisjoint,
    hKD ▸ hcover, hKD ▸ hinterior, hA0, ?_, hB1, egD, dbr, ?_⟩
  · intro u
    exact (hA1 u).trans (hT0 ⟨u, sphere_subset_closedBall u.property⟩).symm
  · intro x hx
    rw [← hB1 ⟨x, hx⟩]
    exact dbr 1 ⟨x, hx⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abxg
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qh X V3} {R L P F : Set X}
    (hR : j3 e R) (hL : j3 e L)
    (hLc : Qi L) (bQU : IsConnected L) (hLR : L ⊆ R)
    (hP : IsClosed P) (hPR : P ⊆ R) (hBP : frontier R ⊆ P)
    (aHb : (Subtype.val : R → X) ⁻¹' P ⊆
      interior ((Subtype.val : R → X) ⁻¹' L))
    (hcompl : IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ))
    (hF : IsClosed F) (bzV : F ⊆ interior R)
    (S : Fin 2 → Set X) (aaW : ∀ i, oG e (S i))
    (aVG : ∀ i, S i ⊆ interior R)
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (hFS : ∀ i, Disjoint F (S i))
    (cW : frontier L = (frontier R ∪ F) ∪ (S 0 ∪ S 1)) :
    ∃ K T : Set X, Qi K ∧ IsConnected K ∧ L ⊆ K ∧ K ⊆ R ∧
      K \ L ⊆ interior R \ P ∧ j3 e K ∧
      Nonempty (oG e T) ∧ T ⊆ interior R ∧ Disjoint F T ∧
      frontier K = frontier R ∪ (F ∪ T) ∧
      frontier ((Subtype.val : R → X) ⁻¹' K) =
        (Subtype.val : R → X) ⁻¹' (F ∪ T) ∧
      (Subtype.val : R → X) ⁻¹' P ⊆ interior ((Subtype.val : R → X) ⁻¹' K) ∧
      ∃ V : Set X, IsOpen V ∧ P ⊆ V ∧ V ∩ K = V ∩ L := by
  have b24 (i : Fin 2) : S i ⊆ frontier L := by
    intro x hx
    apply cW.symm.subset
    apply Or.inr
    fin_cases i
    · exact Or.inl hx
    · exact Or.inr hx
  obtain ⟨a, ha⟩ := (aaW 0).dHK.2.nonempty
  obtain ⟨b, hb⟩ := (aaW 1).dHK.2.nonempty
  have hab : a ≠ b := by
    intro heq
    subst b
    exact disjoint_left.mp (hdisjoint (by decide : (0 : Fin 2) ≠ 1)) ha hb
  obtain ⟨q, hq, hqi, hq0, hq1, kmt, abxh⟩ :=
    hL.abxi hR.closed hP hPR hBP aHb hcompl
      (b24 0 ha) (aVG 0 ha) (b24 1 hb) (aVG 1 hb) hab
  have kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L := by
    intro t ht hqt
    rcases (abxh t ⟨ht.1.le, ht.2.le⟩).mp hqt with ht0 | ht1
    · exact (ne_of_gt ht.1) ht0
    · exact (ne_of_lt ht.2) ht1
  have hBS (i : Fin 2) : Disjoint (frontier R ∪ F) (S i) := by
    apply disjoint_left.mpr
    rintro x (hxB | hxF) hxS
    · exact hxB.2 (aVG i hxS)
    · exact disjoint_left.mp (hFS i) hxF hxS
  have kO : Disjoint P (q '' Icc (0 : ℝ) 1) := by
    apply disjoint_left.mpr
    rintro x hxP ⟨t, ht, rfl⟩
    exact (kmt ht).2 hxP
  have hzero : q 0 ∈ S 0 := by rw [hq0]; exact ha
  have hone : q 1 ∈ S 1 := by rw [hq1]; exact hb
  obtain ⟨K, T, hKc, a89, hLK, hadd, hK, hT, hfr, hBT, iJ⟩ :=
    hL.abxd hLc bQU hq hqi kZ
      S aaW b24 hdisjoint hzero hone (isClosed_frontier.union hF) hP
      cW hBS kO isOpen_interior (fun _ ht => (kmt ht).1)
  have hKR : K ⊆ R := by
    intro x hx
    by_cases hxL : x ∈ L
    · exact hLR hxL
    · exact interior_subset (hadd ⟨hx, hxL⟩).1
  have bO7 : T ⊆ interior R := by
    intro x hxT
    have hxK : x ∈ K := hK.closed.frontier_subset (hfr.symm.subset (Or.inr hxT))
    by_contra hnot
    have hxB : x ∈ frontier R := by
      rw [hR.closed.frontier_eq]
      exact ⟨hKR hxK, hnot⟩
    exact disjoint_left.mp hBT (Or.inl hxB) hxT
  have hfr' : frontier K = frontier R ∪ (F ∪ T) :=
    hfr.trans (union_assoc _ _ _)
  have reW : (Subtype.val : R → X) ⁻¹' P ⊆
      interior ((Subtype.val : R → X) ⁻¹' K) :=
    aHb.trans (interior_mono (preimage_mono hLK))
  have hrel : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' (F ∪ T) :=
    kmu hR.closed hK.closed hKR
      (union_subset bzV bO7) (fun _ hx => reW (hBP hx)) hfr'
  exact ⟨K, T, hKc, a89, hLK, hKR, hadd, hK, hT, bO7,
    hBT.mono subset_union_right subset_rfl, hfr', hrel, reW, iJ⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem abAy
    {E X ι : Type*} [Qj E] [Qp ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qh X V3} {L N : Set X} {j : V2 → X}
    (P : uY e L j) (phi : X → E)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (jw : InjOn phi N) (aa9 : P.wR ⊆ N)
    (Annulus : SimplicialComplex ℝ E) (fY2 : Annulus.faces.Finite)
    (oD : Annulus.space = phi '' (P.map '' (Q ×ˢ J))) :
    Annulus.aiu = 0 := by
  choose C hC hCs using c5x.m2z
  obtain ⟨Cylinder, ewp, m2x, _⟩ :=
    Geometry.SimplicialComplex.bcW C hC
  have fxd : Cylinder.space = Q ×ˢ J := by
    rw [m2x]
    simp only [hCs]
    simpa only [c5x.carrier, neg_div] using c5x.iXQ
  have kL : Cylinder.space ⊆ D ×ˢ Icc (-1 : ℝ) 1 := by
    rw [fxd]
    intro z hz
    exact ⟨sphere_subset_closedBall hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have ft5 (z) (hz : z ∈ Cylinder.space) : P.map z ∈ P.wR := by
    have hz' := fxd.subset hz
    exact mem_image_of_mem P.map ⟨sphere_subset_closedBall hz'.1, hz'.2⟩
  have hf := (P.polyhedral.restrict_finite Cylinder ewp kL).aQN
    Cylinder ewp aDI
  have hinj : InjOn (phi ∘ P.map) Cylinder.space := by
    intro x hx y hy hxy
    exact P.injective (kL hx) (kL hy)
      (jw (aa9 (ft5 x hx)) (aa9 (ft5 y hy)) hxy)
  have himage : (phi ∘ P.map) '' Cylinder.space = Annulus.space := by
    rw [oD, fxd, image_image]
    rfl
  have hdim : ∀ s ∈ Cylinder.faces, s.card ≤ 3 :=
    c5x.q67 Cylinder (by
      simpa only [c5x.carrier, neg_div] using fxd.subset)
  have abAz := hf.f7O ewp hdim Annulus himage.symm.subset
  have hcount : Cylinder.aiu = 0 :=
    c5x.q68 Cylinder ewp (by
      simpa only [neg_div] using fxd)
  exact (hf.e1V ewp fY2 hdim abAz
    hinj himage).symm.trans hcount
end PoincareMT.aY.uY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric unitInterval Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "T" => Icc (-1 : ℝ) 1
private theorem m2j (z : V2) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ Q := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
private theorem rfU (t : I) (z : V2) (hz : z ∈ D) (hzero : z ≠ 0) :
    (1 - (t : ℝ)) • z + (t : ℝ) • (‖z‖⁻¹ • z) ∈ D := by
  exact (convex_closedBall (0 : V2) 1) hz
    (sphere_subset_closedBall (m2j z hzero))
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
theorem abzH
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {K : Set X} {j : V2 → X}
    (P : uY e K j) (F : Set X) (hF : IsCompact F)
    (hPF : ∀ z ∈ D ×ˢ T, P.map z ∈ F ↔ z.1 ∈ Q) :
    let Z := F ∪ P.wR
    let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
    let U := Z \ core
    ∃ H : C(I × U, X),
      (∀ (t : I) (x : U), H (t, x) ∈ Z) ∧
      (∀ x : U, H (0, x) = x) ∧
      (∀ x : U, H (1, x) ∈ F) ∧
      (∀ (t : I) (x : U), (x : X) ∈ F → H (t, x) = x) ∧
      ∀ (t : I) (x : U) (z : V2 × ℝ), z ∈ D ×ˢ J → P.map z = x →
        H (t, x) = P.map ((1 - (t : ℝ)) • z.1 +
          (t : ℝ) • (‖z.1‖⁻¹ • z.1), z.2) := by
  classical
  dsimp only
  let Z := F ∪ P.wR
  let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
  let U := Z \ core
  let A : Set (I × U) := {p | (p.2 : X) ∈ F}
  let B : Set (I × U) := {p | (p.2 : X) ∈ P.wR}
  have kL : D ×ˢ J ⊆ D ×ˢ T := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hA : IsClosed A := hF.isClosed.preimage (continuous_subtype_val.comp continuous_snd)
  have hB : IsClosed B :=
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed.preimage
      (continuous_subtype_val.comp continuous_snd)
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro p
    exact p.2.property.1
  let E := P.embedding.isEmbedding.toHomeomorph
  let source : B → range (fun z : (D ×ˢ T : Set (V2 × ℝ)) => P.map z) := fun p =>
    ⟨p.val.2, by
      obtain ⟨z, hz, hzx⟩ := p.property
      exact ⟨⟨z, kL hz⟩, hzx⟩⟩
  have hsource : Continuous source :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let q : B → (D ×ˢ T : Set (V2 × ℝ)) := fun p => E.symm (source p)
  have hq : Continuous q := E.symm.continuous.comp hsource
  have abR (p : B) : P.map (q p) = p.val.2 := by
    exact congrArg Subtype.val (E.apply_symm_apply (source p))
  have hqJ (p : B) : (q p).val.2 ∈ J := by
    obtain ⟨z, hz, hzx⟩ := p.property
    have heq := P.injective (q p).property (kL hz) ((abR p).trans hzx.symm)
    exact heq ▸ hz.2
  have hqpos (p : B) : 0 < ‖(q p).val.1‖ := by
    have kF : (1 / 2 : ℝ) < ‖(q p).val.1‖ := by
      by_contra hn
      apply p.val.2.property.2
      exact ⟨(q p).val, ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt hn), hqJ p⟩, abR p⟩
    linarith
  let radial : B → (D ×ˢ T : Set (V2 × ℝ)) := fun p =>
    ⟨((1 - (p.val.1 : ℝ)) • (q p).val.1 +
      (p.val.1 : ℝ) • (‖(q p).val.1‖⁻¹ • (q p).val.1), (q p).val.2),
      rfU p.val.1 (q p).val.1 (q p).property.1
        (norm_pos_iff.mp (hqpos p)), (q p).property.2⟩
  have ads : Continuous radial := by
    have ht : Continuous (fun p : B => (p.val.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hz : Continuous (fun p : B => (q p).val.1) := hq.subtype_val.fst
    have hnorm := hz.norm.inv₀ (fun p => ne_of_gt (hqpos p))
    exact (((continuous_const.sub ht).smul hz).add
      (ht.smul (hnorm.smul hz))).prodMk hq.subtype_val.snd |>.subtype_mk _
  let f : C(A, X) := ⟨fun p => p.val.2,
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)⟩
  let g : C(B, X) := ⟨fun p => P.map (radial p), P.embedding.continuous.comp ads⟩
  have hagree (p : I × U) (hpA : p ∈ A) (hpB : p ∈ B) :
      f ⟨p, hpA⟩ = g ⟨p, hpB⟩ := by
    have hnorm : ‖(q ⟨p, hpB⟩).val.1‖ = 1 := by
      apply mem_sphere_zero_iff_norm.mp
      exact (hPF _ (q ⟨p, hpB⟩).property).mp ((abR ⟨p, hpB⟩).symm ▸ hpA)
    change (p.2 : X) = P.map _
    simp only [radial, hnorm, inv_one, one_smul]
    rw [← add_smul, sub_add_cancel, one_smul]
    exact (abR ⟨p, hpB⟩).symm
  obtain ⟨H, hleft, hright⟩ := afP.e1k A B hA hB hcover f g hagree
  have oA (t : I) (x : U) (z : V2 × ℝ) (hz : z ∈ D ×ˢ J)
      (hzx : P.map z = x) :
      H (t, x) = P.map ((1 - (t : ℝ)) • z.1 +
        (t : ℝ) • (‖z.1‖⁻¹ • z.1), z.2) := by
    have hxB : (t, x) ∈ B := ⟨z, hz, hzx⟩
    have heq : (q ⟨(t, x), hxB⟩).val = z :=
      P.injective (q ⟨(t, x), hxB⟩).property (kL hz)
        ((abR ⟨(t, x), hxB⟩).trans hzx.symm)
    rw [hright ⟨(t, x), hxB⟩]
    change P.map _ = _
    simp only [radial, heq]
  have hfix (t : I) (x : U) (hx : (x : X) ∈ F) : H (t, x) = x :=
    hleft ⟨(t, x), hx⟩
  refine ⟨H, ?_, ?_, ?_, hfix, oA⟩
  · intro t x
    rcases x.property.1 with hx | ⟨z, hz, hzx⟩
    · exact Or.inl (hfix t x hx ▸ hx)
    · rw [oA t x z hz hzx]
      have hzero : z.1 ≠ 0 := by
        intro heq
        apply x.property.2
        exact ⟨z, ⟨by rw [heq]; exact mem_closedBall_self (by norm_num), hz.2⟩, hzx⟩
      exact Or.inr ⟨((1 - (t : ℝ)) • z.1 + (t : ℝ) • (‖z.1‖⁻¹ • z.1), z.2),
        ⟨rfU t z.1 hz.1 hzero, hz.2⟩, rfl⟩
  · intro x
    rcases x.property.1 with hx | ⟨z, hz, hzx⟩
    · exact hfix 0 x hx
    · rw [oA 0 x z hz hzx]
      simpa using hzx
  · intro x
    rcases x.property.1 with hx | ⟨z, hz, hzx⟩
    · exact hfix 1 x hx ▸ hx
    · rw [oA 1 x z hz hzx]
      change P.map ((1 - (1 : ℝ)) • z.1 + (1 : ℝ) • (‖z.1‖⁻¹ • z.1), z.2) ∈ F
      simp only [sub_self, zero_smul, one_smul, zero_add]
      have hzero : z.1 ≠ 0 := by
        intro heq
        apply x.property.2
        exact ⟨z, ⟨by rw [heq]; exact mem_closedBall_self (by norm_num), hz.2⟩, hzx⟩
      exact (hPF (‖z.1‖⁻¹ • z.1, z.2)
        (kL (show (‖z.1‖⁻¹ • z.1, z.2) ∈ D ×ˢ J from
          ⟨sphere_subset_closedBall (m2j z.1 hzero), hz.2⟩))).mpr
        (m2j z.1 hzero)
theorem abzD
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {K : Set X} {j : V2 → X}
    (P : uY e K j) (F : Set X) (hF : IsCompact F)
    (hPF : ∀ z ∈ D ×ˢ T, P.map z ∈ F ↔ z.1 ∈ Q) :
    let Z := F ∪ P.wR
    let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
    let U := Z \ core
    ∃ (r : C(U, F))
      (H : (ContinuousMap.inclusion (sdiff_subset : U ⊆ Z)).Homotopy
        ((ContinuousMap.inclusion (subset_union_left : F ⊆ Z)).comp r)),
      (∀ (t : I) (x : U), (x : X) ∈ F → (H (t, x) : X) = x) ∧
      ∀ (t : I) (x : U) (z : V2 × ℝ), z ∈ D ×ˢ J → P.map z = x →
        (H (t, x) : X) = P.map ((1 - (t : ℝ)) • z.1 +
          (t : ℝ) • (‖z.1‖⁻¹ • z.1), z.2) := by
  dsimp only
  let Z := F ∪ P.wR
  let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
  let U := Z \ core
  obtain ⟨G, hGZ, hG0, hG1, hfix, oA⟩ :=
    abzH P F hF hPF
  let r : C(U, F) := ⟨fun x => ⟨G (1, x), hG1 x⟩,
    (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : (ContinuousMap.inclusion (sdiff_subset : U ⊆ Z)).Homotopy
      ((ContinuousMap.inclusion (subset_union_left : F ⊆ Z)).comp r) := {
    toFun := fun p => ⟨G p, hGZ p.1 p.2⟩
    continuous_toFun := G.continuous.subtype_mk _
    map_zero_left := fun x => Subtype.ext (hG0 x)
    map_one_left := fun _ => rfl }
  exact ⟨r, H, hfix, oA⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY
private theorem abzt
    {X : Type*} [Qb X] {A B V : Set X}
    (hA : IsClosed A) (hB : IsClosed B)
    (hAV : IsOpen ((Subtype.val : A → X) ⁻¹' V))
    (hBV : IsOpen ((Subtype.val : B → X) ⁻¹' V)) :
    IsOpen ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' V) := by
  have hAc : IsClosed (A \ V) := by
    have h := hA.isClosedEmbedding_subtypeVal.isClosedMap _ hAV.isClosed_compl
    have heq : (Subtype.val : A → X) '' ((Subtype.val : A → X) ⁻¹' V)ᶜ = A \ V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, hv⟩
        exact ⟨⟨x, hx⟩, hv, rfl⟩
    exact heq ▸ h
  have hBc : IsClosed (B \ V) := by
    have h := hB.isClosedEmbedding_subtypeVal.isClosedMap _ hBV.isClosed_compl
    have heq : (Subtype.val : B → X) '' ((Subtype.val : B → X) ⁻¹' V)ᶜ = B \ V := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, hv⟩
        exact ⟨⟨x, hx⟩, hv, rfl⟩
    exact heq ▸ h
  apply isClosed_compl_iff.mp
  have heq : ((Subtype.val : ↥(A ∪ B) → X) ⁻¹' V)ᶜ =
      (Subtype.val : ↥(A ∪ B) → X) ⁻¹' ((A \ V) ∪ (B \ V)) := by
    ext x
    constructor
    · intro hx
      exact x.property.elim (fun ha => Or.inl ⟨ha, hx⟩) (fun hb => Or.inr ⟨hb, hx⟩)
    · exact fun hx => hx.elim And.right And.right
  rw [heq]
  exact (hAc.union hBc).preimage continuous_subtype_val
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.abzu
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {K F : Set X} {j : V2 → X}
    (P : uY e K j) (hF : IsCompact F)
    (hPF : ∀ z ∈ D ×ˢ I, P.map z ∈ F ↔ z.1 ∈ Q)
    (ahi : IsOpen ((Subtype.val : F → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4))))) :
    let Z := F ∪ P.wR
    let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
    let rE := P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4))
    let U := (Subtype.val : Z → X) ⁻¹' coreᶜ
    let V := (Subtype.val : Z → X) ⁻¹' (P.wR ∪ rE)
    IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      Disjoint F core ∧ rE ⊆ F := by
  dsimp only
  let core := P.map '' (closedBall (0 : V2) (1 / 2) ×ˢ J)
  let rE := P.map '' (Q ×ˢ Ioo (-(3 / 4 : ℝ)) (3 / 4))
  have cQ : closedBall (0 : V2) (1 / 2) ×ˢ J ⊆ D ×ˢ I := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact ⟨closedBall_subset_closedBall (by norm_num) hx, by
      constructor <;> linarith [ht.1, ht.2]⟩
  have lP : IsCompact core :=
    ((isCompact_closedBall (0 : V2) (1 / 2)).prod isCompact_Icc).image_of_continuousOn
      (P.polyhedral.continuousOn.mono cQ)
  have hdisj : Disjoint F core := by
    apply disjoint_left.mpr
    rintro x hxF ⟨⟨z, t⟩, hzt, rfl⟩
    have hQ := (hPF (z, t) (cQ hzt)).mp hxF
    have hn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hQ
    have hz : ‖z‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hzt.1
    linarith
  have sW : rE ⊆ F := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact (hPF (z, t) ⟨sphere_subset_closedBall hz, by
      constructor <;> linarith [ht.1, ht.2]⟩).mpr hz
  have hFB : F ∩ P.wR ⊆ rE := by
    rintro x ⟨hxF, ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩⟩
    have hQ := (hPF (z, t) ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩).mp hxF
    exact ⟨(z, t), ⟨hQ, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩
  have hVF : IsOpen ((Subtype.val : F → X) ⁻¹' (P.wR ∪ rE)) := by
    have heq : (Subtype.val : F → X) ⁻¹' (P.wR ∪ rE) =
        (Subtype.val : F → X) ⁻¹' rE := by
      ext x
      exact ⟨fun hx => hx.elim (fun h => hFB ⟨x.property, h⟩) id, Or.inr⟩
    rw [heq]
    exact ahi
  have hVB : IsOpen ((Subtype.val : P.wR → X) ⁻¹' (P.wR ∪ rE)) := by
    have heq : (Subtype.val : P.wR → X) ⁻¹' (P.wR ∪ rE) = univ := by
      ext x
      exact ⟨fun _ => mem_univ x, fun _ => Or.inl x.property⟩
    rw [heq]
    exact isOpen_univ
  refine ⟨lP.isClosed.isOpen_compl.preimage continuous_subtype_val,
    abzt hF.isClosed (P.brI (by norm_num)).isClosed
      hVF hVB, ?_, hdisj, sW⟩
  apply eq_univ_of_forall
  intro x
  rcases x.property with hxF | hxB
  · exact Or.inl (fun hx => disjoint_left.mp hdisj hxF hx)
  · exact Or.inr (Or.inl hxB)
theorem uY.abzv
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {K F : Set X} {j : V2 → X}
    (P : uY e K j)
    (hPF : ∀ z ∈ D ×ˢ I, P.map z ∈ F ↔ z.1 ∈ Q) :
    let Z := F ∪ P.wR
    let core := P.map '' bzq.core
    let V := (Subtype.val : Z → X) ⁻¹' (P.map '' bzq.cover)
    ContractibleSpace V ∧
      IsPathConnected (((Subtype.val : Z → X) ⁻¹' coreᶜ) ∩ V) := by
  dsimp only
  let Z := F ∪ P.wR
  have hcover : bzq.cover ⊆ D ×ˢ I := by
    rintro ⟨x, t⟩ (hx | hx)
    · exact ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
    · exact ⟨sphere_subset_closedBall hx.1, by
        constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have lP : bzq.core ⊆ D ×ˢ I := by
    rintro ⟨x, t⟩ hx
    exact ⟨closedBall_subset_closedBall (by norm_num) hx.1, by
      constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have hVZ : P.map '' bzq.cover ⊆ Z := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hb | hl
    · exact Or.inr ⟨z, by simpa only [bzq.block, neg_div] using hb, rfl⟩
    · exact Or.inl ((hPF z (hcover (Or.inr hl))).mpr hl.1)
  have hemb : Topology.IsEmbedding (fun z : bzq.cover => P.map z) :=
    P.embedding.isEmbedding.comp (Topology.IsEmbedding.inclusion hcover)
  have hrange : range (fun z : bzq.cover => P.map z) =
      P.map '' bzq.cover := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let H : bzq.cover ≃ₜ (P.map '' bzq.cover) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let : ContractibleSpace bzq.cover := bzq.abzw
  let : ContractibleSpace (P.map '' bzq.cover) := H.symm.contractibleSpace
  let T : ((Subtype.val : Z → X) ⁻¹' (P.map '' bzq.cover)) ≃ₜ
      (P.map '' bzq.cover) :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by simpa using hVZ)
  refine ⟨T.contractibleSpace, ?_⟩
  have himage : P.map '' (bzq.cover \ bzq.core) =
      (P.map '' bzq.cover) \ (P.map '' bzq.core) := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, heq⟩
      exact hn ((P.injective (lP hw) (hcover hz) heq) ▸ hw)
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      exact ⟨z, ⟨hz, fun hc => hn ⟨z, hc, rfl⟩⟩, rfl⟩
  have hp : IsPathConnected (P.map '' (bzq.cover \ bzq.core)) :=
    bzq.abzx.image'
      (P.polyhedral.continuousOn.mono (sdiff_subset.trans hcover))
  have hpZ := hp.preimage_coe ((image_mono sdiff_subset).trans hVZ)
  have heq : ((Subtype.val : Z → X) ⁻¹' (P.map '' bzq.core)ᶜ) ∩
      ((Subtype.val : Z → X) ⁻¹' (P.map '' bzq.cover)) =
      (Subtype.val : Z → X) ⁻¹' (P.map '' (bzq.cover \ bzq.core)) := by
    rw [himage]
    ext x
    exact and_comm
  rw [heq]
  exact hpZ
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.eD4
    {X ι : Type*} [Qb X]
    {e : ι → Qh X V3} {K U F : Set X} {j : V2 → X}
    (P : uY e K j) (j8 : U ∩ frontier K = F)
    (cQ : MapsTo P.map (D ×ˢ I) U) :
    ∀ z ∈ D ×ˢ I, P.map z ∈ F ↔ z.1 ∈ Q := by
  intro z hz
  rw [← j8, mem_inter_iff, and_iff_right (cQ hz)]
  exact P.proper z hz
theorem rfT
    {X : Type*} [Qb X] {K U F W : Set X}
    (j8 : U ∩ frontier K = F)
    (hW : IsOpen ((Subtype.val : frontier K → X) ⁻¹' W)) :
    IsOpen ((Subtype.val : F → X) ⁻¹' W) := by
  exact hW.preimage (continuous_inclusion (j8.symm.subset.trans inter_subset_right))
theorem rfR
    {X : Type*} [Qb X] {K H L Y F : Set X}
    (j8 : Y ∩ frontier K = F) (hFH : F ⊆ interior H)
    (cW : frontier L = frontier K ∪ (frontier H ∩ (interior K)ᶜ)) :
    (interior H ∩ Y) ∩ frontier L = F := by
  rw [cW]
  apply Subset.antisymm
  · rintro x ⟨⟨hxH, hxY⟩, hxK | hxH'⟩
    · exact j8.subset ⟨hxY, hxK⟩
    · exact (hxH'.1.2 hxH).elim
  · intro x hx
    exact ⟨⟨hFH hx, (j8.superset hx).1⟩, Or.inl (j8.superset hx).2⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qj U] [Qp ℝ U]
  [Qj V] [Qp ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qh M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
def eic (i : Fin D.length) (a b : Finset V3) : AffineSubspace ℝ V3 :=
  affineSpan ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3)) ⊓
    affineSpan ℝ (b : Set V3)
def iTX (i : Fin D.length) (a b : Finset V3) : Set V3 :=
  {z | z ∈ D.eic i a b ∧
    Module.finrank ℝ (D.eic i a b).direction = 0}
def cw7 : Set s.Carrier :=
  ⋃ i : Fin D.length, ⋃ old : (D.prior i.val).faces,
    ⋃ a ∈ (D.motions i).aJV.faces,
      ⋃ b ∈ ((D.motions i).targets old).faces,
        (D.aP8 i).lower.symm '' D.iTX i a b
omit [FiniteDimensional ℝ V] in
theorem mWe (i : Fin D.length) (a b : Finset V3) :
    (D.iTX i a b).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  have hxy := (D.eic i a b).vsub_mem_direction hx.1 hy.1
  rw [Submodule.finrank_eq_zero.mp hx.2, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hxy
  exact hxy
omit [FiniteDimensional ℝ V] in
theorem mWc : D.cw7.Finite := by
  apply Set.finite_iUnion
  intro i
  let : Fintype (D.prior i.val).faces :=
    (D.a9B.subset (D.fvU i.val)).fintype
  apply Set.finite_iUnion
  intro old
  exact ((D.motions i).duy.subset (D.motions i).cw6).biUnion
    fun a _ ↦ ((D.motions i).cMA old).biUnion
      fun b _ ↦ (D.mWe i a b).image _
theorem kj9
    (hcard : ∀ a ∈ K.faces, a.card ≤ 3)
    {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((D.states D.length).map x)) =
      step.projection (step.inclusion ((D.states D.length).map y)))
    (hex : step.projection (step.inclusion ((D.states D.length).map x)) ∉ D.cw7) :
    ∃ (i : Fin D.length) (x' y' : V) (old : (D.prior i.val).faces) (a b : Finset V3),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ convexHull ℝ (D.face i : Set V) ∧ x' ∉ (D.prior i.val).space ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V)) ∧
      a ∈ (D.motions i).aJV.faces ∧ a ∉ (D.motions i).aH3.faces ∧
      b ∈ ((D.motions i).targets old).faces ∧ a.card = 3 ∧ b.card = 3 ∧
      (D.face i).card = 3 ∧ old.val.card = 3 ∧
      (D.aP8 i).upper ((D.states D.length).map x') ∈ intrinsicInterior ℝ
        (convexHull ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3))) ∧
      (D.aP8 i).lower (step.projection (step.inclusion ((D.states D.length).map y'))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      affineSpan ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = ⊤ := by
  obtain ⟨i, x', y', old, a, b, hswap, aGG, ajL, bzl,
    ha, ha0, hb, hxa, hyb, hac, hbc, hspan, hrank⟩ :=
    D.abfb hx hy hne hxy
  have ha3 := hac.trans (D.fvQ hcard (D.cMC.subset ⟨i, rfl⟩).1)
  have hb3 := hbc.trans (D.fvQ hcard (D.fvU i.val old.property))
  have hpair : step.projection (step.inclusion ((D.states D.length).map x')) =
      step.projection (step.inclusion ((D.states D.length).map y')) := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  have hbase : step.projection (step.inclusion ((D.states D.length).map x')) =
      step.projection (step.inclusion ((D.states D.length).map x)) := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hxy.symm
  have b1h : (D.states D.length).map x' ∈ (D.aP8 i).upper.source :=
    ((D.states D.length).retained
      ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩ aGG).1
  have bBJ := (D.aP8 i).kj6 b1h
  have hzero : Module.finrank ℝ (D.eic i a b).direction ≠ 0 := by
    intro hzero
    apply hex
    apply mem_iUnion.mpr ⟨i, ?_⟩
    apply mem_iUnion.mpr ⟨old, ?_⟩
    apply mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    apply mem_iUnion₂.mpr ⟨b, hb, ?_⟩
    refine ⟨(D.aP8 i).upper ((D.states D.length).map x'), ⟨?_, hzero⟩, ?_⟩
    · refine ⟨convexHull_subset_affineSpan _ (intrinsicInterior_subset hxa), ?_⟩
      rw [(D.aP8 i).gVc, hpair]
      exact convexHull_subset_affineSpan _ (intrinsicInterior_subset hyb)
    · rw [(D.aP8 i).gVc]
      exact ((D.aP8 i).lower.left_inv bBJ).trans hbase
  change Module.finrank ℝ (D.eic i a b).direction + 3 =
    (a.card - 1) + (b.card - 1) at hrank
  have haa : a.card = 3 := by omega
  have hbb : b.card = 3 := by omega
  have dgV : (D.face i).card = 3 := by
    have h := D.fvQ hcard (D.cMC.subset ⟨i, rfl⟩).1
    omega
  have e3d : old.val.card = 3 := by
    have h := D.fvQ hcard (D.fvU i.val old.property)
    omega
  exact ⟨i, x', y', old, a, b, hswap, aGG, ajL, bzl,
    ha, ha0, hb, haa, hbb, dgV, e3d, hxa, hyb, hspan⟩
end a9E
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.abbm
    {E Y X ι : Type*} [Qb E] [Qb Y]
    [Qb X] [T2Space X]
    {e : ι → Qh X V3} {f : E → X} {g : Y → X}
    {S U : Set E} {T V : Set Y} {R : Set X}
    (hS : Qi S) (hT : Qi T) (hUS : U ⊆ S) (hVT : V ⊆ T)
    (hU : IsOpen ((Subtype.val : S → E) ⁻¹' U))
    (hV : IsOpen ((Subtype.val : T → Y) ⁻¹' V))
    (hf : Qu f S) (hg : Qu g T)
    (H : U ≃ₜ V) (aas : ∀ x : U, g (H x) = f x)
    (p : aac f S → aac f S)
    (hunique : ∀ (x : aac f S) (y : E), y ∈ S →
      f x = f y → (x : E) ≠ y → y = (p x : E))
    (an4 : aac g T ⊆ V)
    (a b : U) (hab : f a = f b) (hne : (a : E) ≠ b)
    (C : arZ e f S R a b)
    (W0 : Set X) (hW0 : IsOpen W0) (fMi : f a ∈ W0) :
    ∃ C' : arZ e g T R (H a) (H b),
      (C'.chart : X → V3) = C.chart ∧ C'.chart.source ⊆ C.chart.source ∧
      C'.chart.source ⊆ W0 ∧ g '' T ∩ C'.chart.source = f '' S ∩ C'.chart.source := by
  have b0H : ∀ x ∈ S, f x = f a → x ∈ U := by
    intro x hx hxa
    exact abbn p hunique (hUS a.property) (hUS b.property)
      hab hne a.property b.property ⟨hx, hxa⟩
  have hga : g (H a) = g (H b) := (aas a).trans (hab.trans (aas b).symm)
  have hgab : (H a : Y) ≠ H b := by
    intro h
    exact hne (congrArg Subtype.val (H.injective (Subtype.ext h)))
  have hfnew : ∀ x ∈ T, g x = f a → x ∈ V := by
    intro x hx hxa
    by_cases heq : x = (H a : Y)
    · exact heq ▸ (H a).property
    · apply an4
      exact ⟨hx, H a, hVT (H a).property, hxa.trans (aas a).symm, heq⟩
  obtain ⟨W, hW, haW, fI9, gUL, e2S, a6E⟩ :=
    abbo hS hT hUS hVT hU hV hf hg H aas
      b0H hfnew W0 hW0 fMi
  have hbW : f b ∈ W := hab ▸ haW
  let A := C.left ∩ f ⁻¹' W
  let B := C.right ∩ f ⁻¹' W
  let L := (fun z : U ↦ (H z : Y)) '' (Subtype.val ⁻¹' A)
  let N := (fun z : U ↦ (H z : Y)) '' (Subtype.val ⁻¹' B)
  have hfS : Qv (fun z : S ↦ f z) := continuousOn_iff_continuous_domRestrict.mp hf
  have hA : IsOpen ((Subtype.val : S → E) ⁻¹' A) := C.bEg.inter (hW.preimage hfS)
  have hB : IsOpen ((Subtype.val : S → E) ⁻¹' B) := C.bEh.inter (hW.preimage hfS)
  obtain ⟨hLS, hLo, hLe, eMu⟩ := q5h hUS hVT hV H aas hA
    (C.brY.comp (IsEmbedding.inclusion inter_subset_left))
  obtain ⟨hNS, hNo, hNe, hNim⟩ := q5h hUS hVT hV H aas hB
    (C.brZ.comp (IsEmbedding.inclusion inter_subset_left))
  have himage (B0 : Set E) (hB0 : B0 ⊆ S) (z : X) (hz : z ∈ W) :
      z ∈ f '' (U ∩ (B0 ∩ f ⁻¹' W)) ↔ z ∈ f '' B0 := by
    constructor
    · rintro ⟨u, ⟨_, hu, _⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨gUL u (hB0 hu) hz, hu, hz⟩, rfl⟩
  let chart := C.chart.restrOpen W hW
  refine ⟨⟨chart, L, N, hLS, hNS, hLo, hNo, ?_, ?_, ?_, hLe, hNe,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, fun _ h ↦ h.1, fun _ h ↦ fI9 h.2, ?_⟩
  · apply disjoint_left.mpr
    rintro z ⟨u, hu, aw6⟩ ⟨v, hv, atL⟩
    have huv : u = v := H.injective (Subtype.ext (aw6.trans atL.symm))
    exact disjoint_left.mp C.disjoint hu.1 (huv.symm ▸ hv.1)
  · rcases C.labels with ⟨haL, hbN⟩ | ⟨haN, hbL⟩
    · exact Or.inl ⟨⟨a, ⟨haL, haW⟩, rfl⟩, ⟨b, ⟨hbN, hbW⟩, rfl⟩⟩
    · exact Or.inr ⟨⟨a, ⟨haN, haW⟩, rfl⟩, ⟨b, ⟨hbL, hbW⟩, rfl⟩⟩
  · exact (aas a).symm ▸ (show f a ∈ chart.source from ⟨C.point, haW⟩)
  · ext z
    constructor
    · rintro ⟨hzT, hzC, hzW⟩
      let u : U := H.symm ⟨z, e2S z hzT hzW⟩
      have aw6 : (H u : Y) = z := congrArg Subtype.val
        (H.apply_symm_apply ⟨z, e2S z hzT hzW⟩)
      have huf : f u = g z := (aas u).symm.trans (congrArg g aw6)
      have huC : f u ∈ C.chart.source := huf.symm ▸ hzC
      have huW : f u ∈ W := huf.symm ▸ hzW
      rcases C.aS1.subset ⟨hUS u.property, huC⟩ with huL | huN
      · exact Or.inl ⟨u, ⟨huL, huW⟩, aw6⟩
      · exact Or.inr ⟨u, ⟨huN, huW⟩, aw6⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · have huC := (C.aS1.symm.subset (Or.inl hu.1)).2
        have hgt : g (H u) ∈ chart.source := (aas u).symm ▸
          (show f u ∈ chart.source from ⟨huC, hu.2⟩)
        exact ⟨hVT (H u).property, hgt⟩
      · have huC := (C.aS1.symm.subset (Or.inr hu.1)).2
        have hgt : g (H u) ∈ chart.source := (aas u).symm ▸
          (show f u ∈ chart.source from ⟨huC, hu.2⟩)
        exact ⟨hVT (H u).property, hgt⟩
  · intro k
    apply (amL _).mpr
    exact ((amL _).mp (C.compatible k)).mono
      ((e k).symm.trans chart).open_source (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  · intro z hz
    rw [eMu, himage C.left C.b7Z z hz.2]
    exact C.blR z hz.1
  · intro z hz
    rw [hNim, himage C.right C.b70 z hz.2]
    exact C.blS z hz.1
  · rcases C.region with hi | ⟨hr, hf'⟩
    · exact Or.inl (fun _ hz ↦ hi hz.1)
    · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hf' z hz.1⟩
  · ext z
    constructor
    · rintro ⟨hz, hzc, hzw⟩
      exact ⟨(a6E.subset ⟨hz, hzw⟩).1, hzc, hzw⟩
    · rintro ⟨hz, hzc, hzw⟩
      exact ⟨(a6E.symm.subset ⟨hz, hzw⟩).1, hzc, hzw⟩
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
theorem kgT {ι : Type*}
    (a r : ι → Set V4) (ha : ∀ i, c8 V3 (a i) (r i))
    (haS : ∀ i, a i ⊆ sphere)
    (hopen : ∀ i, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a i \ r i)))
    (hdis : Pairwise fun i j => Disjoint (a i) (a j)) (i : ι) :
    c8 V3 (sphere \ (a i \ r i)) (r i) ∧
      (∀ j : {j : ι // j ≠ i}, a j ⊆ (sphere \ (a i \ r i)) \ r i) ∧
      ((sphere \ (a i \ r i)) \ ⋃ j : {j : ι // j ≠ i}, a j \ r j) =
        sphere \ ⋃ j, a j \ r j ∧
      ∀ j, r j ⊆ sphere \ ⋃ k, a k \ r k := by
  classical
  refine ⟨(ha i).iQm (haS i) (hopen i), ?_, ?_, ?_⟩
  · intro j x hx
    have hxi : x ∉ a i := fun hi => disjoint_left.mp (hdis j.property) hx hi
    exact ⟨⟨haS j hx, fun h => hxi h.1⟩, fun hr => hxi ((ha i).1 hr)⟩
  · ext x
    constructor
    · rintro ⟨⟨hxS, hxi⟩, bcD⟩
      refine ⟨hxS, ?_⟩
      intro eCz
      obtain ⟨j, hxj⟩ := mem_iUnion.mp eCz
      by_cases hji : j = i
      · exact hxi (hji ▸ hxj)
      · exact bcD (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩)
    · rintro ⟨hxS, eCz⟩
      refine ⟨⟨hxS, fun hx => eCz (mem_iUnion.mpr ⟨i, hx⟩)⟩, ?_⟩
      intro bcD
      obtain ⟨j, hxj⟩ := mem_iUnion.mp bcD
      exact eCz (mem_iUnion.mpr ⟨j, hxj⟩)
  · intro j x hx
    refine ⟨haS j ((ha j).1 hx), ?_⟩
    intro eCz
    obtain ⟨k, hxk, hxrk⟩ := mem_iUnion.mp eCz
    by_cases hjk : j = k
    · exact hxrk (hjk ▸ hx)
    · exact disjoint_left.mp (hdis hjk) ((ha j).1 hx) hxk
end Set
end
