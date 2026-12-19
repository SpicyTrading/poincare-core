/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Connected.Clopen
import PoincareCore.Part164
import PoincareCore.Part163
import PoincareCore.Part165
import PoincareCore.Part162
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => AddCircle
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => DecidableEq
local notation:max "Qi" => IsCompact
local notation:max "Qj" => AffineSubspace
local notation:max "Qk" => Continuous
local notation:max "Ql" => ChartedSpace
local notation:max "Qm" => IsLocalDiffeomorphAt
local notation:max "Qn" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qd M]
  [Ql E₃ M] [IsManifold (𝓡 3) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qd L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Ql E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wP2
    (p : ℕ → (G).point) (hp : ∀ k, 0 < (G).scalar (p k))
    (hd : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9 (bo4 (G) p hp hd) J)
    (hJ : UniqueDiffOn ℝ J) (N : d9 (C.limit.flow.metric 0))
    (m : ℕ) (hm : m + 1 ≤ Nat.floor N.epsilon⁻¹)
    {K : Set C.limit.rS.carrier} (hK : IsCompact K) (hNK : N.carrier ⊆ K)
    (tau : ℝ) (kB : 0 < tau)
    (hold : ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (fun z v w => N.scale⁻¹ ^ 2 *
            oP (C.limit.flow.metric 0) N.cO z v w)
              (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤
                tau / 2) :
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧
      let B : abl := fun z v w => N.scale⁻¹ ^ 2 *
        avJ (C.embedding k) N.cO 0 z v w
      akJ N.epsilon B ∧
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => vh B
          (chartAt E₂ q) y a b - ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau := by
  let lambda := N.scale⁻¹ ^ 2
  have aaY : 0 ≤ lambda := sq_nonneg _
  let rho := tau / (2 * (lambda + 1))
  have jD : 0 < rho := div_pos kB (by positivity)
  have hprod : lambda * rho + tau / 2 ≤ tau := by
    have he : 2 * (lambda + 1) * rho = tau := by dsimp [rho]; field_simp
    nlinarith
  filter_upwards [wP3
    R p hp hd C hJ N m hm hK hNK rho jD] with k hk
  let B := avJ (C.embedding k) N.cO 0
  let D := oP (C.limit.flow.metric 0) N.cO
  have h0 : (0 : ℝ) ∈ Icc (-C.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  have hB : akJ N.epsilon B :=
    wOJ (C.embedding k)
      (C.exhaustion.ak0 k) N.acz
        (fun _ hz => hk.1 (hNK (N.a4z hz.2))) h0
  have hD : akJ N.epsilon D :=
    b2g
      (C.limit.flow.metric 0) N.acz
  refine ⟨hk.1, hB.const_mul, ?_⟩
  intro q s hs j hj a b
  have hx : (0, s) ∈ (chartAt E₂ q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hs⟩
    simpa only [aVm] using
      (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  exact (wNS B D q s lambda j a b
    ((hB q a b).contDiffAt (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hx))
    ((hD q a b).contDiffAt (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hx))
    (hk.2 q s hs j hj a b).le (hold q s hs j hj a b)).trans
      (by simpa only [abs_of_nonneg aaY] using hprod)
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open aOe ah8 hIy
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qd M] [T2Space M]
  [Ql (Qe ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
omit [T2Space M] in
private theorem ckU (g : RiemannianMetric n M) (p : M)
    (v : TangentSpace (𝓡 n) p) (c : ℝ) :
    g.cV p (c • v) = |c| * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
omit [T2Space M] in
private theorem kUi (g : RiemannianMetric n M) (D : aO g)
    (x : M) (u v : TangentSpace (𝓡 n) x) (a : ℝ) :
    D.curvature x u (a • v) (a • v) = a ^ 2 • D.curvature x u v v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change D.jW x u (a • v) w (a • v) =
    inner ℝ (a ^ 2 • D.curvature x u v v) w
  rw [real_inner_smul_left]
  change D.jW x u (a • v) w (a • v) =
    a ^ 2 * D.jW x u v w v
  rw [D.bxr, D.bst]
  ring
theorem ock
    (g : RiemannianMetric n M) (D : aO g) {R : ℝ}
    {e : Qe ℝ (Fin n) → M}
    (he : Qn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (oC : (mfderiv (𝓡 n) (𝓡 n) e 0).IsInvertible)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    {v : Qe ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hmin : g.edist (e ((-β) • v)) (e v) =
      ENNReal.ofReal ((1 + β) * ‖v‖)) :
    (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  apply fGY
  apply (injective_iff_map_eq_zero _).mpr
  change ∀ w : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) e v w = 0 → w = 0
  intro w hw
  by_contra hw0
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hR : 0 < R := (norm_nonneg v).trans_lt hvR
  have as4 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e 0 :=
    he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (sub_pos.mpr hvR) ‖v‖
  let I₀ := Ioo (-(1 + δ)) (1 + δ)
  let q : ℝ → M := fun t => e (t • v)
  let J₀ : (t : ℝ) → TangentSpace (𝓡 n) (q t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  have hdom : ∀ t ∈ I₀, t • v ∈ Metric.ball 0 R := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have htime : |t| ≤ 1 + δ := (abs_lt.mpr ht).le
    have hmul := mul_le_mul_of_nonneg_right htime (norm_nonneg v)
    nlinarith
  have hI₀ : IsOpen I₀ := isOpen_Ioo
  have bzO : g.og q I₀ := fun t ht => ow v hv t (hdom t ht)
  have hq : Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I₀ := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact hdom
  have hJ₀ : ∀ t ∈ I₀, ContDiffAt ℝ ∞ (af5 q (q t) J₀) t := by
    intro t ht
    exact kUj v w
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hdom t ht))) (mem_extChartAt_source _)
  have kUk : ∀ t ∈ I₀,
      afs g q (afs g q J₀ 1) 1 t =
        -D.curvature (q t) (J₀ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    intro t ht
    exact eq_neg_of_add_eq_zero_left
      (g.oal D he ow hv w (hdom t ht))
  have hzero : (0 : ℝ) ∈ I₀ := by constructor <;> linarith
  have kUl : afs g q J₀ 1 0 ≠ 0 := by
    rw [g.glx as4 v w]
    intro hzero
    apply hw0
    apply oC.injective
    simpa only [map_zero] using hzero
  let f : ℝ → ℝ := fun t => (1 + β) * t + (-β)
  let γ := q ∘ f
  let J : (t : ℝ) → TangentSpace (𝓡 n) (γ t) := fun t => J₀ (f t)
  let I := f ⁻¹' I₀
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hI : IsOpen I := hI₀.preimage hf.continuous
  have hγ : Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I :=
    hq.comp hf.contMDiff.contMDiffOn (fun _ ht => ht)
  have eHB : g.og γ I := bzO.bip (1 + β) (-β)
  have hsub : Icc (-δ / 4) (1 + δ / 4) ⊆ I := by
    intro t ht
    change f t ∈ I₀
    dsimp [f, I₀]
    have hA : 0 ≤ 1 + β := by linarith
    have hprod : (1 + β) * (δ / 4) ≤ δ / 2 := by
      have hβδ := mul_le_mul_of_nonneg_right hβ1 hδ.le
      nlinarith
    constructor
    · have htl := mul_le_mul_of_nonneg_left ht.1 hA
      nlinarith
    · have htu := mul_le_mul_of_nonneg_left ht.2 hA
      nlinarith
  have h01 : Icc (0 : ℝ) 1 ⊆ I := by
    intro t ht
    apply hsub
    constructor <;> linarith [ht.1, ht.2]
  have hJ : ∀ t ∈ I, ContDiffAt ℝ ∞ (af5 γ (γ t) J) t := by
    intro t ht
    exact (hJ₀ (f t) ht).comp t hf.contDiffAt
  have hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    intro t ht
    have hqt := hq.contMDiffAt (hI₀.mem_nhds (h01 ht))
    dsimp only [γ, J, Function.comp_def, f]
    rw [kUf g hI₀ hq hJ₀ (h01 ht),
      kUk _ (h01 ht), gql hqt]
    rw [kUi, smul_neg]
  have hJ1 : J 1 = 0 := by
    change J₀ ((1 + β) * 1 + (-β)) = 0
    rw [show (1 + β : ℝ) * 1 + (-β) = 1 by ring]
    exact (d2X v w
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))).trans hw
  have agt : 0 < 1 + β := by linarith
  have hc : β / (1 + β) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hβ.le (le_of_lt agt)
    · exact (div_le_iff₀ agt).2 (by linarith)
  have hJc : J (β / (1 + β)) = 0 := by
    change J₀ ((1 + β) * (β / (1 + β)) + (-β)) = 0
    have heq : (1 + β : ℝ) * (β / (1 + β)) + (-β) = 0 := by
      field_simp [ne_of_gt agt]
      ring
    rw [heq]
    exact dMn e v w
  have kUo : afs g γ J 1 (β / (1 + β)) ≠ 0 := by
    have heq : (1 + β : ℝ) * (β / (1 + β)) + (-β) = 0 := by
      field_simp [ne_of_gt agt]
      ring
    have hd := hIZ g (a := 1 + β) (b := -β)
      (t := β / (1 + β)) (by rw [heq]; exact hq.contMDiffAt (hI₀.mem_nhds hzero))
      (by rw [heq]; exact (hJ₀ 0 hzero).differentiableAt (by simp))
    dsimp only [γ, J, Function.comp_def, f]
    rw [hd, heq]
    exact smul_ne_zero (ne_of_gt agt) kUl
  have eKx := oam D (a := -δ / 4) (b := 1 + δ / 4)
    (by linarith) (by linarith) hc
    hI hγ hsub hJ hjac hJ1 kUo
  obtain ⟨C, hC⟩ := bzO.bxo
    (by linarith : -(1 + δ) < 1 + δ)
  have fGZ : (C : ℝ) = ‖v‖ :=
    (hC 0 hzero).symm.trans (oM v hv 0 (by simp))
  have bRT : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = (1 + β) * ‖v‖ := by
    intro t ht
    have hqt := hq.contMDiffAt (hI₀.mem_nhds (h01 ht))
    dsimp only [γ, Function.comp_def, f]
    rw [gql hqt, ckU,
      abs_of_pos agt, hC _ (h01 ht), fGZ]
  have hn := oak g D
    (a := -δ / 4) (b := 1 + δ / 4) (c := β / (1 + β))
    (by linarith) (by linarith)
    (by constructor
        · exact div_pos hβ agt
        · exact (div_lt_iff₀ agt).2 (by linarith))
    hI hγ eHB hsub hJ hjac hJ1 eKx
    (mul_pos agt (norm_pos_iff.mpr hv0)) bRT
    (by simpa [γ, q, f, show (1 + β : ℝ) + -β = 1 by ring] using hmin)
  exact hn hJc
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qd M]
  [Ql (Qe ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem advu (A : d9 g)
    (f : aZ → ℝ) (hf : Qk f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {S : Set M} (hS : IsPreconnected S) (hsub : S ⊆ A.carrier)
    (kO : Disjoint S (range (fun q => A.cO (q, f q)))) :
    S ⊆ A.bUg f ∨ S ⊆ A.a9l f := by
  have hc := (A.afX.continuousOn.snd.sub
    (hf.comp_continuousOn A.afX.continuousOn.fst)).mono hsub
  have hne (x : M) (hx : x ∈ S) :
      (A.dD x).2 - f (A.dD x).1 ≠ 0 := by
    intro heq
    exact disjoint_left.mp kO hx
      ((A.dcq f hdom).mpr ⟨hsub hx, sub_eq_zero.mp heq⟩)
  rcases hS.mapsTo_Ioi_or_Iio hc hne with h | h
  · exact Or.inr (fun x hx => ⟨hsub hx, sub_pos.mp (h hx)⟩)
  · exact Or.inl (fun x hx => ⟨hsub hx, sub_neg.mp (h hx)⟩)
theorem l7O (A B : d9 g)
    (f : aZ → ℝ) (hf : Qk f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hsq : s < -B.epsilon⁻¹ / 2)
    (r7 : range (fun q => A.cO (q, f q)) =
      range (fun q : aZ => B.cO (q, s)))
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (hdisj : Disjoint (A.bUg f) (B.region s B.epsilon⁻¹)) :
    B.region (-B.epsilon⁻¹) s ⊆ A.bUg f := by
  have hsub : B.region (-B.epsilon⁻¹) s ⊆ A.carrier :=
    fun x hx => hneg ⟨hx.1, hx.2.1, hx.2.2.trans hsq⟩
  have kO : Disjoint (B.region (-B.epsilon⁻¹) s)
      (range (fun q => A.cO (q, f q))) := by
    rw [r7]
    apply disjoint_left.mpr
    rintro x hx ⟨q, rfl⟩
    have hz : (q, s) ∈ B.acG := ⟨mem_univ _, hs⟩
    have heq := congrArg Prod.snd (B.aib hz)
    exact (ne_of_lt hx.2.2) heq
  rcases A.advu f hf hdom
    (B.aXh le_rfl hs.2.le hs.1).2 hsub kO with h | h
  · exact h
  exfalso
  let q := (A.dD A.center).1
  have hxB : A.cO (q, f q) ∈ B.carrier := by
    have hx : A.cO (q, f q) ∈ range
        (fun q : aZ => B.cO (q, s)) := r7 ▸ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact B.acj ⟨mem_univ _, hs⟩
  obtain ⟨x, hxB, fPz⟩ := mem_closure_iff_nhds.mp
    (A.gJR f hdom q)
    B.carrier (B.rO.mem_nhds hxB)
  have bLi : (B.dD x).2 < s := by
    rcases lt_trichotomy (B.dD x).2 s with hlt | heq | hgt
    · exact hlt
    · exfalso
      have bTk : x ∈ range (fun q => A.cO (q, f q)) := by
        rw [r7]
        refine ⟨(B.dD x).1, ?_⟩
        change B.cO ((B.dD x).1, s) = x
        rw [← heq, Prod.mk.eta, B.aif hxB]
      exact (ne_of_lt fPz.2) ((A.dcq f hdom).mp bTk).2
    · exact False.elim (disjoint_left.mp hdisj fPz
        ⟨hxB, hgt, (B.aa3 x hxB).2.2⟩)
  exact disjoint_left.mp (A.advv f) fPz
    (h ⟨hxB, (B.aa3 x hxB).2.1, bLi⟩)
theorem advw (A B : d9 g)
    (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q => A.cO (q, f q)) =
      range (fun q : aZ => B.cO (q, s)))
    (hdisj : Disjoint (A.bUg f) (B.region s B.epsilon⁻¹))
    (jG : B.region (-B.epsilon⁻¹) s ⊆ A.bUg f)
    {x : M} (hxA : x ∈ A.carrier) (hxB : x ∈ B.carrier) :
    s < (B.dD x).2 ↔ f (A.dD x).1 <
      (A.dD x).2 := by
  have heq : (B.dD x).2 = s ↔
      (A.dD x).2 = f (A.dD x).1 := by
    constructor
    · intro hx
      apply ((A.dcq f hdom).mp ?_).2
      rw [r7]
      refine ⟨(B.dD x).1, ?_⟩
      change B.cO ((B.dD x).1, s) = x
      rw [← hx, Prod.mk.eta, B.aif hxB]
    · intro hx
      have bTk := (A.dcq f hdom).mpr ⟨hxA, hx⟩
      rw [r7] at bTk
      obtain ⟨q, hq⟩ := bTk
      rw [← hq, B.aib ⟨mem_univ _, hs⟩]
  constructor
  · intro hpos
    rcases lt_trichotomy (A.dD x).2
        (f (A.dD x).1) with hlt | he | hgt
    · exact False.elim (disjoint_left.mp hdisj ⟨hxA, hlt⟩
        ⟨hxB, hpos, (B.aa3 x hxB).2.2⟩)
    · exact False.elim ((ne_of_gt hpos) (heq.mpr he))
    · exact hgt
  · intro hpos
    rcases lt_trichotomy (B.dD x).2 s with hlt | he | hgt
    · exact False.elim ((jG ⟨hxB, (B.aa3 x hxB).2.1, hlt⟩).2.not_gt hpos)
    · exact False.elim ((ne_of_gt hpos) (heq.mp he))
    · exact hgt
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
theorem advx (A B : d9 g)
    (f : aZ → ℝ) (hf : Qk f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q => A.cO (q, f q)) =
      range (fun q : aZ => B.cO (q, s)))
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (ars : ∀ x ∈ A.carrier ∩ B.carrier,
      (B.dD x).2 < B.epsilon⁻¹ / 2) :
    A.a9l f ⊆ B.carrier := by
  let P := A.a9l f ∩ B.carrier
  let K := B.cO '' (univ ×ˢ Icc s (B.epsilon⁻¹ / 2))
  have kF : B.epsilon⁻¹ / 2 < B.epsilon⁻¹ := by
    linarith [inv_pos.mpr B.epsilon_pos]
  have hK : Qi K := B.aOz hs.1 kF
  have hKsub : K ⊆ B.carrier := B.foC hs.1 kF
  have hPK : P ⊆ K := by
    intro x hx
    exact ⟨B.dD x, ⟨mem_univ _,
      ((kH x ⟨hx.1.1, hx.2⟩).mpr hx.1.2).le,
      (ars x ⟨hx.1.1, hx.2⟩).le⟩,
      B.aif hx.2⟩
  let q := (A.dD A.center).1
  have hxB : A.cO (q, f q) ∈ B.carrier := by
    have hx : A.cO (q, f q) ∈ range
        (fun q : aZ => B.cO (q, s)) := r7 ▸ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact B.acj ⟨mem_univ _, hs⟩
  obtain ⟨x, hxB, fPA⟩ := mem_closure_iff_nhds.mp
    (A.advy f hdom q)
    B.carrier (B.rO.mem_nhds hxB)
  have hsub : A.a9l f ⊆ P :=
    (A.advz f hf hdom).2.subset_of_closure_inter_subset
      ((A.kyx f hf).inter B.rO)
      ⟨x, fPA, fPA, hxB⟩ (by
        intro x hx
        exact ⟨hx.2, hKsub ((closure_minimal hPK hK.isClosed) hx.1)⟩)
  exact fun x hx => (hsub hx).2
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M] in
theorem advA (A B : d9 g)
    (f : aZ → ℝ)
    (s : ℝ) (hsq : s < -B.epsilon⁻¹ / 2)
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (j4 : A.a9l f ⊆ B.carrier) :
    A.carrier ∪ B.carrier =
      (A.carrier \ A.a9l f) ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint (A.carrier \ A.a9l f) (B.region s B.epsilon⁻¹) := by
  constructor
  · ext x
    constructor
    · rintro (hxA | hxB)
      · by_cases hx : x ∈ A.a9l f
        · exact Or.inr ⟨j4 hx,
            (kH x ⟨hxA, j4 hx⟩).mpr hx.2,
            (B.aa3 x (j4 hx)).2.2⟩
        · exact Or.inl ⟨hxA, hx⟩
      · by_cases hx : s < (B.dD x).2
        · exact Or.inr ⟨hxB, hx, (B.aa3 x hxB).2.2⟩
        · have hxA : x ∈ A.carrier := hneg ⟨hxB,
            (B.aa3 x hxB).2.1, (le_of_not_gt hx).trans_lt hsq⟩
          exact Or.inl ⟨hxA, fun ha => hx ((kH x ⟨hxA, hxB⟩).mpr ha.2)⟩
    · rintro (hx | hx)
      · exact Or.inl hx.1
      · exact Or.inr hx.1
  · apply disjoint_left.mpr
    intro x hxA hxB
    exact hxA.2 ⟨hxA.1, (kH x ⟨hxA.1, hxB.1⟩).mp hxB.2.1⟩
theorem jXD (A B : d9 g)
    (f : aZ → ℝ) (hf : Qk f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hsq : s < -B.epsilon⁻¹ / 2)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q => A.cO (q, f q)))
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (ars : A.carrier ∩ B.carrier ⊆
      A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) :
    (∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2) ∧
    A.carrier ∪ B.carrier =
      (A.carrier \ A.a9l f) ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint (A.carrier \ A.a9l f) (B.region s B.epsilon⁻¹) := by
  have hd := A.l7N B f hf hdom hs r7 ars
  have hl := A.l7O B f hf hdom s hs hsq r7.symm hneg hd
  have kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2 := by
    intro x hx
    exact A.advw B f hdom s hs r7.symm hd hl hx.1 hx.2
  have hu := A.advx B f hf hdom s hs r7.symm kH
    (fun x hx => (ars hx).2.2.2)
  exact ⟨kH, A.advA B f s hsq hneg kH hu⟩
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Pointwise
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qe Real (Fin 3)
theorem zJE
    {v : E3} (hv : ‖v‖ = 1) (c : Real) {r b s : Real}
    (hr : 0 < r) (hb : c + 2 * r ^ 2 < b) (hs : 0 < s) :
    ∃ A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v),
      (∀ x, A x = r • x) ∧
      ∃ F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
        F '' sphere (0 : E3) 1 =
          bYn v c r ∪
            (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
              (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) ∪
            agE hv b s hs.ne' A '' ah3 v := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let β := (b - c) / r ^ 2 - 2
  have hβ : 0 < β := by
    have hb' : 2 < (b - c) / r ^ 2 := (lt_div_iff₀ hr2).mpr (by linarith)
    dsimp [β]
    linarith
  let σ := s / r ^ 2
  have hσ : 0 < σ := div_pos hs hr2
  obtain ⟨B, hB⟩ := zJF hv hβ hσ
  let A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v) :=
    (LinearEquiv.smulOfNeZero Real (Hemisphere.Plane v) r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  have hA (x : Hemisphere.Plane v) : A x = r • x := rfl
  let S := agE hv (c + 2 * r ^ 2) (r ^ 2) hr2.ne' A
  have hcap : S '' bYn v (-2) 1 = bYn v c r :=
    quA hv c hr A hA
  let ψ : Real → Real := fun t => c + 2 * r ^ 2 + r ^ 2 * t
  have hS (t : Real) (q : Hemisphere.Plane v) :
      S (t • v + (q : E3)) = ψ t • v + (A q : E3) := by
    have he := (aDg hv).symm_apply_apply (t, q)
    rw [show S (t • v + (q : E3)) = agE hv
      (c + 2 * r ^ 2) (r ^ 2) hr2.ne' A (t • v + (q : E3)) from rfl,
      bgG, show inner Real v (t • v + (q : E3)) = t from
        congrArg Prod.fst he, show (Hemisphere.Plane v).orthogonalProjectionOnto
          (t • v + (q : E3)) = q from congrArg Prod.snd he]
  have ipB : Qk ψ := continuous_const.add (continuous_const.mul continuous_id)
  have mtL : StrictMono ψ := by
    intro x y hxy
    change c + 2 * r ^ 2 + r ^ 2 * x < c + 2 * r ^ 2 + r ^ 2 * y
    linarith [mul_lt_mul_of_pos_left hxy hr2]
  have ahM : ψ '' Icc (-2 + (7 / 8 : Real) ^ 2) β = Icc (c + (7 * r / 8) ^ 2) b := by
    rw [ipB.image_Icc_of_strictMono mtL]
    congr 1 <;> dsimp [ψ, β] <;> field_simp <;> ring
  have f3H : A '' sphere (0 : Hemisphere.Plane v) 1 = sphere 0 r := by
    have hAe : (A : Hemisphere.Plane v → Hemisphere.Plane v) = fun x => r • x := funext hA
    rw [hAe]
    change r • sphere (0 : Hemisphere.Plane v) 1 = _
    rw [smul_sphere' hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have a6w : S ''
      ((fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (-2 + (7 / 8 : Real) ^ 2) β ×ˢ sphere (0 : Hemisphere.Plane v) 1)) =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
    apply Subset.antisymm
    · rintro y ⟨_, ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩, rfl⟩
      refine ⟨(ψ t, A q), ⟨?_, ?_⟩, (hS t q).symm⟩
      · rw [← ahM]
        exact ⟨t, ht, rfl⟩
      · rw [← f3H]
        exact ⟨q, hq, rfl⟩
    · rintro y ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
      rw [← ahM] at ht
      rw [← f3H] at hq
      obtain ⟨z, hz, rfl⟩ := ht
      obtain ⟨x, hx, rfl⟩ := hq
      exact ⟨z • v + (x : E3), ⟨(z, x), ⟨hz, hx⟩, rfl⟩, hS z x⟩
  have j4 : S ''
      (agE hv β σ hσ.ne'
        (Diffeomorph.refl 𝓘(Real, Hemisphere.Plane v) (Hemisphere.Plane v) ∞) ''
          ah3 v) =
      agE hv b s hs.ne' A '' ah3 v := by
    rw [image_image]
    apply image_congr
    intro y _
    change agE hv (c + 2 * r ^ 2) (r ^ 2) hr2.ne' A
      (agE hv β σ hσ.ne' _ y) = _
    rw [bgG, bKP,
      dxg, bgG]
    congr 2
    dsimp [β, σ]
    field_simp
    ring
  refine ⟨A, hA, B.trans S, ?_⟩
  change (S ∘ B) '' sphere (0 : E3) 1 = _
  rw [image_comp, hB, image_union, image_union, hcap, a6w, j4]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.eZb
open Poincare.Geometry.Euclidean
private abbrev E3 := Qe Real (Fin 3)
def eAC {v : E3} (hv : ‖v‖ = 1) (φ : Real ≃ₘ[Real] Real) :
    Qg (𝓡 3) (𝓡 3) E3 E3 ∞ := by
  let C := (aDg hv).toDiffeomorph
  let P : (Real × Hemisphere.Plane v) ≃ₘ[Real] (Real × Hemisphere.Plane v) := {
    toEquiv := φ.toEquiv.prodCongr (Equiv.refl _)
    contMDiff_toFun := ((φ.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    contMDiff_invFun := ((φ.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
  exact (C.symm.trans P).trans C
theorem zRQ {v : E3} (hv : ‖v‖ = 1)
    (φ : Real ≃ₘ[Real] Real) (y : E3) :
    eAC hv φ y = φ (inner Real v y) • v +
      ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) := rfl
theorem mv0 {v : E3} (hv : ‖v‖ = 1)
    (φ : Real ≃ₘ[Real] Real) (y : E3) :
    inner Real v (eAC hv φ y) = φ (inner Real v y) :=
  cF8 hv _
theorem qyu {v : E3} (hv : ‖v‖ = 1)
    (φ : Real ≃ₘ[Real] Real) (y : E3) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (eAC hv φ y) =
      (Hemisphere.Plane v).orthogonalProjectionOnto y :=
  congrArg Prod.snd ((aDg hv).symm_apply_apply _)
theorem zRR {v : E3} (hv : ‖v‖ = 1)
    (φ : Real ≃ₘ[Real] Real) {y : E3} (hy : φ (inner Real v y) = inner Real v y) :
    eAC hv φ y = y := by
  rw [zRQ, hy]
  exact (aDg hv).apply_symm_apply y
theorem zQ7 {v : E3} (hv : ‖v‖ = 1)
    {a : Real} (ha : 0 < a) (ha1 : a < 1)
    (φ : Real ≃ₘ[Real] Real) (hmono : StrictMono φ) (hzero : φ a = 0)
    (tW : ∀ t, 1 ≤ t → φ t = t) :
    eAC hv φ '' (ah3 v ∩ {y | a ≤ inner Real v y}) =
      ah3 v := by
  have hmem (y : E3) : eAC hv φ y ∈ ah3 v ↔
      y ∈ ah3 v ∧ a ≤ inner Real v y := by
    by_cases ht : 1 ≤ inner Real v y
    · rw [zRR hv φ (tW _ ht)]
      exact (and_iff_left (ha1.le.trans ht)).symm
    have ht' : inner Real v y < 1 := lt_of_not_ge ht
    have hφt : inner Real v (eAC hv φ y) < 1 := by
      rw [mv0, ← tW 1 le_rfl]
      exact hmono ht'
    have zRS : 0 ≤ φ (inner Real v y) ↔ a ≤ inner Real v y := by
      rw [← hzero]
      exact hmono.le_iff_le
    rw [gOX hv hφt,
      gOX hv ht',
      mv0, qyu, zRS]
    constructor
    · rintro ⟨hat, hn⟩
      exact ⟨⟨ha.le.trans hat, hn⟩, hat⟩
    · rintro ⟨⟨_, hn⟩, hat⟩
      exact ⟨hat, hn⟩
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact (hmem y).mpr hy
  · intro y hy
    obtain ⟨z, rfl⟩ := (eAC hv φ).surjective y
    exact ⟨z, (hmem z).mp hy, rfl⟩
end Poincare.Manifold.kG.eZb
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qe Real (Fin 3)
theorem zPu
    {V : Type*} [Qb V] [Qc Real V] [Nontrivial V]
    {Ω : Set (Real × V)} (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω)
    {a b : Real} (hab : a < b)
    (cW : ∀ z ∈ Ioo a b, ∀ x : V, (z, x) ∈ frontier Ω ↔ ‖x‖ = 1) :
    Ioo a b ×ˢ ball (0 : V) 1 ⊆ Ω := by
  obtain ⟨M, hM⟩ := hbounded.exists_norm_le
  have hout (z : Real) (hz : z ∈ Ioo a b) (x : V) (hx : 1 < ‖x‖) : (z, x) ∉ Ω := by
    intro hin
    let T : Real := |M| + 2
    have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg M]
    let c : Real → Real × V := fun t => (z, t • x)
    have hc : Qk c := continuous_const.prodMk (continuous_id.smul continuous_const)
    have hconn : IsPreconnected (c '' Icc 1 T) := isPreconnected_Icc.image c hc.continuousOn
    have hdis : Disjoint (c '' Icc 1 T) (frontier Ω) := by
      apply disjoint_left.mpr
      rintro y ⟨t, ht, rfl⟩ hfy
      have hn := (cW z hz (t • x)).mp hfy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])] at hn
      nlinarith [norm_nonneg x, ht.1]
    have hsub : c '' Icc 1 T ⊆ Ω :=
      Poincare.Topology.c3I hΩ hconn hdis
        ⟨(z, x), ⟨1, ⟨le_rfl, hT⟩, by simp [c]⟩, hin⟩
    have hb := hM (c T) (hsub (mem_image_of_mem c ⟨hT, le_rfl⟩))
    have hxbound : ‖T • x‖ ≤ M := (norm_snd_le (c T)).trans hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hxbound
    dsimp [T] at hxbound
    nlinarith [le_abs_self M, abs_nonneg M]
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := V) (x := 0)).mpr
    (show (0 : Real) ≤ 1 by norm_num)
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have ah0 : ((a + b) / 2, x) ∈ frontier Ω :=
    (cW _ hmid x).mpr (mem_sphere_zero_iff_norm.mp hx)
  obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.mp (frontier_subset_closure ah0)
    (Ioo a b ×ˢ (univ : Set V)) (isOpen_Ioo.prod isOpen_univ) ⟨hmid, mem_univ _⟩
  have azk : y.2 ∈ ball (0 : V) 1 := by
    rw [mem_ball_zero_iff]
    rcases lt_trichotomy ‖y.2‖ 1 with hlt | heq | hgt
    · exact hlt
    · have hf := (cW y.1 hyW.1 y.2).mpr heq
      rw [frontier, hΩ.interior_eq] at hf
      exact False.elim (hf.2 hyΩ)
    · exact False.elim (hout y.1 hyW.1 y.2 hgt hyΩ)
  apply Poincare.Topology.c3I hΩ
    (isPreconnected_Ioo.prod (convex_ball (0 : V) 1).isPreconnected)
  · apply disjoint_left.mpr
    intro z hz hf
    exact (mem_ball_zero_iff.mp hz.2).ne ((cW z.1 hz.1 z.2).mp hf)
  · exact ⟨y, ⟨hyW.1, azk⟩, hyΩ⟩
theorem zPv
    {V : Type*} [Qb V] [Qc Real V] [Nontrivial V]
    (H : (Real × V) ≃ₜ E3) (F : E3 ≃ₜ E3) {a b : Real} (hab : a < b)
    (fq : ∀ z ∈ Ioo a b, ∀ x : V,
      H (z, x) ∈ F '' sphere (0 : E3) 1 ↔ ‖x‖ = 1) :
    H '' (Ioo a b ×ˢ ball (0 : V) 1) ⊆ F '' ball (0 : E3) 1 := by
  let Ω := H.symm '' (F '' ball (0 : E3) 1)
  have hΩ : IsOpen Ω := H.symm.isOpenMap _ (F.isOpenMap _ isOpen_ball)
  have hb : Bornology.IsBounded Ω :=
    (((isCompact_closedBall (0 : E3) 1).image F.continuous).image H.symm.continuous).isBounded.subset
      (image_mono (image_mono ball_subset_closedBall))
  have cW : frontier Ω = H.symm '' (F '' sphere (0 : E3) 1) := by
    rw [show Ω = _ from rfl, ← H.symm.image_frontier, ← F.image_frontier,
      frontier_ball _ one_ne_zero]
  have hsub := zPu hΩ hb hab (by
    intro z hz x
    rw [cW]
    have heq : (z, x) ∈ H.symm '' (F '' sphere (0 : E3) 1) ↔
        H (z, x) ∈ F '' sphere (0 : E3) 1 := by
      constructor
      · rintro ⟨y, hy, heq⟩
        rw [← heq, H.apply_symm_apply]
        exact hy
      · intro hy
        exact ⟨H (z, x), hy, H.symm_apply_apply _⟩
    exact heq.trans (fq z hz x))
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨y, hy, heq⟩ := hsub hz
  rw [← heq, H.apply_symm_apply]
  exact hy
theorem zPk
    {v : E3} (hv : ‖v‖ = 1) {a b u w : Real} (hab : a ≤ b)
    (hu : 0 < u) (hw : 0 < w)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (F : E3 ≃ₜ E3)
    (hF : F '' sphere (0 : E3) 1 =
      (agE hv a (-u) (neg_ne_zero.mpr hu.ne') A '' ah3 v) ∪
      ((fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
        (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1)) ∪
      (agE hv b w hw.ne' A '' ah3 v))
    {y : E3} (hy : inner Real v y ∈ Ioo b (b + w))
    (hp : (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' ball 0 1) :
    y ∈ F '' ball (0 : E3) 1 := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] Qe Real (Fin 2) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hv0; simp [hv0] at hv)).repr
  let : Nontrivial (Hemisphere.Plane v) := Module.nontrivial_of_finrank_pos
    (R := Real) (by rw [J.toLinearEquiv.finrank_eq]; norm_num)
  let H : (Real × Hemisphere.Plane v) ≃ₜ E3 :=
    ((Homeomorph.refl Real).prodCongr A.toHomeomorph).trans (aDg hv).toHomeomorph
  have hH (z : Real) (x : Hemisphere.Plane v) : H (z, x) = z • v + (A x : E3) := rfl
  have bqD (z : Real) (x : Hemisphere.Plane v) : inner Real v (H (z, x)) = z :=
    cF8 hv (z, A x)
  have fq (z : Real) (hz : z ∈ Ioo b (b + w)) (x : Hemisphere.Plane v) :
      H (z, x) ∈ F '' sphere (0 : E3) 1 ↔ ‖x‖ = 1 := by
    have ht : (z - b) / w ∈ Ico (0 : Real) 1 :=
      ⟨div_nonneg (by linarith [hz.1]) hw.le, (div_lt_one hw).mpr (by linarith [hz.2])⟩
    have hzt : b + w * ((z - b) / w) = z := by field_simp; ring
    have sO := eY7 hv b w hw.ne' A ht
    rw [hzt] at sO
    have j4 : H (z, x) ∈ agE hv b w hw.ne' A ''
        ah3 v ↔ ‖x‖ = 1 := by
      constructor
      · intro hx
        have hmem : H (z, x) ∈ (fun q : Hemisphere.Plane v => z • v + (A q : E3)) ''
            sphere (0 : Hemisphere.Plane v) 1 := by
          rw [← sO]
          exact ⟨hx, bqD z x⟩
        obtain ⟨q, hq, heq⟩ := hmem
        change H (z, q) = H (z, x) at heq
        have hqx : q = x := congrArg Prod.snd (H.injective heq)
        simpa only [hqx] using mem_sphere_zero_iff_norm.mp hq
      · intro hx
        have hmem : H (z, x) ∈ (fun q : Hemisphere.Plane v => z • v + (A q : E3)) ''
            sphere (0 : Hemisphere.Plane v) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩
        rw [← sO] at hmem
        exact hmem.1
    rw [hF]
    constructor
    · rintro ((jG | agG) | hcap)
      · obtain ⟨q, hq, heq⟩ := jG
        have hh := congrArg (inner Real v) heq
        rw [bKP, bqD] at hh
        have hq0 := cUy hq
        nlinarith [hz.1]
      · obtain ⟨⟨t, q⟩, ⟨ht, _⟩, heq⟩ := agG
        change H (t, q) = H (z, x) at heq
        have htq : t = z := congrArg Prod.fst (H.injective heq)
        exact False.elim (hz.1.not_ge (htq ▸ ht.2))
      · exact j4.mp hcap
    · intro hx
      exact Or.inr (j4.mpr hx)
  have hsub := zPv H F
    (show b < b + w by linarith) fq
  obtain ⟨x, hx, heq⟩ := hp
  apply hsub
  refine ⟨(inner Real v y, x), ⟨hy, hx⟩, ?_⟩
  rw [hH, heq]
  exact (aDg hv).apply_symm_apply y
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
open  Poincare.Geometry.Euclidean
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
def dHa {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) :
    Qg (𝓡 3) (𝓡 3) E3 E3 ∞ :=
  ((zJ0 (fun _ : E2 => (0 : Real)) contDiff_const).symm.trans
    (ContinuousLinearEquiv.prodComm Real E2 Real).toDiffeomorph).trans
      (((ContinuousLinearEquiv.refl Real Real).prodCongr
        J.symm.toContinuousLinearEquiv).trans (aDg hv)).toDiffeomorph
theorem j7I {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (p : E3) :
    dHa hv J p = p 2 • v + (J.symm (horizontal p) : E3) := by
  change (p 2 - 0) • v + (J.symm (horizontal p) : E3) = _
  rw [sub_zero]
@[simp] theorem zMI {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (p : E3) :
    inner Real v (dHa hv J p) = p 2 := by
  rw [j7I]
  simp [inner_add_right, inner_smul_right, hv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J.symm (horizontal p)).property]
@[simp] theorem afvw {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (p : E3) :
    (Hemisphere.Plane v).orthogonalProjectionOnto (dHa hv J p) =
      J.symm (horizontal p) := by
  rw [j7I]
  simp [Hemisphere.Plane]
theorem zMJ {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (p : E3) :
    ‖dHa hv J p‖ = ‖p‖ := by
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (J.symm (horizontal p)).property
  have he : ‖dHa hv J p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [j7I, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hv, mul_one, inner_smul_left, hz,
      mul_zero, add_zero]
    change |p 2| ^ 2 + ‖J.symm (horizontal p)‖ ^ 2 = ‖p‖ ^ 2
    rw [J.symm.norm_map]
    rw [EuclideanSpace.norm_sq_eq (horizontal p), EuclideanSpace.norm_sq_eq p]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, horizontal, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (dHa hv J p), norm_nonneg p]
theorem zMK {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (s : Real) (p : E3) :
    dHa hv J (s • p) = s • dHa hv J p := by
  have hh : horizontal (s • p) = s • horizontal p := by ext i; fin_cases i <;> rfl
  simp [j7I, hh, smul_add, smul_smul]
def muU {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (c z : Real) (hz : z ≠ 0) :
    Qg (𝓡 3) (𝓡 3) E3 E3 ∞ :=
  (dHa hv J).trans (agE hv c z hz
    (Diffeomorph.refl 𝓘(Real, Hemisphere.Plane v) (Hemisphere.Plane v) ∞))
theorem zML {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (c z : Real) (hz : z ≠ 0) (p : E3) :
    muU hv J c z hz p =
      (c + z * p 2) • v + (J.symm (horizontal p) : E3) := by
  simp [muU]
@[simp] theorem afvx {v : E3} (hv : ‖v‖ = 1)
    (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2) (c z : Real) (hz : z ≠ 0) (p : E3) :
    inner Real v (muU hv J c z hz p) = c + z * p 2 := by
  rw [zML]
  simp [inner_add_right, inner_smul_right, hv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J.symm (horizontal p)).property]
end Poincare.Manifold.kG.Saddle.Wall.Smoothing.Exterior.af4
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qe Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qe Real (Fin 3)) 1
theorem iHI
    {C : S1 → S2} (hC : ContMDiff (𝓡 1) (𝓡 2) ∞ C)
    (hCi : Injective C) (hCd : ∀ p, Injective (mfderiv (𝓡 1) (𝓡 2) C p))
    {K : Set S2} (hK : IsClosed K) (kZ : K ≠ univ)
    (cW : frontier K ⊆ range C)
    (hne : (interior K \ range C).Nonempty) :
    ∃ d : Qa E2 S2,
      closedBall 0 1 ⊆ d.source ∧
      Qn (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qn (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      d '' closedBall 0 1 = K ∧ d '' sphere (0 : E2) 1 = range C := by
  obtain ⟨e₀, e₁, hs₀, hs₁, he₀, drr, he₁, ckT, hb₀, hb₁,
    _, hdis, hcover, _⟩ := qts hC hCi hCd
  have lU (e : Qa E2 S2)
      (hb : e '' sphere (0 : E2) 1 = range C) :
      e '' closedBall 0 1 \ range C ⊆ e '' ball 0 1 := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, mem_ball_zero_iff.mpr ?_, rfl⟩
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
    intro heq
    exact hy (hb ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.mpr heq))
  have qAF (e : Qa E2 S2)
      (hs : closedBall 0 1 ⊆ e.source)
      (hb : e '' sphere (0 : E2) 1 = range C) :
      Disjoint (e '' ball 0 1) (frontier K) := by
    apply disjoint_left.mpr
    intro p hp hpf
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, hyx⟩ := hb.symm ▸ cW hpf
    have heq := e.injOn (hs (sphere_subset_closedBall hy)) (hs (ball_subset_closedBall hx)) hyx
    rw [heq, mem_sphere_zero_iff_norm] at hy
    have hlt := mem_ball_zero_iff.mp hx
    linarith
  have hconn (e : Qa E2 S2) (hs : closedBall 0 1 ⊆ e.source) :
      IsPreconnected (e '' ball 0 1) :=
    (isPreconnected_ball : IsPreconnected (ball (0 : E2) 1)).image e
      (e.continuousOn.mono (ball_subset_closedBall.trans hs))
  have dEZ (d e : Qa E2 S2)
      (hds : closedBall 0 1 ⊆ d.source) (hes : closedBall 0 1 ⊆ e.source)
      (hdb : d '' sphere (0 : E2) 1 = range C)
      (heb : e '' sphere (0 : E2) 1 = range C)
      (hcover : d '' closedBall 0 1 ∪ e '' closedBall 0 1 = univ)
      (nZ : (d '' ball 0 1 ∩ interior K).Nonempty) : d '' closedBall 0 1 = K := by
    have ik0 := Poincare.Topology.beV
      (hconn d hds) (qAF d hds hdb) nZ
    have hdc : d '' closedBall 0 1 ⊆ K := by
      rw [← bBe.cnm zero_lt_one d hds]
      exact closure_minimal (ik0.trans interior_subset) hK
    obtain ⟨q, hq⟩ := Set.nonempty_compl.mpr kZ
    have eZi : q ∈ d '' closedBall 0 1 ∪ e '' closedBall 0 1 := hcover ▸ mem_univ q
    have hqe : q ∈ e '' ball 0 1 := by
      apply lU e heb
      refine ⟨eZi.resolve_left (fun h => hq (hdc h)), ?_⟩
      intro hqC
      exact hq (hdc (image_mono sphere_subset_closedBall (hdb.symm ▸ hqC)))
    have mxl : e '' ball 0 1 ⊆ interior Kᶜ := by
      apply Poincare.Topology.beV (hconn e hes)
      · simpa only [frontier_compl] using qAF e hes heb
      · exact ⟨q, hqe, hK.isOpen_compl.interior_eq.symm ▸ hq⟩
    apply hdc.antisymm
    intro p hp
    by_contra hpd
    have hpe : p ∈ e '' ball 0 1 := by
      apply lU e heb
      refine ⟨(hcover ▸ mem_univ p).resolve_left hpd, ?_⟩
      exact fun h => hpd (image_mono sphere_subset_closedBall (hdb.symm ▸ h))
    exact (interior_subset (mxl hpe)) hp
  obtain ⟨p, hpi, hpC⟩ := hne
  have eAJ : p ∈ e₀ '' closedBall 0 1 ∪ e₁ '' closedBall 0 1 := hcover ▸ mem_univ p
  rcases eAJ with hp | hp
  · exact ⟨e₀, hs₀, he₀, drr,
      dEZ e₀ e₁ hs₀ hs₁ hb₀ hb₁ hcover ⟨p, lU e₀ hb₀ ⟨hp, hpC⟩, hpi⟩, hb₀⟩
  · exact ⟨e₁, hs₁, he₁, ckT,
      dEZ e₁ e₀ hs₁ hs₀ hb₁ hb₀ (by simpa only [union_comm] using hcover)
        ⟨p, lU e₁ hb₁ ⟨hp, hpC⟩, hpi⟩, hb₁⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qe Real (Fin 2)
private abbrev E3 := Qe Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qwN
    (B D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (ake : D '' (B '' closedBall (0 : E3) 1) ⊆ B '' closedBall (0 : E3) 1)
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hsub : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hfix : ∀ x ∈ g '' closedBall (0 : E2) r, D x = x)
    {O : Set E3} (hO : IsOpen O)
    (hBO : (B '' closedBall (0 : E3) 1) \ (g '' closedBall (0 : E2) 1) ⊆ O)
    (p0 : S2) :
    ∃ K : Set E3, Qi K ∧ K ⊆ O ∧ Disjoint K (g '' closedBall (0 : E2) 1) ∧
      ∃ F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, F y = y) ∧
        F '' (B '' closedBall (0 : E3) 1) = D '' (B '' closedBall (0 : E3) 1) := by
  obtain ⟨E, W, hW, zUd, hEW, hEB⟩ :=
    zUe B D ake g hg hgi hgd hr hsub hfix
  have hcap : g '' closedBall (0 : E2) 1 ⊆ B '' sphere (0 : E3) 1 :=
    (image_mono (closedBall_subset_closedBall hr.le)).trans hsub
  obtain ⟨m, hmi, hml, hm⟩ := qzm B g hg hgi.injOn
    (fun x _ => hgd x) hcap p0
  have cou : (fun x => B (m x : E3)) '' closedBall (0 : E2) 1 =
      g '' closedBall (0 : E2) 1 := image_congr hm
  obtain ⟨K, hK, hKO, hKD, F, arE, zUf⟩ :=
    zT9 B E m hmi hml hW hO
      (cou.symm ▸ zUd) hEW (by rwa [cou]) (by
        rw [cou, hEB]
        exact fun y hy => hBO ⟨ake hy.1, hy.2⟩)
  refine ⟨K, hK, hKO, cou ▸ hKD, F, arE, ?_⟩
  exact (image_congr zUf).trans hEB
theorem qzt
    (B D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (ake : D '' (B '' closedBall (0 : E3) 1) ⊆ B '' closedBall (0 : E3) 1)
    (g : E2 → E3) (hg : ContDiff Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 1 < r)
    (hsub : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hfix : ∀ x ∈ g '' closedBall (0 : E2) r, D x = x)
    {C : Set E3} (hC : IsClosed C)
    (hBC : (B '' closedBall (0 : E3) 1) ∩ C ⊆ g '' closedBall (0 : E2) 1)
    (p0 : S2) :
    ∃ F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y ∈ C, F y = y) ∧
      (∀ y ∈ g '' closedBall (0 : E2) 1, F y = y) ∧
      F '' (B '' closedBall (0 : E3) 1) = D '' (B '' closedBall (0 : E3) 1) := by
  obtain ⟨K, _, hKO, hKD, F, arE, hFB⟩ :=
    qwN B D ake g hg hgi hgd hr hsub hfix
      hC.isOpen_compl (fun y hy hyC => hy.2 (hBC ⟨hy.1, hyC⟩)) p0
  refine ⟨F, ?_, ?_, hFB⟩
  · intro y hy
    exact arE y (fun hyK => hKO hyK hy)
  · intro y hy
    exact arE y (fun hyK => disjoint_left.mp hKD hyK hy)
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Nested
open cob
private abbrev E2 := Qe Real (Fin 2)
private theorem zy4
    (F G : Qg (𝓡 2) (𝓡 2) E2 E2 ∞) {p : E2}
    (hFG : (F : E2 → E2) =ᶠ[𝓝 p] G) :
    ∃ U : Set E2, IsOpen U ∧ F p ∈ U ∧
      ∀ S : Set E2, U ∩ (F '' S) = U ∩ (G '' S) := by
  obtain ⟨V, hVeq, hV, hpV⟩ := _root_.mem_nhds_iff.mp hFG
  refine ⟨F '' V, F.toHomeomorph.isOpenMap _ hV, mem_image_of_mem _ hpV, ?_⟩
  intro S
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
    have heq : z = x := F.injective hzx
    subst z
    exact ⟨mem_image_of_mem _ hx, x, hz, (hVeq hx).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
    have heq : z = x := G.injective (hzx.trans (hVeq hx))
    subst z
    exact ⟨mem_image_of_mem _ hx, x, hz, rfl⟩
theorem qpN
    (A B R : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 0 < w)
    (daE : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1)
    (clK : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ B '' sphere (0 : E2) 1)
    (fqU : ∀ᶠ t in 𝓝[<] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∈ A '' ball (0 : E2) 1)
    (dWg : ∀ᶠ t in 𝓝[<] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∈ B '' ball (0 : E2) 1) :
    ∃ U : Set E2, IsOpen U ∧ R 0 ∈ U ∧
      U ∩ (A '' closedBall (0 : E2) 1) = U ∩ (B '' closedBall (0 : E2) 1) ∧
      U ∩ (A '' ball (0 : E2) 1) = U ∩ (B '' ball (0 : E2) 1) := by
  obtain ⟨F, hFc, hFo, _, hF⟩ :=
    mpm A R hw daE fqU
  obtain ⟨G, hGc, hGo, _, hG⟩ :=
    mpm B R hw clK dWg
  obtain ⟨U, hU, hpU, hUS⟩ := zy4 F G (hF.trans hG.symm)
  have hp : F (bQu : E2) = R 0 := by
    have hzero : (WithLp.toLp 2 ![0, 0] : E2) = 0 := by ext i; fin_cases i <;> rfl
    have hflat : cUk (bQu : E2) = 0 := by
      simpa only [add_zero, one_smul, hzero] using j5q 0
    simpa only [hflat] using hF.eq_of_nhds
  refine ⟨U, hU, hp ▸ hpU, ?_, ?_⟩
  · simpa only [hFc, hGc] using hUS (closedBall (0 : E2) 1)
  · simpa only [hFo, hGo] using hUS (ball (0 : E2) 1)
theorem zyI
    (A B R : Fin 2 → Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 0 < w)
    (daE : ∀ i s, s ∈ Ioo (-w) w →
      R i (WithLp.toLp 2 ![s, 0]) ∈ A i '' sphere (0 : E2) 1)
    (clK : ∀ i s, s ∈ Ioo (-w) w →
      R i (WithLp.toLp 2 ![s, 0]) ∈ B i '' sphere (0 : E2) 1)
    (aYz : ∀ i, ∀ᶠ t in 𝓝[>] (0 : Real),
      R i (WithLp.toLp 2 ![0, t]) ∈
        ((A 0 '' ball (0 : E2) 1) \ (A 1 '' closedBall (0 : E2) 1)) ∩
        ((B 0 '' ball (0 : E2) 1) \ (B 1 '' closedBall (0 : E2) 1))) :
    ∀ i, ∃ U : Set E2, IsOpen U ∧ R i 0 ∈ U ∧
      U ∩ (A i '' closedBall (0 : E2) 1) = U ∩ (B i '' closedBall (0 : E2) 1) ∧
      U ∩ (A i '' ball (0 : E2) 1) = U ∩ (B i '' ball (0 : E2) 1) := by
  intro i
  fin_cases i
  · have hneg : Tendsto (fun t : Real => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using (tendsto_neg_nhdsLT_neg (a := (0 : Real)))
    have hin := hneg.eventually (aYz 0)
    have fqU : ∀ᶠ t in 𝓝[<] (0 : Real),
        (gNI.trans (R 0)) (WithLp.toLp 2 ![0, t]) ∈
          A 0 '' ball (0 : E2) 1 := by
      filter_upwards [hin] with t ht
      exact ht.1.1
    have dWg : ∀ᶠ t in 𝓝[<] (0 : Real),
        (gNI.trans (R 0)) (WithLp.toLp 2 ![0, t]) ∈
          B 0 '' ball (0 : E2) 1 := by
      filter_upwards [hin] with t ht
      exact ht.2.1
    have hzero : gNI (0 : E2) = 0 := by
      change WithLp.toLp 2 ![(0 : E2) 0, -(0 : E2) 1] = 0
      ext i
      fin_cases i <;> simp
    obtain ⟨U, hU, hpU, hc, ho⟩ :=
      qpN (A 0) (B 0)
        (gNI.trans (R 0)) hw
        (by simpa using daE 0) (by simpa using clK 0) fqU dWg
    change (R 0) (gNI 0) ∈ U at hpU
    exact ⟨U, hU, hzero ▸ hpU, hc, ho⟩
  · exact qpN (A 1) (B 1) (R 1) hw
      (daE 1) (clK 1)
      (mpl (A 1) (R 1) hw (daE 1)
        ((aYz 1).mono (fun _ ht => ht.1.2)))
      (mpl (B 1) (R 1) hw (clK 1)
        ((aYz 1).mono (fun _ ht => ht.2.2)))
end Poincare.Manifold.kG.akl.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open cob
private abbrev E2 := Qe Real (Fin 2)
private def mrK (s : Real) : Qg (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![s + x 0, x 1]
  invFun x := WithLp.toLp 2 ![x 0 - s, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.sub contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
private theorem zDr
    (A B R : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 0 < w)
    (daE : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1)
    (clK : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ B '' sphere (0 : E2) 1)
    (bJS : ∀ᶠ t in 𝓝[>] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∉ A '' closedBall (0 : E2) 1)
    (de3 : ∀ᶠ t in 𝓝[>] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∉ B '' closedBall (0 : E2) 1) :
    ∃ W : Set E2, IsOpen W ∧ R 0 ∈ W ∧
      W ∩ (A '' closedBall 0 1) = W ∩ (B '' closedBall 0 1) := by
  obtain ⟨F, hFc, _, _, hF⟩ :=
    qoy A R hw daE bJS
  obtain ⟨G, hGc, _, _, hG⟩ :=
    qoy B R hw clK de3
  obtain ⟨U, hUeq, hU, hpU⟩ := _root_.mem_nhds_iff.mp (hF.trans hG.symm)
  have hpF : F bQu = R 0 := by
    have h := hF.self_of_nhds
    have hz : (WithLp.toLp 2 ![0, 0] : E2) = 0 := by ext i; fin_cases i <;> rfl
    simpa [cUk, bQu, hz] using h
  refine ⟨F '' U, F.toHomeomorph.isOpenMap _ hU,
    hpF ▸ mem_image_of_mem F hpU, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    rw [← hFc] at hy
    obtain ⟨z, hz, heq⟩ := hy
    have hzx : z = x := F.injective heq
    subst z
    refine ⟨mem_image_of_mem F hx, ?_⟩
    rw [← hGc]
    exact ⟨x, hz, (hUeq hx).symm⟩
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    rw [← hGc] at hy
    obtain ⟨z, hz, heq⟩ := hy
    have hzx : z = x := G.injective (heq.trans (hUeq hx))
    subst z
    refine ⟨mem_image_of_mem F hx, ?_⟩
    rw [← hFc]
    exact mem_image_of_mem F hz
theorem qqs
    (A B : Fin 2 → Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1))
    (hB : Disjoint (B 0 '' closedBall 0 1) (B 1 '' closedBall 0 1))
    (R : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (_hw : 0 < w)
    (u6 : ∀ s ∈ Ioo (-w) w, R (WithLp.toLp 2 ![s, 0]) ∈
      (A 0 '' sphere (0 : E2) 1) ∩ (B 0 '' sphere (0 : E2) 1))
    (ax8 : ∀ s ∈ Ioo (-w) w, R (WithLp.toLp 2 ![s, 1]) ∈
      (A 1 '' closedBall (0 : E2) 1) ∩ (B 1 '' closedBall (0 : E2) 1))
    (kO : ∀ s ∈ Ioo (-w) w,
      Disjoint ((fun t : Real => R (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
        ((frontier (A 0 '' closedBall 0 1) ∪ frontier (A 1 '' closedBall 0 1)) ∪
          (frontier (B 0 '' closedBall 0 1) ∪ frontier (B 1 '' closedBall 0 1)))) :
    ∃ V : Set E2, IsOpen V ∧
      (fun s : Real => R (WithLp.toLp 2 ![s, 0])) '' Ioo (-w) w ⊆ V ∧
      V ∩ (A 0 '' closedBall 0 1) = V ∩ (B 0 '' closedBall 0 1) := by
  classical
  have hlocal (s : Ioo (-w) w) : ∃ W : Set E2, IsOpen W ∧
      R (WithLp.toLp 2 ![(s : Real), 0]) ∈ W ∧
      W ∩ (A 0 '' closedBall 0 1) = W ∩ (B 0 '' closedBall 0 1) := by
    let β : Real → E2 := fun t => R (WithLp.toLp 2 ![(s : Real), t])
    have hβ : Continuous β := R.continuous.comp (by fun_prop)
    have bJS := cDe.mrL
      ((isCompact_closedBall _ _).image (A 0).continuous).isClosed
      ((isCompact_closedBall _ _).image (A 1).continuous).isClosed hA hβ.continuousOn
      (image_mono sphere_subset_closedBall (u6 s s.property).1)
      (ax8 s s.property).1 ((kO s s.property).mono_right subset_union_left)
    have de3 := cDe.mrL
      ((isCompact_closedBall _ _).image (B 0).continuous).isClosed
      ((isCompact_closedBall _ _).image (B 1).continuous).isClosed hB hβ.continuousOn
      (image_mono sphere_subset_closedBall (u6 s s.property).2)
      (ax8 s s.property).2 ((kO s s.property).mono_right subset_union_right)
    let ε := min ((s : Real) + w) (w - s)
    have hε : 0 < ε := lt_min (by linarith [s.property.1]) (by linarith [s.property.2])
    have hshift {u : Real} (hu : u ∈ Ioo (-ε) ε) :
        (s : Real) + u ∈ Ioo (-w) w := by
      have hl := min_le_left ((s : Real) + w) (w - s)
      have hr := min_le_right ((s : Real) + w) (w - s)
      change -ε < u ∧ u < ε at hu
      constructor <;> dsimp [ε] at hu <;> linarith
    have zDs : ∀ u ∈ Ioo (-ε) ε,
        ((mrK s).trans R) (WithLp.toLp 2 ![u, 0]) ∈
          A 0 '' sphere (0 : E2) 1 := by
      intro u hu
      exact (u6 _ (hshift hu)).1
    have f3o : ∀ u ∈ Ioo (-ε) ε,
        ((mrK s).trans R) (WithLp.toLp 2 ![u, 0]) ∈
          B 0 '' sphere (0 : E2) 1 := by
      intro u hu
      exact (u6 _ (hshift hu)).2
    obtain ⟨W, hW, hpW, kH⟩ := zDr
      (A 0) (B 0) ((mrK s).trans R) hε zDs f3o
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : Real) < 1 by norm_num)] with t ht
        intro hm
        apply bJS (mem_image_of_mem β ht)
        apply Or.inl
        change R (WithLp.toLp 2 ![(s : Real) + 0, t]) ∈ _ at hm
        simpa only [add_zero] using hm)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : Real) < 1 by norm_num)] with t ht
        intro hm
        apply de3 (mem_image_of_mem β ht)
        apply Or.inl
        change R (WithLp.toLp 2 ![(s : Real) + 0, t]) ∈ _ at hm
        simpa only [add_zero] using hm)
    change R (WithLp.toLp 2 ![(s : Real) + 0, 0]) ∈ W at hpW
    exact ⟨W, hW, by simpa only [add_zero] using hpW, kH⟩
  choose W hW hpW kH using hlocal
  refine ⟨⋃ s, W s, isOpen_iUnion hW, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hpW ⟨s, hs⟩⟩
  · ext x
    constructor
    · rintro ⟨hx, hxa⟩
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨s, hs⟩, ((kH s) ▸ (show x ∈ W s ∩ _ from ⟨hs, hxa⟩)).2⟩
    · rintro ⟨hx, hxb⟩
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨s, hs⟩, ((kH s).symm ▸ (show x ∈ W s ∩ _ from ⟨hs, hxb⟩)).2⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E] {T : azB E}
theorem fwP.ft4 (F : fwP T)
    {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) :
    ∃ P : kmf T s,
      (∀ t ∈ (T.marked 2).faces, t.card = 3 → s ⊆ t →
        ∀ x ∈ (T.ad3 t ∩ (T.marked 2).space) ×ˢ I, P.map x = F.map t x.2) ∧
      (s ∈ (T.marked 1).faces →
        (fun r : ℝ ↦ P.map (s.centroid ℝ id, r)) '' I =
          T.ad3 s ∩ (T.marked 1).space) := by
  classical
  obtain ⟨endpoints⟩ := F.iWJ hs hcard
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  let B := T.ad3 s ∩ (T.marked 2).space
  have hN := T.e3Y p hps hs hcard
  have hzero : T.ad3 s ∩ {x | T.height p x = 0} = B := by
    ext x
    exact and_congr_right (fun hx ↦ T.cpQ p hps hx)
  have ajO : T.ak6 s ∩ {x | T.height p x = 0} =
      {endpoints.endpoint false, endpoints.endpoint true} := by
    rw [← endpoints.fwT]
    ext x
    exact and_congr_right (fun hx ↦ T.cpQ p hps (hN.1 hx))
  obtain ⟨G, hG, hG0, hGF, duu, bbN, ga7⟩ :=
    PoincareMT.aY.afP.gWy
      endpoints.endpoint hN endpoints.base
      endpoints.distinct (T.height p) (T.dZP p hps)
      hzero ajO endpoints.fiber endpoints.afd endpoints.injective
      endpoints.central endpoints.image_subset endpoints.disjoint
      (fun i r hr ↦ endpoints.positive i p hps r hr)
      (fun i r hr ↦ endpoints.negative i p hps r hr)
  obtain ⟨g, hg, hval⟩ := hG
  have hi : InjOn g (B ×ˢ I) := by
    intro x hx y hy he
    have hxy : G ⟨x, hx⟩ = G ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (G.injective hxy)
  have him : g '' (B ×ˢ I) = T.ad3 s := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval ⟨x, hx⟩) ▸ (G ⟨x, hx⟩).property
    · intro y hy
      let x := G.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      exact (hval x).symm.trans (congrArg Subtype.val (G.apply_symm_apply ⟨y, hy⟩))
  have haB (i : Bool) : endpoints.endpoint i ∈ B := by
    apply endpoints.base.1
    cases i <;> simp
  have aas (i : Bool) (r : ℝ) (hr : r ∈ I) :
      g (endpoints.endpoint i, r) = endpoints.fiber i r :=
    (hval ⟨(endpoints.endpoint i, r), haB i, hr⟩).symm.trans (hGF i ⟨r, hr⟩)
  have fq (hsB : s ∈ (T.marked 1).faces) :
      (fun r : ℝ ↦ g (s.centroid ℝ id, r)) '' I =
        T.ad3 s ∩ (T.marked 1).space := by
    obtain ⟨i, hi0, hiF⟩ := endpoints.boundary hsB
    rw [← hiF]
    apply image_congr
    intro r hr
    simpa only [hi0] using aas i r hr
  have iWK : ∀ x ∈ B ×ˢ I, g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
    intro x hx
    by_cases hsB : s ∈ (T.marked 1).faces
    · have kS := T.duT hs hcard hsB
      have hcs : s.centroid ℝ id ∈ B ∩ (T.marked 1).space := kS.symm.subset rfl
      constructor
      · intro hgf
        obtain ⟨r, hr, he⟩ := (fq hsB).symm.subset
          ⟨him.subset (mem_image_of_mem g hx), hgf⟩
        have hxeq := hi ⟨hcs.1, hr⟩ hx he
        have fO := congrArg (fun z : E × ℝ ↦ z.1) hxeq
        exact fO ▸ hcs.2
      · intro hxf
        have fO : x.1 = s.centroid ℝ id := kS.subset ⟨hx.1, hxf⟩
        have hxval : g (s.centroid ℝ id, x.2) = g x :=
          congrArg g (Prod.ext fO.symm rfl)
        exact ((fq hsB).subset ⟨x.2, hx.2, hxval⟩).2
    · let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
      have hempty : T.ad3 s ∩ (T.marked 1).space = ∅ := by
        rw [T.iWI]
        exact (T.marked 1).bh1
          ((T.marked 2).nonempty_of_mem_faces hs) hsB
      exact iff_of_false
        (fun h ↦ hempty.subset ⟨him.subset (mem_image_of_mem g hx), h⟩)
        (fun h ↦ hempty.subset ⟨hx.1.1, h⟩)
  have iWL : ∀ x ∈ B ×ˢ I,
      g x ∈ T.ak6 s ↔ x.1 ∈ T.ak6 s ∩ (T.marked 2).space ∨
        x.2 ∈ ({-1, 1} : Set ℝ) := by
    intro x hx
    rw [← hval ⟨x, hx⟩, duu, endpoints.fwT]
  have d9C : ∀ q : (T.marked 2).vertices, (q : E) ∈ s →
      ∀ x ∈ B ×ˢ I, 0 ≤ T.height q (g x) ↔ 0 ≤ x.2 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have heq := (T.eiR p q hps hqs).1
    have he : 0 ≤ T.height q (g x) ↔ 0 ≤ T.height p (g x) :=
      ⟨fun h ↦ (heq.symm.subset ⟨hxm, h⟩).2, fun h ↦ (heq.subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact bbN ⟨x, hx⟩
  have fwU : ∀ q : (T.marked 2).vertices, (q : E) ∈ s →
      ∀ x ∈ B ×ˢ I, T.height q (g x) ≤ 0 ↔ x.2 ≤ 0 := by
    intro q hqs x hx
    have hxm := him.subset (mem_image_of_mem g hx)
    have heq := (T.eiR p q hps hqs).2
    have he : T.height q (g x) ≤ 0 ↔ T.height p (g x) ≤ 0 :=
      ⟨fun h ↦ (heq.symm.subset ⟨hxm, h⟩).2, fun h ↦ (heq.subset ⟨hxm, h⟩).2⟩
    rw [he, ← hval ⟨x, hx⟩]
    exact ga7 ⟨x, hx⟩
  let P : kmf T s :=
    { map := g
      afd := hg
      injective := hi
      image_eq := him
      central := fun x hx ↦
        (hval ⟨(x, 0), hx, by norm_num⟩).symm.trans (hG0 ⟨x, hx⟩)
      proper := iWK
      rim := iWL
      positive := d9C
      negative := fwU }
  refine ⟨P, ?_, fq⟩
  intro t ht htc hst x hx
  obtain ⟨i, hi0, hieq⟩ := endpoints.coface t ht htc hst
  have fO : x.1 = endpoints.endpoint i :=
    ((T.duR ht htc).subset hx.1).trans hi0.symm
  calc
    P.map x = g (endpoints.endpoint i, x.2) := congrArg g (Prod.ext fO rfl)
    _ = endpoints.fiber i x.2 := aas i x.2 hx.2
    _ = F.map t x.2 := hieq hx.2
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
local notation "I" => Icc (-1 : ℝ) 1
structure dZQ (T : azB E) where
  map : Finset E → E × ℝ → E
  afd : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    fF (map s) (T.aCI s ×ˢ I)
  injective : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → InjOn (map s) (T.aCI s ×ˢ I)
  image_eq : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    map s '' (T.aCI s ×ˢ I) = T.ad3 s
  central : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ x ∈ T.aCI s, map s (x, 0) = x
  proper : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → ∀ x ∈ T.aCI s ×ˢ I,
    map s x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  rim : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → ∀ x ∈ T.aCI s ×ˢ I,
    map s x ∈ T.ak6 s ↔
      x.1 ∈ T.ak6 s ∩ (T.marked 2).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ p : (T.marked 2).vertices, (p : E) ∈ s →
      ∀ x ∈ T.aCI s ×ˢ I, 0 ≤ T.height p (map s x) ↔ 0 ≤ x.2
  negative : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ p : (T.marked 2).vertices, (p : E) ∈ s →
      ∀ x ∈ T.aCI s ×ˢ I, T.height p (map s x) ≤ 0 ↔ x.2 ≤ 0
  restrict : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, s ⊆ t → ∀ x ∈ T.aCI t ×ˢ I, map s x = map t x
  agrees : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, 2 ≤ t.card →
      ∀ x ∈ (T.aCI s ∩ T.aCI t) ×ˢ I, map s x = map t x
  cEu : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, 2 ≤ t.card →
      map s '' ((T.aCI s ∩ T.aCI t) ×ˢ I) =
        T.ad3 s ∩ T.ad3 t
  bM0 : ∀ s ∈ (T.marked 2).faces, s.card = 2 → s ∈ (T.marked 1).faces →
    (fun r : ℝ => map s (s.centroid ℝ id, r)) '' I =
      T.ad3 s ∩ (T.marked 1).space
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
local notation "I-" => Icc (-1 : ℝ) 0
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.abwJ
    {B q N Nm Np : Set E} (hB : c8 (ℝ × ℝ) B q)
    (M : (B ×ˢ I+ : Set (E × ℝ)) ≃ₜ Nm)
    (P : (B ×ˢ I+ : Set (E × ℝ)) ≃ₜ Np)
    (hM : M.f8) (hP : P.f8)
    (hM0 : ∀ (x : E) (hx : x ∈ B),
      (M ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (hP0 : ∀ (x : E) (hx : x ∈ B),
      (P ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (nZ : Nm ∩ Np = B) (hcover : Nm ∪ Np = N) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.f8 ∧
      (∀ (x : E × ℝ) (hx : x ∈ B ×ˢ I+),
        (H ⟨x, ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩⟩ : E) = P ⟨x, hx⟩) ∧
      (∀ (x : E × ℝ) (hx : x ∈ B ×ˢ I-),
        (H ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans zero_le_one⟩⟩ : E) =
          M ⟨(x.1, -x.2), ⟨hx.1, neg_nonneg.mpr hx.2.2,
            by linarith [hx.2.1]⟩⟩) ∧
      (∀ (x : E) (hx : x ∈ B),
        (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ Np ↔ 0 ≤ (x : E × ℝ).2) ∧
      ∀ x : (B ×ˢ I : Set (E × ℝ)),
        (H x : E) ∈ Nm ↔ (x : E × ℝ).2 ≤ 0 := by
  obtain ⟨H, hH, cWw, cV0⟩ :=
    hB.m1n M P hM hP hM0 hP0 nZ hcover
  have hcenter (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x :=
    (cWw                   (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans (hP0 x hx)
  have mo (x : (B ×ˢ I : Set (E × ℝ)))
      (ht : 0 ≤ (x : E × ℝ).2) : (H x : E) ∈ Np := by
    have hx : (x : E × ℝ) ∈ B ×ˢ I+ := ⟨x.property.1, ht, x.property.2.2⟩
    have he : (H x : E) = P ⟨x, hx⟩ := cWw x hx
    exact he.symm ▸ (P ⟨x, hx⟩).property
  have abH (x : (B ×ˢ I : Set (E × ℝ)))
      (ht : (x : E × ℝ).2 ≤ 0) : (H x : E) ∈ Nm := by
    have hx : (x : E × ℝ) ∈ B ×ˢ I- := ⟨x.property.1, x.property.2.1, ht⟩
    have he := cV0 x hx
    exact he.symm ▸ (M ⟨((x : E × ℝ).1, -(x : E × ℝ).2),
      ⟨x.property.1, neg_nonneg.mpr ht, by linarith [x.property.2.1]⟩⟩).property
  have hbase (x : (B ×ˢ I : Set (E × ℝ)))
      (hx : (H x : E) ∈ B) : (x : E × ℝ).2 = 0 := by
    have he : H ⟨((H x : E), 0), ⟨hx, by norm_num, zero_le_one⟩⟩ = H x :=
      Subtype.ext                         (hcenter (H x) hx)
    exact (congrArg (fun z : (B ×ˢ I : Set (E × ℝ)) ↦ (z : E × ℝ).2)
      (H.injective he)).symm
  refine ⟨H, hH, cWw, cV0, hcenter, ?_, ?_⟩
  · intro x
    refine ⟨?_, mo x⟩
    intro hx
    by_contra ht
    have hz := hbase x (nZ.subset ⟨abH x (lt_of_not_ge ht).le, hx⟩)
    exact ht (by rw [hz])
  · intro x
    refine ⟨?_, abH x⟩
    intro hx
    by_contra ht
    have hz := hbase x (nZ.subset ⟨hx, mo x (lt_of_not_ge ht).le⟩)
    exact ht (by rw [hz])
end Set
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qb E] [Qc ℝ E]
  [Qh E] (T : azB E)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem gbs (p : (T.marked 2).vertices) (w : ℝ) (hw : w ≠ 0) :
    ∃ (boundary : Bool) (g : E → C3),
      (T.aiQ p).n9 g ∧ InjOn g (T.aiQ p).space ∧
      g p = 0 ∧ (0 : C3) ∈ interior (g '' (T.aiQ p).space) ∧
      (∀ x, (g x).2 = w * T.height p x) ∧
      (∀ x ∈ (T.aiQ p).space,
        x ∈ (T.marked 0).space ↔ (boundary = true → 0 ≤ (g x).1.1)) ∧
      (∀ x ∈ (T.aiQ p).space,
        x ∈ (T.marked 2).space ↔
          (boundary = true → 0 ≤ (g x).1.1) ∧ (g x).2 = 0) ∧
      ∀ x ∈ (T.aiQ p).space,
        x ∈ (T.marked 1).space ↔ boundary = true ∧ (g x).1.1 = 0 := by
  classical
  let N := T.aiQ p
  obtain ⟨_, hpN, _, hf, hfi, hint⟩ := T.kmo p
  have hNS := T.reP p
  have hpS := hNS (N.vertices_subset_space hpN)
  have hpzero : (T.chart p p).2 = 0 :=
    ((T.e3X p p hpS).mp ((T.marked 2).vertices_subset_space p.property)).2
  let A : C3 →ᴬ[ℝ] C3 := ContinuousAffineMap.id ℝ C3 -
    ContinuousAffineMap.const ℝ C3 (T.chart p p)
  let S : C3 ≃L[ℝ] C3 :=
    ((LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ w hw)).toContinuousLinearEquiv
  let g : E → C3 := fun x => S (A (T.chart p x))
  have hg : N.n9 g :=
    (hf.postcomp A).postcomp S.toContinuousLinearMap.toContinuousAffineMap
  have hgi : InjOn g N.space := by
    intro x hx y hy he
    exact hfi hx hy (sub_left_inj.mp (S.injective he))
  have hgp : g p = 0 := by
    change S (T.chart p p - T.chart p p) = 0
    rw [sub_self, map_zero]
  let H : C3 ≃ₜ C3 :=
    (ContinuousAffineEquiv.constVAdd ℝ C3 (-T.chart p p)).toHomeomorph.trans S.toHomeomorph
  have hH (x : C3) : H x = S (A x) := by
    change S (-T.chart p p + x) = S (x - T.chart p p)
    rw [sub_eq_add_neg, add_comm]
  have hgint : (0 : C3) ∈ interior (g '' N.space) := by
    have hopen := H.isOpenMap _ (isOpen_interior (s := T.chart p '' N.space))
    have hsub : H '' interior (T.chart p '' N.space) ⊆ g '' N.space := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      exact ⟨x, hx, (hH _).symm⟩
    apply interior_maximal hsub hopen
    exact ⟨T.chart p p, hint, (hH _).trans hgp⟩
  have hn (x : E) : (g x).2 = w * T.height p x := by
    change w * ((T.chart p x).2 - (T.chart p p).2) = w * (T.chart p x).2
    rw [hpzero, sub_zero]
  have hn0 (x : E) : (g x).2 = 0 ↔ T.height p x = 0 := by
    rw [hn, mul_eq_zero, or_iff_right hw]
  have fO (x : E) : (g x).1.1 = (T.chart p x).1.1 - (T.chart p p).1.1 := rfl
  by_cases hpB : (p : E) ∈ (T.marked 1).space
  · have hb := T.duS p
    rcases hb with hb | hb
    · exact (disjoint_left.mp hb.2 hpS hpB).elim
    have erZ := (hb.2 p hpS).mp hpB
    have a1l (x : E) : (g x).1.1 = (T.chart p x).1.1 := by
      rw [fO, erZ, sub_zero]
    refine ⟨true, g, hg, hgi, hgp, hgint, hn, ?_, ?_, ?_⟩
    · intro x hx
      simpa only [true_implies, a1l] using hb.1 x (hNS hx)
    · intro x hx
      rw [T.e3X p x (hNS hx), hb.1 x (hNS hx)]
      simp only [true_implies, a1l, hn0]
      rfl
    · intro x hx
      simpa only [true_and, a1l] using hb.2 x (hNS hx)
  · have a7e : {(p : E)} ∈ (T.marked 2).faces := p.property
    have aSL : {(p : E)} ∉ (T.marked 1).faces :=
      fun h => hpB ((T.marked 1).vertices_subset_space h)
    have hNR : N.space ⊆ (T.marked 0).space :=
      T.m1u a7e aSL
    have hNB : N.space ∩ (T.marked 1).space = ∅ :=
      T.kmc a7e aSL
    refine ⟨false, g, hg, hgi, hgp, hgint, hn, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Bool.false_eq_true, false_implies, iff_true]
      exact hNR hx
    · intro x hx
      simp only [Bool.false_eq_true, false_implies, true_and, hn0]
      exact (T.height_eq_zero_iff p (hNS hx) (hNR hx)).symm
    · intro x hx
      simp only [Bool.false_eq_true, false_and, iff_false]
      exact fun h => hNB.subset ⟨hx, h⟩
end Geometry.SimplicialComplex.azB
end
section
open Set Metric unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.rgt
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {N Y F O : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (hO : IsOpen O) {x : X} (hx : x ∈ Y) (xQ : x ∈ O) :
    ∃ p : C(I, X), p 0 = x ∧ (∀ t, p t ∈ O ∩ Y) ∧
      (x ∉ F → ∀ t, p t = x) ∧
      ∀ t : I, 0 < (t : ℝ) → p t ∉ F := by
  by_cases hxF : x ∈ F
  · obtain ⟨B, hxB, hBY, _, ayi⟩ :=
      hN.rgw hY j8 x hx
    rcases ayi with hdis | ⟨ell, v, hv, _, cW⟩
    · exact False.elim (disjoint_left.mp hdis hxB hxF)
    have hzero : ell (B x) = 0 := (cW x hxB).mp hxF
    let a : ℝ → V3 := fun t => B x + t • v
    have ha : Qk a := continuous_const.add (continuous_id.smul continuous_const)
    have hopen : IsOpen (a ⁻¹' (B.target ∩ B.symm ⁻¹' O)) :=
      (B.isOpen_inter_preimage_symm hO).preimage ha
    have h0 : (0 : ℝ) ∈ a ⁻¹' (B.target ∩ B.symm ⁻¹' O) := by
      simpa only [a, zero_smul, add_zero, mem_preimage, mem_inter_iff,
        B.left_inv hxB] using And.intro (B.map_source hxB) xQ
    obtain ⟨r, hr, aQe⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have cQ (t : I) : a ((t : ℝ) * (r / 2)) ∈ B.target ∩ B.symm ⁻¹' O := by
      apply aQe
      rw [mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg t.property.1 (by positivity))]
      nlinarith [t.property.2]
    let p : C(I, X) := ⟨fun t => B.symm (a ((t : ℝ) * (r / 2))),
      B.symm.continuousOn.comp_continuous
        (ha.comp (continuous_subtype_val.mul continuous_const)) (fun t => (cQ t).1)⟩
    refine ⟨p, ?_, ?_, fun h => False.elim (h hxF), ?_⟩
    · exact (by change B.symm (B x + (0 * (r / 2)) • v) = x
                simpa using B.left_inv hxB)
    · intro t
      exact ⟨(cQ t).2, hBY (B.symm.map_source (cQ t).1)⟩
    · intro t ht hmem
      have hz := (cW (p t) (B.symm.map_source (cQ t).1)).mp hmem
      change ell (B (B.symm (a ((t : ℝ) * (r / 2))))) = 0 at hz
      rw [B.right_inv (cQ t).1] at hz
      have ju (s : ℝ) : ell (a s) = s := by
        dsimp only [a]
        rw [add_comm (B x), ← vadd_eq_add, ContinuousAffineMap.map_vadd,
          map_smul, hv, smul_eq_mul, mul_one, hzero, vadd_eq_add, add_zero]
      rw [ju] at hz
      exact (ne_of_gt (mul_pos ht (by positivity))) hz
  · exact ⟨ContinuousMap.const I x, rfl, fun _ => ⟨xQ, hx⟩,
      fun _ _ => rfl, fun _ _ => hxF⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X κ : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qd X]
theorem abCs
    (J : SimplicialComplex ℝ E) (g : E → X) (N : Set X)
    (q : κ → Qa X V3)
    (lV : ∀ i j, (q i).symm.trans (q j) ∈ jz V3)
    (label : ∀ i, LocallyConstant {z : J.space | g z ∈ (q i).source} buv)
    (apo : ∀ i j (z : J.space) (hi : g z ∈ (q i).source)
      (hj : g z ∈ (q j).source),
      (label j ⟨z, hj⟩).val =
        a8o q lV i j ⟨g z, hi, hj⟩ * (label i ⟨z, hi⟩).val)
    (b : Module.Basis (Fin 3) ℝ V3)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (oD : convexHull ℝ (range p) ⊆ J.space)
    (hgi : InjOn g J.space) (cW : MapsTo g J.space (frontier N))
    (i j : κ) (ell m : V3 →ᴬ[ℝ] ℝ) (n n' : V3)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (hi : MapsTo g (convexHull ℝ (range p)) (q i).source)
    (hj : MapsTo g (convexHull ℝ (range p)) (q j).source)
    (abCt : ∀ y ∈ (q i).source, y ∈ N ↔ 0 ≤ ell (q i y))
    (abCu : ∀ y ∈ (q j).source, y ∈ N ↔ 0 ≤ m (q j y))
    (A D : E →ᴬ[ℝ] V3)
    (hA : EqOn (q i ∘ g) A (convexHull ℝ (range p)))
    (hD : EqOn (q j ∘ g) D (convexHull ℝ (range p)))
    (z w : convexHull ℝ (range p)) :
    (label i ⟨⟨z, oD z.property⟩, hi z.property⟩).val *
        SignType.sign (b.det ![q i (g (p 1)) - q i (g (p 0)),
          q i (g (p 2)) - q i (g (p 0)), n]) =
      (label j ⟨⟨w, oD w.property⟩, hj w.property⟩).val *
        SignType.sign (b.det ![q j (g (p 1)) - q j (g (p 0)),
          q j (g (p 2)) - q j (g (p 0)), n']) := by
  let restrict (k : κ) (hk : MapsTo g (convexHull ℝ (range p)) (q k).source) :
      C(convexHull ℝ (range p), {z : J.space | g z ∈ (q k).source}) :=
    ⟨fun x => ⟨⟨x, oD x.property⟩, hk x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have h := abB6 b (q i) (q j) (lV i j)
    N ell m n n' hn hn' abCt abCu p hp g (hgi.mono oD) hi hj
    (fun _ hx => cW (oD hx)) A D hA hD
    (LocallyConstant.comap (restrict i hi) (label i))
    (LocallyConstant.comap (restrict j hj) (label j))
    (fun x => apo i j ⟨x, oD x.property⟩ (hi x.property) (hj x.property)) z w
  have hAi (k : Fin 3) : A (p k) = q i (g (p k)) :=
    (hA (subset_convexHull ℝ _ (mem_range_self k))).symm
  have hDj (k : Fin 3) : D (p k) = q j (g (p k)) :=
    (hD (subset_convexHull ℝ _ (mem_range_self k))).symm
  simpa only [hAi, hDj, LocallyConstant.coe_comap_apply, restrict,
    ContinuousMap.coe_mk] using h
theorem abCv
    (J : SimplicialComplex ℝ E) (g : E → X) (N : Set X)
    (hgi : InjOn g J.space) (cW : MapsTo g J.space (frontier N))
    (b : Module.Basis (Fin 3) ℝ V3)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (oD : convexHull ℝ (range p) ⊆ J.space)
    (H : Qa X V3) (ell : V3 →ᴬ[ℝ] ℝ) (n : V3)
    (hn : ell.contLinear n = 1)
    (hsource : MapsTo g (convexHull ℝ (range p)) H.source)
    (kH : ∀ y ∈ H.source, y ∈ N ↔ 0 ≤ ell (H y))
    (A : E →ᴬ[ℝ] V3) (hA : EqOn (H ∘ g) A (convexHull ℝ (range p))) :
    b.det ![H (g (p 1)) - H (g (p 0)), H (g (p 2)) - H (g (p 0)), n] ≠ 0 := by
  have hAi : InjOn A (convexHull ℝ (range p)) := by
    intro x hx y hy he
    apply hgi (oD hx) (oD hy)
    apply H.injOn (hsource hx) (hsource hy)
    exact (hA hx).trans (he.trans (hA hy).symm)
  have hpa := A.toAffineMap.c4o hp hAi
  have heq : A.toAffineMap ∘ p = H ∘ g ∘ p := by
    funext k
    exact (hA (subset_convexHull ℝ _ (mem_range_self k))).symm
  rw [heq] at hpa
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : ell.contLinear n = 0 := congrArg (fun L : V3 →ₗ[ℝ] ℝ => L n) he
    rw [hn] at hz
    norm_num at hz
  have hf := H.aN7 ell hell kH
  apply rgM b ell n hn (H ∘ g ∘ p) hpa
  intro k
  have hk := subset_convexHull ℝ (range p) (mem_range_self k)
  exact (hf.apply_mem_iff (hsource hk)).mpr (cW (oD hk))
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {F : Type*} [Qb F] [Qc ℝ F]
noncomputable def m2Y (b : Module.Basis (Fin 3) ℝ F)
    (v n : F) : F →ₗ[ℝ] ℝ :=
  b.det.toMultilinearMap.toLinearMap ![v, 0, n] 1
theorem rgU (b : Module.Basis (Fin 3) ℝ F)
    (v n z : F) : m2Y b v n z = b.det ![v, z, n] := by
  change b.det (Function.update ![v, 0, n] 1 z) = _
  congr 1
  funext i
  fin_cases i <;> simp
namespace SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem n9.iX0
    (K : SimplicialComplex ℝ E) (f : E → F) (hf : K.n9 f)
    (t : Finset E) (ht : t ∈ K.faces) (a : E)
    (L : F →ₗ[ℝ] ℝ) (o : F)
    (hzero : ∀ x ∈ t, x ≠ a → L (f x - o) = 0) :
    (L (f (t.centroid ℝ id) - o) < 0 → L (f a - o) < 0) ∧
      (0 < L (f (t.centroid ℝ id) - o) → 0 < L (f a - o)) := by
  obtain ⟨A, hA⟩ := hf t ht
  let B : E →ᵃ[ℝ] ℝ := L.toAffineMap.comp A.toAffineMap - AffineMap.const ℝ E (L o)
  have hB (x : E) (hx : x ∈ convexHull ℝ (t : Set E)) : B x = L (f x - o) := by
    change L (A x) - L o = _
    rw [← hA hx, map_sub]
  have aWL : t.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    t.centroid_mem_convexHull (K.nonempty_of_mem_faces ht)
  constructor
  · intro hneg
    by_contra hnot
    have aeu : (t : Set E) ⊆ B ⁻¹' Ici 0 := by
      intro x hx
      rw [mem_preimage, mem_Ici, hB x (subset_convexHull ℝ _ hx)]
      by_cases he : x = a
      · exact he.symm ▸ le_of_not_gt hnot
      · exact (hzero x hx he).symm.le
    have oL := convexHull_min aeu ((convex_Ici (0 : ℝ)).affine_preimage B)
    have hnonneg : 0 ≤ B (t.centroid ℝ id) := oL aWL
    rw [hB _ aWL] at hnonneg
    exact (not_lt_of_ge hnonneg) hneg
  · intro hpos
    by_contra hnot
    have aeu : (t : Set E) ⊆ B ⁻¹' Iic 0 := by
      intro x hx
      rw [mem_preimage, mem_Iic, hB x (subset_convexHull ℝ _ hx)]
      by_cases he : x = a
      · exact he.symm ▸ le_of_not_gt hnot
      · exact (hzero x hx he).le
    have oL := convexHull_min aeu ((convex_Iic (0 : ℝ)).affine_preimage B)
    have atw : B (t.centroid ℝ id) ≤ 0 := oL aWL
    rw [hB _ aWL] at atw
    exact (not_lt_of_ge atw) hpos
theorem n9.abCp
    (K : SimplicialComplex ℝ E) (f : E → F)
    (hf : K.n9 f) (hi : InjOn f K.space)
    (b : Module.Basis (Fin 3) ℝ F)
    (ell : F →ᴬ[ℝ] ℝ) (n : F) (hn : ell.contLinear n = 1)
    (adH : ∀ x ∈ K.space, ell (f x) = 0)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = 2) (htc : t.card = 3) (huc : u.card = 3)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (hpt : ∀ i, p i ∈ t) (hsp : ∀ x ∈ s, x = p 0 ∨ x = p 1) :
    let D := fun x => b.det ![f (p 1) - f (p 0), f x - f (p 0), n]
    (D (t.centroid ℝ id) < 0 ∧ 0 < D (u.centroid ℝ id)) ∨
      (0 < D (t.centroid ℝ id) ∧ D (u.centroid ℝ id) < 0) := by
  have aJQ : convexHull ℝ (range p) ⊆ convexHull ℝ (t : Set E) :=
    convexHull_mono (by rintro x ⟨i, rfl⟩; exact hpt i)
  obtain ⟨A, hA⟩ := hf t ht
  have hAi : InjOn A (convexHull ℝ (range p)) := by
    intro x hx y hy he
    exact hi (K.convexHull_subset_space ht (aJQ hx))
      (K.convexHull_subset_space ht (aJQ hy))
      ((hA (aJQ hx)).trans (he.trans (hA (aJQ hy)).symm))
  have hpA := A.toAffineMap.c4o hp hAi
  have heq : A.toAffineMap ∘ p = f ∘ p := by
    funext i
    exact (hA (subset_convexHull ℝ _ (hpt i))).symm
  rw [heq] at hpA
  have hz (i : Fin 3) : ell ((f ∘ p) i) = 0 := adH _ (K.subset_space ht (hpt i))
  have hdet := rgM b ell n hn (f ∘ p) hpA hz
  let L := m2Y b (f (p 1) - f (p 0)) n
  have hL (z : F) : L z = b.det ![f (p 1) - f (p 0), z, n] :=
    rgU _ _ _ _
  have hzero (x : E) (hx : x ∈ s) : L (f x - f (p 0)) = 0 := by
    rcases hsp x hx with rfl | rfl
    · simp only [sub_self, map_zero]
    · rw [hL]
      exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hnonzero : L (f (p 2) - f (p 0)) ≠ 0 := by
    rw [hL]
    exact hdet
  have hdim : Module.finrank ℝ F = 3 := by simpa using Module.finrank_eq_card_basis b
  have hsign := hf.abCq K f hi hdim ell n (f (p 0)) hn
    (hz 0) adH hs ht hu hsc htc huc hst hsu htu L hzero (p 2)
    (K.subset_space ht (hpt 2)) hnonzero
  simpa only [hL] using hsign
open Classical in
theorem n9.abCn
    (K : SimplicialComplex ℝ E) (f : E → F)
    (hf : K.n9 f) (hi : InjOn f K.space)
    (b : Module.Basis (Fin 3) ℝ F)
    (ell : F →ᴬ[ℝ] ℝ) (n : F) (hn : ell.contLinear n = 1)
    (adH : ∀ x ∈ K.space, ell (f x) = 0)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = 2) (htc : t.card = 3) (huc : u.card = 3)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (hpt : ∀ i, p i ∈ t) (hsp : ∀ x ∈ s, x = p 0 ∨ x = p 1) :
    ∃ q : E, q ∉ s ∧ u = insert q s ∧
      b.det ![f (p 1) - f (p 0), f (p 2) - f (p 0), n] *
        b.det ![f (p 1) - f (p 0), f q - f (p 0), n] < 0 := by
  classical
  obtain ⟨q, hqs, hqu⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsu, by omega⟩
  have aSN : Finset.univ.image p = t := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hpt i
    · rw [Finset.card_image_iff.mpr hp.injective.injOn, htc]
      decide
  let L := m2Y b (f (p 1) - f (p 0)) n
  have hL (z : F) : L z = b.det ![f (p 1) - f (p 0), z, n] :=
    rgU _ _ _ _
  have hz0 : L (f (p 0) - f (p 0)) = 0 := by rw [sub_self, map_zero]
  have hz1 : L (f (p 1) - f (p 0)) = 0 := by
    rw [hL]
    exact b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have dP4 (x : E) (hx : x ∈ t) (hx2 : x ≠ p 2) : L (f x - f (p 0)) = 0 := by
    rw [← aSN] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i
    · exact hz0
    · exact hz1
    · exact (hx2 rfl).elim
  have aO7 (x : E) (hx : x ∈ u) (hxq : x ≠ q) : L (f x - f (p 0)) = 0 := by
    rw [← hqu] at hx
    rcases Finset.mem_insert.mp hx with he | hx
    · exact (hxq he).elim
    · rcases hsp x hx with rfl | rfl
      · exact hz0
      · exact hz1
  have hT := hf.iX0 K f t ht (p 2) L (f (p 0)) dP4
  have hU := hf.iX0 K f u hu q L (f (p 0)) aO7
  have hsign := hf.abCp K f hi b ell n hn adH
    hs ht hu hsc htc huc hst hsu htu p hp hpt hsp
  simp only [hL] at hT hU
  refine ⟨q, hqs, hqu.symm, ?_⟩
  rcases hsign with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
  · exact mul_neg_of_neg_of_pos (hT.1 hneg) (hU.2 hpos)
  · exact mul_neg_of_pos_of_neg (hT.2 hpos) (hU.1 hneg)
end SimplicialComplex
end Geometry
end
section
open Set
namespace Set
theorem abDE
    {E : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    (B T : Fin (n + 2) → Set E) (J Q : Fin (n + 1) → Set E)
    {F₀ F₁ : Set E}
    (hB : ∀ i, c8 ((ℝ × ℝ) × ℝ) (B i) (T i))
    (hJ : ∀ i, c8 (ℝ × ℝ) (J i) (Q i))
    (kS : ∀ i, B i.castSucc ∩ B i.succ = J i)
    (fq : ∀ i, J i ⊆ T i.castSucc ∧ J i ⊆ T i.succ)
    (acH : ∀ i j, i.val + 1 < j.val → Disjoint (B i) (B j))
    (eiD : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hF₀ : F₀ ⊆ T 0) (hF₁ : F₁ ⊆ T (Fin.last (n + 1)))
    (f7W : F₀.Nonempty) (hne₁ : F₁.Nonempty)
    (kO : ∀ i, Disjoint F₀ (J i) ∧ Disjoint F₁ (J i)) :
    c8 ((ℝ × ℝ) × ℝ) (⋃ i, B i)
        ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
      F₀ ⊆ ((⋃ i, T i) \ ⋃ i, J i \ Q i) ∧
      F₁ ⊆ ((⋃ i, T i) \ ⋃ i, J i \ Q i) := by
  let b : ℕ → Set E := fun i => if hi : i < n + 2 then B ⟨i, hi⟩ else ∅
  let t : ℕ → Set E := fun i => if hi : i < n + 2 then T ⟨i, hi⟩ else ∅
  let j : ℕ → Set E := fun i => if hi : i < n + 1 then J ⟨i, hi⟩ else ∅
  let q : ℕ → Set E := fun i => if hi : i < n + 1 then Q ⟨i, hi⟩ else ∅
  have hb (i : ℕ) (hi : i < n + 2) : b i = B ⟨i, hi⟩ := dif_pos hi
  have ht (i : ℕ) (hi : i < n + 2) : t i = T ⟨i, hi⟩ := dif_pos hi
  have hj (i : ℕ) (hi : i < n + 1) : j i = J ⟨i, hi⟩ := dif_pos hi
  have hq (i : ℕ) (hi : i < n + 1) : q i = Q ⟨i, hi⟩ := dif_pos hi
  have ahJ (i : ℕ) (hi : i ≤ n + 1) :
      c8 ((ℝ × ℝ) × ℝ) (b i) (t i) := by
    rw [hb i (by omega), ht i (by omega)]
    exact hB _
  have a5d (i : ℕ) (hi : i < n + 1) :
      c8 (ℝ × ℝ) (j i) (q i) := by
    rw [hj i hi, hq i hi]
    exact hJ _
  have axW (i : ℕ) (hi : i < n + 1) : b i ∩ b (i + 1) = j i := by
    rw [hb i (by omega), hb (i + 1) (by omega), hj i hi]
    exact kS ⟨i, hi⟩
  have edp (i : ℕ) (hi : i < n + 1) :
      j i ⊆ t i ∧ j i ⊆ t (i + 1) := by
    rw [hj i hi, ht i (by omega), ht (i + 1) (by omega)]
    exact fq ⟨i, hi⟩
  have dL3 (i : ℕ) (hi : i ≤ n + 1) (k : ℕ) (hk : k ≤ n + 1)
      (hik : i + 1 < k) : Disjoint (b i) (b k) := by
    rw [hb i (by omega), hb k (by omega)]
    exact acH _ _ hik
  have abDF (i : ℕ) (hi : i < n + 1) (k : ℕ) (hk : k < n + 1)
      (hik : i ≠ k) : Disjoint (j i) (j k) := by
    rw [hj i hi, hj k hk]
    exact eiD _ _ (fun he => hik (congrArg Fin.val he))
  have fO : F₀ ⊆ t 0 := by
    rw [ht 0 (by omega)]
    exact hF₀
  have hlast : F₁ ⊆ t (n + 1) := by
    rw [ht (n + 1) (by omega)]
    exact hF₁
  have bqC (i : ℕ) (hi : i < n + 1) :
      Disjoint F₀ (j i) ∧ Disjoint F₁ (j i) := by
    rw [hj i hi]
    exact kO _
  have hball := abDx b t j q (n + 1)
    ahJ a5d axW edp dL3 abDF
    fO hlast f7W hne₁ bqC
  have mrb : (⋃ i ≤ n + 1, b i) = ⋃ i, B i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      rw [hb i (by omega)] at hxi
      exact mem_iUnion.mpr ⟨⟨i, by omega⟩, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion₂.mpr ⟨i.val, by omega, ?_⟩
      rwa [hb i.val i.isLt]
  have iX4 : (⋃ i ≤ n + 1, t i) = ⋃ i, T i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      rw [ht i (by omega)] at hxi
      exact mem_iUnion.mpr ⟨⟨i, by omega⟩, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion₂.mpr ⟨i.val, by omega, ?_⟩
      rwa [ht i.val i.isLt]
  have abDG : (⋃ i < n + 1, j i \ q i) = ⋃ i, J i \ Q i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      rw [hj i hi, hq i hi] at hxi
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion₂.mpr ⟨i.val, i.isLt, ?_⟩
      rwa [hj i.val i.isLt, hq i.val i.isLt]
  simpa only [mrb, iX4, abDG] using hball
end Set
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abyB
    {E X : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E] [Qd X]
    {C L : Set X} (hL : IsClosed L) (hLC : L ⊆ interior C)
    (K D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hDK : D ≤ K) (F : X → E) (H : (C \ interior L : Set X) ≃ₜ K.space)
    (g : E → (C \ interior L : Set X))
    (hHF : ∀ x : (C \ interior L : Set X), (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hD : D.space = F '' frontier L) {p : E} (hp : p ∈ D.vertices)
    (B : Qa X V3) (lU : B.source ⊆ interior C)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (A : V3 →L[ℝ] ℝ) (v : V3) (hv : A v = 1)
    (kF : ∀ y ∈ B.source, y ∈ L ↔ 0 ≤ A (B y)) :
    ∃ _G : cD2 K D p,
      c8 (ℝ × ℝ) ((K.m6 {p}).link p).space
        (((K.m6 {p}).link p).space ∩ (D.m6 {p}).space) ∧
      c8 (ℝ × ℝ) (D.m6 {p}).space
        (((K.m6 {p}).link p).space ∩ (D.m6 {p}).space) := by
  have bBl : frontier L ⊆ C \ interior L :=
    fun _ hx => ⟨interior_subset (hLC (hL.frontier_subset hx)), hx.2⟩
  have hgF (x : X) (hx : x ∈ C \ interior L) : (g (F x) : X) = x := by
    have h := hg (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at h
    simpa only [hHF] using h
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩]
    exact (hHF (H.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  have hmark (z : E) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier L ↔ z ∈ D.space := by
    rw [hD]
    constructor
    · intro hzb
      exact ⟨g z, hzb, hFg z hz⟩
    · rintro ⟨x, hxb, hxz⟩
      rw [← hxz, hgF x (bBl hxb)]
      exact hxb
  let ell := A.toContinuousAffineMap
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [he] at hv'
    exact zero_ne_one hv'
  obtain ⟨hext, fq⟩ :=
    B.m01 lU ell hell kF
  have hnormal : (-ell).contLinear (-v) = 1 := by
    change -A (-v) = 1
    rw [map_neg, neg_neg, hv]
  have hlocal (z : E) (hz : z ∈ (K.jZ p).space) :
      (g z : X) ∈ frontier (C \ interior L) ↔ z ∈ D.space := by
    exact (fq (g z) (hsource hz)).trans
      (hmark z (zV (show K.jZ p ≤ K from fun _ hs => hs.1) hz))
  obtain ⟨G⟩ := abC7 K D hDK H g hg hp B
    hsource n8 hlocal (-ell) (-v) hnormal hext
  exact ⟨G, G.qMY⟩
end PoincareMT.aY
end
section
open Set Geometry aoI PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
theorem abxc
    {E : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qh E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (hcount : Nat.card (K.abX C).vertices +
      Nat.card (Triangle
        (K.abX C).lJ.toPreAbstractSimplicialComplex) =
      Nat.card (Edge
        (K.abX C).lJ.toPreAbstractSimplicialComplex) + 2) :
    ∃ b : (K.abX C).space ≃ₜ Metric.sphere (0 : Fin 3 → ℝ) 1,
      b.f8 := by
  classical
  let J := K.abX C
  have hJ : J.faces.Finite := hK.subset (K.aqj C)
  let : Fintype J.vertices := (J.asy hJ).fintype
  have gbd : ∀ p ∈ K.vertices,
      (K.aaQ {p}).lJ.pZ.Preconnected := by
    intro p hp
    exact ((K.aaQ {p}).bns
      (SimplicialComplex.cwM hK _) (abz p hp)).preconnected
  obtain ⟨T, hT, dg9, ays⟩ :=
    J.lJ.mVP
      (K.gTN C)
      (K.f8B C k9)
      (K.khA C hpure gbd) hcount
  obtain ⟨H, hH⟩ :=
    K.q3Q hK C hpure k9 abz T hT dg9 ays
  have hcv : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  exact hH.gU5 (cMf (Or.inl rfl)) hcv
    (c43 (h := 1) (Or.inl rfl)) hdim
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abhD
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (zW : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V2)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V2))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → Qa t.Carrier V3)
    (B : Fin n → Qa s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} (states : ℕ → e2h t K U R wS)
    (motions : ∀ i : Fin n,
      bBs step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V2))) :
    ∃ T : Finset (Qj ℝ (V2 × V2)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z : V2 × V2, z.1 ∈ K.space → z.2 ∈ K.space → z.1 ≠ z.2 →
        step.projection (step.inclusion ((states n).map z.1)) =
          step.projection (step.inclusion ((states n).map z.2)) →
        ∃ L ∈ T, z ∈ L := by
  classical
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ (states n).map
  let ordered (i k : Fin n) : Set (V2 × V2) :=
    {z | k < i ∧ z.1 ∈ convexHull ℝ ((order i).val : Set V2) ∧
      z.1 ∉ (P i.val).space ∧
      z.2 ∈ convexHull ℝ ((order k).val : Set V2) ∧ p z.1 = p z.2}
  have hinj (l : ℕ) : InjOn (states l).map K.space := by
    intro x hx y hy hxy
    have heq : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := (states l).embedding.injective hxy
    exact congrArg Subtype.val heq
  have aj4 (i k : Fin n) : ∃ T : Finset (Qj ℝ (V2 × V2)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z ∈ ordered i k, ∃ L ∈ T, z ∈ L := by
    by_cases hki : k < i
    · have dFk : (order k).val ∈ (P i.val).faces :=
        (hP i.val).2.symm.subset ⟨k, hki, rfl⟩
      let old : (P i.val).faces := ⟨(order k).val, dFk⟩
      have hmarked : boundary i = true →
          (order i).val ∈ A.faces ∧ old.val ∈ A.faces := by
        intro hb
        have hiA := (fq i).mp hb
        exact ⟨hiA, zW i k hki hiA⟩
      have hnext : EqOn (states n).map ((motions i).ambient 1 ∘ (states i.val).map)
          (P (i.val + 1)).space := by
        intro x hx
        exact (aBd (i.val + 1) n (by omega) le_rfl hx).trans
          (congrFun (bW0 i) x)
      obtain ⟨T, hT, hTc⟩ := (motions i).mXs
        hK (hP i.val).1 (order i).property (hsucc i) (states i.val).bnz
        (hinj i.val) (states n).bnz (hinj n) (hQ i)
        (fun x hx => hUQ i ((states i.val).retained (order i) hx)) (hB i)
        (hval i) (hmaps i) (aBd i.val n i.isLt.le le_rfl) hnext
        A hA old hmarked (hcell (order k))
      exact ⟨T, hT, fun z hz => hTc z hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2⟩
    · exact ⟨∅, by simp, fun z hz => False.elim (hki hz.1)⟩
  choose covers hdim hcover using aj4
  let swap : V2 × V2 →ᵃ[ℝ] V2 × V2 :=
    (LinearEquiv.prodComm ℝ V2 V2).toAffineEquiv.toAffineMap
  let pool : Set (Qj ℝ (V2 × V2)) :=
    ⋃ i, ⋃ k, (covers i k : Set (Qj ℝ (V2 × V2))) ∪
      (fun L => L.map swap) '' (covers i k : Set (Qj ℝ (V2 × V2)))
  have dJu : pool.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun k =>
    (covers i k).finite_toSet.union ((covers i k).finite_toSet.image (fun L => L.map swap))
  let T := dJu.toFinset
  refine ⟨T, ?_, ?_⟩
  · intro L hL
    obtain ⟨i, k, hL⟩ := mem_iUnion₂.mp (dJu.mem_toFinset.mp hL)
    rcases hL with hL | ⟨A', hA', rfl⟩
    · exact hdim i k L hL
    · rw [AffineSubspace.map_direction]
      exact (Submodule.finrank_map_le _ _).trans (hdim i k A' hA')
  · intro z hx hy hne hpair
    obtain ⟨i, k, x, y, hki, hswap, aGG, bzl, ajL, _, hxy⟩ :=
      SimplicialComplex.gTF hK order horder aeP P
        (fun l => (hP l).2) hcell hx hy hne hpair
    have hmem : (x, y) ∈ ordered i k :=
      ⟨hki, intrinsicInterior_subset aGG, ajL, intrinsicInterior_subset bzl, hxy⟩
    obtain ⟨L, hL, iUK⟩ := hcover i k (x, y) hmem
    rcases hswap with ⟨hxz, hyz⟩ | ⟨hxz, hyz⟩
    · refine ⟨L, dJu.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨i, k, Or.inl hL⟩), ?_⟩
      exact (show (x, y) = z from Prod.ext hxz hyz) ▸ iUK
    · refine ⟨L.map swap, dJu.mem_toFinset.mpr
        (mem_iUnion₂.mpr ⟨i, k, Or.inr (mem_image_of_mem (fun A' => A'.map swap) hL)⟩), ?_⟩
      exact ⟨(x, y), iUK, Prod.ext hyz hxz⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
structure b3w {E X Y ι : Type*}
    [Qd X] [Qd Y]
    (e : ι → Qa Y V3) (p : X → Y) (d : E → X)
    (S : Set E) (R : Set Y) (x y : E) where
  window : a3z p
  chart : Qa Y V3
  labels : (d x ∈ window.left.source ∧ d y ∈ window.right.source) ∨
    (d x ∈ window.right.source ∧ d y ∈ window.left.source)
  point : p (d x) ∈ chart.source
  source : chart.source ⊆ window.target
  compatible : ∀ k, (e k).symm.trans chart ∈ jz V3
  blR : ∀ z ∈ chart.source, z ∈ p '' (d '' S ∩ window.left.source) ↔
    chart z 0 = 0 ∧ z ∈ R
  blS : ∀ z ∈ chart.source, z ∈ p '' (d '' S ∩ window.right.source) ↔
    chart z 1 = 0 ∧ z ∈ R
  region : chart.source ⊆ interior R ∨
    ((∀ z ∈ chart.source, z ∈ R ↔ 0 ≤ chart z 2) ∧
      ∀ z ∈ chart.source, z ∈ frontier R ↔ chart z 2 = 0)
namespace b3w
variable {E X Y ι : Type*} [Qd X] [Qd Y]
  {e : ι → Qa Y V3} {p : X → Y} {d g : E → X}
  {S : Set E} {R : Set Y} {x y : E}
def transport (B : b3w e p d S R x y)
    (hx : g x = d x) (hy : g y = d y)
    (himage : ∀ A : Set X, ∀ z ∈ B.chart.source,
      z ∈ p '' (g '' S ∩ A) ↔ z ∈ p '' (d '' S ∩ A)) :
    b3w e p g S R x y where
  window := B.window
  chart := B.chart
  labels := by simpa only [hx, hy] using B.labels
  point := hx.symm ▸ B.point
  source := B.source
  compatible := B.compatible
  blR := fun z hz ↦ (himage B.window.left.source z hz).trans (B.blR z hz)
  blS := fun z hz ↦ (himage B.window.right.source z hz).trans (B.blS z hz)
  region := B.region
theorem kka
    (e : ι → Qa Y V3) (p : X → Y) (d : E → X)
    (S : Set E) (R : Set Y) (x y : E) (w : a3z p)
    (T : Qa Y V3) (L : V3 ≃L[ℝ] V3)
    (hne : d x ≠ d y) (hpair : p (d x) = p (d y))
    (hpoint : p (d x) ∈ T.source) (hsource : T.source ⊆ w.target)
    (hPL : ∀ k, (e k).symm.trans T ∈ jz V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' S ∩ w.left.source) ↔
      L (T z) 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' S ∩ w.right.source) ↔
      L (T z) 1 = 0 ∧ z ∈ R)
    (wD : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ L (T z) 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ L (T z) 2 = 0)) :
    ∃ B : b3w e p d S R x y, B.chart.source = T.source := by
  let Q := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hQs : Q.source = T.source := by ext z; simp [Q]
  have akn : ∀ k, (e k).symm.trans Q ∈ jz V3 := by
    intro k
    apply (amL _).mpr
    have h := (adV
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hPL k).1
    exact h.mono ((e k).symm.trans Q).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  refine ⟨{
    window := w
    chart := Q
    labels := mQy w hne hpair (hsource hpoint)
    point := hQs.symm ▸ hpoint
    source := hQs ▸ hsource
    compatible := akn
    blR := fun z hz ↦ hleft z (hQs ▸ hz)
    blS := fun z hz ↦ hright z (hQs ▸ hz)
    region := ?_ }, hQs⟩
  rcases wD with h | ⟨hR, hF⟩
  · exact Or.inl (hQs.symm ▸ h)
  · exact Or.inr ⟨fun z hz ↦ hR z (hQs ▸ hz), fun z hz ↦ hF z (hQs ▸ hz)⟩
end b3w
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
private theorem aa91 :
    ∃ A : (I ×ˢ I : Set P2) ≃ₜ rectangle (4 * 8) 1, A.f8 ∧
      ∀ z : (I ×ˢ I : Set P2), (A z : P2) = (32 * (z : P2).1, 2 * (z : P2).2 - 1) := by
  let a : P2 →ᴬ[ℝ] P2 :=
    ((32 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
      ((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ P2 1)
  have ha (z : P2) : a z = (32 * z.1, 2 * z.2 - 1) := rfl
  have hb := (aa2 zero_lt_one).prod (aa2 zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hb
  have hPL : fF a (I ×ˢ I : Set P2) :=
    ⟨K, hK, hKs, K.wY a⟩
  have hinj : InjOn a (I ×ˢ I : Set P2) := by
    intro x _ y _ h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change 32 * x.1 = 32 * y.1 at hx
    change 2 * x.2 - 1 = 2 * y.2 - 1 at hy
    exact Prod.ext (by linarith) (by linarith)
  have himage : a '' (I ×ˢ I : Set P2) = rectangle (4 * 8) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      change (32 * z.1 ∈ Icc 0 (4 * 8)) ∧ (2 * z.2 - 1 ∈ Icc (-1) 1)
      constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    · intro z hz
      refine ⟨(z.1 / 32, (z.2 + 1) / 2), ⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hz.1.1, hz.1.2]
      · constructor <;> linarith [hz.2.1, hz.2.2]
      · rw [ha]
        apply Prod.ext <;> dsimp <;> ring
  obtain ⟨A, hA, hAv⟩ := hPL.akI hinj
  exact ⟨A.trans (Homeomorph.setCongr himage), hA.setCongr rfl himage, hAv⟩
theorem aa92
    (e : Bool → I ≃ₜ I) (he : ∀ b, (e b).f8)
    (hzero : ∀ b, (e b ⟨0, by norm_num⟩ : ℝ) = 0)
    (hone : ∀ b, (e b ⟨1, by norm_num⟩ : ℝ) = 1) :
    ∃ A : m9 8 1 ≃ₜ m9 8 1, A.f8 ∧
      ∀ (b : Bool) (s : I),
        (A ⟨aen 8 (by norm_num)
          (((32 * (s : ℝ) : ℝ) : Qf (4 * (8 : ℝ))), if b then 1 else -1),
          _root_.dO.ax1 (by norm_num) (by norm_num) _
            ⟨if b then 1 else -1, by cases b <;> norm_num⟩⟩ : P2) =
        aen 8 (by norm_num)
          (((32 * (e b s : ℝ) : ℝ) : Qf (4 * (8 : ℝ))), if b then 1 else -1) := by
  obtain ⟨H, hH, hB, hT, hL, hR⟩ := aa9Z
    (e false) (e true) (he false) (he true) (hzero false) (hone false)
    (hzero true) (hone true)
  obtain ⟨C, hC, hCv⟩ := aa91
  let G : rectangle (4 * 8) 1 ≃ₜ rectangle (4 * 8) 1 := C.symm.trans (H.trans C)
  have hG : G.f8 := hC.symm.trans (hH.trans hC)
  have hGC (w : (I ×ˢ I : Set P2)) : G (C w) = C (H w) := by simp [G]
  have ao6 (a : ℝ) (ha : a = 0 ∨ a = 1)
      (kH : ∀ t : I, (H ⟨(a, t), by rcases ha with rfl | rfl <;> norm_num, t.property⟩ : P2) = (a, (t : ℝ)))
      (u : Icc (-1 : ℝ) 1) :
      (G ⟨(32 * a, u), by rcases ha with rfl | rfl <;> norm_num, u.property⟩ : P2) =
        (32 * a, (u : ℝ)) := by
    let t : I := ⟨((u : ℝ) + 1) / 2, by constructor <;> linarith [u.property.1, u.property.2]⟩
    let w : (I ×ˢ I : Set P2) := ⟨(a, t), by rcases ha with rfl | rfl <;> norm_num, t.property⟩
    have hCw : C w = ⟨(32 * a, u), by rcases ha with rfl | rfl <;> norm_num, u.property⟩ := by
      apply Subtype.ext
      rw [hCv]
      apply Prod.ext
      · rfl
      · dsimp [w, t]
        ring
    rw [← hCw, hGC, hCv, kH t]
    apply Prod.ext
    · rfl
    · dsimp [t]
      ring
  have hleft : ∀ u : Icc (-1 : ℝ) 1,
      (G ⟨(0, u), by norm_num, u.property⟩ : P2) = (0, (u : ℝ)) := by
    intro u
    simpa only [mul_zero] using ao6 0 (Or.inl rfl) hL u
  have hright : ∀ u : Icc (-1 : ℝ) 1,
      (G ⟨(32, u), by norm_num, u.property⟩ : P2) = (32, (u : ℝ)) := by
    intro u
    simpa only [mul_one] using ao6 1 (Or.inr rfl) hR u
  obtain ⟨A, hA, hAv⟩ := q4B
    (L := 8) (d := 1) (by norm_num) (by norm_num) G hG hleft
      (by simpa only [show (4 : ℝ) * 8 = 32 by norm_num] using hright)
  refine ⟨A, hA, ?_⟩
  intro b s
  have hs : 32 * (s : ℝ) ∈ Icc (0 : ℝ) (4 * 8) := by
    constructor <;> linarith [s.property.1, s.property.2]
  rw [hAv _ hs ⟨if b then 1 else -1, by cases b <;> norm_num⟩]
  have acR : (G ⟨(32 * (s : ℝ), -1), hs, by norm_num⟩ : P2) =
      (32 * (e false s : ℝ), -1) := by
    have hc : C ⟨(s, 0), s.property, by norm_num⟩ =
        ⟨(32 * (s : ℝ), -1), hs, by norm_num⟩ := by
      apply Subtype.ext
      simpa using hCv ⟨(s, 0), s.property, by norm_num⟩
    rw [← hc, hGC, hCv, hB]
    norm_num
  have htop : (G ⟨(32 * (s : ℝ), 1), hs, by norm_num⟩ : P2) =
      (32 * (e true s : ℝ), 1) := by
    have hc : C ⟨(s, 1), s.property, by norm_num⟩ =
        ⟨(32 * (s : ℝ), 1), hs, by norm_num⟩ := by
      apply Subtype.ext
      convert hCv ⟨(s, 1), s.property, by norm_num⟩ using 1
      norm_num
    rw [← hc, hGC, hCv, hT]
    norm_num
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [acR]
  · rw [htop]
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "C" => AddCircle (4 * (8 : ℝ))
local notation "A" => m9 8 1
noncomputable def ab3 (b : Bool) (z : C) : A :=
  ⟨aen 8 (by norm_num) (z, if b then 1 else -1),
    _root_.dO.ax1 (by norm_num) (by norm_num) z
      ⟨if b then 1 else -1, by cases b <;> norm_num⟩⟩
theorem aa9S :
    ∃ R : A ≃ₜ A, R.f8 ∧
      ∀ (b : Bool) (z : C), R (ab3 b z) = ab3 b (-z) := by
  obtain ⟨R, hR, hv⟩ := aa9T (L := 8) (d := 1)
    (by norm_num) (by norm_num)
  refine ⟨R, hR, ?_⟩
  intro b z
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let s : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have hs : s ∈ Icc 0 (4 * 8) :=
    ⟨(AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.1,
      by simpa only [zero_add] using (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.2.le⟩
  have hsz : (s : C) = z := AddCircle.coe_equivIco
  have hh := hv s hs ⟨if b then 1 else -1, by cases b <;> norm_num⟩
  rw [hsz] at hh
  exact Subtype.ext hh
theorem aa9U (a : Bool → ℝ)
    (ha : ∀ b, a b ∈ Icc 0 32) :
    ∃ S : A ≃ₜ A, S.f8 ∧
      ∀ (b : Bool) (z : C), S (ab3 b z) =
        ab3 b (z + ((a b : ℝ) : C)) := by
  have ha' (b : Bool) : a b ∈ Icc 0 (4 * (8 : ℝ)) := by norm_num; exact ha b
  obtain ⟨S, hS, _, hv⟩ := q4z (L := 8) (d := 1)
    (by norm_num) (by norm_num) (ha' false) (ha' true)
  refine ⟨S, hS, ?_⟩
  intro b z
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let s : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have hs : s ∈ Icc 0 (4 * 8) :=
    ⟨(AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.1,
      by simpa only [zero_add] using (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.2.le⟩
  have hsz : (s : C) = z := AddCircle.coe_equivIco
  have hh := hv s hs ⟨if b then 1 else -1, by cases b <;> norm_num⟩
  have heq : s + (a false + a true) / 2 + (a true - a false) / (2 * 1) *
      (if b then 1 else -1) = s + a b := by cases b <;> norm_num <;> ring
  simp only [heq, AddCircle.coe_add, hsz] at hh
  exact Subtype.ext hh
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open scoped unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "Cyl" => Set.prod Q (Icc (-1 : ℝ) 1)
noncomputable def bnD (u : Q) (t : unitInterval) : Cyl :=
  ⟨(u, 2 * (t : ℝ) - 1), u.property,
    by constructor <;> linarith [t.property.1, t.property.2]⟩
theorem e27 :
    Qk (fun z : unitInterval × Q ↦ bnD z.2 z.1) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).prodMk (by fun_prop)
theorem q6z
    {X E : Type*} [Qd X] [Qb E] [Qc ℝ E]
    {D B : Set E} (hD : c8 (ℝ × ℝ) D B)
    (F₀ F₁ : C(Cyl, X)) (q : Q ≃ₜ Q)
    (ajN : ∀ u, F₀ (bnD u 1) = F₁ (bnD (q u) 0))
    (cap : C(D, X)) (aAh : C(Q, D))
    (hcap : ∀ u, F₁ (bnD (q u) 1) = cap (aAh u)) :
    (⟨fun u ↦ F₀ (bnD u 0),
      F₀.continuous.comp (e27.comp
        (continuous_const.prodMk continuous_id))⟩ : C(Q, X)).Nullhomotopic := by
  let a : C(Q, X) := ⟨fun u ↦ F₀ (bnD u 0),
    F₀.continuous.comp (e27.comp
      (continuous_const.prodMk continuous_id))⟩
  let b : C(Q, X) := ⟨fun u ↦ F₀ (bnD u 1),
    F₀.continuous.comp (e27.comp
      (continuous_const.prodMk continuous_id))⟩
  let h₀ : a.Homotopy b := {
    toFun z := F₀ (bnD z.2 z.1)
    continuous_toFun := F₀.continuous.comp e27
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }
  let h₁ : b.Homotopy (cap.comp aAh) := {
    toFun z := F₁ (bnD (q z.2) z.1)
    continuous_toFun := F₁.continuous.comp (e27.comp
      (continuous_fst.prodMk (q.continuous.comp continuous_snd)))
    map_zero_left := fun u ↦ (ajN u).symm
    map_one_left := hcap }
  obtain ⟨_, K, _, hcv, hne, H, _, _⟩ := hD
  let : ContractibleSpace K := hcv.contractibleSpace (hne.mono interior_subset)
  let : ContractibleSpace D := H.contractibleSpace
  obtain ⟨x, hx⟩ := ((id_nullhomotopic D).comp_left aAh).comp_right cap
  exact ⟨x, (show a.Homotopic (cap.comp aAh) from ⟨h₀.trans h₁⟩).trans hx⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology Filter
open scoped Topology
namespace PoincareMT.aY.dO.Annuli
open Classical in
theorem abdh
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) (hR : MapsTo f K.space R)
    (hclosed : IsClosed (aac f K.space))
    (hinterior : MapsTo f (aac f K.space) (interior R))
    (mD : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      Nonempty (arZ e f K.space R x y))
    (hunique : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    ∃ (G : SimplicialComplex ℝ E) (ae4 : G.space ≃ₜ G.space),
      G.faces.Finite ∧ G.space = aac f K.space ∧
      ae4.f8 ∧ ae4.symm.f8 ∧ Function.Involutive ae4 ∧
      (∀ x : G.space, (ae4 x : E) ≠ x) ∧
      (∀ x : G.space, f (ae4 x) = f x) ∧
      (∀ (x : G.space) (y : E), y ∈ K.space → (x : E) ≠ y →
        f x = f y → y = (ae4 x : E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard = 2 := by
  obtain ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi⟩ :=
    q6v he K hK hf hclosed mD hunique
  have btA : ∀ x ∈ G.space, ∃ u v : E, u ≠ x ∧ v ≠ x ∧
      segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v := by
    intro x hx
    have hxG := hGs.subset hx
    obtain ⟨hxK, y, hyK, hxy, hne⟩ := hxG
    obtain ⟨C⟩ := mD x hxK y hyK hne hxy
    have agN : ∃ side : Bool, x ∈ if side then C.right else C.left := by
      rcases C.labels with h | h
      · exact ⟨false, h.1⟩
      · exact ⟨true, h.1⟩
    obtain ⟨side, kH⟩ := agN
    simpa only [hGs] using
      C.q6w hf hR side ⟨x, hxK⟩ kH
        (hGs.subset hx) (hinterior (hGs.subset hx))
  obtain ⟨hcard, hdegree⟩ := G.abdg hG btA
  exact ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hcard, hdegree⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
def dIZ (t : ℝ) : Set P2 := {t} ×ˢ Icc (-1 : ℝ) 1
theorem abhu (t : unitInterval) : dIZ t ⊆ source := by
  rintro x ⟨hx, hy⟩
  exact ⟨hx ▸ t.property, hy⟩
theorem aa9J
    {E : Type*} {Q : Set E} (c : P2 → E)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1) :
    (c '' source) ∩ Q = c '' cMo := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxQ⟩
    exact ⟨x, ⟨(hcQ x hx).mp hxQ, hx.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxS := mQS hx
    exact ⟨⟨x, hxS, rfl⟩, (hcQ x hxS).mpr hx.1⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry wZ
open scoped Topology
open PoincareMT.aY.dO.aef
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem abik
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).vH) (amM : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).vH) (b71 : ∀ i, Function.Injective (I i))
    (bh7 : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (e3q : ∀ i, (I i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (fwf : Disjoint (closure (P false).inside) (closure (P true).inside))
    (eb : (I false).boundary ℝ ≃ₜ (I true).boundary ℝ) (heb : eb.f8)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (c : (i : Bool) → m9 L d ≃ₜ ↥(closure (P i).inside \ (I i).inside))
    (hc : ∀ i, (c i).f8)
    (abH : ∀ i (p : m9 L d),
      (c i p : V2) ∈ (P i).boundary ℝ ↔ depth L p = -d)
    (mo : ∀ i (p : m9 L d),
      (c i p : V2) ∈ (I i).boundary ℝ ↔ depth L p = d)
    (f : V2 → X) (hf : e5 e f D)
    (hlocal : IsLocallyInjective (fun x : D => f x))
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (o9 : ∀ i (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : m9 L d),
      (p : P2) = aen L (by linarith) ((s : AddCircle (4 * L)), -d) →
        f (c i p) = τ ((-d, if i then d else -d), s))
    (hinner : ∀ i (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : m9 L d)
      (x : (I (!i)).boundary ℝ),
      (p : P2) = aen L (by linarith) ((s : AddCircle (4 * L)), d) →
      (eiu (A := fun k => ↥((I k).boundary ℝ)) eb i x : V2) = c i p →
        f x = τ ((d, if i then d else -d), s))
    (bXW : Set V2) (ajU : D ∩ f ⁻¹' (τ '' aeU L d) = bXW)
    (iUN : bXW ∩ (D \ ((P false).inside ∪ (P true).inside)) =
      (P false).boundary ℝ ∪ (P true).boundary ℝ)
    (iUO : ∀ i, bXW ∩ closure (I i).inside = (I i).boundary ℝ) :
    let S := fun i => closure (I i).inside
    let C := fun i => closure (P i).inside \ (I i).inside
    let O := D \ ((P false).inside ∪ (P true).inside)
    ∃ (H : S false ≃ₜ S true) (j : Bool → V2 → V2) (a : Bool → P2 → X) (g : V2 → X),
      H.f8 ∧
      (∀ i, fF (j i) (S (!i))) ∧
      (∀ i (x : S (!i)),
        j i x = (eiu (A := fun k => ↥(S k)) H i x : V2)) ∧
      (∀ i, j i '' S (!i) = S i) ∧
      (∀ i, ∀ x ∈ S (!i), j (!i) (j i x) = x) ∧
      (∀ i (x : (I (!i)).boundary ℝ), j i x =
        (eiu (A := fun k => ↥((I k).boundary ℝ)) eb i x : V2)) ∧
      (∀ i, Topology.IsEmbedding (fun p : m9 L d => a i p) ∧
        e5 e (a i) (m9 L d)) ∧
      Disjoint (a false '' m9 L d) (a true '' m9 L d) ∧
      e5 e g D ∧ IsLocallyInjective (fun x : D => g x) ∧
      (∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x ∧
        Topology.IsEmbedding (fun y : K => g (y : D))) ∧
      (∀ i, ∀ x ∈ S (!i), g (j i x) = f x) ∧ EqOn g f O ∧ EqOn g f R ∧
      (∀ i (p : m9 L d), g (c i p) = a i p) ∧
      (∀ i (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a i (aen L (by linarith) ((s : AddCircle (4 * L)), u)) =
          τ ((u, bEe b i u), s)) ∧
      g '' D = ((f '' S false ∪ f '' S true) ∪ f '' O) ∪
        (a false '' m9 L d ∪ a true '' m9 L d) ∧
      (∀ x ∈ C false ∪ C true, ∀ y ∈ (S false ∪ S true) ∪ O,
        g x = g y ↔ x = y) ∧
      (∀ W : Set X, D ∩ g ⁻¹' W =
        ((j false '' (S true ∩ f ⁻¹' W) ∪ j true '' (S false ∩ f ⁻¹' W)) ∪ (O ∩ f ⁻¹' W)) ∪
          ((fun p : m9 L d => (c false p : V2)) '' {p | a false p ∈ W} ∪
           (fun p : m9 L d => (c true p : V2)) '' {p | a true p ∈ W})) ∧
      (∀ Z : Set X, (∀ x ∈ D, f x ∈ Z ↔ x ∈ R) →
        Disjoint (τ '' aeU L d) Z →
        (∀ x ∈ D, g x ∈ Z ↔ x ∈ R) ∧ c8 V2 D (D ∩ g ⁻¹' Z)) := by
  classical
  let S := fun i => closure (I i).inside
  let C := fun i => closure (P i).inside \ (I i).inside
  let O := D \ ((P false).inside ∪ (P true).inside)
  obtain ⟨hcover, duj, dI3, bY3, b3y, dG0, gae, cip, cMw,
      bER, bqH, lW⟩ :=
    kkt P I hP amM hI b71 bh7 hIP fwf
  have hSsub (i : Bool) : S i ⊆ D := (bER i).trans ball_subset_closedBall
  have aBf (i : Bool) : C i ⊆ D := (bqH i).trans ball_subset_closedBall
  obtain ⟨H, j0, j1, hH, hj0, hj1, hj0H, hj1H, afzB, afzC, cJJ, cJK,
    eRC, abin, hb0, hb1, _⟩ := abh9
      (I false) (I true) (hI false) (b71 false) (hI true) (b71 true)
      (e3q false) (e3q true) bY3 eb heb
  let j : Bool → V2 → V2 := fun i => if i then j0 else j1
  have hj (i : Bool) : fF (j i) (S (!i)) := by cases i <;> assumption
  have hjH (i : Bool) (x : S (!i)) :
      j i x = (eiu (A := fun k => ↥(S k)) H i x : V2) := by
    cases i
    · exact hj1H x
    · exact hj0H x
  have brG (i : Bool) : j i '' S (!i) = S i := by cases i <;> assumption
  have bXT (i : Bool) : MapsTo (j i) (S (!i)) (S i) :=
    fun _ hx => brG i ▸ mem_image_of_mem (j i) hx
  have dnE (i : Bool) (x : V2) (hx : x ∈ S (!i)) : j (!i) (j i x) = x := by
    cases i
    · exact abin x hx
    · exact eRC x hx
  have hjb (i : Bool) (x : (I (!i)).boundary ℝ) :
      j i x =
        (eiu (A := fun k => ↥((I k).boundary ℝ)) eb i x : V2) := by
    cases i
    · exact hb1 x
    · exact hb0 x
  have hji (i : Bool) : InjOn (j i) (S (!i)) := by
    intro x hx y hy heq
    exact (dnE i x hx).symm.trans ((congrArg (j (!i)) heq).trans (dnE i y hy))
  obtain ⟨a, ha, cpw⟩ :=
    abio e lV hd oT hb hbd τ hτ abD
  have b1k (i : Bool) : a i '' m9 L d ⊆ τ '' aeU L d := by
    rw [(ha i).2.2.2.1]
    exact image_mono (image_subset_iff.mpr (iUP hbd.le i))
  choose rC hrC cEN using fun i => (hc i).symm
  have aLk (i : Bool) : MapsTo (rC i) (C i) (m9 L d) := by
    intro x hx
    rw [← cEN i ⟨x, hx⟩]
    exact ((c i).symm ⟨x, hx⟩).property
  have hrci (i : Bool) (p : m9 L d) : rC i (c i p) = p := by
    rw [← cEN, (c i).symm_apply_apply]
  have jU (i : Bool) (x : C i) : (c i ⟨rC i x, aLk i x.property⟩ : V2) = x := by
    have he : (⟨rC i x, aLk i x.property⟩ : m9 L d) = (c i).symm x :=
      Subtype.ext (cEN i x).symm
    rw [he, (c i).apply_symm_apply]
  have aCa (i : Bool) (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) :
      a i (aen L (by linarith) ((s : AddCircle (4 * L)), -d)) =
        τ ((-d, if i then d else -d), s) ∧
      a i (aen L (by linarith) ((s : AddCircle (4 * L)), d)) =
        τ ((d, if i then d else -d), s) := by
    have hm := (ha i).2.2.1 s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
    have hp := (ha i).2.2.1 s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
    simpa only [bEe, height, abs_neg, abs_of_pos hd, max_eq_left hbd.le] using
      And.intro hm hp
  have iSP (i : Bool) (x : V2) (hx : x ∈ (P i).boundary ℝ) :
      a i (rC i x) = f x := by
    have hxC : x ∈ C i := ((dI3 i).symm ▸ hx).1
    let p : m9 L d := ⟨rC i x, aLk i hxC⟩
    have hcp : (c i p : V2) = x := jU i ⟨x, hxC⟩
    have ahb := (abH i p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    rw [ahb] at hsp
    exact (congrArg (a i) hsp).trans ((aCa i s hs).1.trans
      ((o9 i s hs p hsp).symm.trans (congrArg f hcp)))
  have kiq (i : Bool) : (I i).boundary ℝ ⊆ S i := by
    obtain ⟨hball, _⟩ := cET (I i)
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hI i) (b71 i) (convex_ball _ _) (e3q i)
    exact hball.1
  have gUP (i : Bool) (x : V2) (hx : x ∈ (I i).boundary ℝ) :
      a i (rC i x) = f (j (!i) x) := by
    have hxC : x ∈ C i := ((duj i).symm ▸ hx).2
    let p : m9 L d := ⟨rC i x, aLk i hxC⟩
    let E := eiu (A := fun k => ↥((I k).boundary ℝ)) eb i
    let q : (I (!i)).boundary ℝ := E.symm ⟨x, hx⟩
    have hq : j i q = x := (hjb i q).trans
      (congrArg Subtype.val (E.apply_symm_apply _))
    have hrq : j (!i) x = q := by rw [← hq]; exact dnE i q (kiq (!i) q.property)
    have hcp : (c i p : V2) = x := jU i ⟨x, hxC⟩
    have ahb := (mo i p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    rw [ahb] at hsp
    have heq : (E q : V2) = c i p :=
      (congrArg Subtype.val (E.apply_symm_apply _)).trans hcp.symm
    rw [hrq]
    exact (congrArg (a i) hsp).trans ((aCa i s hs).2.trans (hinner i s hs p q hsp heq).symm)
  have d76 (i : Bool) : fF (j (!i)) (S i) := by
    simpa only [Bool.not_not] using hj (!i)
  have eDD (i : Bool) : MapsTo (j (!i)) (S i) (S (!i)) := by
    simpa only [Bool.not_not] using bXT (!i)
  choose KI hKI aXA gUQ using fun i => d76 i
  choose KC hKC bBv gUR using fun i => hrC i
  obtain ⟨KO, hKO, c5t⟩ := abij
    (P false) (P true) (hP false) (amM false) (hP true) (amM true) (bh7 false) (bh7 true)
  have hfi (i : Bool) : e5 e (f ∘ j (!i)) (KI i).space :=
    hf.afH (KI i) (hKI i) (by simpa only [aXA i] using d76 i)
      (fun _ hx => hSsub (!i) (eDD i ((aXA i).subset hx)))
  have hfa (i : Bool) : e5 e (a i ∘ rC i) (KC i).space :=
    (ha i).2.1.afH (KC i) (hKC i) (by simpa only [bBv i] using hrC i)
      (fun _ hx => aLk i ((bBv i).subset hx))
  have hfo : e5 e f KO.space :=
    hf.restrict_finite KO hKO (fun _ hx => (c5t.subset hx).1)
  obtain ⟨vI, hvI, hvi0, hvi1⟩ := bJ8 lV
    (KI false) (KI true) (hKI false) (hKI true) (hfi false) (hfi true)
      (fun x hx hy =>
        (Set.disjoint_left.mp bY3 ((aXA false).subset hx) ((aXA true).subset hy)).elim)
  obtain ⟨KII, q82, iUQ⟩ :=
    (KI false).a8k (KI true) (hKI false) (hKI true)
  obtain ⟨vR, hvR, gVv, hvro⟩ := bJ8 lV KII KO q82 hKO
    (by simpa only [iUQ] using hvI) hfo (by
      intro x hx hy
      have hxI : x ∈ S false ∪ S true := by simpa only [iUQ, aXA] using hx
      exact (Set.disjoint_left.mp b3y hxI (c5t.subset hy)).elim)
  obtain ⟨KR, hKR, dul⟩ := KII.a8k KO q82 hKO
  obtain ⟨vA, hvA, hva0, hva1⟩ := bJ8 lV
    (KC false) (KC true) (hKC false) (hKC true) (hfa false) (hfa true)
      (fun x hx hy =>
        (Set.disjoint_left.mp dG0 ((bBv false).subset hx) ((bBv true).subset hy)).elim)
  obtain ⟨KA, hKA, q83⟩ :=
    (KC false).a8k (KC true) (hKC false) (hKC true)
  have mXy (i : Bool) (x : V2) (hx : x ∈ S i) : vR x = f (j (!i) x) := by
    cases i
    · exact (gVv (iUQ.symm ▸ Or.inl ((aXA false).symm ▸ hx))).trans
        (hvi0 ((aXA false).symm ▸ hx))
    · exact (gVv (iUQ.symm ▸ Or.inr ((aXA true).symm ▸ hx))).trans
        (hvi1 ((aXA true).symm ▸ hx))
  have q84 (x : V2) (hx : x ∈ O) : vR x = f x := hvro (c5t.symm ▸ hx)
  have aT9 (i : Bool) (x : V2) (hx : x ∈ C i) : vA x = a i (rC i x) := by
    cases i
    · exact hva0 ((bBv false).symm ▸ hx)
    · exact hva1 ((bBv true).symm ▸ hx)
  have iUR : KR.space = (S false ∪ S true) ∪ O := by rw [dul, iUQ, aXA, aXA, c5t]
  have mXz : KA.space = C false ∪ C true := by rw [q83, bBv, bBv]
  have hagree (i : Bool) (x : V2) (hx : x ∈ C i) (hy : x ∈ (S false ∪ S true) ∪ O) :
      vR x = vA x := by
    rw [aT9 i x hx]
    rcases hy with (hy0 | hy1) | hyO
    · cases i
      · exact (mXy false x hy0).trans (gUP false x (duj false ▸ ⟨hy0, hx⟩)).symm
      · exact (Set.disjoint_left.mp (gae true) hy0 hx).elim
    · cases i
      · exact (Set.disjoint_left.mp (gae false) hy1 hx).elim
      · exact (mXy true x hy1).trans (gUP true x (duj true ▸ ⟨hy1, hx⟩)).symm
    · exact (q84 x hyO).trans (iSP i x (dI3 i ▸ ⟨hx, hyO⟩)).symm
  obtain ⟨g, hg, hgr, hga⟩ := bJ8 lV KR KA hKR hKA
    (by simpa only [dul] using hvR) (by simpa only [q83] using hvA) (by
      intro x hx hy
      rcases mXz.subset hy with hy0 | hy1
      · exact hagree false x hy0 (iUR.subset hx)
      · exact hagree true x hy1 (iUR.subset hx))
  have hdom : KR.space ∪ KA.space = D := by rw [iUR, mXz]; exact hcover
  have hgD : e5 e g D := by simpa only [hdom] using hg
  have hgi (i : Bool) (x : V2) (hx : x ∈ S i) : g x = f (j (!i) x) := by
    have hxR : x ∈ (S false ∪ S true) ∪ O := by
      cases i
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
    exact (hgr (iUR.symm ▸ hxR)).trans (mXy i x hx)
  have hgo : EqOn g f O := fun x hx =>
    (hgr (iUR.symm ▸ Or.inr hx)).trans (q84 x hx)
  have hgc (i : Bool) (x : V2) (hx : x ∈ C i) : g x = a i (rC i x) := by
    have hxA : x ∈ C false ∪ C true := by
      cases i
      · exact Or.inl hx
      · exact Or.inr hx
    exact (hga (mXz.symm ▸ hxA)).trans (aT9 i x hx)
  have hgj (i : Bool) (x : V2) (hx : x ∈ S (!i)) : g (j i x) = f x := by
    rw [hgi i (j i x) (bXT i hx), dnE i x hx]
  have dY4 (i : Bool) (p : m9 L d) : g (c i p) = a i p := by
    rw [hgc i (c i p) (c i p).property, hrci i p]
  have q85 (i : Bool) : InjOn g (C i) := by
    intro x hx y hy heq
    rw [hgc i x hx, hgc i y hy] at heq
    have hp := (ha i).1.injective (show a i (⟨rC i x, aLk i hx⟩ : m9 L d) =
      a i (⟨rC i y, aLk i hy⟩ : m9 L d) from heq)
    exact (jU i ⟨x, hx⟩).symm.trans
      ((congrArg (fun p => (c i p : V2)) hp).trans (jU i ⟨y, hy⟩))
  have e3r (i : Bool) (x : V2) (hx : x ∈ C i) : g x ∈ a i '' m9 L d :=
    ⟨rC i x, aLk i hx, (hgc i x hx).symm⟩
  have gVw : InjOn g (C false ∪ C true) := by
    intro x hx y hy heq
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact q85 false hx0 hy0 heq
    · exact (Set.disjoint_left.mp cpw (e3r true y hy1) (heq ▸ e3r false x hx0)).elim
    · exact (Set.disjoint_left.mp cpw (e3r true x hx1)
        (heq.symm ▸ e3r false y hy0)).elim
    · exact q85 true hx1 hy1 heq
  have mD : ∀ x ∈ C false ∪ C true, ∀ y ∈ (S false ∪ S true) ∪ O,
      g x = g y → x = y := by
    intro x hx y hy heq
    have bRQ : g x ∈ τ '' aeU L d := by
      rcases hx with hx0 | hx1
      · exact b1k false (e3r false x hx0)
      · exact b1k true (e3r true x hx1)
    have edi : g y ∈ τ '' aeU L d := heq ▸ bRQ
    have hcap (i : Bool) (hyI : y ∈ S i) : y ∈ C i := by
      rw [hgi i y hyI] at edi
      have erg : j (!i) y ∈ (I (!i)).boundary ℝ := iUO (!i) ▸
        ⟨ajU ▸ ⟨hSsub (!i) (eDD i hyI), edi⟩, eDD i hyI⟩
      have eiv : y ∈ (I i).boundary ℝ := by
        have he := (hjb i ⟨j (!i) y, erg⟩).symm.trans
          (by simpa only [Bool.not_not] using
            dnE (!i) y (by simpa only [Bool.not_not] using hyI))
        let E := eiu (A := fun k => ↥((I k).boundary ℝ)) eb i
        rw [← show (E ⟨j (!i) y, erg⟩ : V2) = y from he]
        exact (E ⟨j (!i) y, erg⟩).property
      exact ((duj i).symm ▸ eiv).2
    apply gVw hx ?_ heq
    rcases hy with (hy0 | hy1) | hyO
    · exact Or.inl (hcap false hy0)
    · exact Or.inr (hcap true hy1)
    · rw [hgo hyO] at edi
      have eiv := iUN ▸ (show y ∈ bXW ∩ O from ⟨ajU ▸ ⟨hyO.1, edi⟩, hyO⟩)
      exact eiv.elim (fun h => Or.inl (((dI3 false).symm ▸ h).1))
        (fun h => Or.inr (((dI3 true).symm ▸ h).1))
  have cEU (i : Bool) : IsLocallyInjective (fun x : S i => g x) := by
    let k : S i → D := fun x => ⟨j (!i) x, hSsub (!i) (eDD i x.property)⟩
    have hk : Continuous k := ((d76 i).continuousOn.domRestrict).subtype_mk _
    have hki : Function.Injective k := by
      intro x y heq
      apply Subtype.ext
      exact hji (!i) (by simpa only [Bool.not_not] using x.property)
        (by simpa only [Bool.not_not] using y.property) (congrArg (fun z : D => (z : V2)) heq)
    have he : (fun x : S i => g x) = (fun x : D => f x) ∘ k := funext fun x => hgi i x x.property
    rw [he]
    exact hlocal.comp_right hk hki
  have mXA : IsLocallyInjective (fun x : O => g x) := by
    have he : (fun x : O => g x) =
        (fun x : D => f x) ∘ Set.inclusion (show O ⊆ D from sdiff_subset) :=
      funext fun x => hgo x.property
    rw [he]
    exact hlocal.comp_right (continuous_inclusion _) (Set.inclusion_injective _)
  have abiv := mXB isClosed_closure isClosed_closure
    bY3 (cEU false) (cEU true)
  have egs := mXB
    (isClosed_closure.union isClosed_closure) cMw b3y abiv mXA
  have e80 : IsLocallyInjective (fun x : ↥(C false ∪ C true) => g x) := by
    have hi : Function.Injective (fun x : ↥(C false ∪ C true) => g x) :=
      fun x y heq => Subtype.ext (gVw x.property y.property heq)
    exact hi.IsLocallyInjective
  have mXC := q86 ((cip false).union (cip true))
    ((isClosed_closure.union isClosed_closure).union cMw) e80 egs mD
  have oL : (C false ∪ C true) ∪ ((S false ∪ S true) ∪ O) = D := by
    rw [union_comm]; exact hcover
  have iUS : IsLocallyInjective (fun x : D => g x) :=
    mXC.comp_right (Homeomorph.setCongr oL.symm).continuous
      (Homeomorph.setCongr oL.symm).injective
  have aQ8 : ∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x ∧
      Topology.IsEmbedding (fun y : K => g (y : D)) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
    exact q87 hgD.continuousOn.domRestrict iUS
  refine ⟨H, j, a, g, hH, hj, hjH, brG, dnE, hjb, fun i => ⟨(ha i).1, (ha i).2.1⟩,
    cpw.symm, hgD, iUS, aQ8, hgj, hgo, fun _ hx => hgo (lW hx), dY4,
    fun i => (ha i).2.2.1, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases hcover.symm ▸ hx with ((hx0 | hx1) | xQ) | (gaf | gag)
      · exact Or.inl (Or.inl (Or.inr ⟨j true x, eDD false hx0, (hgi false x hx0).symm⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨j false x, eDD true hx1, (hgi true x hx1).symm⟩))
      · exact Or.inl (Or.inr ⟨x, xQ, (hgo xQ).symm⟩)
      · exact Or.inr (Or.inl (e3r false x gaf))
      · exact Or.inr (Or.inr (e3r true x gag))
    · rintro _ (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · exact ⟨j true x, hSsub true (bXT true hx), hgj true x hx⟩
      · exact ⟨j false x, hSsub false (bXT false hx), hgj false x hx⟩
      · exact ⟨x, hx.1, hgo hx⟩
      · exact ⟨c false ⟨p, hp⟩, aBf false (c false ⟨p, hp⟩).property, dY4 false ⟨p, hp⟩⟩
      · exact ⟨c true ⟨p, hp⟩, aBf true (c true ⟨p, hp⟩).property, dY4 true ⟨p, hp⟩⟩
  · intro x hx y hy
    exact ⟨mD x hx y hy, congrArg g⟩
  · intro W
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      change g x ∈ W at hxW
      rcases hcover.symm ▸ hx with ((hx0 | hx1) | xQ) | (gaf | gag)
      · exact Or.inl (Or.inl (Or.inl ⟨j true x,
          ⟨eDD false hx0, by rwa [hgi false x hx0] at hxW⟩, dnE true x hx0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j false x,
          ⟨eDD true hx1, by rwa [hgi true x hx1] at hxW⟩, dnE false x hx1⟩))
      · exact Or.inl (Or.inr ⟨xQ, by rwa [hgo xQ] at hxW⟩)
      · exact Or.inr (Or.inl ⟨⟨rC false x, aLk false gaf⟩,
          by rwa [hgc false x gaf] at hxW, jU false ⟨x, gaf⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨rC true x, aLk true gag⟩,
          by rwa [hgc true x gag] at hxW, jU true ⟨x, gag⟩⟩)
    · rintro (((⟨y, ⟨hy, hyW⟩, rfl⟩ | ⟨y, ⟨hy, hyW⟩, rfl⟩) | ⟨xQ, hxW⟩) |
        (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · exact ⟨hSsub false (bXT false hy), by rwa [mem_preimage, hgj false y hy]⟩
      · exact ⟨hSsub true (bXT true hy), by rwa [mem_preimage, hgj true y hy]⟩
      · exact ⟨xQ.1, by rwa [mem_preimage, hgo xQ]⟩
      · exact ⟨aBf false (c false p).property, by rwa [mem_preimage, dY4 false p]⟩
      · exact ⟨aBf true (c true p).property, by rwa [mem_preimage, dY4 true p]⟩
  · intro Z kZ kO
    have eiw : ∀ x ∈ D, g x ∈ Z ↔ x ∈ R := by
      intro x hx
      have hcap (i : Bool) (hi : x ∈ S i) : g x ∈ Z ↔ x ∈ R := by
        have hleft : g x ∉ Z := by
          rw [hgi i x hi]
          intro hZ
          exact (ne_of_lt (bER (!i) (eDD i hi)))
            ((kZ _ (hSsub (!i) (eDD i hi))).mp hZ)
        exact iff_of_false hleft (fun hr => (ne_of_lt (bER i hi)) hr)
      have aYz (i : Bool) (hi : x ∈ C i) : g x ∈ Z ↔ x ∈ R :=
        iff_of_false (Set.disjoint_left.mp kO (b1k i (e3r i x hi)))
          (fun hr => (ne_of_lt (bqH i hi)) hr)
      rcases hcover.symm ▸ hx with ((hx0 | hx1) | xQ) | (gaf | gag)
      · exact hcap false hx0
      · exact hcap true hx1
      · rw [hgo xQ]; exact kZ x xQ.1
      · exact aYz false gaf
      · exact aYz true gag
    refine ⟨eiw, ?_⟩
    have hr : D ∩ g ⁻¹' Z = R := by
      ext x
      exact ⟨fun hx => (eiw x hx.1).mp hx.2,
        fun hx =>
          ⟨sphere_subset_closedBall hx, (eiw x (sphere_subset_closedBall hx)).mpr hx⟩⟩
    rw [hr]
    exact arl
end dO
end
section
open Set Geometry wZ
open PoincareMT.aY.dO.aef
namespace dO
theorem abiH
    {F X ι : Type*} [Qb F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X] [T2Space X]
    (e : ι → Qa X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hτ : e5 e τ (aSs L d))
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))) :
    ∃ (a : Qf (4 * L) × Icc (-d) d → X)
      (E : (Qf (4 * L) × Icc (-d) d) ≃ₜ m9 L d)
      (g : (ℝ × ℝ) → X),
      Topology.IsEmbedding a ∧
      Topology.IsEmbedding (fun x : m9 L d => g x) ∧
      e5 e g (m9 L d) ∧
      (∀ p, (E p : ℝ × ℝ) = aen L (by linarith) (p.1, p.2)) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a ((s : Qf (4 * L)), u) =
          if s ≤ 2 * L then τ ((u, max |(u : ℝ)| b), s)
          else τ ((u, -max |(u : ℝ)| b), s - 2 * L)) ∧
      g '' m9 L d =
        cdd L τ '' (strip b true '' rectangle (4 * L) d) ∧
      g '' m9 L d ⊆ τ '' aSs L d ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (aen L (by linarith) ((s : Qf (4 * L)), -d)) =
          (if s ≤ 2 * L then τ ((-d, d), s) else τ ((-d, -d), s - 2 * L)) ∧
        g (aen L (by linarith) ((s : Qf (4 * L)), d)) =
          (if s ≤ 2 * L then τ ((d, d), s) else τ ((d, -d), s - 2 * L))) ∧
      m9 L d ∩ g ⁻¹' (τ '' mXv L d) =
        frontier (m9 L d) := by
  obtain ⟨hPL, _, _, abiO, himage, kH⟩ :=
    abie lV (by linarith) hd τ hτ abD
  obtain ⟨a, E, g, b3x, bDG, abw, hE, hgE, p8, ax9, d3r, _, _, cW⟩ :=
    abiA e lV hd oT hb hbd
      (cdd L τ) hPL abiO
  refine ⟨a, E, g, b3x, bDG, abw, hE, hgE, ?_, ax9, ?_, ?_, ?_⟩
  · intro s hs u
    simpa only [cdd, c5D] using p8 s hs u
  · rw [ax9, ← himage]
    apply image_mono
    rintro _ ⟨p, hp, rfl⟩
    change ((p.2 ∈ Icc (-d) d) ∧ max |p.2| b ∈ Icc (-d) d) ∧ p.1 ∈ Icc 0 (4 * L)
    exact ⟨⟨hp.2, ⟨by linarith [le_max_right |p.2| b],
      max_le (abs_le.mpr hp.2) hbd.le⟩⟩, hp.1⟩
  · intro s hs
    simpa only [cdd, c5D] using d3r s hs
  · simpa only [kH] using cW
end dO
end
section
open Set Geometry Metric wZ
open PoincareMT.aY.dO
namespace dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
def aeD (L u : ℝ) : Set P2 := Icc u (L - u) ×ˢ Icc u (L - u)
theorem a0d (L u : ℝ) (p : P2) :
    p ∈ aeD L u ↔ u ≤ depth L p := by
  simp only [aeD, mem_prod, mem_Icc, depth, le_min_iff]
  constructor
  · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    exact ⟨⟨hx, hy⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
theorem bgn (L u : ℝ) (p : P2) :
    p ∈ interior (aeD L u) ↔ u < depth L p := by
  simp only [aeD, interior_prod_eq, interior_Icc, mem_prod,
    mem_Ioo, depth, lt_min_iff]
  constructor
  · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    exact ⟨⟨hx, hy⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
theorem bey (L u : ℝ) (p : P2) :
    p ∈ frontier (aeD L u) ↔ depth L p = u := by
  have hc : IsClosed (aeD L u) := isClosed_Icc.prod isClosed_Icc
  rw [frontier, hc.closure_eq, mem_sdiff, a0d,
    bgn]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1, fun h => by simp [h]⟩
theorem brN {L u : ℝ} (hu : 2 * u < L) :
    c8 P2 (aeD L u) (frontier (aeD L u)) := by
  have h := (aa2 (by linarith : u < L - u)).prod
    (aa2 (by linarith : u < L - u))
  exact (h.aGR rfl).symm ▸ h
theorem kcn {L d : ℝ} (hd : 0 < d) :
    aeD L d ∪ m9 L d = aeD L (-d) ∧
      aeD L d ∩ m9 L d = frontier (aeD L d) ∧
      frontier (aeD L (-d)) ⊆ m9 L d := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    rw [mem_union, a0d, arO,
      a0d]
    simp only [mem_Icc]
    constructor
    · rintro (h | h)
      · linarith
      · exact h.1
    · intro h
      by_cases hp : d ≤ depth L p
      · exact Or.inl hp
      · exact Or.inr ⟨h, (lt_of_not_ge hp).le⟩
  · ext p
    rw [mem_inter_iff, a0d, arO,
      bey]
    simp only [mem_Icc]
    constructor
    · exact fun h => le_antisymm h.2.2 h.1
    · intro h
      rw [h]
      exact ⟨le_rfl, by linarith, le_rfl⟩
  · intro p hp
    rw [bey] at hp
    rw [arO, hp]
    exact ⟨le_rfl, by linarith⟩
theorem q8S {L u : ℝ} (hu : 2 * u < L) :
    ∃ (n : ℕ) (P : Polygon P2 (n + 3)), P.vH ∧
      Function.Injective P ∧ P.boundary ℝ = frontier (aeD L u) := by
  obtain ⟨e, he, heb⟩ := (brN hu).aXz
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨f, hf, hef⟩ := he.symm
  have hi : InjOn f (closedBall (0 : V2) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext
      ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  have hsub : aK2.boundary ℝ ⊆ closedBall (0 : V2) 1 := by
    rw [bD9]
    exact sphere_subset_closedBall
  obtain ⟨n, P, hPi, hPs, hPb⟩ := aK2.brO
    a7i fvl hf hsub (hi.mono hsub)
  refine ⟨n, P, hPs, hPi, hPb.trans ?_⟩
  rw [bD9]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hef ⟨x, sphere_subset_closedBall hx⟩]
    apply (heb (e.symm ⟨x, sphere_subset_closedBall hx⟩)).mpr
    rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero]
    exact hx
  · intro hy
    let y' : aeD L u := ⟨y, (isClosed_Icc.prod isClosed_Icc).frontier_subset hy⟩
    refine ⟨e y', ?_, ?_⟩
    · have h := (heb y').mp hy
      rwa [frontier_closedBall _ one_ne_zero] at h
    · rw [← hef, e.symm_apply_apply]
theorem q8T {T : Set P2} {L d u : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (hu : u = -d ∨ u = d)
    (c : m9 L d ≃ₜ T) (hc : c.f8) :
    ∃ (n : ℕ) (P : Polygon P2 (n + 3)), P.vH ∧
      Function.Injective P ∧
      P.boundary ℝ ⊆ T ∧
      ∀ p : m9 L d, (c p : P2) ∈ P.boundary ℝ ↔ depth L p = u := by
  obtain ⟨n, Q, hQ, hQi, hQb⟩ := q8S
    (L := L) (u := u) (by rcases hu with rfl | rfl <;> linarith)
  obtain ⟨f, hf, hcf⟩ := hc
  have hsub : Q.boundary ℝ ⊆ m9 L d := by
    intro p hp
    have he := (bey L u p).mp (hQb ▸ hp)
    rw [arO, he]
    rcases hu with rfl | rfl <;> constructor <;> linarith
  have hi : InjOn f (m9 L d) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((hcf ⟨x, hx⟩).trans (hxy.trans (hcf ⟨y, hy⟩).symm))))
  obtain ⟨m, P, hPi, hP, hPb⟩ := Q.brO hQ hQi hf hsub (hi.mono hsub)
  refine ⟨m, P, hP, hPi, ?_, ?_⟩
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := hPb ▸ hy
    rw [← hcf ⟨x, hsub hx⟩]
    exact (c ⟨x, hsub hx⟩).property
  · intro p
    rw [hPb, hcf p]
    constructor
    · rintro ⟨x, hx, hxp⟩
      have he := hi (hsub hx) p.property hxp
      exact (bey L u p).mp (he ▸ (hQb ▸ hx))
    · intro hp
      exact ⟨p, hQb.symm ▸ (bey L u p).mpr hp, rfl⟩
end dO
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
def gau : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]
open Classical in
theorem abjy
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (W rim : Set E) (f : E → V3)
    (C0 : Set V3) (hC : Qi C0) (hcv : Convex ℝ C0)
    (hC0 : (0 : V3) ∈ interior C0) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
    (hrep : C0 = {x | ∀ j, L j x ≤ 1})
    (theta : W ≃ₜ C0) (lX : theta.f8)
    (ace : ∀ z : W, (z : E) ∈ rim ↔ (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ j (z : W), ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j)) :
    ∀ (j : Fin 3) (active signs : Fin 2 → Bool),
      c8 P2
        {z | z ∈ W ∧ f z j = 0 ∧ ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ f z (gau j k)
          else f z (gau j k) ≤ 0}
        {z | z ∈ W ∧ f z j = 0 ∧
          (∀ k : Fin 2, active k = true →
            if signs k then 0 ≤ f z (gau j k)
            else f z (gau j k) ≤ 0) ∧
          (z ∈ rim ∨ ∃ k : Fin 2, active k = true ∧ f z (gau j k) = 0)} := by
  classical
  obtain ⟨q, hq, abR⟩ := lX.symm
  have bkF (x : V3) (hx : x ∈ C0) : q x ∈ W := by
    rw [← abR ⟨x, hx⟩]
    exact (theta.symm ⟨x, hx⟩).property
  have yI (x : V3) (hx : x ∈ C0) : (theta ⟨q x, bkF x hx⟩ : V3) = x := by
    have he : (⟨q x, bkF x hx⟩ : W) = theta.symm ⟨x, hx⟩ :=
      Subtype.ext (abR ⟨x, hx⟩).symm
    rw [he, theta.apply_symm_apply]
  have wL (z : W) : q (theta z) = z := by
    rw [← abR (theta z), theta.symm_apply_apply]
  have hqi : InjOn q C0 := by
    intro x hx y hy he
    have he' : (⟨q x, bkF x hx⟩ : W) = ⟨q y, bkF y hy⟩ := Subtype.ext he
    have ht := congrArg (fun z : W => (theta z : V3)) he'
    exact (yI x hx).symm.trans (ht.trans (yI y hy))
  have ajO (x : V3) (hx : x ∈ C0) (j : Fin 3) : x j = 0 ↔ f (q x) j = 0 := by
    have h := (hmarks j ⟨q x, bkF x hx⟩).1
    rwa [yI x hx] at h
  have hqpos (x : V3) (hx : x ∈ C0) (j : Fin 3) : 0 ≤ x j ↔ 0 ≤ f (q x) j := by
    have h := (hmarks j ⟨q x, bkF x hx⟩).2
    rwa [yI x hx] at h
  have cHJ (x : V3) (hx : x ∈ C0) (j : Fin 3) (b : Bool) :
      (if b then 0 ≤ x j else x j ≤ 0) ↔
        (if b then 0 ≤ f (q x) j else f (q x) j ≤ 0) := by
    cases b
    · change x j ≤ 0 ↔ f (q x) j ≤ 0
      constructor
      · intro hn
        by_contra hp
        have hz := le_antisymm hn ((hqpos x hx j).mpr (le_of_lt (lt_of_not_ge hp)))
        exact (lt_of_not_ge hp).ne' ((ajO x hx j).mp hz)
      · intro hn
        by_contra hp
        have hz := le_antisymm hn ((hqpos x hx j).mp (le_of_lt (lt_of_not_ge hp)))
        exact (lt_of_not_ge hp).ne' ((ajO x hx j).mpr hz)
    · exact hqpos x hx j
  have aCe (x : V3) (hx : x ∈ C0) : x ∈ frontier C0 ↔ q x ∈ rim := by
    rw [ace ⟨q x, bkF x hx⟩, yI x hx]
  have himage (P : V3 → Prop) (Q : E → Prop)
      (hPQ : ∀ x ∈ C0, P x ↔ Q (q x)) :
      q '' {x | x ∈ C0 ∧ P x} = {z | z ∈ W ∧ Q z} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bkF x hx.1, (hPQ x hx.1).mp hx.2⟩
    · rintro ⟨hz, hQ⟩
      refine ⟨theta ⟨z, hz⟩, ⟨(theta ⟨z, hz⟩).property, ?_⟩, wL ⟨z, hz⟩⟩
      apply (hPQ _ (theta ⟨z, hz⟩).property).mpr
      simpa only [wL] using hQ
  have adi {Y : Type} [Qb Y] [Qc ℝ Y]
      [FiniteDimensional ℝ Y] {α : Type} [Fintype α]
      (a : Y →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] Y) (hleft : Function.LeftInverse r a)
      (ha0 : a 0 = 0) (cuts : α → Y →ₗ[ℝ] ℝ)
      (hpos : ∃ v : Y, ∀ i, 0 < cuts i v) :
      c8 Y {w | a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w}
        {w | (a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w) ∧
          (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} :=
    q9p C0 hC hcv hC0 L hrep a r hleft ha0 cuts hpos
  let idx : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]
  have iVb (i : Fin 2) : idx i.castSucc 0 = i.rev.castSucc := by fin_cases i <;> rfl
  have hidx1 (i : Fin 2) : idx i.castSucc 1 = 2 := by fin_cases i <;> rfl
  let a (j : Fin 3) : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun k : Fin 3 =>
    if k = idx j 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else
      if k = idx j 1 then ContinuousLinearMap.snd ℝ ℝ ℝ else 0).toContinuousAffineMap
  let r (j : Fin 3) : V3 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.proj (idx j 0)).prod
      (ContinuousLinearMap.proj (idx j 1))).toContinuousAffineMap
  have hleft (j : Fin 3) : Function.LeftInverse (r j) (a j) := by
    intro w
    fin_cases j <;> simp [a, r, idx]
  have ha0 (j : Fin 3) : a j 0 = 0 := by fin_cases j <;> ext k <;> fin_cases k <;> simp [a, idx]
  have har (j : Fin 3) (x : V3) : a j (r j x) = x ↔ x j = 0 := by
    fin_cases j <;> simp [a, r, idx, funext_iff, Fin.forall_fin_succ, eq_comm]
  have adH (j : Fin 3) (active signs : Fin 2 → Bool) :
      c8 P2
        {z | z ∈ W ∧ f z j = 0 ∧ ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0}
        {z | z ∈ W ∧ f z j = 0 ∧
          (∀ k : Fin 2, active k = true →
            if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
          (z ∈ rim ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0)} := by
    let cuts : {k : Fin 2 // active k = true} → P2 →ₗ[ℝ] ℝ := fun k =>
      (if signs k then 1 else -1 : ℝ) •
        (if (k : Fin 2) = 0 then LinearMap.fst ℝ ℝ ℝ else LinearMap.snd ℝ ℝ ℝ)
    have hpos : ∃ v : P2, ∀ k, 0 < cuts k v := by
      refine ⟨(if signs 0 then 1 else -1, if signs 1 then 1 else -1), ?_⟩
      rintro ⟨k, hk⟩
      fin_cases k
      · cases hs : signs 0 <;> norm_num [cuts, hs]
      · cases hs : signs 1 <;> norm_num [cuts, hs]
    have kH (x : V3) : (∀ k, 0 ≤ cuts k (r j x)) ↔
        ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0 := by
      simp only [Subtype.forall]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      fin_cases k
      · cases hs : signs 0 <;> simp [cuts, r, hs]
      · cases hs : signs 1 <;> simp [cuts, r, hs]
    have hzero (x : V3) : (∃ k, cuts k (r j x) = 0) ↔
        ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0 := by
      constructor
      · rintro ⟨⟨k, hk⟩, hz⟩
        refine ⟨k, hk, ?_⟩
        fin_cases k
        · cases hs : signs 0 <;> simpa [cuts, r, hs] using hz
        · cases hs : signs 1 <;> simpa [cuts, r, hs] using hz
      · rintro ⟨k, hk, hz⟩
        refine ⟨⟨k, hk⟩, ?_⟩
        fin_cases k
        · cases hs : signs 0 <;> simpa [cuts, r, hs] using hz
        · cases hs : signs 1 <;> simpa [cuts, r, hs] using hz
    let U : Set P2 := {w | a j w ∈ C0 ∧ ∀ k, 0 ≤ cuts k w}
    let bU : Set P2 := {w | w ∈ U ∧ (a j w ∈ frontier C0 ∨ ∃ k, cuts k w = 0)}
    have eSL : c8 P2 U bU := adi (a j) (r j) (hleft j) (ha0 j) cuts hpos
    have b7a : a j '' U = {x | x ∈ C0 ∧ x j = 0 ∧ ∀ k : Fin 2,
        active k = true → if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hw.1, (har j _).mp (by rw [hleft j]), ?_⟩
        apply (kH _).mp
        rw [hleft j w]
        exact hw.2
      · rintro ⟨hx, hz, hs⟩
        refine ⟨r j x, ⟨?_, (kH x).mpr hs⟩, (har j x).mpr hz⟩
        rwa [(har j x).mpr hz]
    have mXS : a j '' bU = {x | x ∈ C0 ∧ x j = 0 ∧
        (∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0) ∧
        (x ∈ frontier C0 ∨ ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0)} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have h := b7a.subset (mem_image_of_mem (a j) hw.1)
        refine ⟨h.1, h.2.1, h.2.2, ?_⟩
        rcases hw.2 with hc | hc
        · exact Or.inl hc
        · right
          apply (hzero _).mp
          rw [hleft j w]
          exact hc
      · rintro ⟨hx, hz, hs, hb⟩
        refine ⟨r j x, ⟨⟨?_, (kH x).mpr hs⟩, ?_⟩, (har j x).mpr hz⟩
        · rwa [(har j x).mpr hz]
        · rw [(har j x).mpr hz]
          exact hb.imp id (hzero x).mpr
    have hb := (eSL.affine_image (a j) (hleft j).injective.injOn).aqT hq
      (by rintro _ ⟨w, hw, rfl⟩; exact hw.1) hqi
    rw [b7a, mXS] at hb
    have ciq := himage
      (fun x => x j = 0 ∧ ∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0)
      (fun z => f z j = 0 ∧ ∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0)
      (fun x hx => (ajO x hx j).and (forall_congr' fun k =>
        forall_congr' fun (_ : active k = true) => cHJ x hx (idx j k) (signs k)))
    have lW := himage
      (fun x => x j = 0 ∧ (∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0) ∧
        (x ∈ frontier C0 ∨ ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0))
      (fun z => f z j = 0 ∧ (∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
        (z ∈ rim ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0))
      (fun x hx => (ajO x hx j).and
        ((forall_congr' fun k => forall_congr' fun (_ : active k = true) =>
          cHJ x hx (idx j k) (signs k)).and
          ((aCe x hx).or (exists_congr fun k =>
            and_congr_right' (ajO x hx (idx j k))))))
    simpa only [ciq, lW] using hb
  exact adH
end PoincareMT.aY.dO
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem aa45
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A M C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pL pR pC : I01 → E}
    (s : c5c A M C source pA pL pR pC cMl cMm
      f (τ ∘ alternate (1 / 4) false) f (τ ∘ alternate (1 / 4) true) f g)
    (hAM : Disjoint A M) (hAC : Disjoint A C) (hMC : Disjoint M C)
    (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = B0 ∪ B1)
    (hAS : A ⊆ S) (hMS : M ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hM0 : M ∩ B0 = range pR) (hM1 : M ∩ B1 = range pL)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t)) :
    let jAM := bBt hAM s.jA s.jM
    let j := bBt (disjoint_union_left.mpr ⟨hAC, hMC⟩) jAM s.jC
    Function.Injective j ∧ range j = (range s.jA ∪ range s.jM) ∪ range s.jC ∧
      (∀ x : ((A ∪ M) ∪ C : Set E), g (j x) = f x) ∧
      {v : V2 × V2 | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : ((A ∪ M) ∪ C : Set E) × ((A ∪ M) ∪ C : Set E) ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} ∧
      {z : V2 | z ∈ D ∧ ∃ w ∈ D, g z = g w ∧ z ≠ w} =
        j '' {x : ((A ∪ M) ∪ C : Set E) |
          ∃ y : ((A ∪ M) ∪ C : Set E), f x = f y ∧ (x : E) ≠ y} := by
  let jAM := bBt hAM s.jA s.jM
  have iRZ : Disjoint (A ∪ M) C := disjoint_union_left.mpr ⟨hAC, hMC⟩
  let j := bBt iRZ jAM s.jC
  have amI : Disjoint (range cMl) (range cMm) := by
    apply disjoint_left.mpr
    rintro z ⟨u, rfl⟩ ⟨v, hv⟩
    have hbad := congrArg (fun x : source ↦ x.val.2) hv
    norm_num [cMl, cMm] at hbad
  have hjAM : Function.Injective jAM := dYP hAM
    s.embeddings.1.injective s.embeddings.2.2.1.injective (s.aa47 amI)
  have q2W : range jAM = range s.jA ∪ range s.jM := c5d hAM _ _
  have a6E : Disjoint (range jAM) (range s.jC) := by
    rw [q2W]
    exact disjoint_union_left.mpr ⟨s.aa48 amI, s.aa49 amI⟩
  have hj : Function.Injective j := dYP iRZ
    hjAM s.embeddings.2.2.2.2.injective a6E
  have hrange : range j = (range s.jA ∪ range s.jM) ∪ range s.jC := by
    rw [c5d, q2W]
  have aa65 (x : (A ∪ M : Set E)) : g (jAM x) = f x :=
    dYQ hAM s.fuX s.q1U x
  have aas (x : ((A ∪ M) ∪ C : Set E)) : g (j x) = f x :=
    dYQ iRZ aa65 s.iRp x
  have hcover : range j ∪ (range s.jL ∪ range s.jR) = D := by
    rw [hrange, ← s.cover]
    ac_rfl
  have af9 : ∀ z ∈ range s.jL ∪ range s.jR, ∀ w ∈ D, g w = g z → w = z := by
    rintro z (⟨y, rfl⟩ | ⟨y, rfl⟩) w hw h
    · exact (q2P s hτ kL hAS hMS hCS hA0 hA1 hM0 hM1
        hC0 hC1 hA hL hR hC y hw).1.mp h
    · exact (q2P s hτ kL hAS hMS hCS hA0 hA1 hM0 hM1
        hC0 hC1 hA hL hR hC y hw).2.mp h
  exact ⟨hj, hrange, aas, eCR j hj hcover aas af9,
    e2r j hj hcover aas af9⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
theorem mRQ
    {E0 E1 F X ι : Type*}
    [Qb E0] [Qc ℝ E0] [FiniteDimensional ℝ E0]
    [Qb E1] [Qc ℝ E1] [FiniteDimensional ℝ E1]
    [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qd X] (e : ι → Qa X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 V1 : Set E1}
    {a0 b0 : E0} {a1 b1 c1 d1 : E1}
    (hS0 : c8 P2 S0 Q0) (hS1 : c8 P2 S1 Q1)
    (hW0 : c8 ℝ W0 {a0, b0}) (hW1 : c8 ℝ W1 {a1, b1})
    (bzj : W0 ⊆ Q0) (bNx : W1 ⊆ Q1) (hab0 : a0 ≠ b0) (hab1 : a1 ≠ b1)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (bBu : (p0 i0 : E0) = a0) (bvx : (p0 i1 : E0) = b0)
    (bwh : (p1 i0 : E1) = a1) (bGo : (p1 i1 : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : e5 e f0 S0) (hf1 : e5 e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
    (Z : Set X) (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (cpc : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (cLV : W1 ∩ f1 ⁻¹' Z = {a1, b1})
    (hV1 : c8 ℝ V1 {c1, d1}) (f8M : V1 ⊆ Q1)
    (hdisj : W1 ∩ V1 = ∅) (pV : I01 ≃ₜ V1) (hpV : pV.f8)
    (iRr : (pV i0 : E1) = c1) (iRs : (pV i1 : E1) = d1)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (dGZ : V1 ∩ f1 ⁻¹' Z = {c1, d1})
    (s t : I01) (α : Path c1 (p1 s : E1)) (β : Path (p0 s : E0) (p0 t : E0))
    (γ : Path (p1 t : E1) d1)
    (hαS : ∀ r : I01, α r ∈ S1) (hβS : ∀ r : I01, β r ∈ S0)
    (hγS : ∀ r : I01, γ r ∈ S1)
    (hαZ : ∀ r : I01, f1 (α r) ∈ Z) (hβZ : ∀ r : I01, f0 (β r) ∈ Z)
    (hγZ : ∀ r : I01, f1 (γ r) ∈ Z)
    {x0 x1 x2 x3 : Z} (A : Path x0 x1) (B : Path x1 x2) (C : Path x2 x3)
    (hA : ∀ r : I01, (A r : X) = f1 (α r))
    (hB : ∀ r : I01, (B r : X) = f0 (β r))
    (hC : ∀ r : I01, (C r : X) = f1 (γ r)) :
    ∃ (g : P2 → X) (V : Set P2) (q : I01 ≃ₜ V)
      (P : Path (q i0 : P2) (q i1 : P2)),
      e5 e g T ∧ g '' T = f0 '' S0 ∪ f1 '' S1 ∧
      c8 P2 T ((T ∩ g ⁻¹' Z) ∪ V) ∧
      c8 ℝ V {(q i0 : P2), (q i1 : P2)} ∧ q.f8 ∧
      (q i0 : P2) ≠ q i1 ∧ V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} ∧
      (∀ r : I01, g (q r) = f1 (pV r)) ∧
      (∀ r : I01, P r ∈ T) ∧ (∀ r : I01, g (P r) ∈ Z) ∧
      (∀ r : I01, (((A.trans B).trans C) r : X) = g (P r)) ∧
      ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE),
        n0.f8 ∧ n1.f8 ∧ p.f8 ∧
        (∀ r : I01, (n0 ⟨p0 r, hS0.1 (bzj (p0 r).property)⟩ : P2) = p r) ∧
        (∀ r : I01, (n1 ⟨p1 r, hS1.1 (bNx (p1 r).property)⟩ : P2) = p r) ∧
        Topology.IsEmbedding (fun x : S0 ↦ (n0 x : P2)) ∧
        Topology.IsEmbedding (fun x : S1 ↦ (n1 x : P2)) ∧
        range (fun x : S0 ↦ (n0 x : P2)) ∪ range (fun x : S1 ↦ (n1 x : P2)) = T ∧
        (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
        (∀ (x : S0) (y : S1), (n0 x : P2) = n1 y ↔
          ∃! r : I01, (x : E0) = p0 r ∧ (y : E1) = p1 r) ∧
        (∀ U : Set X, T ∩ g ⁻¹' U =
          (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
          (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
        V = (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1) ∧
        ∀ r : I01, (q r : P2) = n1 ⟨pV r, hS1.1 (f8M (pV r).property)⟩ := by
  obtain ⟨n0, n1, p, g, V, q, hn0, hn1, hp, _, _, cwT, cwU,
    hg, hg0, hg1, himage, hpre, hball, hVeq, hV, hq, abR, kS⟩ :=
    q1H e lV hS0 hS1 hW0 hW1 bzj bNx hab0 hab1
      p0 p1 hp0 hp1 bBu bvx bwh bGo hf0 hf1 hagree Z hQ0 cpc cLV
      hV1 f8M hdisj pV hpV iRr iRs hQ1 dGZ
  let a0' : S0 := ⟨p0 s, hS0.1 (bzj (p0 s).property)⟩
  let b0' : S0 := ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩
  let a1' : S1 := ⟨p1 s, hS1.1 (bNx (p1 s).property)⟩
  let b1' : S1 := ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩
  let u : S1 := ⟨c1, hS1.1 (f8M (hV1.1 (Or.inl rfl)))⟩
  let v : S1 := ⟨d1, hS1.1 (f8M (hV1.1 (Or.inr rfl)))⟩
  let αS : Path u a1' :=
    { toFun r := ⟨α r, hαS r⟩
      continuous_toFun := α.continuous.subtype_mk _
      source' := Subtype.ext α.source
      target' := Subtype.ext α.target }
  let βS : Path a0' b0' :=
    { toFun r := ⟨β r, hβS r⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := Subtype.ext β.source
      target' := Subtype.ext β.target }
  let γS : Path b1' v :=
    { toFun r := ⟨γ r, hγS r⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hq0 : (q i0 : P2) = n1 u := by
    rw [abR]
    exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext iRr)
  have hq1 : (q i1 : P2) = n1 v := by
    rw [abR]
    exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext iRs)
  have rP : (q i0 : P2) ≠ q i1 := by
    intro heq
    have h01 := congrArg (fun r : I01 ↦ (r : ℝ)) (q.injective (Subtype.ext heq))
    norm_num at h01
  have hV' : c8 ℝ V {(n1 u : P2), (n1 v : P2)} := by
    simpa only [hq0, hq1] using hV
  have eOc : (n1 u : P2) ≠ n1 v := by simpa only [hq0, hq1] using rP
  have bcj : V ∩ g ⁻¹' Z = {(n1 u : P2), (n1 v : P2)} := by
    simpa only [hq0, hq1] using kS
  obtain ⟨_, uB, aB, bB, vB, αB, βB, γB, P, hu, _, _, hv,
    mR0, mR1, evN, hP, _, _, _, _, _⟩ :=
    q15 n0 n1 hg.continuousOn hg0 hg1
      ((cwU s).trans (cwT s).symm) ((cwT t).trans (cwU t).symm)
      αS βS γS hαZ hβZ hγZ hball hV' eOc bcj
  let P' := (P.map continuous_subtype_val).cast (hq0.trans hu.symm) (hq1.trans hv.symm)
  refine ⟨g, V, q, P', hg, himage, hball, hV, hq, rP, kS,
    ?_, fun r ↦ (P r).property.1, fun r ↦ (P r).property.2, ?_,
    n0, n1, p, hn0, hn1, hp, cwT, cwU,
    Topology.IsEmbedding.subtypeVal.comp n0.isEmbedding,
    Topology.IsEmbedding.subtypeVal.comp n1.isEmbedding,
    ?_, hg0, hg1, ?_, hpre, hVeq, abR⟩
  · intro r
    rw [abR, hg1]
  · intro r
    change (((A.trans B).trans C) r : X) = g (P r)
    rw [hP]
    simp only [Path.trans_apply]
    split_ifs
    · rw [mR0, hg1]
      exact hA _
    · rw [mR1, hg0]
      exact hB _
    · rw [evN, hg1]
      exact hC _
  · ext y
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact Or.inl (n0 x).property
      · exact Or.inr (n1 x).property
    · rintro (hy | hy)
      · exact Or.inl ⟨n0.symm ⟨y, hy⟩, congrArg Subtype.val (n0.apply_symm_apply ⟨y, hy⟩)⟩
      · exact Or.inr ⟨n1.symm ⟨y, hy⟩, congrArg Subtype.val (n1.apply_symm_apply ⟨y, hy⟩)⟩
  · intro x y
    constructor
    · exact mQL (bzj.trans hS0.1) (bNx.trans hS1.1)
        n0 n1 p0 p1 p cwT cwU x y
    · rintro ⟨r, hr, _⟩
      exact (e2s (bzj.trans hS0.1) (bNx.trans hS1.1)
        n0 n1 p0 p1 p cwT cwU x y).mpr ⟨r, hr⟩
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
theorem mRp
    {E F X ι : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qc ℝ F]
    [Qd X] {e : ι → Qa X F}
    {S A B : Set E} {f : E → X} (hf : e5 e f S)
    (hA : c8 P2 A B) (hAS : A ⊆ S) :
    e5 e f A := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hA
  simpa only [hKs] using hf.restrict_finite K hK (hKs.subset.trans hAS)
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
theorem aa7b
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : c8 P2 S Q) (c : Bool → P2 → E)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source)) :
    ∃ (A M C L R : Set E) (s0 s1 : Bool) (u v : E),
      let a0 := c false (0, adl (!s0))
      let a1 := c false (1, adl (!s0))
      let l0 := c false (0, adl s0)
      let l1 := c false (1, adl s0)
      let r0 := c true (0, adl s1)
      let r1 := c true (1, adl s1)
      let c0 := c true (0, adl (!s1))
      let c1 := c true (1, adl (!s1))
      let WA := c false '' arm (adl (!s0))
      let WL := c false '' arm (adl s0)
      let WR := c true '' arm (adl s1)
      let WC := c true '' arm (adl (!s1))
      c8 P2 A ((A ∩ Q) ∪ WA) ∧
      c8 P2 M (((M ∩ Q) ∪ WL) ∪ WR) ∧
      c8 P2 C ((C ∩ Q) ∪ WC) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
      (c false '' source) ∩ A = WA ∧ (c false '' source) ∩ M = WL ∧
      (c true '' source) ∩ M = WR ∧ (c true '' source) ∩ C = WC ∧
      Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
      c8 ℝ (A ∩ Q) {a0, a1} ∧
      c8 ℝ (C ∩ Q) {c0, c1} ∧
      ((u = r0 ∧ v = r1) ∨ (u = r1 ∧ v = r0)) ∧ u ≠ v ∧
      c8 ℝ L {l0, u} ∧ c8 ℝ R {v, l1} ∧
      Disjoint L R ∧ L ∪ R = M ∩ Q ∧
      L ∩ WL = {l0} ∧ R ∩ WL = {l1} ∧ L ∩ WR = {u} ∧ R ∩ WR = {v} := by
  obtain ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0⟩ :=
    q2n hS c apZ hci hcS hcQ hdisj
  have acH (s : Bool) : adl s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [adl]
  obtain ⟨hWA, hane, _⟩ :=
    c5l (c false) (apZ false) (hci false)
      (adl (!s0)) (acH (!s0))
  obtain ⟨hWL, efs, _⟩ :=
    c5l (c false) (apZ false) (hci false)
      (adl s0) (acH s0)
  obtain ⟨hWR, hrne, _⟩ :=
    c5l (c true) (apZ true) (hci true)
      (adl s1) (acH s1)
  obtain ⟨hWC, hcne, _⟩ :=
    c5l (c true) (apZ true) (hci true)
      (adl (!s1)) (acH (!s1))
  have cVV := fu4 (c false) (hcQ false)
    (adl (!s0)) (acH (!s0))
  have hWLQ := fu4 (c false) (hcQ false)
    (adl s0) (acH s0)
  have hWRQ := fu4 (c true) (hcQ true)
    (adl s1) (acH s1)
  have dIQ := fu4 (c true) (hcQ true)
    (adl (!s1)) (acH (!s1))
  have hAL := f8Q hA hWA hane cVV
  have hCL := f8Q hC hWC hcne dIQ
  have aa7e := hdisj.mono (image_mono (b7L s0))
    (image_mono (b7L s1))
  obtain ⟨L, R, u, v, hpair, huv, hL, hR, hLR, dYW, hLW, hRW, hLZ, hRZ⟩ :=
    q2f hM hWL hWR efs hrne aa7e hWLQ hWRQ
  exact ⟨A, M, C, L, R, s0, s1, u, v, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0, hAL, hCL, pair_eq_pair_iff.mp hpair,
    huv, hL, hR, hLR, dYW, hLW, hRW, hLZ, hRZ⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem aa3T
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pC : I01 → E}
    (s : dgZ A C source pA pC cMl cMm
      f (τ ∘ strip (1 / 4) true) f g)
    (hAC : Disjoint A C) (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = B0 ∪ B1) (hAS : A ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t)) :
    let j := bBt hAC s.jA s.jC
    Function.Injective j ∧ range j = range s.jA ∪ range s.jC ∧
      (∀ x : (A ∪ C : Set E), g (j x) = f x) ∧
      {v : V2 × V2 | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        (fun v : (A ∪ C : Set E) × (A ∪ C : Set E) ↦ (j v.1, j v.2)) ''
          {v | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} ∧
      {z : V2 | z ∈ D ∧ ∃ w ∈ D, g z = g w ∧ z ≠ w} =
        j '' {x : (A ∪ C : Set E) | ∃ y : (A ∪ C : Set E), f x = f y ∧ (x : E) ≠ y} := by
  let j := bBt hAC s.jA s.jC
  have amI : Disjoint (range cMl) (range cMm) := by
    apply disjoint_left.mpr
    rintro z ⟨u, rfl⟩ ⟨v, hv⟩
    have hbad := congrArg (fun x : source ↦ x.val.2) hv
    norm_num [cMl, cMm] at hbad
  have hj : Function.Injective j := dYP hAC
    s.embeddings.1.injective s.embeddings.2.2.injective (s.aa3U amI)
  have hrange : range j = range s.jA ∪ range s.jC := c5d hAC _ _
  have aas (x : (A ∪ C : Set E)) : g (j x) = f x :=
    dYQ hAC s.fuX s.iRp x
  have hcover : range j ∪ range s.jS = D := by
    rw [hrange, ← s.cover]
    ac_rfl
  have af9 : ∀ z ∈ range s.jS, ∀ w ∈ D, g w = g z → w = z := by
    rintro z ⟨y, rfl⟩ w hw h
    exact (aa3V s hτ kL hAS hCS hA0 hA1 hC0 hC1 hA hC y hw).mp h
  exact ⟨hj, hrange, aas, eCR j hj hcover aas af9,
    e2r j hj hcover aas af9⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem klc
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.m6 s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).m6 s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      ∃ G : oN ≃ₜ J.space, G.f8 ∧
        (p : E) ∈ s ∧
        (∀ eps delta (x : oN),
          (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ Q eps delta) ∧
        (∀ i sign (x : oN),
          (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign) ∧
        (∀ i (x : oN), (x : P2) ∈ alP i ↔ (G x : E) ∈ I i) ∧
        (G ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ : E) = m ∧
        (∀ i sign,
          (G ⟨aoj i sign,
            axu i sign (right_mem_segment ℝ _ _)⟩ : E) = a i sign) ∧
        (∀ eps delta, ∃ quarter : ahI eps delta ≃ₜ Q eps delta,
          quarter.f8 ∧ ∀ x : ahI eps delta,
            (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) = quarter x) ∧
        (∀ i sign, ∃ radius : afy i sign ≃ₜ rad i sign,
          radius.f8 ∧ ∀ x : afy i sign,
            (G ⟨x, axu i sign x.property⟩ : E) = radius x) ∧
        J.space = ((M reg).m6 s).space ∧
        Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
        (∀ v ∈ s, J.space ⊆ ((K.m6 {v}).link v).space) ∧
        (∀ i sign, a i sign ≠ m) ∧
        (∀ eps delta : Bool,
          let U := rad 0 delta ∪ rad 1 eps
          let O := Q eps delta ∩ q
          c8 P2 (Q eps delta) (O ∪ U) ∧
          c8 ℝ U {a 0 delta, a 1 eps} ∧
          c8 ℝ O {a 0 delta, a 1 eps} ∧
          U ∩ O = {a 0 delta, a 1 eps} ∧
          Q eps delta ∩ (M (sheet 0)).space = rad 0 delta ∧
          Q eps delta ∩ (M (sheet 1)).space = rad 1 eps ∧
          rad 0 delta ∩ rad 1 eps = {m}) ∧
        ∀ v : (M arc).vertices, (v : E) ∈ s → ∃ eta : Fin 2 → Bool,
          (∀ i : Fin 2,
            if eta i then
              B v (g (a i.rev false)) i.castSucc < 0 ∧
                0 < B v (g (a i.rev true)) i.castSucc
            else
              0 < B v (g (a i.rev false)) i.castSucc ∧
                B v (g (a i.rev true)) i.castSucc < 0) ∧
          ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
            ((if sign then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
              if (if eta i then sign else !sign) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0) := by
  classical
  let J := K.m6 s
  let m := s.centroid ℝ id
  obtain ⟨p, T, G, hG, _, _, kcr, dZu, gay, gaz, hps,
    quarter, radius, bpD, czB, ra8, gVR, afzP, abmR,
    dYm, aso, cUm, abz, eDO, abmS, apo⟩ :=
    abmT
      hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB s hs hcard
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ m (a i sign)
  let Q : Bool → Bool → Set E := fun eps delta =>
    {z | z ∈ J.space ∧
      (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
      if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
  have abmU (i : Fin 2) (sign : Bool) : rad i sign ⊆ J.space := by
    fin_cases i
    · intro z hz
      exact ((gay false sign).symm.subset hz).1.1
    · intro z hz
      exact ((gaz sign false).symm.subset hz).1.1
  have abmV (eps delta : Bool) (x : oN) :
      (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ Q eps delta :=
    G.aH0 (quarter eps delta)
      (fun _ hx => mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩)
      (fun _ hz => hz.1)
      (fun z => Subtype.ext (ra8 eps delta z)) x
  have abmW (i : Fin 2) (sign : Bool) (x : oN) :
      (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign :=
    G.aH0 (radius i sign) (axu i sign)
      (abmU i sign) (fun z => Subtype.ext (gVR i sign z)) x
  refine ⟨p, T, G, hG, hps, abmV, abmW, kcr, dZu, ?_, ?_, ?_,
    dYm, aso, cUm, abz, eDO, abmS, apo⟩
  · intro i sign
    exact (gVR i sign ⟨aoj i sign, right_mem_segment ℝ _ _⟩).trans
      ((abmR i sign ⟨aoj i sign, right_mem_segment ℝ _ _⟩).mpr rfl)
  · intro eps delta
    exact ⟨quarter eps delta, bpD eps delta, ra8 eps delta⟩
  · intro i sign
    exact ⟨radius i sign, czB i sign, gVR i sign⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem aboO
    {V E F : Type*} [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {s b : Set E} {t c : Set F}
    (hs : c8 V s b) (ht : c8 V t c)
    (e : s ≃ₜ t) (he : e.f8) (x : s) :
    (x : E) ∈ b ↔ (e x : F) ∈ c := by
  obtain ⟨f, hf, hval⟩ := he
  have hinj : InjOn f s := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hval ⟨z, hz⟩).trans (hzw.trans (hval ⟨w, hw⟩).symm))))
  have himage : f '' s = t := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hval ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hval, e.apply_symm_apply]
  have hball := hs.image hf hinj
  rw [himage] at hball
  have fq : f '' b = c := hball.fus ht
  rw [← fq, hval]
  constructor
  · exact fun hx => mem_image_of_mem f hx
  · rintro ⟨z, hz, hzx⟩
    exact hinj (hs.1 hz) x.property hzx ▸ hz
end PoincareMT.aY.dO
end
section
open Set
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem abl5
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (m : E) (a : Fin 2 → Bool → E) (rad : Fin 2 → Bool → Set E)
    (Q : Bool → Bool → Set E) (q : Set E) (eps delta : Bool)
    (hQB : c8 P2 (Q eps delta)
      ((Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps)))
    (hOB : c8 ℝ (Q eps delta ∩ q) {a 0 delta, a 1 eps})
    (hUO : (rad 0 delta ∪ rad 1 eps) ∩ (Q eps delta ∩ q) = {a 0 delta, a 1 eps})
    (d7u : rad 0 delta ∩ rad 1 eps = {m})
    (e : ∀ i sign, afy i sign ≃ₜ rad i sign)
    (he : ∀ i sign, (e i sign).f8)
    (dZv : ∀ i sign (x : afy i sign),
      (e i sign x : E) = m ↔ (x : P2) = (0, 0))
    (dp0 : ∀ i sign (x : afy i sign),
      (e i sign x : E) = a i sign ↔ (x : P2) = aoj i sign) :
    ∃ f : ahI eps delta ≃ₜ Q eps delta, f.f8 ∧
      (∀ x : afy 0 delta,
        (f ⟨x, (bgr eps delta).1 (Or.inr (Or.inl x.property))⟩ : E) =
          e 0 delta x) ∧
      (∀ x : afy 1 eps,
        (f ⟨x, (bgr eps delta).1 (Or.inr (Or.inr x.property))⟩ : E) =
          e 1 eps x) ∧
      (∀ x : ahI eps delta,
        (x : P2) ∈ bU5 eps delta ↔ (f x : E) ∈ Q eps delta ∩ q) ∧
      ∀ x : ahI eps delta,
        (x : P2) ∈ bQ9 eps delta ↔ (f x : E) ∈ rad 0 delta ∪ rad 1 eps := by
  have axH := gVF eps delta
  have hm1 : m ∈ rad 1 eps := by
    have h := (e 1 eps ⟨(0, 0), left_mem_segment ℝ _ _⟩).property
    rwa [(dZv 1 eps ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl] at h
  have adq (x : afy 0 delta) :
      (x : P2) ∈ afy 1 eps ↔ (e 0 delta x : E) ∈ rad 1 eps := by
    have hs : (x : P2) ∈ afy 1 eps ↔ (x : P2) = (0, 0) := by
      constructor
      · intro hx
        exact axH.subset ⟨x.property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    have ht : (e 0 delta x : E) ∈ rad 1 eps ↔ (e 0 delta x : E) = m := by
      constructor
      · intro hx
        exact d7u.subset ⟨(e 0 delta x).property, hx⟩
      · intro hx
        rw [hx]
        exact hm1
    exact hs.trans ((dZv 0 delta x).symm.trans ht.symm)
  have hagree (x : P2) (hx : x ∈ afy 0 delta)
      (hy : x ∈ afy 1 eps) :
      (e 0 delta ⟨x, hx⟩ : E) = e 1 eps ⟨x, hy⟩ := by
    have hzero : x = (0, 0) := axH.subset ⟨hx, hy⟩
    exact ((dZv 0 delta ⟨x, hx⟩).mpr hzero).trans
      ((dZv 1 eps ⟨x, hy⟩).mpr hzero).symm
  obtain ⟨r, hr, hr0, hr1⟩ := Homeomorph.a8h
    (e 0 delta) (e 1 eps) (he 0 delta) (he 1 eps) adq hagree
  have ehQ : aoj 0 delta ∈ bQ9 eps delta :=
    Or.inl (right_mem_segment ℝ _ _)
  have ehR : aoj 1 eps ∈ bQ9 eps delta :=
    Or.inr (right_mem_segment ℝ _ _)
  have fwj : (r ⟨aoj 0 delta, ehQ⟩ : E) = a 0 delta :=
    (hr0 ⟨aoj 0 delta, right_mem_segment ℝ _ _⟩).trans
      ((dp0 0 delta ⟨aoj 0 delta, right_mem_segment ℝ _ _⟩).mpr rfl)
  have fwk : (r ⟨aoj 1 eps, ehR⟩ : E) = a 1 eps :=
    (hr1 ⟨aoj 1 eps, right_mem_segment ℝ _ _⟩).trans
      ((dp0 1 eps ⟨aoj 1 eps, right_mem_segment ℝ _ _⟩).mpr rfl)
  have iVd (x : bQ9 eps delta) :
      (x : P2) ∈ ({aoj 0 delta, aoj 1 eps} : Set P2) ↔
        (r x : E) ∈ ({a 0 delta, a 1 eps} : Set E) := by
    have h0 : (r x : E) = a 0 delta ↔ (x : P2) = aoj 0 delta := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans fwj.symm)))
      · intro h
        exact (congrArg (fun y : bQ9 eps delta => (r y : E))
          (show x = ⟨aoj 0 delta, ehQ⟩ from Subtype.ext h)).trans fwj
    have h1 : (r x : E) = a 1 eps ↔ (x : P2) = aoj 1 eps := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans fwk.symm)))
      · intro h
        exact (congrArg (fun y : bQ9 eps delta => (r y : E))
          (show x = ⟨aoj 1 eps, ehR⟩ from Subtype.ext h)).trans fwk
    simp only [mem_insert_iff, mem_singleton_iff, h0, h1]
  have hOuter : c8 ℝ (bU5 eps delta)
      {aoj 0 delta, aoj 1 eps} := by
    simpa only [bU5, pair_comm] using kkM
      (aoj 1 eps) (aoj 0 delta)
      (kkN 1 eps 0 delta (by simp))
  obtain ⟨f, hf, hfR, abnk, abnl⟩ :=
    (bgr eps delta).c42
      hQB hOuter hOB (kkO eps delta)
      (by simpa only [inter_comm] using hUO) r hr iVd
  refine ⟨f, hf, ?_, ?_, abnk, abnl⟩
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inl x.property⟩)).trans (hr0 x)
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inr x.property⟩)).trans (hr1 x)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
def cpF (α β : ℝ) : Set (P2 × ℝ) := {(0, 0)} ×ˢ Icc α β
def dJe (i : Fin 2) (sign : Bool) (α β : ℝ) : Set (P2 × ℝ) :=
  ({aoj i sign} ×ˢ Icc α β) ∪ (afy i sign ×ˢ {α, β})
theorem mYk (α β : ℝ) (hαβ : α < β) :
    c8 ℝ (cpF α β) {((0, 0), α), ((0, 0), β)} := by
  let f : ℝ →ᴬ[ℝ] P2 × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (0, 0)).prod (ContinuousAffineMap.id ℝ ℝ)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have h := (aa2 hαβ).affine_image f hf.injOn
  change c8 ℝ ((fun t : ℝ => ((0, 0), t)) '' Icc α β)
    ((fun t : ℝ => ((0, 0), t)) '' {α, β}) at h
  simpa only [cpF, singleton_prod, image_pair] using h
theorem q97 (i : Fin 2) (sign : Bool) (t : ℝ) :
    c8 ℝ (afy i sign ×ˢ {t})
      {((0, 0), t), (aoj i sign, t)} := by
  have h := (fvo i sign).prod_singleton t
  have heq : ({(0, 0), aoj i sign} : Set P2) ×ˢ {t} =
      {((0, 0), t), (aoj i sign, t)} := by
    ext x
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
    tauto
  rwa [heq] at h
theorem abll (i : Fin 2) (sign : Bool) (α β : ℝ) (hαβ : α < β) :
    c8 P2 (afy i sign ×ˢ Icc α β)
      (cpF α β ∪ dJe i sign α β) ∧
    c8 ℝ (dJe i sign α β)
      {((0, 0), α), ((0, 0), β)} ∧
    cpF α β ∩ dJe i sign α β =
      {((0, 0), α), ((0, 0), β)} := by
  let r := afy i sign
  let c := aoj i sign
  let axis := cpF α β
  let outer := dJe i sign α β
  have hz : (0, 0) ∈ r := left_mem_segment ℝ _ _
  have hc : c ≠ (0, 0) := dY1 i sign
  have hcover : axis ∪ outer =
      (({(0, 0), c} : Set P2) ×ˢ Icc α β) ∪ (r ×ˢ {α, β}) := by
    ext x
    simp only [axis, outer, cpF, dJe,
      mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hball : c8 P2 (r ×ˢ Icc α β) (axis ∪ outer) := by
    rw [hcover]
    exact (fvo i sign).prod (aa2 hαβ)
  have hinter : axis ∩ outer = {((0, 0), α), ((0, 0), β)} := by
    ext x
    constructor
    · rintro ⟨hxA, xQ | xQ⟩
      · exact False.elim (hc (xQ.1.symm.trans hxA.1))
      · rcases xQ.2 with hα | hβ
        · exact Or.inl (Prod.ext hxA.1 hα)
        · exact Or.inr (Prod.ext hxA.1 hβ)
    · rintro (rfl | rfl)
      · exact ⟨⟨rfl, le_rfl, hαβ.le⟩, Or.inr ⟨hz, Or.inl rfl⟩⟩
      · exact ⟨⟨rfl, hαβ.le, le_rfl⟩, Or.inr ⟨hz, Or.inr rfl⟩⟩
  have hne : (((0, 0) : P2), α) ≠ ((0, 0), β) := fun h => hαβ.ne (congrArg Prod.snd h)
  obtain ⟨W, hW, hAW, hIW⟩ := hball.bG2
    (mYk α β hαβ) subset_union_left hne
  have hWO : W = outer := by
    ext x
    have hu := Set.ext_iff.mp hAW x
    have hi := Set.ext_iff.mp hIW x
    have hj := Set.ext_iff.mp hinter x
    change (x ∈ axis ∨ x ∈ W) ↔ (x ∈ axis ∨ x ∈ outer) at hu
    change (x ∈ axis ∧ x ∈ W) ↔ x ∈ ({((0, 0), α), ((0, 0), β)} : Set (P2 × ℝ)) at hi
    change (x ∈ axis ∧ x ∈ outer) ↔ x ∈ ({((0, 0), α), ((0, 0), β)} : Set (P2 × ℝ)) at hj
    by_cases hx : x ∈ axis
    · exact ⟨fun h => (hj.mpr (hi.mp ⟨hx, h⟩)).2,
        fun h => (hi.mpr (hj.mp ⟨hx, h⟩)).2⟩
    · exact ⟨fun h => (hu.mp (Or.inr h)).resolve_left hx,
        fun h => (hu.mpr (Or.inr h)).resolve_left hx⟩
  refine ⟨hball, ?_, hinter⟩
  simpa only [hWO] using hW
noncomputable def q99 (i : Fin 2) (sign : Bool) (t : ℝ) :
    ↥(afy i sign ×ˢ {t}) ≃ₜ afy i sign :=
  (Homeomorph.Set.prod _ _).trans (Homeomorph.prodUnique _ _)
noncomputable def q98 (α β : ℝ) :
    cpF α β ≃ₜ Icc α β :=
  (Homeomorph.Set.prod _ _).trans (Homeomorph.uniqueProd _ _)
theorem ablk (i : Fin 2) (sign : Bool) (t : ℝ) :
    (q99 i sign t).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := q97 i sign t
  exact ⟨Prod.fst, ⟨K, hK, hKs,
    K.wY (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap⟩, fun _ => rfl⟩
theorem ablj (α β : ℝ) (hαβ : α < β) :
    (q98 α β).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := mYk α β hαβ
  exact ⟨Prod.snd, ⟨K, hK, hKs,
    K.wY (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap⟩, fun _ => rfl⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.mOT
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j ajg : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space) (hfinal : InjOn ajg K.space)
    {Q : Qa t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : Qa s.Carrier V3}
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (cQ : boundary = true ∨ face.card ≤ 2 ∨ old.val.card ≤ 2)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ ajg)
      (convexHull ℝ (old.val : Set V2))) :
    {z : V2 × V2 | z.1 ∈ convexHull ℝ (face : Set V2) ∧ z.1 ∉ K₀.space ∧
      z.2 ∈ convexHull ℝ (old.val : Set V2) ∧
      step.projection (step.inclusion (ajg z.1)) =
        step.projection (step.inclusion (ajg z.2))}.Finite := by
  let pairs : Set (V2 × V2) :=
    {z | z.1 ∈ convexHull ℝ (face : Set V2) ∧ z.1 ∉ K₀.space ∧
      z.2 ∈ convexHull ℝ (old.val : Set V2) ∧
      step.projection (step.inclusion (ajg z.1)) =
        step.projection (step.inclusion (ajg z.2))}
  let value (z : V2 × V2) : V3 := Q (ajg z.1)
  have aae (z : V2 × V2) (hz : z ∈ pairs) : ajg z.1 ∈ Q.source ∧
      value z ∈ motion.coordinates.map 1 '' motion.source.space ∧
      value z ∉ motion.bQZ.space ∧ value z ∈ (motion.targets old).space := by
    have aPb : z.1 ∈ K₁.space := hsucc.symm.subset (Or.inr hz.1)
    have hxQ := hjQ hz.1
    have hxC : Q (j z.1) ∈ motion.support.space :=
      interior_subset (motion.ehh z.1 aPb hz.2.1)
    have hvalue : value z = motion.coordinates.map 1 (Q (j z.1)) :=
      motion.c48 hnext aPb hxQ hxC
    have hwC : value z ∈ motion.support.space := by
      rw [hvalue]
      exact (motion.coordinates.carrier 1).subset
        (mem_image_of_mem (motion.coordinates.map 1) hxC)
    have dIG : ajg z.1 = Q.symm (motion.coordinates.map 1 (Q (j z.1))) :=
      (hnext aPb).trans (motion.dgU 1 hxQ)
    have cVN : ajg z.1 ∈ Q.source := by
      rw [dIG]
      apply Q.map_target
      apply motion.cVO
      rwa [← hvalue]
    refine ⟨cVN, ?_, ?_, ?_⟩
    · refine ⟨Q (j z.1), ?_, hvalue.symm⟩
      rw [motion.ayU]
      exact ⟨⟨j z.1, ⟨mem_image_of_mem j aPb, hxQ⟩, rfl⟩, hxC⟩
    · intro aZh
      have hfix : motion.coordinates.map 1 (value z) = value z :=
        motion.coordinates.a4Q 1 (value z) aZh
      have aap : Q (j z.1) = value z := (motion.coordinates.map 1).injective
        (hvalue.symm.trans hfix.symm)
      rw [motion.ci5] at aZh
      obtain ⟨⟨v, ⟨⟨cwP, ajL, rfl⟩, dIH⟩, jU⟩, _⟩ := aZh
      have hjx : j z.1 = j cwP := Q.injOn hxQ dIH (aap.trans jU.symm)
      have hxx : z.1 = cwP := hji (K.convexHull_subset_space n8 hz.1)
        (SimplicialComplex.zV hK₀ ajL) hjx
      exact hz.2.1 (hxx.symm ▸ ajL)
    · have agh : value z = B (step.projection (step.inclusion (ajg z.2))) := by
        change Q (ajg z.1) = B (step.projection (step.inclusion (ajg z.2)))
        rw [hval, hz.2.2.2]
      rw [motion.dII hold old]
      refine ⟨⟨step.projection (step.inclusion (ajg z.2)), ?_, agh.symm⟩, hwC⟩
      refine ⟨mem_image_of_mem ((step.projection ∘ step.inclusion) ∘ ajg) hz.2.2.1, ?_⟩
      have hyB := hmaps cVN
      change step.projection (step.inclusion (ajg z.1)) ∈ B.source at hyB
      rwa [hz.2.2.2] at hyB
  have hinj : InjOn value pairs := by
    intro z hz w hw hzw
    have hx : z.1 = w.1 := hfinal (K.convexHull_subset_space n8 hz.1)
      (K.convexHull_subset_space n8 hw.1)
      (Q.injOn (aae z hz).1 (aae w hw).1 hzw)
    have hy : z.2 = w.2 := hcell hz.2.2.1 hw.2.2.1
      (hz.2.2.2.symm.trans ((congrArg
        (fun x => step.projection (step.inclusion (ajg x))) hx).trans hw.2.2.2))
    exact Prod.ext hx hy
  have hfinite := motion.mOU
    hK hK₀ n8 hsucc hj hQ A hA old hmarked cQ
  exact hfinite.of_injOn (fun z hz => (aae z hz).2) hinj
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z
open Set Geometry PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [Qb U] [Qc ℝ U]
  [Qb G] [Qc ℝ G] [FiniteDimensional ℝ G]
  [Qh G] [Qd M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.aa8Y (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [Qd Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    (c : A.lJ.pZ.ConnectedComponent) :
    ∃ T : SimpleGraph (A.abX c).vertices,
      T ≤ (A.abX c).lJ.pZ ∧ T.IsTree ∧
      (ayq
        (A.abX c).lJ.toPreAbstractSimplicialComplex T).IsTree :=
  by
    classical
    have hA : A.faces.Finite := hK.subset hAK
    let : Fintype A.vertices := (A.asy hA).fintype
    have fq (x : G) (hx : x ∈ K.space) :
        (g x : st.Carrier) ∈ frontier N ↔ x ∈ A.space := by
      rw [hAs]
      exact PoincareMT.aY.bUK J F g hJF hg
        hN.frontier_subset ⟨x, hx⟩
    obtain ⟨hpure, aKZ, abz⟩ := PoincareMT.aY.dtL
      K A hK hAK hN.frontier_subset J g hg fq ac6
    have aJE := (st.abkY hN hDN hNR hu hfu
      a H ha K hK A hAK kL J F g hJF hg hAs ac6 yP).1
    apply A.abkZ c hpure _ _ aJE
    · intro s hs hsc
      have ace : (A.aaQ s).vertices.ncard =
          {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
        simpa only [hsc] using A.a7d s
      exact ace.symm.trans (aKZ s hs hsc)
    · intro p hp
      exact ((A.aaQ {p}).bns
        (SimplicialComplex.cwM hA _) (abz p hp)).preconnected
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def c5o (t : unitInterval) (positive : Bool) : source :=
  ⟨((t : ℝ), if positive then 1 else -1), t.property, by cases positive <;> norm_num⟩
def cVY (t : unitInterval) :
    Path (c5o t false) (c5o t true) where
  toFun s := ⟨((t : ℝ), 2 * (s : ℝ) - 1), t.property, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; norm_num [c5o]
  target' := by apply Subtype.ext; norm_num [c5o]
theorem aa9G (t s : unitInterval) :
    (cVY t s : P2) = ((t : ℝ), 2 * (s : ℝ) - 1) := rfl
theorem aa9H (t : unitInterval)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (s : unitInterval) :
    (cVY t s : P2) ∈ cMo := by
  refine ⟨?_, (cVY t s).property.2⟩
  simpa only [aa9G, mem_insert_iff, mem_singleton_iff] using ht
theorem mRO
    {X : Type*} {Z : Set X} (τ : C3 → X)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Z)
    {b : ℝ} (hb : b ≤ 1) (a9D positive : Bool)
    (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (s : unitInterval) :
    τ (resolutionMap b a9D positive (cVY t s)) ∈ Z :=
  aa4n τ bQ4 hb a9D positive
    (aa9H t ht s)
end PoincareMT.aY.dO.aef
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acJv
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    (hqP : q ∉ P.boundary ℝ) {d s₀ s₁ U : Set E}
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ (P.boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ (P.boundary ℝ))
    (hunion : s₀ ∪ s₁ = S) (hinter : s₀ ∩ s₁ = P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) (hU : IsOpen U) (hdU : d ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) s' (P.boundary ℝ) ∧
      s ∪ s' = S ∧ s ∩ s' = P.boundary ℝ ∧
      d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q} ∧
      P.boundary ℝ \ {q} ⊆ closure ((s ∪ d) ∩ {x | 0 < A x}) ∧
      ∃ t : ℝ, t ∈ Ioo 0 β ∧ ∃ p : E, p ∈ d \ P.boundary ℝ ∧
        ∃ H : E ≃ₜ E,
          (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H : E → E) L.space) ∧
          fF (H : E → E) (s ∪ d) ∧
          c8 (ℝ × ℝ) (H '' d) (H '' P.boundary ℝ) ∧
          (∀ x ∈ M.residual, H x = x) ∧
          (∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x) ∧
          (∀ x, β ≤ A x → H x = x) ∧
          (∀ x, x ∉ U → H x = x) ∧ (∀ x, δ ≤ |A x| → H x = x) ∧
          (∀ x, A x ≤ A (H x)) ∧
          ((H '' (s ∪ d)) ∩ {x | A x = 0} = (((s ∪ d) ∩ {x | A x = 0}) \ d)) ∧
          (q ∈ s →
            Nonempty (aml (H '' (s ∪ d)) A q β) ∧
            Nonempty (aml (H '' (s ∪ d)) (-A) q γ)) ∧
          ((H '' d) ∩ {x | A x = t * (2 / 3)} = {H p}) ∧
          (∀ c : ℝ, c < t * (2 / 3) ∨ t < c → (H '' d) ∩ {x | A x = c} = ∅) ∧
          (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
            c8 (ℝ × ℝ) ((H '' d) ∩ {x | A x ≤ t * a})
              ((H '' d) ∩ {x | A x = t * a})) ∧
          (∀ c : ℝ, c < 0 ∨ t ≤ c →
            ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
              ((H '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8) ∧
          (∀ c ∈ Ioo (0 : ℝ) t,
            ∃ (Z : Set E) (f : E → E) (X Y : Set E),
              fF f Z ∧ InjOn f Z ∧ P.boundary ℝ ⊆ Z ∧
              s ∩ {x | A x = c} = (f '' P.boundary ℝ) ∪ X ∧
              Disjoint (f '' P.boundary ℝ) X ∧
              (H '' (s ∪ d)) ∩ {x | A x = c} = ((H '' d) ∩ {x | A x = c}) ∪ Y ∧
              Disjoint ((H '' d) ∩ {x | A x = c}) Y ∧
              ∃ F : X ≃ₜ Y, F.f8) ∧
          (∀ a b : ℝ, t < a → b ≤ β →
            ∃ G : (s ∩ {x | A x ∈ Icc a b} : Set E) ≃ₜ
                ((H '' (s ∪ d)) ∩ {x | A x ∈ Icc a b} : Set E),
              G.f8 ∧ ∀ x, A (G x) = A x) ∧
          (∀ x ∈ H '' d, x ≠ H p →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
          ∃ TX TY : Set E, TX ⊆ M.collar ∧ TY ⊆ M.collar ∧ TX ⊆ s ∧ TY ⊆ s ∧
            M.collar ∩ s = TX ∪ TY ∧ Disjoint TX TY ∧ Disjoint d TX ∧
            (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
                p.2 ∈ Icc 0 (M.upper p.1)},
              (M.chart p : E) ∈ TX ↔ (p : E × ℝ).1 ∈ N.space ∩ s) ∧
            (∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
                p.2 ∈ Icc 0 (M.upper p.1)},
              (M.chart p : E) ∈ TY ↔ (p : E × ℝ).1 ∈ P.boundary ℝ) ∧
            ∃ F : (TX ∪ (M.residual ∩ s) : Set E) ≃ₜ
                ((H '' TX) ∪ (M.residual ∩ s) : Set E), F.f8 ∧
              (∀ x : (TX ∪ (M.residual ∩ s) : Set E), A (F x) = A x) ∧
              (∀ x : (M.residual ∩ s : Set E), (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
              (∀ x : (TX ∪ (M.residual ∩ s) : Set E),
                (x : E) ∈ TX ↔ (F x : E) ∈ H '' TX) ∧
              (∀ x : (TX ∪ (M.residual ∩ s) : Set E),
                (x : E) ∈ M.residual ∩ s ↔ (F x : E) ∈ M.residual ∩ s) ∧
              (∀ x ∈ P.boundary ℝ, t < M.upper x) ∧
              (∀ x ∈ TY, t ≤ A (H x)) ∧
              ∀ x ∈ TY, A (H x) = t → x ∈ P.boundary ℝ := by
  classical
  have hP : P.boundary ℝ ⊆ S ∩ {x | A x = 0} :=
    subset_union_left.trans adi.symm.subset
  have hqd : q ∉ d := fun h => hqP (hcap.subset ⟨h, M.cWE⟩)
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, aeG, kH, bt7⟩ :=
    M.rH7 P hPe hPi hd hs₀ hs₁ hunion hinter aiW hcap
      N hN adi hdN
  obtain ⟨ec⟩ := P.blL hPe hPi
  have cxe := dZ1 (P.boundary ℝ) ec q
  obtain ⟨x, hx⟩ := cxe.nonempty
  obtain ⟨v, hv⟩ := M.knD (hP hx.1) hx.2
  let V : Set E := U ∩ {x | |A x| < δ}
  have hV : IsOpen V := hU.inter
    (isOpen_lt A.continuous_of_finiteDimensional.abs continuous_const)
  have hdV : d ⊆ V := fun x hx => ⟨hdU hx, by
    change |A x| < δ
    rw [aiW hx, abs_zero]
    exact hδ⟩
  obtain ⟨g, hg, hgN, hgR, hgb, p, hp, ε, hε, acNC, H, ahv, _, _, oA,
      hall⟩ := M.acND
    P hPe hPi hqd hd hs hs'.isCompact.isClosed
      hss bnH.subset aiW hcap N hN adi hdN aeG v hv hV hdV
  have dit := hs
  have cDY := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks, hKs, blV, _⟩, _⟩, _⟩ := dit
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Kd, hKd, dvK, _⟩, _⟩, _⟩ := cDY
  have hbN : Disjoint (P.boundary ℝ) N.space := by
    apply disjoint_left.mpr
    intro x hx hy
    have hxq : x = q := hdN ⟨hd.1 hx, hy⟩
    exact hqd (hxq ▸ hd.1 hx)
  obtain ⟨TX, TY, hTX, hTY, hXs, hYs, hsplit, hdisj, dNM, hCX, hCY,
      η, hη, awd⟩ := M.acLy hs.isCompact.isClosed
    hs'.isCompact.isClosed hss bnH.subset hcap N Ks (P.aSn hPe)
    hN hKs blV (P.bew hPe) (P.a69 hPe)
    adi hbN aeG hg hgN hgR v hv
  obtain ⟨κ₀, hκ₀, nj4⟩ :=
    M.acNF hg hgb v hv
  have aUM (x : E) (hx : x ∈ s ∩ {x | A x = 0}) : g x ≤ 1 := by
    rcases adi.subset ⟨hss.subset (Or.inl hx.1), hx.2⟩ with hxr | hxN
    · rw [hgb x hxr]
    · rw [hgN x hxN]
      exact zero_le_one
  obtain ⟨κ₁, hκ₁, yP⟩ := M.acM4
    hs.isCompact.isClosed hs'.isCompact.isClosed hss bnH.subset hs.1
      (fun x hx => (hP hx).2) aeG Ks hKs blV hg aUM hgR v hv
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  let ρ := min ε (min η κ) / 2
  have cQ : 0 < min ε (min η κ) := lt_min hε.1 (lt_min hη hκ)
  have hρ : 0 < ρ := half_pos cQ
  have hρε : ρ < ε := (half_lt_self cQ).trans_le (min_le_left _ _)
  have hρη : ρ < η :=
    (half_lt_self cQ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρκ : ρ < κ :=
    (half_lt_self cQ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let embed : Icc (-ρ) ρ → Icc (-ε) ε := fun t =>
    ⟨t, (neg_le_neg hρε.le).trans t.property.1, t.property.2.trans hρε.le⟩
  have htime : ∃ t : Icc (-ε) ε, 0 < (t : ℝ) ∧ |(t : ℝ)| < η ∧ |(t : ℝ)| < κ ∧
      (q ∈ s → Nonempty (aml (H t '' (s ∪ d)) A q β)) := by
    by_cases hqs : q ∈ s
    · obtain ⟨t, ht, cmf⟩ := M.acNw
        hs.isCompact.isClosed hs'.isCompact.isClosed hss bnH.subset hqs hqd
        hcap hd.1 aiW N Ks Kd (P.aSn hPe) hN hKs blV hKd dvK
        (P.bew hPe) (P.a69 hPe)
        adi hdN aeG hg hgN hgR v hv hρ (fun t => H (embed t))
        (fun t L hL => ahv (embed t) L hL) (fun t x => oA (embed t) x)
        (fun t ht => by
          obtain ⟨_, hneg, _, tW, _, mo⟩ := hall (embed t)
          obtain ⟨aD3, hzero, _⟩ := mo ht
          exact ⟨aD3, fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩, tW, hzero⟩)
      refine ⟨embed t, ht, ?_, ?_, fun _ => cmf⟩
      · change |(t : ℝ)| < η
        rw [abs_of_pos ht]
        exact t.property.2.trans_lt hρη
      · change |(t : ℝ)| < κ
        rw [abs_of_pos ht]
        exact t.property.2.trans_lt hρκ
    · let t : Icc (-ε) ε := ⟨ρ, (neg_lt_zero.mpr hε.1).le.trans hρ.le, hρε.le⟩
      exact ⟨t, hρ, by change |ρ| < η; rw [abs_of_pos hρ]; exact hρη,
        by change |ρ| < κ; rw [abs_of_pos hρ]; exact hρκ,
        fun h => (hqs h).elim⟩
  obtain ⟨t, ht, htη, htκ, cmf⟩ := htime
  have nj5 : |(t : ℝ)| < κ₀ := htκ.trans_le (min_le_left _ _)
  obtain ⟨F, hF, hFA, hFR, hFT, e5H⟩ := awd t htη (H t) (ahv t) (oA t)
  have acNG (x : E) (hx : x ∈ TY) : (t : ℝ) ≤ A (H t x) := by
    let p := M.chart.symm ⟨x, hTY hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    have h := (nj4 t nj5 (H t : E → E) (fun x _ => oA t x) p
      ((hCY p).mp (hp.symm ▸ hx))).1
    rwa [hp] at h
  have acNH (x : E) (hx : x ∈ TY) (hAx : A (H t x) = (t : ℝ)) :
      x ∈ P.boundary ℝ :=
    M.acNI hTY (fun w hw => (hCY w).mp hw)
      (H t) (fun w hw hpos => (nj4 t nj5 (H t : E → E)
        (fun x _ => oA t x) w hw).2 hpos) hx hAx
  obtain ⟨coT, hneg, dtk, tW, hball, mo⟩ := hall t
  obtain ⟨aD3, hzero, ai4, hempty, a5d, ao2, nW⟩ := mo ht
  have lXY (x : E) (hx : x ∈ d) : A (H t x) ≤ (t : ℝ) := by
    apply le_of_not_gt
    intro hgt
    have hmem : H t x ∈ (H t '' d) ∩ {y | A y = A (H t x)} :=
      ⟨mem_image_of_mem (H t) hx, rfl⟩
    rw [hempty _ (Or.inr hgt)] at hmem
    exact hmem
  have acNJ := yP t ht (htκ.trans_le (min_le_right _ _))
    (H t) (ahv t) (oA t) (fun x _ => aD3 x)
      (fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩) d lXY
  have ni2 (x : E) (hx : x ∈ H t '' d) (hne : x ≠ H t p) :
      x ∈ closure ((H t '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H t '' (s ∪ d)) ∩ {y | A x < A y}) := by
    apply M.njT hP hqP (H t) ht aeG
      (fun w hw => (nj4 t nj5 (H t : E → E)
        (fun x _ => oA t x) w hw).2) hball hempty a5d x hx
    intro heq
    have ahL : x ∈ (H t '' d) ∩ {y | A y = (t : ℝ) * (2 / 3)} := ⟨hx, heq⟩
    rw [ai4] at ahL
    exact hne ahL
  have abH (hqs : q ∈ s) :=
    bby.acL0 P hPe hPi hd hs hs'
      hss bnH hqs hqd aiW N hN adi hdN kH (H t) aD3 hneg hzero
  obtain ⟨J, hJ, hJs⟩ := Ks.a8k Kd hKs hKd
  rw [blV, dvK] at hJs
  have hPL : fF (H t : E → E) (s ∪ d) :=
    hJs ▸ ahv t J hJ
  refine ⟨s, s', ae0, hs, hs', hss, bnH, kH, bt7,
    t, ⟨ht, t.property.2.trans_lt hε.2⟩, p, hp, H t,
    ahv t, hPL, hball, coT, hneg, tW, ?_, ?_, aD3, hzero,
    (fun hqs => ⟨cmf hqs, abH hqs⟩),
    ai4, hempty, a5d, ao2, nW, acNJ, ni2,
    TX, TY, hTX, hTY, hXs, hYs, hsplit,
    hdisj, dNM, hCX, hCY, F, hF, hFA, hFR, hFT, e5H,
    (fun x hx => t.property.2.trans_lt (acNC x hx)), acNG, acNH⟩
  · exact fun x hx => dtk x (fun h => hx h.1)
  · exact fun x hx => dtk x (fun h => (not_lt_of_ge hx) h.2)
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acJp
    {S s s' b d U : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : c8 (ℝ × ℝ) s b) (hs' : IsClosed s')
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (hqb : q ∈ b) (hunion : s ∪ s' = S) (hinter : s ∩ s' ⊆ b)
    (hcap : d ∩ S = b) (_hbconn : IsConnected (b \ {q}))
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (hB : S ∩ {x | A x = 0} = b ∪ N.space) (hdN : d ∩ N.space ⊆ {q})
    (kH : d ∩ closure ((s ∪ d) ∩ {x | A x < 0}) ⊆ {q})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (v : E) (hv : A.linear v = 1) (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ g : E → ℝ, fF g M.collar ∧
      (∀ x ∈ d, g x ≤ 2) ∧ (∀ x ∈ d, g x = 2 → x ∈ b) ∧
      (∀ x ∈ d,
        (0 < g x → x ∈ closure (d ∩ {y | g y < g x})) ∧
          (g x < 2 → x ∈ closure (d ∩ {y | g x < g y}))) ∧
      (∀ x ∈ N.space, g x = 0) ∧ g q = 0 ∧
      (∀ x ∈ M.residual, g x = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
        (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H t : E → E) L.space) ∧
        Qk (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
        Qk (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
        (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
        ∀ t : Icc (-ε) ε,
          fF (H t : E → E) (s ∪ d) ∧
          c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
          (∀ x ∈ M.residual, H t x = x) ∧
          (∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H t x = x) ∧
          (∀ x, x ∉ U → H t x = x) ∧
          (∀ x, β ≤ A x → H t x = x) ∧
          ∀ _ht : 0 < (t : ℝ),
            (∀ x, A x ≤ A (H t x)) ∧
            ((H t '' (s ∪ d)) ∩ {x | A x = 0} =
              (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q})) ∧
            ∀ c : ℝ, c ≠ 0 →
              ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
                  ((H t '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8 ∧
                ∀ x : ((M.residual ∩ s) ∩ {x | A x = c} : Set E),
                  ∃ y : (s ∩ {x | A x = c} : Set E), (y : E) = x ∧ (F y : E) = x := by
  have hbB : b ⊆ S ∩ {x | A x = 0} := subset_union_left.trans hB.symm.subset
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have coU : d ∩ M.collar = b := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ hTS).trans hcap.subset
    · exact fun x hx => ⟨hd.1 hx, M.du4 (hbB hx)⟩
  have hbN : b ∩ N.space ⊆ {q} := fun _ hx => hdN ⟨hd.1 hx.1, hx.2⟩
  have aUI : (s ∩ {x | A x = 0}) \ b ⊆ N.space := by
    rintro x ⟨hx, dfa⟩
    exact (hB.subset ⟨hsS hx.1, hx.2⟩).resolve_left dfa
  obtain ⟨Q, hQ, _, hdQ, bog, frA⟩ :=
    hs.rGk hd A q N hN kH hdN aUI
  let V := U ∩ {x | A x < β}
  have hV : IsOpen V := hU.inter (isOpen_lt A.continuous_of_finiteDimensional continuous_const)
  have hdV : d ⊆ V := fun x hx =>
    ⟨hdU hx, by change A x < β; rw [aiW hx]; exact M.anr⟩
  obtain ⟨g, hg, hgn, hmin, geX, gZY, hgQ, hgN, hgR, hgV,
      ε, hε, H, ahv, hcont, hinv, oA, hall⟩ :=
    M.bG9.acJq
      (fun x hx => (M.bzr x hx).1) M.cE1 A M.height M.bottom
      hd aiW ⟨q, hqb⟩ (hbB hqb) M.cpY M.bVb coU
      hs hs' (hTS.trans hunion.symm.subset) hinter aeG v hv Q hQ hdQ
      N hN rfl hB hbN M.b3I M.cpW M.cpX
      M.cWF M.avx_contact hV hdV
  have geY (t : Icc (-ε) ε) (x : E) (hx : g x = 0) : H t x = x := by
    rw [oA, hx, mul_zero, zero_smul, add_zero]
  have a16 (t : Icc (-ε) ε) (x : E) (hx : x ∈ Q.space) : H t x = x :=
    geY t x (hgQ x hx)
  have tW (t : Icc (-ε) ε) (x : E) (hx : β ≤ A x) : H t x = x :=
    geY t x (hgV x (fun h => (not_lt_of_ge hx) h.2))
  have hgq : g q = 0 := (hmin q (hd.1 hqb)).2.mpr rfl
  refine ⟨g, hg, (fun x hx => (hmin x hx).1.2), geX, gZY, hgN, hgq, hgR,
    ε, hε, H, ahv, hcont, hinv, oA, fun t => ?_⟩
  obtain ⟨hfix, hHd, hHT, hball, ao2⟩ := hall t
  have hneg (x : E) (hx : x ∈ (s ∪ d) ∩ {x | A x < 0}) : H t x = x :=
    a16 t x (bog hx)
  have hPL := hs.acJr hd A hsS M.cover Q M.b3I
    hQ M.cpW M.cpX
    (fun x hx => bog ⟨Or.inl hx.1, hx.2⟩)
    (H t) hHd hHT (a16 t) hfix (tW t)
  refine ⟨hPL, hball, hfix, hneg, ?_, tW t, fun ht => ?_⟩
  · exact fun x hx => geY t x (hgV x (fun h => hx h.1))
  · have aD3 (x : E) : A x ≤ A (H t x) := by
      rw [oA, add_comm x]
      change A x ≤ A (((t : ℝ) * g x) • v +ᵥ x)
      rw [A.map_vadd, map_smul, hv]
      change A x ≤ (t : ℝ) * g x * 1 + A x
      simpa only [mul_one] using le_add_of_nonneg_left (mul_nonneg ht.le (hgn x))
    refine ⟨aD3, ?_, ?_⟩
    · exact A.rGl subset_union_right aiW q v hv g
        (fun x _ => hgn x) (fun x hx => (hmin x hx).2)
        (fun x hx hxA => hgQ x (bog ⟨hx, hxA⟩))
        (fun x hx hxA hxd => hgQ x (frA ⟨⟨hx, hxA⟩, hxd⟩)) ht (H t)
        (fun x _ => oA t x)
    · apply hs.acJs A aiW (H t)
        aD3 hneg (tW t)
      intro c hc
      obtain ⟨F, hF, hFR⟩ := ao2 ht c hc.1
      have hsource := i3H hsS M.cover ⟨hc.1.le, hc.2.le⟩
      have htarget := gZZ (d := d) hsS M.cover (H t)
        (fun x _ => aD3 x) (fun x hx hxA => hneg x ⟨Or.inl hx, hxA⟩) hfix
        ⟨hc.1, hc.2.le⟩
      let F' := (Homeomorph.setCongr hsource.symm).trans
        (F.trans (Homeomorph.setCongr htarget.symm))
      refine ⟨F', hF.setCongr hsource htarget.symm, fun x => ?_⟩
      exact ⟨⟨x, x.property.1.2, x.property.2⟩, rfl, hFR x⟩
end Geometry
end
section
open Set alF
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem acJ5
    (F₀ F₁ : ((ℝ × ℝ) × ℝ) → E)
    (f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (hF₀ : fF F₀ (box r))
    (hF₁ : fF F₁ (box r))
    (b2m : InjOn F₀ (box r)) (b5E : InjOn F₁ (box r))
    (e4g : ∀ t z, t ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F₀ ((t, r), z) = f ((t, 0), z))
    (fxq : ∀ t z, t ∈ Icc (-r) r → z ∈ Icc (-r) r →
      F₁ ((t, -r), z) = f ((t, 0), z))
    (kS : (F₀ '' box r) ∩ (F₁ '' box r) =
      f '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r)) :
    f 0 ∈ interior ((F₀ '' box r) ∪ (F₁ '' box r)) := by
  let d := f '' ((Icc (-r) r ×ˢ {0}) ×ˢ Icc (-r) r)
  let q := f '' ((({-r, r} ×ˢ {0}) ×ˢ Icc (-r) r) ∪
    ((Icc (-r) r ×ˢ {0}) ×ˢ {-r, r}))
  have hball := abEW F₀ F₁ f hr
    hF₀ hF₁ b2m b5E e4g fxq kS
  change c8 ((ℝ × ℝ) × ℝ) ((F₀ '' box r) ∪ (F₁ '' box r))
    (((F₀ '' cpZ r) \ (d \ q)) ∪
      ((F₁ '' cpZ r) \ (d \ q))) at hball
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le, hr.le⟩
  have rGA : (0 : ℝ) ∉ ({-r, r} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (h | h) <;> linarith
  have hd : f 0 ∈ d := ⟨0, ⟨⟨hzero, rfl⟩, hzero⟩, rfl⟩
  have hq : f 0 ∉ q := by
    rintro ⟨x, hx, hfx⟩
    have amE : x = 0 := f.injective hfx
    subst x
    rcases hx with hx | hx
    · exact rGA hx.1.1
    · exact rGA hx.2
  rw [hball.aYn f.linear.finrank_eq]
  refine ⟨Or.inl ⟨((0, r), 0), ⟨⟨hzero, by constructor <;> linarith⟩, hzero⟩,
    e4g 0 0 hzero hzero⟩, ?_⟩
  rintro (h | h)
  · exact h.2 ⟨hd, hq⟩
  · exact h.2 ⟨hd, hq⟩
end Geometry
end
section
open Set Geometry
namespace wZ
theorem acJG {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) (lP : 6 * d ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ H : OpenPartialHomeomorph (AddCircle (4 * L) × AddCircle (4 * L)) (ℝ × ℝ),
      H.source = univ ×ˢ (((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d) ∧
      (∀ p, H p = cFo L hL
        (p.1, (AddCircle.br6 (4 * L) d).symm p.2)) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        H ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ, ((AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
        (AddCircle.openPartialHomeomorphCoe (4 * L) b)).trans H ∈
          jz (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have a8Z : d < (4 * L) / 2 := by linarith
  obtain ⟨e, heS, heval, cdb⟩ := rGr hL hd oT
  let q := AddCircle.br6 (4 * L) d
  let H := ((OpenPartialHomeomorph.refl (AddCircle (4 * L))).prod q.symm).trans e
  have hHS : H.source = univ ×ˢ q.target := by
    ext p
    change ((p.1 ∈ univ ∧ p.2 ∈ q.target) ∧ (p.1, q.symm p.2) ∈ e.source) ↔
      (p.1 ∈ univ ∧ p.2 ∈ q.target)
    constructor
    · exact And.left
    · intro hp
      refine ⟨hp, ?_⟩
      rw [heS]
      refine ⟨mem_univ _, ?_⟩
      rw [← AddCircle.d0n (4 * L) a8Z]
      exact q.symm.mapsTo hp.2
  have anh (p : AddCircle (4 * L) × AddCircle (4 * L)) :
      H p = cFo L hL (p.1, q.symm p.2) := by
    change e (p.1, q.symm p.2) = _
    rw [heval]
  refine ⟨H, ?_, anh, ?_, ?_⟩
  · rw [hHS, AddCircle.eEt (4 * L) a8Z]
  · intro s hs t ht
    rw [anh, AddCircle.kua (4 * L) a8Z ht]
    exact niU hL oT lP
      (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  · intro a b
    let qa := AddCircle.openPartialHomeomorphCoe (4 * L) a
    let qb := AddCircle.openPartialHomeomorphCoe (4 * L) b
    have xg : (qa.prod qb).trans H =
        ((OpenPartialHomeomorph.refl ℝ).prod (qb.trans q.symm)).trans
          ((qa.prod (OpenPartialHomeomorph.refl ℝ)).trans e) := by
      simp only [H, ← OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.prod_trans,
        OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_trans]
    rw [xg]
    apply (jz (ℝ × ℝ)).trans
    · exact fv5 _ _ (jz ℝ).id_mem
        (AddCircle.i3I (4 * L) d b)
    · exact cdb a
end wZ
end
section
open Set Geometry
namespace wZ
theorem acIF {L s t : ℝ} (hL : 0 < L)
    (ht : 4 * |t| < L) (hl : 2 * |t| ≤ L / 2 + s)
    (hr : 2 * |t| ≤ L / 2 - s) :
    cFo L hL ((s : Qf (4 * L)), t) = (s, t) := by
  unfold cFo
  rw [← AddCircle.coe_add, rFH hL ht hl (by linarith)]
  exact Prod.ext (by dsimp; ring) rfl
theorem niK {L d : ℝ} (hL : 0 < L)
    (hd : 0 ≤ d) (oT : 4 * d < L) (z : Qf (4 * L))
    {t : ℝ} (ht : t ∈ Icc (-d) d) :
    (cFo L hL (z, t)).2 ∈ Icc (-d) (L + d) := by
  let q : Qf (4 * L) := ((L / 2 : ℝ) : Qf (4 * L)) + z
  have hq : aen L hL (q, t) ∈ m9 L d := by
    rw [← gXs hL hd oT]
    exact ⟨(q, ⟨t, ht⟩), rfl⟩
  exact hq.1.2
end wZ
namespace kt3
noncomputable def squash : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1, z.2 / 64)
  invFun z := (z.1, 64 * z.2)
  left_inv z := Prod.ext rfl (by dsimp; ring)
  right_inv z := Prod.ext rfl (by dsimp; ring)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.div_const 64)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.const_mul 64)
theorem acIG :
    squash.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) := by
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  apply (amL squash.toOpenPartialHomeomorph).mpr
  apply (adV (a.prod ((1 / 64 : ℝ) • b)) isOpen_univ).congr
  intro z _
  exact Prod.ext rfl (by change 1 / 64 * z.2 = z.2 / 64; ring)
noncomputable def width (x : ℝ) : ℝ := max 0 (|x| - 1)
theorem rFI : Qk width := by
  unfold width
  fun_prop
theorem acIH : k7 width univ := by
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
  have hi := (K.wY (ContinuousAffineMap.id ℝ ℝ)).afb hK
  have hn := (K.wY (-ContinuousAffineMap.id ℝ ℝ)).afb hK
  have habs : fF (abs : ℝ → ℝ) K.space :=
    (hi.max hn).congr (fun _ _ => abs_eq_max_neg.symm)
  have hone := (K.wY
    (ContinuousAffineMap.const ℝ ℝ (1 : ℝ))).afb hK
  obtain ⟨J, hJ, hJK, hw⟩ := (habs.sub hone).cdm
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, hw⟩
  rw [hJK]
  exact hxK (mem_singleton x)
noncomputable def expand : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  aPj.homeomorph 64 (by norm_num) width
    (fun _ => le_max_left _ _) rFI
theorem acII :
    expand.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) :=
  aPj.gSP
    64 (by norm_num) width (fun _ => le_max_left _ _)
      rFI acIH
theorem acIJ {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    expand (squash (s, t)) = (s, t) := by
  apply Prod.ext
  · rfl
  · change aPj.value 64 (width s) (t / 64) = t
    rw [width, max_eq_left (sub_nonpos.mpr hs), aPj.iPB]
    ring
theorem acIK {s t : ℝ} (hs : 5 < |s|) (ht : |t| < 1) :
    expand (squash (s, t)) = squash (s, t) := by
  have hw : 4 < width s := by
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  apply Prod.ext
  · rfl
  · change aPj.value 64 (width s) (t / 64) = t / 64
    apply aPj.c4r
    have ht' := abs_lt.mp ht
    constructor <;> linarith [ht'.1, ht'.2]
theorem acIL (s : ℝ) {t : ℝ} (ht : |t| < 1) :
    (expand (squash (s, t))).2 ∈ Ioo (-1) 1 := by
  have h := aPj.rFJ
    (delta := (64 : ℝ)) (w := width s) (t := t / 64) (by norm_num) (le_max_left _ _)
  have hbound : 64 * |t / 64| = |t| := by rw [abs_div]; norm_num; ring
  change aPj.value 64 (width s) (t / 64) ∈ Ioo (-1) 1
  exact abs_lt.mp (lt_of_le_of_lt (h.trans_eq hbound) ht)
end kt3
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem qOP
    (J M G : SimplicialComplex ℝ V3)
    (hJ : J.faces.Finite) (hM : M.faces.Finite) (hMJ : M.space ⊆ J.space)
    (hbound : ∀ a ∈ M.faces, a.card ≤ 3)
    (hG : G.faces.Finite) (a1t : ∀ a ∈ G.faces, a.card ≤ 2)
    {t : Finset V3} (hGs : G.space = M.space ∩ convexHull ℝ (t : Set V3))
    (htJ : convexHull ℝ (t : Set V3) ⊆ interior J.space)
    (height : V3 →ᵃ[ℝ] ℝ)
    (ju : ∀ x, height x = 0 ↔ x ∈ affineSpan ℝ (t : Set V3))
    {p : V3} (hpM : p ∈ M.space)
    (hpt : p ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)))
    (hdegree : ∀ hpG : p ∈ G.vertices,
      (G.lJ.pZ.neighborSet ⟨p, hpG⟩).ncard = 2)
    {d rim : Set V3} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdM : d ⊆ M.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen ((Subtype.val : M.space → V3) ⁻¹' (d \ rim)))
    (hneg : p ∈ closure (M.space ∩ {x | height x < 0}))
    (hpos : p ∈ closure (M.space ∩ {x | 0 < height x}))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ B : Qa V3 C3,
      p ∈ B.source ∧ B.source ⊆ O ∧ B p = 0 ∧
      k7 B B.source ∧
      k7 B.symm B.target ∧
      (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
      ∀ x ∈ B.source, x ∈ convexHull ℝ (t : Set V3) ↔ (B x).1.1 = 0 := by
  classical
  have hpG : p ∈ G.space := hGs.symm.subset ⟨hpM, intrinsicInterior_subset hpt⟩
  obtain ⟨u, v, hu, hv, hinter, acP⟩ :=
    G.aayU hG a1t hpG hdegree
  obtain ⟨U, hU, hpU, hUeq⟩ := Set.mCJ hpt
  have htarget (x : V3) (hx : x ∈ U) :
      x ∈ convexHull ℝ (t : Set V3) ↔ height x = 0 := by
    have h := hUeq x hx
    rw [affineSpan_convexHull] at h
    exact h.trans (ju x).symm
  have adi : ∀ᶠ x in 𝓝 p,
      x ∈ M.space ∩ {x | height x = 0} ↔
        x ∈ segment ℝ p u ∪ segment ℝ p v := by
    filter_upwards [acP, hU.mem_nhds hpU] with x hx hxU
    rw [hGs, mem_inter_iff, htarget x hxU] at hx
    exact hx
  obtain ⟨K, L, hK, _, _, hLK, _, hLM, _, _, hpL, hpK, hLb, _⟩ :=
    J.qQz M hJ hM hMJ hbound hpM
      (htJ (intrinsicInterior_subset hpt))
  have mHA : IsOpen ((Subtype.val : L.space → V3) ⁻¹' (d \ rim)) := by
    obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopen
    apply isOpen_induced_iff.mpr
    refine ⟨V, hV, ?_⟩
    ext x
    exact Set.ext_iff.mp hVeq ⟨x, hLM.subset x.property⟩
  obtain ⟨B, hpB, hBO, hBp, hB, aVs, hBM, hBt, _⟩ :=
    K.qQt L hK hLK hLb hpL hpK hd
      (hdM.trans hLM.symm.subset) hpd mHA
      height hu hv hinter (by simpa only [hLM] using adi)
      (by simpa only [hLM] using hneg) (by simpa only [hLM] using hpos)
      (hO.inter hU) ⟨hpO, hpU⟩
  refine ⟨B, hpB, fun _ hx => (hBO hx).1, hBp, hB, aVs, ?_, ?_⟩
  · simpa only [hLM] using hBM
  · intro x hx
    exact (htarget x (hBO hx).2).trans (hBt x hx)
end Geometry.SimplicialComplex
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped Simplicial
universe w v u v' u'
namespace PoincareMT.aY.eB3
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.Additive] [PreservesColimitsOfSize.{w, w} F]
set_option backward.isDefEq.respectTransparency false in
def iOc (X : SSet.{w}) (A : C) :
    X.chainComplex (F.obj A) ≅ (F.mapHomologicalComplex _).obj (X.chainComplex A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => asIso (sigmaComparison F (fun _ : X _⦋n⦌ => A))) (by
      rintro i j (rfl : j + 1 = i)
      apply SSet.chainComplex_hom_ext
      intro x
      symm
      simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp,
        Preadditive.zsmul_comp]
      change (∑ k : Fin (j + 2), (-1 : ℤ) ^ k.val •
        (Sigma.ι (fun _ : X _⦋j⦌ => F.obj A) (X.δ k x) ≫
          sigmaComparison F (fun _ : X _⦋j⦌ => A))) =
        Sigma.ι (fun _ : X _⦋j + 1⦌ => F.obj A) x ≫
          sigmaComparison F (fun _ : X _⦋j + 1⦌ => A) ≫
            F.map ((X.chainComplex A).d (j + 1) j)
      simp only [ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc, ← F.map_comp]
      change (∑ k : Fin (j + 2), (-1 : ℤ) ^ k.val •
        F.map (X.ιChainComplex (R := A) (X.δ k x))) =
        F.map (X.ιChainComplex x ≫ (X.chainComplex A).d (j + 1) j)
      rw [SSet.ιChainComplex_d, F.map_sum]
      simp only [F.map_zsmul])
def aaAd {X Y : SSet.{w}} (A : C)
    (e : HomotopyEquiv (X.chainComplex A) (Y.chainComplex A)) :
    HomotopyEquiv (X.chainComplex (F.obj A)) (Y.chainComplex (F.obj A)) :=
  ((HomotopyEquiv.ofIso (iOc F X A)).trans (F.mapHomotopyEquiv e)).trans
    (HomotopyEquiv.ofIso (iOc F Y A).symm)
def qQ0 {R : Type*} [CommRing R] (X : SSet.{w}) (A : ModuleCat.{w} R) (n : ℕ) :
    (X.chainComplex A).X n ≃ₗ[R] (X _⦋n⦌ →₀ A) :=
  ((X.isColimitChainComplexXCofan A n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit R A (X _⦋n⦌))).toLinearEquiv
theorem iOb (X : SSet.{w}) (n : ℕ) :
    Projective ((X.chainComplex PoincareMT.Proofs.M02.Topology.akY.{w}).X n) := by
  let e := qQ0 X PoincareMT.Proofs.M02.Topology.akY.{w} n
  let : Module.Free ℤ ((X.chainComplex
    PoincareMT.Proofs.M02.Topology.akY.{w}).X n) :=
      Module.Free.of_equiv e.symm
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ
    ((X.chainComplex PoincareMT.Proofs.M02.Topology.akY.{w}).X n))
theorem aaAe {R : Type*} [CommRing R] (X : SSet.{w}) (A : ModuleCat.{w} R)
    [Module.Finite R A] (n : ℕ) [Finite (X _⦋n⦌)] :
    Module.Finite R ((X.chainComplex A).X n) := by
  let := Fintype.ofFinite (X _⦋n⦌)
  exact Module.Finite.equiv (qQ0 X A n).symm
set_option backward.isDefEq.respectTransparency.types false in
def kdT :
    (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).obj
      PoincareMT.Proofs.M02.Topology.akY.{w} ≅
      ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)) := by
  apply LinearEquiv.toModuleIso
  convert! (((TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl (ZMod 2) (ZMod 2))
    (ULift.moduleEquiv : ULift.{w} ℤ ≃ₗ[ℤ] ℤ)).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ (ZMod 2) (ZMod 2))).trans
        (ULift.moduleEquiv : ULift.{w} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm) using 1 <;>
    try rfl
  all_goals congr 1 <;> try rfl
  all_goals
    first
    | exact Subsingleton.elim _ _
    | congr 2; try rfl
  all_goals
    first
    | exact Subsingleton.elim _ _
    | exact proof_irrel_heq _ _
set_option backward.isDefEq.respectTransparency false in
theorem aaAf {X Y : SSet.{w}} (f : X ⟶ Y)
    (hf : QuasiIso (SSet.chainComplexMap f
      PoincareMT.Proofs.M02.Topology.akY.{w})) :
    Nonempty (HomotopyEquiv
      (X.chainComplex (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))))
      (Y.chainComplex (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))))) := by
  let := iOb X
  let := iOb Y
  obtain ⟨e, _⟩ := (ChainComplex.quasiIso_iff_of_projective
    (SSet.chainComplexMap f PoincareMT.Proofs.M02.Topology.akY.{w})).mp hf
  let F : ModuleCat.{w} ℤ ⥤ ModuleCat.{w} (ZMod 2) :=
    ModuleCat.extendScalars (Int.castRingHom (ZMod 2))
  let : F.Additive := by
    constructor
    intro M N f g
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).map (f + g) _ =
      (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).map f _ +
      (ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).map g _
    simp only [ModuleCat.ExtendScalars.map_tmul]
    let : Module ℤ (ZMod 2) := Module.compHom (ZMod 2) (Int.castRingHom (ZMod 2))
    exact TensorProduct.tmul_add _ _ _
  let e' := aaAd F _ e
  let eX := ((SSet.chainComplexFunctor (ModuleCat.{w} (ZMod 2))).mapIso
    kdT).app X
  let eY := ((SSet.chainComplexFunctor (ModuleCat.{w} (ZMod 2))).mapIso
    kdT).app Y
  exact ⟨((HomotopyEquiv.ofIso eX.symm).trans e').trans (HomotopyEquiv.ofIso eY)⟩
end PoincareMT.aY.eB3
end
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaCi
    {X : Type*} [Qd X]
    (Q : Qa X V3) {J L : Set V3}
    (hJQ : J ⊆ Q.target) (hLQ : L ⊆ Q.target)
    (A : V3 → ℝ) (t : ℝ) {S : Set X} (N : Bool → Set X)
    (kS : (N true ∪ N false) ∩ Q.symm '' (Q.target ∩ {x | A x = t}) =
      (S ∩ Q.symm '' (Q.target ∩ {x | A x = t})) \ Q.symm '' L) :
    ((Q '' (N true ∩ Q.source) ∩ J) ∩ {x | A x = t}) ∪
        ((Q '' (N false ∩ Q.source) ∩ J) ∩ {x | A x = t}) =
      ((Q '' (S ∩ Q.source) ∩ J) ∩ {x | A x = t}) \ L := by
  have hmem (T : Set X) {x : V3} (hx : x ∈ Q.target) :
      x ∈ Q '' (T ∩ Q.source) ↔ Q.symm x ∈ T := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [Q.left_inv hy.2] using hy.1
    · intro h
      exact ⟨Q.symm x,⟨h,Q.map_target hx⟩,Q.right_inv hx⟩
  ext x
  constructor
  · intro hx
    have hxJ : x ∈ J := hx.elim (fun h => h.1.2) (fun h => h.1.2)
    have hxT : A x = t := hx.elim (fun h => h.2) (fun h => h.2)
    have hxQ := hJQ hxJ
    have hnew : Q.symm x ∈ N true ∪ N false :=
      hx.elim (fun h => Or.inl ((hmem _ hxQ).mp h.1.1))
        (fun h => Or.inr ((hmem _ hxQ).mp h.1.1))
    have a5u := kS.subset ⟨hnew,⟨x,⟨hxQ,hxT⟩,rfl⟩⟩
    exact ⟨⟨⟨(hmem _ hxQ).mpr a5u.1.1,hxJ⟩,hxT⟩,
      fun h => a5u.2 (mem_image_of_mem Q.symm h)⟩
  · rintro ⟨hx,hxL⟩
    have hxQ := hJQ hx.1.2
    have hn : Q.symm x ∉ Q.symm '' L := by
      rintro ⟨y,hy,hyx⟩
      exact hxL ((Q.symm.injOn (hLQ hy) hxQ hyx) ▸ hy)
    have a5u := kS.superset
      ⟨⟨(hmem _ hxQ).mp hx.1.1,⟨x,⟨hxQ,hx.2⟩,rfl⟩⟩,hn⟩
    exact a5u.1.elim
      (fun h => Or.inl ⟨⟨(hmem _ hxQ).mpr h,hx.1.2⟩,hx.2⟩)
      (fun h => Or.inr ⟨⟨(hmem _ hxQ).mpr h,hx.1.2⟩,hx.2⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem aaBJ
    {X : Type*} [Qd X] {S T G : Set X}
    (Q : Qa X V3) {J : Set V3} (hJQ : J ⊆ Q.target)
    (A : V3 →ᵃ[ℝ] ℝ) (t : ℝ) (hG : IsOpen G)
    (hTG : T ∩ Q.symm '' (Q.target ∩ {x | A x = t}) ⊆ G)
    (hagree : ∀ x ∈ G, x ∈ T ↔ x ∈ S)
    (mD : ∀ w ∈ (Q '' (S ∩ Q.source) ∩ J) ∩ {x | A x = t},
      ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∩ interior J ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, A x - t = (B x).1.1) :
    ∀ w ∈ (Q '' (T ∩ Q.source) ∩ J) ∩ {x | A x = t},
      ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ B : Qa V3 P3,
        w ∈ B.source ∧ B.source ⊆ O ∩ interior J ∧ B w = 0 ∧
        k7 B B.source ∧
        k7 B.symm B.target ∧
        (∀ x ∈ B.source, Q.symm x ∈ T ↔ (B x).2 = 0) ∧
        ∀ x ∈ B.source, A x - t = (B x).1.1 := by
  intro w hw O hO hwO
  have hwQ := hJQ hw.1.2
  have hwT : Q.symm w ∈ T := by
    obtain ⟨x,hx,hxw⟩ := hw.1.1
    rw [← hxw,Q.left_inv hx.2]
    exact hx.1
  have hwG := hTG ⟨hwT,⟨w,⟨hwQ,hw.2⟩,rfl⟩⟩
  have hwS : w ∈ (Q '' (S ∩ Q.source) ∩ J) ∩ {x | A x = t} :=
    ⟨⟨⟨Q.symm w,⟨(hagree _ hwG).mp hwT,Q.map_target hwQ⟩,Q.right_inv hwQ⟩,hw.1.2⟩,hw.2⟩
  let V := O ∩ (Q.target ∩ Q.symm ⁻¹' G)
  have hV : IsOpen V := hO.inter (Q.symm.isOpen_inter_preimage hG)
  obtain ⟨B,hwB,hBV,hB0,hB,aVs,hBS,hBA⟩ := mD w hwS V hV ⟨hwO,hwQ,hwG⟩
  refine ⟨B,hwB,fun _ hx => ⟨(hBV hx).1.1,(hBV hx).2⟩,hB0,hB,aVs,?_,hBA⟩
  intro x hx
  exact (hagree _ (hBV hx).1.2.2).trans (hBS x hx)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qRp
    {E κ : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Finite κ] [Qh κ]
    (C : κ → Set E) (hC : ∀ i, IsClosed (C i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) (j : κ)
    (hpres : asa (⋃ i, C i))
    {n : ℕ} (L : Polygon E (n + 3))
    (hi : Function.Injective L) (he : L.vH) (hLC : L.boundary ℝ ⊆ C j)
    (awd : Qi ((⋃ i, C i) \ L.boundary ℝ))
    (N : Bool → Set E) (hN : ∀ b, IsClosed (N b)) (hNd : Disjoint (N true) (N false))
    (hNC : ∀ b i, i ≠ j → Disjoint (N b) (C i))
    (blA : N true ∪ N false = C j \ L.boundary ℝ) :
    ∀ b, asa (⋃ i, Function.update C j (N b) i) ∧
      Nat.card (ConnectedComponents ↥(⋃ i, Function.update C j (N b) i)) <
        Nat.card (ConnectedComponents ↥(⋃ i, C i)) := by
  classical
  let U := ⋃ i : {i : κ // i ≠ j}, C i
  have hUc : IsClosed U := isClosed_iUnion_of_finite (fun i => hC i)
  have hUL : Disjoint U (L.boundary ℝ) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hdis i.property) hi (hLC hy)
  have oL : C j ∪ U = ⋃ i, C i := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion_of_mem j hx
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem i.val hi
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · exact Or.inl (hij ▸ hi)
      · exact Or.inr (mem_iUnion_of_mem ⟨i,hij⟩ hi)
  have hLN : L.boundary ℝ ⊆ ⋃ i, C i := fun _ hx => mem_iUnion_of_mem j (hLC hx)
  have hsplit : L.boundary ℝ ∪ ((⋃ i, C i) \ L.boundary ℝ) = ⋃ i, C i :=
    union_sdiff_cancel hLN
  have aaCC := ((hsplit.symm ▸ hpres).iOm L.isClosed_boundary awd.isClosed
    disjoint_sdiff_right).2
  intro b
  have bCc : (⋃ i, Function.update C j (N b) i) = N b ∪ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      by_cases hij : i = j
      · subst i
        exact Or.inl (by simpa only [Function.update_self] using hi)
      · exact Or.inr (mem_iUnion_of_mem ⟨i,hij⟩ (by
          simpa only [Function.update_of_ne hij] using hi))
    · rintro (hx | hx)
      · exact mem_iUnion_of_mem j (by simpa only [Function.update_self] using hx)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem i.val (by simpa only [Function.update_of_ne i.property] using hi)
  have hpair : Disjoint (N b) (N (!b)) := by
    cases b
    · exact hNd.symm
    · exact hNd
  have abZ : Disjoint U (N (!b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hNC (!b) i.val i.property) hy hi
  have aqU : (N b ∪ U) ∪ N (!b) = (⋃ i, C i) \ L.boundary ℝ := by
    have hNb : N b ∪ N (!b) = C j \ L.boundary ℝ := by
      cases b
      · simpa only [Bool.not_false,union_comm] using blA
      · exact blA
    rw [union_right_comm,hNb,← oL,union_sdiff_distrib]
    rw [hUL.sdiff_eq_left]
  have aKZ := aaCD hpres L hi he hLN awd
    ((hN b).union hUc) (hN (!b)) (hpair.union_left abZ) aqU
  have aaCE := (aqU.symm ▸ aaCC).iOm ((hN b).union hUc) (hN (!b))
    (hpair.union_left abZ)
  rw [bCc]
  exact ⟨aaCE.1,aKZ.2.1⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem asa.aaCT
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S C : Set E} (hS : asa S)
    (hCS : C ⊆ S) (hC : IsConnected C) (hclosed : IsClosed C)
    (hrest : IsClosed (S \ C)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)),
      Function.Injective P ∧ P.vH ∧ P.boundary ℝ = C := by
  obtain ⟨m,k,P,hP,hcover,hdis⟩ := hS
  have hconn (i : Fin m) : IsConnected ((P i).boundary ℝ) := by
    obtain ⟨e⟩ := (P i).blL (hP i).2 (hP i).1
    exact isConnected_iff_connectedSpace.mpr (e.connectedSpace_iff.mpr inferInstance)
  obtain ⟨x,hx⟩ := hC.nonempty
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover.subset (hCS hx))
  have xO := Poincare.Topology.eeQ
    (fun i => (P i).boundary ℝ) (fun i => (P i).isClosed_boundary)
    (fun i => (hconn i).isPreconnected) hdis hcover.symm hj
  have hCP : C ⊆ (P j).boundary ℝ :=
    xO ▸ hC.isPreconnected.subset_connectedComponentIn hx hCS
  have hPS : (P j).boundary ℝ ⊆ S := fun _ hz =>
    hcover.symm.subset (mem_iUnion_of_mem j hz)
  have hPC : (P j).boundary ℝ ⊆ C := by
    have kH := isPreconnected_iff_subset_of_disjoint_closed.mp
      (hconn j).isPreconnected C (S \ C) hclosed hrest
      (fun z hz => by
        by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · exact Or.inr ⟨hPS hz,hzC⟩)
      (by simp only [inter_sdiff_self,inter_empty])
    exact kH.resolve_right (fun h => (h hj).2 hx)
  exact ⟨k j,P j,(hP j).1,(hP j).2,Subset.antisymm hPC hCP⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E] {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : cwo K L}
local notation "I" => Icc (0 : ℝ) 1
open Classical in
theorem cLH.f7X (P : cLH T)
    (hLK : L ≤ K) (aIs : ∀ u ∈ L.faces, u.card ≤ 3)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {p : E} (hp : p ∈ L.vertices) :
    let B := ((K.m6 {p}).link p).space
    let W := (L.m6 {p}).space
    let q := B ∩ W
    ∃ f : E × ℝ → E, fF f (q ×ˢ I) ∧
      InjOn f (q ×ˢ I) ∧ MapsTo f (q ×ˢ I) B ∧
      (∀ x ∈ q, f (x, 0) = x) ∧
      (∀ x ∈ q ×ˢ I, f x ∈ W ↔ x.2 = 0) ∧
      (∀ s ∈ L.faces, s.card = 2 → p ∈ s →
        ∀ x ∈ (L.m6 s).space ×ˢ I, f x = P.map s x) := by
  classical
  let B := ((K.m6 {p}).link p).space
  let W := (L.m6 {p}).space
  let q := B ∩ W
  let J := {s : Finset E // s ∈ L.faces ∧ s.card = 2 ∧ p ∈ s}
  have f7Y : {s : Finset E | s ∈ L.faces ∧ s.card = 2 ∧ p ∈ s}.Finite :=
    (Set.toFinite L.faces).subset (fun _ hs => hs.1)
  let : Finite J := f7Y.to_subtype
  let S : J → Set E := fun s => (L.m6 s).space
  have htarget (s : J) : (K.m6 s).space ⊆ B :=
    K.mNn L hLK hp s.property.2.1 s.property.2.2
  have hSq (s : J) : S s ⊆ q := by
    intro x hx
    exact ⟨htarget s (zV
      (K.bG0 L hLK s) hx),
      zV (L.a04
        (Finset.singleton_subset_iff.mpr s.property.2.2)) hx⟩
  have hcover : (⋃ s : J, S s) = q := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact hSq s hs
    · intro x hx
      have hx' := (K.aaW7 L hLK hp).subset
        ⟨hx.2, hx.1⟩
      simp only [mem_iUnion] at hx'
      obtain ⟨s, hs, hc, hp, hx⟩ := hx'
      exact mem_iUnion.mpr ⟨⟨s, hs, hc, hp⟩, hx⟩
  have bNq : (⋃ s : J, S s ×ˢ I) = q ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨hcover.subset (mem_iUnion.mpr ⟨s, hs.1⟩), hs.2⟩
    · intro hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover.symm.subset hx.1)
      exact mem_iUnion.mpr ⟨s, hs, hx.2⟩
  have hagree (s t : J) (x : E × ℝ) (hx : x ∈ S s ×ˢ I)
      (hy : x ∈ S t ×ˢ I) : P.map s x = P.map t x :=
    P.agrees hLK aIs kL s.property.1 t.property.1
      s.property.2.1 t.property.2.1 x ⟨⟨hx.1, hy.1⟩, hx.2⟩
  have eMr (s t : J) (x y : E × ℝ) (hx : x ∈ S s ×ˢ I)
      (hy : y ∈ S t ×ˢ I) (he : P.map s x = P.map t y) : x = y := by
    have hxN := (P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hx, rfl⟩
    have hyN : P.map s x ∈ (K.m6 t).space := he.symm ▸
      (P.image_eq t t.property.1 t.property.2.1).subset ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (P.cEu hLK aIs kL
      s.property.1 t.property.1 s.property.2.1 t.property.2.1).symm.subset ⟨hxN, hyN⟩
    have bcz : z = x := P.injective s s.property.1 s.property.2.1
      ⟨hz.1.1, hz.2⟩ hx hzx
    subst z
    exact P.injective t t.property.1 t.property.2.1 ⟨hz.1.2, hz.2⟩ hy
      ((hagree s t x hx ⟨hz.1.2, hz.2⟩).symm.trans he)
  let f : E × ℝ → E := fun x => if hx : x ∈ ⋃ s : J, S s ×ˢ I then
    P.map (mem_iUnion.mp hx).choose x else 0
  have hvalue (s : J) (x : E × ℝ) (hx : x ∈ S s ×ˢ I) : f x = P.map s x := by
    have hu : x ∈ ⋃ s : J, S s ×ˢ I := mem_iUnion.mpr ⟨s, hx⟩
    dsimp only [f]
    rw [dif_pos hu]
    exact hagree _ s x (mem_iUnion.mp hu).choose_spec hx
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← bNq]
    exact fF.iUnion fun s =>
      (P.afd s s.property.1 s.property.2.1).congr
        (fun x hx => (hvalue s x hx).symm)
  · intro x hx y hy he
    obtain ⟨s, hs⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    obtain ⟨t, ht⟩ := mem_iUnion.mp (bNq.symm.subset hy)
    exact eMr s t x y hs ht ((hvalue s x hs).symm.trans (he.trans (hvalue t y ht)))
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue s x hs]
    exact htarget s ((P.image_eq s s.property.1 s.property.2.1).subset ⟨x, hs, rfl⟩)
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    exact (hvalue s (x, 0) ⟨hs, by norm_num⟩).trans
      (P.central s s.property.1 s.property.2.1 x hs)
  · intro x hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp (bNq.symm.subset hx)
    rw [hvalue s x hs]
    constructor
    · intro hy
      exact (P.boundary s s.property.1 s.property.2.1 x hs).mp
        (L.azA.aaN.subset
          (zV (L.bbp {p}) hy))
    · intro ht
      have he : x = (x.1, 0) := Prod.ext rfl ht
      rw [he, P.central s s.property.1 s.property.2.1 _ hs.1]
      exact (hSq s hs.1).2
  · intro s hs hc hp x hx
    exact hvalue ⟨s, hs, hc, hp⟩ x hx
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaKA
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      ∃ T : SimplicialComplex.cwo K (A 0),
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).aaQ t).vertices.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).aaQ {p}).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 →
        c8 ℝ (K.aaQ t).space ((A 0).aaQ t).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ∃ P : (s → ℝ × V3) × ℝ → (s → ℝ × V3),
        fF P (((A 0).m6 t).space ×ˢ I) ∧
        InjOn P (((A 0).m6 t).space ×ˢ I) ∧
        P '' (((A 0).m6 t).space ×ˢ I) = (K.m6 t).space ∧
        (∀ x ∈ ((A 0).m6 t).space, P (x, 0) = x) ∧
        (∀ u ∈ (A 0).faces, t ⊆ u → u.card = 3 → ∀ r ∈ I,
          P (u.centroid ℝ id, r) = T.map u r) ∧
        (∀ x ∈ ((A 0).m6 t).space ×ˢ I,
          P x ∈ (A 0).space ↔ x.2 = 0) ∧
        ∀ x ∈ ((A 0).m6 t).space ×ˢ I,
          P x ∈ ((K.m6 t).link (t.centroid ℝ id)).space ↔
            x.1 ∈ ((A 0).m6 t).space ∩
              ((K.m6 t).link (t.centroid ℝ id)).space ∨ x.2 = 1) ∧
      ∀ p ∈ (A 0).vertices,
        Nonempty (SimplicialComplex.cD2 K (A 0) p) := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu,
    u6, bJL⟩ := aaKx hR he hDR b
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := hL.fintype
  refine ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu,
    u6, bJL, ?_⟩
  intro p hp
  obtain ⟨B, hsource, _, n8, wD⟩ := ac6 p ((hA 0).1 hp)
  exact K.aaXr (A 0) (hA 0).1 H g hg HB hHB
    hp B hsource n8 wD
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aeQ
theorem mMh
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {D r : Set E} (hD : c8 (ℝ × ℝ) D r) : IsConnected r := by
  let c : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨d,_,hdr⟩ := hD.aXz c
  let e := d.aqz hD.1 isClosed_closedBall.frontier_subset hdr
  exact e.eBv (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp)
theorem aaUs
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {B S U : Set E} (hB : c8 (Fin 3 → ℝ) B S)
    (A a : Bool → Set E) (hA : ∀ b, c8 (ℝ × ℝ) (A b) (a b))
    (hdis : Disjoint (A false) (A true)) (hU : IsClosed U)
    (kS : ∀ b, U ∩ A b = a b) (hcover : (U ∪ A false) ∪ A true = S) :
    IsConnected U := by
  have hc (b : Bool) := mMh (hA b)
  obtain ⟨H₀,_⟩ := Topology.kgm hU
    (hA false).isCompact.isClosed (hA false).isConnected
      ((kS false).symm ▸ hc false)
  have hinter : (U ∪ A false) ∩ A true = a true := by
    rw [union_inter_distrib_right,hdis.inter_eq,union_empty,kS]
  obtain ⟨H₁,_⟩ := Topology.kgm
    (hU.union (hA false).isCompact.isClosed)
    (hA true).isCompact.isClosed (hA true).isConnected (hinter.symm ▸ hc true)
  have czN : ConnectedSpace ((U ∪ A false) ∪ A true : Set E) := by
    rw [hcover]
    exact isConnected_iff_connectedSpace.mp hB.mMW
  let := czN
  have ctp (x y : U) : ConnectedComponents.mk x = ConnectedComponents.mk y :=
    H₀.injective (H₁.injective (Subsingleton.elim _ _))
  let : PreconnectedSpace U := preconnectedSpace_iff_connectedComponent.mpr (fun x => by
    apply eq_univ_of_forall
    intro y
    exact ConnectedComponents.coe_eq_coe'.mp (ctp y x))
  obtain ⟨x,hx⟩ := (hc false).nonempty
  let : Nonempty U := ⟨⟨x,((kS false).symm.subset hx).1⟩⟩
  let : ConnectedSpace U := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  exact isConnected_iff_connectedSpace.mpr (show ConnectedSpace U from inferInstance)
end PoincareMT.aY.aeQ
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.acr
theorem rps
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qh E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    [SimplyConnectedSpace K.space] :
    K.aiu = 2 := by
  classical
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : Fintype K.faces := hK.fintype
  let : Fintype K.vertices := (K.asy hK).fintype
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have htri := K.eCE
    (K.eCF hK
      (fun s hs => by
        obtain ⟨t, ht, htc, hst⟩ := hpure s hs
        exact ⟨t, ht, hst, htc⟩)
      hconn (fun p hp => by simpa only [K.aYo] using abz p hp))
  have bQO (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
      (azV K.lJ.toPreAbstractSimplicialComplex e).card = 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have hcount := K.lJ.mOI
    (K.bns hK hconn) K.mPC
    bQO htri
  rw [K.dut]
  omega
theorem rpu
    {E : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qh E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard ≤ 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (fq : ∃ e ∈ K.faces, e.card = 2 ∧
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 1)
    [SimplyConnectedSpace K.space] :
    K.aiu = 1 := by
  classical
  let : LocallyPathConnectedSpace K.space := K.locallyPathConnectedSpace_of_finite hK
  let : Fintype K.faces := hK.fintype
  let : Fintype K.vertices := (K.asy hK).fintype
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have htri := K.eCE
    (K.eCF hK
      (fun s hs => by
        obtain ⟨t, ht, htc, hst⟩ := hpure s hs
        exact ⟨t, ht, hst, htc⟩)
      hconn (fun p hp => by simpa only [K.aYo] using abz p hp))
  have bQO (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
      (azV K.lJ.toPreAbstractSimplicialComplex e).card ≤ 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have bFu : ∃ e : Edge K.lJ.toPreAbstractSimplicialComplex,
      (azV K.lJ.toPreAbstractSimplicialComplex e).card = 1 := by
    obtain ⟨s, hs, hsc, hcount⟩ := fq
    refine ⟨(K.aFD 2).symm ⟨s, hs, hsc⟩, ?_⟩
    rw [K.cwO, K.bQX]
    exact hcount
  have hcount := K.lJ.q0r
    (K.bns hK hconn) K.mPC
    bQO htri.preconnected bFu
  rw [K.dut]
  omega
end PoincareMT.aY.acr
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.ksU
local notation "P2" => (ℝ × ℝ)
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
theorem ksV {X : Type*} {S0 S1 : Set P2}
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (f0 f1 : P2 → X)
    (hagree : ∀ (x : S0) (y : S1), (n0 x : P2) = n1 y → f0 x = f1 y)
    (x0 : X) :
    ∃ g : P2 → X,
      (∀ x : S0, g (n0 x) = f0 x) ∧
      (∀ x : S1, g (n1 x) = f1 x) ∧
      ∀ U : Set X, T ∩ g ⁻¹' U =
        (fun x : S0 => (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
          (fun x : S1 => (n1 x : P2)) '' {x : S1 | f1 x ∈ U} := by
  classical
  let g : P2 → X := fun z => if h0 : z ∈ TR then f0 (n0.symm ⟨z, h0⟩)
    else if h1 : z ∈ TL then f1 (n1.symm ⟨z, h1⟩) else x0
  have hv0 (x : S0) : g (n0 x) = f0 x := by
    simp only [g, dif_pos (n0 x).property, n0.symm_apply_apply]
  have hv1 (x : S1) : g (n1 x) = f1 x := by
    by_cases hx : (n1 x : P2) ∈ TR
    · dsimp only [g]
      rw [dif_pos hx]
      exact hagree _ x (congrArg Subtype.val (n0.apply_symm_apply _))
    · simp only [g, dif_neg hx, dif_pos (n1 x).property, n1.symm_apply_apply]
  refine ⟨g, hv0, hv1, ?_⟩
  intro U
  ext z
  constructor
  · rintro ⟨hz | hz, hU⟩
    · let x := n0.symm ⟨z, hz⟩
      have hx : (n0 x : P2) = z := congrArg Subtype.val (n0.apply_symm_apply _)
      refine Or.inl ⟨x, ?_, hx⟩
      simpa only [← hx, mem_preimage, hv0, mem_ofPred_eq] using hU
    · let x := n1.symm ⟨z, hz⟩
      have hx : (n1 x : P2) = z := congrArg Subtype.val (n1.apply_symm_apply _)
      refine Or.inr ⟨x, ?_, hx⟩
      simpa only [← hx, mem_preimage, hv1, mem_ofPred_eq] using hU
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨Or.inl (n0 x).property, by simpa only [mem_preimage, hv0, mem_ofPred_eq] using hx⟩
    · exact ⟨Or.inr (n1 x).property, by simpa only [mem_preimage, hv1, mem_ofPred_eq] using hx⟩
theorem acA2 {E : Type*} {W B M P : Set E}
    (hunion : W ∪ B = M ∪ W) (hinter : W ∩ B = P) (hmark : W ∩ M = P) : B = M := by
  ext x
  have h0 := congrArg (fun U : Set E => x ∈ U) hunion
  have h1 := congrArg (fun U : Set E => x ∈ U) hinter
  have h2 := congrArg (fun U : Set E => x ∈ U) hmark
  simp only [mem_union, mem_inter_iff] at h0 h1 h2
  tauto
theorem acA3 {X : Type*} {S V : Set P2} {f g : P2 → X} {Z : Set X}
    (j : S → P2) {a b : P2} (ha : a ∈ S) (hb : b ∈ S)
    (hmark : V ∩ f ⁻¹' Z = {a, b}) (aas : ∀ x : S, g (j x) = f x) :
    j '' (Subtype.val ⁻¹' V) ∩ g ⁻¹' Z = {j ⟨a, ha⟩, j ⟨b, hb⟩} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hg⟩
    have hm : (x : P2) ∈ V ∩ f ⁻¹' Z := ⟨hx, by simpa only [mem_preimage, aas] using hg⟩
    rcases hmark.subset hm with hxa | hxb
    · exact Or.inl (congrArg j (Subtype.ext hxa))
    · exact Or.inr (congrArg j (Subtype.ext hxb))
  · rintro (rfl | rfl)
    · have hm := hmark.symm.subset (show a ∈ ({a, b} : Set P2) from Or.inl rfl)
      exact ⟨⟨⟨a, ha⟩, hm.1, rfl⟩, by simpa only [mem_preimage, aas] using hm.2⟩
    · have hm := hmark.symm.subset (show b ∈ ({a, b} : Set P2) from Or.inr rfl)
      exact ⟨⟨⟨b, hb⟩, hm.1, rfl⟩, by simpa only [mem_preimage, aas] using hm.2⟩
theorem ngv {X : Type*}
    {S0 Q0 W0 B0 P0 S1 Q1 W1 B1 P1 V1 V D : Set P2}
    {f0 f1 g : P2 → X} {Z : Set X} {a b : P2}
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (cVU : W0 ⊆ S0) (c5e : W1 ⊆ S1)
    (dt7 : W0 ∪ B0 = Q0) (dIP : W1 ∪ B1 = Q1)
    (hi0 : W0 ∩ B0 = P0) (hi1 : W1 ∩ B1 = P1)
    (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (cpc : W0 ∩ f0 ⁻¹' Z = P0) (cLV : W1 ∩ f1 ⁻¹' Z = P1)
    (hdisj : W1 ∩ V1 = ∅)
    (aWN : ∀ x : S1, g (n1 x) = f1 x)
    (hpre : T ∩ g ⁻¹' Z =
      (fun x : S0 => (n0 x : P2)) '' {x : S0 | f0 x ∈ Z} ∪
        (fun x : S1 => (n1 x : P2)) '' {x : S1 | f1 x ∈ Z})
    (hV : V = (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' V1))
    (ha : a ∈ S1) (hb : b ∈ S1) (dGZ : V1 ∩ f1 ⁻¹' Z = {a, b})
    (hunion : V ∪ D =
      (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
        (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1))
    (hinter : V ∩ D = {(n1 ⟨a, ha⟩ : P2), (n1 ⟨b, hb⟩ : P2)}) :
    D = T ∩ g ⁻¹' Z ∧
      V ∩ g ⁻¹' Z = {(n1 ⟨a, ha⟩ : P2), (n1 ⟨b, hb⟩ : P2)} := by
  have lW := khP (fun x : S0 => (n0 x : P2))
    (fun x : S1 => (n1 x : P2)) cVU c5e dt7 dIP hi0 hi1 hQ0 hQ1
      cpc cLV hdisj hpre
  rw [← hV] at lW
  have hmark : V ∩ g ⁻¹' Z = {(n1 ⟨a, ha⟩ : P2), (n1 ⟨b, hb⟩ : P2)} := by
    rw [hV]
    exact acA3 _ ha hb dGZ aWN
  have hVT : V ⊆ T := by
    rw [hV]
    rintro z ⟨x, _, rfl⟩
    exact Or.inr (n1 x).property
  refine ⟨acA2 (hunion.trans lW) hinter ?_, hmark⟩
  rwa [← inter_assoc, inter_eq_left.mpr hVT]
end PoincareMT.aY.dO.ksU
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.bBA
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
variable {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
  (s : bBA SA SM SC pA pL pR pC)
def br0 (x : SA) : T := aBs s.mR
  (aBs s.aPn (aBs s.mL (aBs s.nA x)))
def ekc (x : Strip) : T := aBs s.mR
  (aBs s.aPn (aBs s.mL (a2i s.nL x)))
def ekd (x : SM) : T := aBs s.mR
  (aBs s.aPn (a2i s.nM x))
def eke (x : Strip) : T := aBs s.mR (a2i s.nR x)
def eER (x : SC) : T := a2i s.nC x
theorem embeddings : Topology.IsEmbedding s.br0 ∧ Topology.IsEmbedding s.ekc ∧
    Topology.IsEmbedding s.ekd ∧ Topology.IsEmbedding s.eke ∧
      Topology.IsEmbedding s.eER := by
  exact ⟨(((bh5 s.mR).comp
      (bh5 s.aPn)).comp (bh5 s.mL)).comp
      (bh5 s.nA),
    (((bh5 s.mR).comp
      (bh5 s.aPn)).comp (bh5 s.mL)).comp
      (eCW s.nL),
    ((bh5 s.mR).comp (bh5 s.aPn)).comp
      (eCW s.nM),
    (bh5 s.mR).comp (eCW s.nR),
    eCW s.nC⟩
theorem cover : (((range s.br0 ∪ range s.ekc) ∪ range s.ekd) ∪
    range s.eke) ∪ range s.eER = univ := by
  apply eq_univ_of_forall
  intro z
  rcases eCX s.mR s.nC z with ⟨z3, rfl⟩ | ⟨x, rfl⟩
  · rcases eCX s.aPn s.nR z3 with ⟨z2, rfl⟩ | ⟨x, rfl⟩
    · rcases eCX s.mL s.nM z2 with ⟨z1, rfl⟩ | ⟨x, rfl⟩
      · rcases eCX s.nA s.nL z1 with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨x, rfl⟩))
    · exact Or.inl (Or.inr ⟨x, rfl⟩)
  · exact Or.inr ⟨x, rfl⟩
private theorem e5y {S U V : Set P2} (j : S → U)
    (hj : ∃ f : P2 → P2, fF f S ∧ ∀ x : S, (j x : P2) = f x)
    (n : U ≃ₜ V) (hn : n.f8) :
    ∃ f : P2 → P2, fF f S ∧ ∀ x : S, (n (j x) : P2) = f x := by
  obtain ⟨f, hf, hfv⟩ := hj
  obtain ⟨g, hg, hgv⟩ := hn
  have hm : MapsTo f S U := by
    intro x hx
    rw [← hfv ⟨x, hx⟩]
    exact (j ⟨x, hx⟩).property
  refine ⟨g ∘ f, hg.comp hf hm, ?_⟩
  intro x
  rw [hgv, hfv]
  rfl
theorem acAr : ∃ f : P2 → P2, fF f SA ∧
    ∀ x : SA, (s.br0 x : P2) = f x := by
  have h1 := e5y (aBs s.nA) s.iRm s.mL s.khM
  have h2 := e5y (aBs s.mL ∘ aBs s.nA)
    h1 s.aPn s.iRo
  exact e5y
    (aBs s.aPn ∘ aBs s.mL ∘ aBs s.nA) h2 s.mR s.gTU
theorem acAv : ∃ f : P2 → P2, fF f Strip ∧
    ∀ x : Strip, (s.ekc x : P2) = f x := by
  have h1 := e5y (a2i s.nL) s.mQI s.mL s.khM
  have h2 := e5y (aBs s.mL ∘ a2i s.nL)
    h1 s.aPn s.iRo
  exact e5y
    (aBs s.aPn ∘ aBs s.mL ∘ a2i s.nL) h2 s.mR s.gTU
theorem acAs : ∃ f : P2 → P2, fF f SM ∧
    ∀ x : SM, (s.ekd x : P2) = f x := by
  have h1 := e5y (a2i s.nM) s.mQJ s.aPn s.iRo
  exact e5y (aBs s.aPn ∘ a2i s.nM)
    h1 s.mR s.gTU
theorem acAw : ∃ f : P2 → P2, fF f Strip ∧
    ∀ x : Strip, (s.eke x : P2) = f x :=
  e5y (a2i s.nR) s.mQK s.mR s.gTU
theorem acAt : ∃ f : P2 → P2, fF f SC ∧
    ∀ x : SC, (s.eER x : P2) = f x := s.iRn
end PoincareMT.aY.dO.bBA
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczw
    {K Q : Set P2} (H : Sq ≃ₜ K) (hH : H.f8)
    (hQ : ∀ z : Sq, (H z : P2) ∈ Q ↔ (z : P2).2 = 0) :
    c8 ℝ (K ∩ Q)
      {(H ⟨(0, 0), by norm_num, by norm_num⟩ : P2),
        (H ⟨(1, 0), by norm_num, by norm_num⟩ : P2)} ∧
      ∃ q : I ≃ₜ (K ∩ Q : Set P2), q.f8 ∧
        ∀ t : I, (q t : P2) = H ⟨(t, 0), t.property, by norm_num⟩ := by
  let z (t : I) : Sq := ⟨(t, 0), t.property, by norm_num⟩
  have hrange : range (fun t : I ↦ (H (z t) : P2)) = K ∩ Q := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(H (z t)).property, (hQ (z t)).mpr rfl⟩
    · rintro ⟨hx, hxQ⟩
      let w := H.symm ⟨x, hx⟩
      have hw : (H w : P2) = x := congrArg Subtype.val (H.apply_symm_apply _)
      have hw0 := (hQ w).mp (hw.symm ▸ hxQ)
      have hz : z ⟨w.val.1, w.property.1⟩ = w := Subtype.ext (Prod.ext rfl hw0.symm)
      exact ⟨⟨w.val.1, w.property.1⟩, (congrArg (fun u : Sq ↦ (H u : P2)) hz).trans hw⟩
  obtain ⟨q, hq, abR⟩ := aczx H hH (by norm_num : (0 : ℝ) ∈ I)
  let q' := q.trans (Homeomorph.setCongr hrange)
  have hq' : q'.f8 := hq.setCongr rfl hrange
  have ngg (t : I) : (q' t : P2) = H (z t) := abR t
  refine ⟨?_, q', hq', ngg⟩
  obtain ⟨p, hp, anH⟩ := hq'
  have hpi : InjOn p I := by
    intro x hx y hy he
    exact congrArg Subtype.val (q'.injective (Subtype.ext
      ((anH ⟨x, hx⟩).trans (he.trans (anH ⟨y, hy⟩).symm))))
  have him : p '' I = K ∩ Q := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact anH ⟨t, ht⟩ ▸ (q' ⟨t, ht⟩).property
    · intro hx
      obtain ⟨t, ht⟩ := q'.surjective ⟨x, hx⟩
      exact ⟨t, t.property, (anH t).symm.trans (congrArg Subtype.val ht)⟩
  have hb := (aa2 (show (0 : ℝ) < 1 by norm_num)).image hp hpi
  rw [him, image_pair] at hb
  have h0 : p 0 = H (z 0) := (anH 0).symm.trans (ngg 0)
  have h1 : p 1 = H (z 1) := (anH 1).symm.trans (ngg 1)
  simpa [h0, h1, z] using hb
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def b8h : P2 →ᴬ[ℝ] P2 :=
  (ContinuousAffineMap.const ℝ P2 1 - (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
def cW6 : C3 →ᴬ[ℝ] C3 :=
  (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap.prod
    (ContinuousAffineMap.const ℝ C3 1 - (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap)
theorem e5o (p : P2) : b8h p = (1 - p.1, p.2) := rfl
theorem nfL (z : C3) : cW6 z = (z.1, 1 - z.2) := rfl
theorem gY4 : Function.Involutive b8h := by
  intro p
  ext <;> simp [e5o]
theorem ksw : Function.Involutive cW6 := by
  intro z
  exact Prod.ext rfl (by simp [nfL])
theorem cp9 : MapsTo b8h source source := by
  intro p hp
  exact ⟨⟨by change 0 ≤ 1 - p.1; linarith [hp.1.2],
    by change 1 - p.1 ≤ 1; linarith [hp.1.1]⟩, hp.2⟩
theorem dik : MapsTo cW6 iG iG := by
  intro z hz
  exact ⟨hz.1, ⟨by change 0 ≤ 1 - z.2; linarith [hz.2.2],
    by change 1 - z.2 ≤ 1; linarith [hz.2.1]⟩⟩
theorem krH : b8h '' source = source :=
  Subset.antisymm (image_subset_iff.mpr cp9)
    (fun p hp ↦ ⟨b8h p, cp9 hp,
      gY4 p⟩)
theorem nfK : cW6 '' iG = iG :=
  Subset.antisymm (image_subset_iff.mpr dik)
    (fun z hz ↦ ⟨cW6 z, dik hz,
      ksw z⟩)
theorem i2h (u : ℝ) : b8h '' arm u = arm u := by
  have hmaps : MapsTo b8h (arm u) (arm u) := by
    intro p hp
    exact ⟨⟨by change 0 ≤ 1 - p.1; linarith [hp.1.2],
      by change 1 - p.1 ≤ 1; linarith [hp.1.1]⟩, hp.2⟩
  exact Subset.antisymm (image_subset_iff.mpr hmaps)
    (fun p hp ↦ ⟨b8h p, hmaps hp, gY4 p⟩)
theorem krG : fF b8h source := by
  have hb := (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hb
  exact ⟨K, hK, hKs, K.wY b8h⟩
theorem acy0 : fF cW6 iG := by
  obtain ⟨K, hK, hKs, _⟩ := mZu 1
  exact ⟨K, hK, hKs, K.wY cW6⟩
theorem rA4
    {X ι : Type*} [Qd X] {e : ι → Qa X (Fin 3 → ℝ)}
    {τ : C3 → X} (hτ : e5 e τ iG) :
    e5 e (τ ∘ cW6) iG := by
  obtain ⟨K, hK, hKs, aWW⟩ := acy0
  simpa only [hKs] using hτ.afH K hK
    ⟨K, hK, rfl, aWW⟩ (hKs.symm ▸ dik)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
theorem acBd
    {S T : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (c : Bool → P2 → P2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcin : ∀ i, MapsTo (c i) source (T \ interior S))
    (o9 : ∀ i z, z ∈ source → (c i z ∈ frontier T ↔ z.1 = 0))
    (hinner : ∀ i z, z ∈ source → (c i z ∈ frontier S ↔ z.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source)) :
    ∃ (positive : Bool → Bool) (E : Fin 2 → Set P2),
      let sign := fun (j : Fin 2) (i : Bool) ↦ if j = 0 then positive i else !(positive i)
      let W := fun j i ↦ c i '' arm (adl (sign j i))
      (∀ j, c8 P2 (E j)
        (((E j ∩ (frontier T ∪ frontier S)) ∪ W j false) ∪ W j true)) ∧
      (∀ j, E j ⊆ T \ interior S) ∧ Disjoint (E 0) (E 1) ∧
      (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) = T \ interior S ∧
      (∀ j i, E j ∩ (c i '' source) = W j i) ∧
      ∀ j i, c8 ℝ (W j i)
        {c i (0, adl (sign j i)), c i (1, adl (sign j i))} := by
  classical
  obtain ⟨D, positive, hL, hR, _, _, _, _, hpos, hneg⟩ :=
    acA5 hS hT hST c apZ hci hcin o9 hinner hdis
  let sign (j : Fin 2) (i : Bool) := if j = 0 then positive i else !(positive i)
  let H (j : Fin 2) (i : Bool) := c i '' aow (sign j i)
  let W (j : Fin 2) (i : Bool) := c i '' arm (adl (sign j i))
  let E (j : Fin 2) := D.disk j \ ((H j false \ W j false) ∪ (H j true \ W j true))
  let Q := frontier T ∪ frontier S
  have hQ (i : Bool) (z : P2) (hz : z ∈ source) :
      c i z ∈ Q ↔ z.1 = 0 ∨ z.1 = 1 := by
    change c i z ∈ frontier T ∪ frontier S ↔ _
    rw [mem_union, o9 i z hz, hinner i z hz]
  have kF (j : Fin 2) (i : Bool) : H j i ⊆ D.disk j := by
    fin_cases j
    · exact hpos i
    · exact hneg i
  have aqU (j : Fin 2) : D.disk j ∩ Q = D.outer j ∪ D.inner j := by
    ext z
    constructor
    · rintro ⟨hz, hzo | hzi⟩
      · exact Or.inl ((D.iSb j ⟨z, hz⟩).mp hzo)
      · exact Or.inr ((D.iSc j ⟨z, hz⟩).mp hzi)
    · rintro (hzo | hzi)
      · have hz := D.mSF j hzo
        exact ⟨hz, Or.inl ((D.iSb j ⟨z, hz⟩).mpr hzo)⟩
      · have hz := D.mSG j hzi
        exact ⟨hz, Or.inr ((D.iSc j ⟨z, hz⟩).mpr hzi)⟩
  have hQM (j : Fin 2) :
      (D.outer j ∪ D.inner j) ∪ (D.left ∪ D.right) =
        ((D.disk j ∩ Q) ∪ c false '' arm 0) ∪ c true '' arm 0 := by
    rw [aqU, hL, hR]
    exact (union_assoc _ _ _).symm
  have z4 (j : Fin 2) :
      c8 P2 (E j) (((E j ∩ Q) ∪ W j false) ∪ W j true) ∧
      (H j false ∪ H j true) ∪ E j = D.disk j ∧
      (∀ i, H j i ∩ E j = W j i) ∧
      (∀ i, c8 ℝ (W j i)
        {c i (0, adl (sign j i)), c i (1, adl (sign j i))}) ∧
      Disjoint (E j) ((c false '' arm 0) ∪ (c true '' arm 0)) :=
    q2h (D.cV1 j) c (sign j) apZ hci hQ
      (kF j) hdis (hQM j)
  have hED (j : Fin 2) : E j ⊆ D.disk j := sdiff_subset
  have hES (j : Fin 2) : E j ⊆ T \ interior S := by
    intro z hz
    apply D.cMr.subset
    fin_cases j
    · exact Or.inl (hED 0 hz)
    · exact Or.inr (hED 1 hz)
  have hEdis : Disjoint (E 0) (E 1) := by
    refine disjoint_left.mpr ?_
    intro z hz₀ hz₁
    have hzC := D.ehK.subset ⟨hED 0 hz₀, hED 1 hz₁⟩
    rw [hL, hR] at hzC
    exact disjoint_left.mp (z4 0).2.2.2.2 hz₀ hzC
  have b6E (j : Fin 2) (i : Bool) : H j i ⊆ c i '' source :=
    image_mono (bNo (sign j i))
  have hcover : (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) =
      T \ interior S := by
    apply Subset.antisymm
    · rintro z ((hz | hz) | hz | hz)
      · exact (image_subset_iff.mpr (hcin false)) hz
      · exact (image_subset_iff.mpr (hcin true)) hz
      · exact hES 0 hz
      · exact hES 1 hz
    · intro z hz
      rcases D.cMr.symm.subset hz with hz | hz
      · rcases (z4 0).2.1.symm.subset hz with (h₀ | h₁) | hE
        · exact Or.inl (Or.inl (b6E 0 false h₀))
        · exact Or.inl (Or.inr (b6E 0 true h₁))
        · exact Or.inr (Or.inl hE)
      · rcases (z4 1).2.1.symm.subset hz with (h₀ | h₁) | hE
        · exact Or.inl (Or.inl (b6E 1 false h₀))
        · exact Or.inl (Or.inr (b6E 1 true h₁))
        · exact Or.inr (Or.inr hE)
  have acBf (i : Bool) : H 0 i ∪ H 1 i = c i '' source := by
    rw [← image_union]
    change c i '' (aow (positive i) ∪ aow (!(positive i))) = _
    rw [mRN]
  have kS (j : Fin 2) (i : Bool) : E j ∩ (c i '' source) = W j i := by
    apply Subset.antisymm
    · intro z hz
      rcases (acBf i).symm.subset hz.2 with h₀ | h₁
      · fin_cases j
        · exact (z4 0).2.2.1 i |>.subset ⟨h₀, hz.1⟩
        · have aWL := D.ehK.subset ⟨kF 0 i h₀, hED 1 hz.1⟩
          rw [hL, hR] at aWL
          exact (disjoint_left.mp (z4 1).2.2.2.2 hz.1 aWL).elim
      · fin_cases j
        · have aWL := D.ehK.subset ⟨hED 0 hz.1, kF 1 i h₁⟩
          rw [hL, hR] at aWL
          exact (disjoint_left.mp (z4 0).2.2.2.2 hz.1 aWL).elim
        · exact (z4 1).2.2.1 i |>.subset ⟨h₁, hz.1⟩
    · intro z hz
      have h := ((z4 j).2.2.1 i).symm.subset hz
      exact ⟨h.2, b6E j i h.1⟩
  exact ⟨positive, E, fun j ↦ (z4 j).1, hES, hEdis, hcover, kS,
    fun j i ↦ (z4 j).2.2.2.1 i⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology Filter
open scoped Topology
namespace PoincareMT.aY.dO.Annuli
open Classical in
theorem acyz
    {E X ι : Type*} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (Q : Set E)
    (hf : e5 e f K.space) (hR : MapsTo f K.space R)
    (hclosed : IsClosed (aac f K.space))
    (kZ : ∀ x ∈ K.space, f x ∈ frontier R ↔ x ∈ Q)
    (mD : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      Nonempty (arZ e f K.space R x y))
    (hunique : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    ∃ (G : SimplicialComplex ℝ E) (ae4 : G.space ≃ₜ G.space),
      G.faces.Finite ∧ G.space = aac f K.space ∧
      ae4.f8 ∧ ae4.symm.f8 ∧ Function.Involutive ae4 ∧
      (∀ x : G.space, (ae4 x : E) ≠ x) ∧
      (∀ x : G.space, f (ae4 x) = f x) ∧
      (∀ (x : G.space) (y : E), y ∈ K.space → (x : E) ≠ y →
        f x = f y → y = (ae4 x : E)) ∧
      (∀ x : G.space, (ae4 x : E) ∈ Q ↔ (x : E) ∈ Q) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard =
        if (v : E) ∈ Q then 1 else 2) ∧
      G.space ∩ Q = Subtype.val '' {v : G.vertices |
        (G.lJ.pZ.neighborSet v).ncard = 1} := by
  obtain ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi⟩ :=
    q6v he K hK hf hclosed mD hunique
  have btA : ∀ x ∈ G.space, ∃ u v : E, u ≠ x ∧ v ≠ x ∧
      (x ∈ Q → u = v) ∧
      (x ∉ Q → segment ℝ x u ∩ segment ℝ x v ⊆ {x}) ∧
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v := by
    intro x hx
    have hxG := hGs.subset hx
    obtain ⟨hxK, y, hyK, hxy, hne⟩ := hxG
    obtain ⟨C⟩ := mD x hxK y hyK hne hxy
    have agN : ∃ side : Bool, x ∈ if side then C.right else C.left := by
      rcases C.labels with h | h
      · exact ⟨false, h.1⟩
      · exact ⟨true, h.1⟩
    obtain ⟨side, kH⟩ := agN
    by_cases hxQ : x ∈ Q
    · obtain ⟨u, hu, iJ⟩ := C.acyA hf hR side
        ⟨x, hxK⟩ kH (hGs.subset hx) ((kZ x hxK).mpr hxQ)
      refine ⟨u, u, hu, hu, fun _ => rfl, fun hn => (hn hxQ).elim, ?_⟩
      simpa only [hGs, union_self] using iJ
    · have hint : f x ∈ interior R := by
        by_contra hn
        exact hxQ ((kZ x hxK).mp ⟨subset_closure (hR hxK), hn⟩)
      obtain ⟨u, v, hu, hv, hi, hn⟩ := C.q6w hf hR side
        ⟨x, hxK⟩ kH (hGs.subset hx) hint
      exact ⟨u, v, hu, hv, fun h => (hxQ h).elim, fun _ => hi, by simpa only [hGs] using hn⟩
  obtain ⟨hcard, hdegree, lW⟩ :=
    G.rz1 hG Q btA
  refine ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, ?_,
    hcard, hdegree, lW⟩
  intro x
  rw [← kZ _ (hGs.subset (ae4 x).property).1,
    ← kZ _ (hGs.subset x.property).1, hvalue]
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem m9E
    {V X ι : Type*} [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qd X]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → X} (hj : e5 e j K.space)
    (hemb : Topology.IsEmbedding (fun z : K.space => j z))
    (z : K.space) (H : Qa V V2)
    (hzH : (z : V) ∈ H.source) (hHz : H z = 0)
    (hHi : k7 H.symm H.target)
    (B : V2 →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (kF : ∀ x ∈ H.source, x ∈ K.space ↔ 0 ≤ B (H x))
    (G : Qa X V3)
    (lV : ∀ i, (e i).symm.trans G ∈ jz V3)
    (hzG : j z ∈ G.source) (hGz : G (j z) = 0)
    (A : V3 →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (mo : ∀ x ∈ K.space, j x ∈ G.source → 0 ≤ A (G (j x)))
    (hzero : ∀ x ∈ K.space, x ∈ H.source → j x ∈ G.source →
      (A (G (j x)) = 0 ↔ B (H x) = 0)) :
    ∃ C : Qa X C3,
      j z ∈ C.source ∧ C.source ⊆ G.source ∧
      C.target = interior (alF.box 1) ∧ C (j z) = 0 ∧
      (∀ x ∈ C.source, 0 ≤ A (G x) ↔ 0 ≤ (C x).1.1) ∧
      (∀ x ∈ C.source, x ∈ j '' K.space ↔ 0 ≤ (C x).1.1 ∧ (C x).2 = 0) ∧
      ∀ i,
        k7 ((e i).symm.trans C) ((e i).symm.trans C).source ∧
        k7 (C.symm.trans (e i)) (C.symm.trans (e i)).source := by
  classical
  obtain ⟨N, W, hN, hNK, hW, hzW, hWN, hNG, aae⟩ :=
    hj.eBY K hK G lV z hzG
  have hzN : (z : V) ∈ N.space := hWN ⟨z, hzW, rfl⟩
  obtain ⟨v, T, hT, hNT, hv, acxN⟩ := aae.dYf
  have hvj (x : V) (hx : x ∈ N.space) : v x = G (j x) := acxN hx
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hzO : (z : V) ∈ O := by
    change z ∈ (Subtype.val : K.space → V) ⁻¹' O
    rwa [hOW]
  have hON : O ∩ K.space ⊆ N.space := by
    intro x hx
    have hxW : (⟨x, hx.2⟩ : K.space) ∈ W := by rw [← hOW]; exact hx.1
    exact hWN ⟨⟨x, hx.2⟩, hxW, rfl⟩
  let U := H.target ∩ H.symm ⁻¹' (T ∩ O)
  have hU : IsOpen U := H.isOpen_inter_preimage_symm (hT.inter hO)
  have iYB : H.symm 0 = (z : V) :=
    (congrArg H.symm hHz.symm).trans (H.left_inv hzH)
  have h0U : (0 : V2) ∈ U := by
    refine ⟨hHz ▸ H.map_source hzH, ?_⟩
    change H.symm 0 ∈ T ∩ O
    rw [iYB]
    exact ⟨hNT hzN, hzO⟩
  let f : V2 → V3 := v ∘ H.symm
  have bmT : k7 f U :=
    (hv.comp hHi).mono hU (fun x hx => ⟨hx.1, hx.2.1⟩)
  obtain ⟨C0, forms, _, hC0, _, nf2, hC0U, _, hrep, _, _⟩ :=
    hU.knq h0U (ContinuousLinearEquiv.refl ℝ V2)
  let Q := C0 ∩ {x | 0 ≤ B x}
  have hQc : Qi Q := hC0.inter_right
    (isClosed_le continuous_const B.continuous_of_finiteDimensional)
  let bounds : Finset (V2 →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (forms i).toAffineMap - AffineMap.const ℝ V2 1)
  have hbounds : C0 = {x | ∀ a ∈ bounds, a x ≤ 0} := by
    rw [hrep]
    ext x
    simp only [bounds, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_sub,
      Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
  have iYC : Q = {x | ∀ a ∈ insert (-B.toAffineMap) bounds, a x ≤ 0} := by
    ext x
    simp only [Q, mem_inter_iff, hbounds, mem_ofPred_eq, Finset.mem_insert,
      forall_eq_or_imp]
    change ((∀ a ∈ bounds, a x ≤ 0) ∧ 0 ≤ B x) ↔
      (-B x ≤ 0 ∧ ∀ a ∈ bounds, a x ≤ 0)
    rw [neg_nonpos, and_comm]
  obtain ⟨J, hJ, hJQ⟩ := hQc.b3f _ iYC
  have hQU : Q ⊆ U := fun _ hx => hC0U hx.1
  have hf : fF f Q := by
    rw [← hJQ]
    exact bmT.afb J hJ (hJQ.subset.trans hQU)
  have hqK (x : V2) (hx : x ∈ Q) : H.symm x ∈ K.space := by
    apply (kF (H.symm x) (H.map_target (hQU hx).1)).mpr
    rw [H.right_inv (hQU hx).1]
    exact hx.2
  have hqN (x : V2) (hx : x ∈ Q) : H.symm x ∈ N.space :=
    hON ⟨(hQU hx).2.2, hqK x hx⟩
  have hvalue (x : V2) (hx : x ∈ Q) : f x = G (j (H.symm x)) := hvj _ (hqN x hx)
  have hinj : InjOn f Q := by
    intro x hx y hy hxy
    have f89 : j (H.symm x) = j (H.symm y) :=
      G.injOn (hNG (hqN x hx)) (hNG (hqN y hy))
        ((hvalue x hx).symm.trans (hxy.trans (hvalue y hy)))
    have hxy' : (⟨H.symm x, hqK x hx⟩ : K.space) = ⟨H.symm y, hqK y hy⟩ :=
      hemb.injective f89
    have jU := congrArg (fun w : K.space => H w) hxy'
    simpa only [H.right_inv (hQU hx).1, H.right_inv (hQU hy).1] using jU
  have hf0 : f 0 = 0 := by
    change v (H.symm 0) = 0
    rw [iYB, hvj _ hzN, hGz]
  have h0Q : (0 : V2) ∈ Q := ⟨interior_subset nf2, by simp⟩
  have iYs (x : V2) (hx : x ∈ Q) : 0 ≤ A (f x) := by
    rw [hvalue x hx]
    exact mo _ (hqK x hx) (hNG (hqN x hx))
  have hfzero (x : V2) (hx : x ∈ Q) : A (f x) = 0 ↔ B x = 0 := by
    rw [hvalue x hx,
      hzero _ (hqK x hx) (H.map_target (hQU hx).1) (hNG (hqN x hx)),
      H.right_inv (hQU hx).1]
  let P := H.symm '' Q
  have hPK : P ⊆ K.space := by rintro _ ⟨x, hx, rfl⟩; exact hqK x hx
  have hPG : MapsTo j P G.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hNG (hqN x hx)
  let W' : Set K.space := Subtype.val ⁻¹' (H.source ∩ H ⁻¹' interior C0)
  have hW' : IsOpen W' :=
    (H.isOpen_inter_preimage isOpen_interior).preimage continuous_subtype_val
  have mWW : z ∈ W' := by
    refine ⟨hzH, ?_⟩
    change H z ∈ interior C0
    rw [hHz]
    exact nf2
  have mWX : Subtype.val '' W' ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨H x, ⟨interior_subset hx.2, (kF x hx.1).mp x.property⟩,
      H.left_inv hx.1⟩
  obtain ⟨V, hV, hzV, hVt, kL⟩ :=
    hemb.kke G hPK hPG z W' hW' mWW mWX
  have h0V : (0 : V3) ∈ V := hGz ▸ hzV
  have himage : (G ∘ j) '' P = f '' Q := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, hvalue y hy⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨H.symm y, ⟨y, hy, rfl⟩, (hvalue y hy).symm⟩
  have b4q : (G '' (j '' K.space ∩ G.source)) ∩ V = (f '' Q) ∩ V := by
    rw [← himage]
    exact kL
  obtain ⟨C, h0C, hCV, hCt, hC, hCi, hC0', hCA, hCS⟩ :=
    afP.riq (by simp)
      hf hinj hf0 h0Q B hB (fun _ hx => hx.2) isOpen_interior nf2
      (fun _ hx => ⟨fun h => h.2, fun h => ⟨interior_subset hx, h⟩⟩)
      A hA iYs hfzero hV h0V b4q
  let F := G.trans C
  have hzF : j z ∈ F.source := by
    refine ⟨hzG, ?_⟩
    change G (j z) ∈ C.source
    rwa [hGz]
  have hFt : F.target = C.target := by
    apply inter_eq_left.mpr
    exact fun x hx => hVt (hCV (C.map_target hx))
  refine ⟨F, hzF, inter_subset_left, hFt.trans hCt, ?_, ?_, ?_, ?_⟩
  · change C (G (j z)) = 0
    rw [hGz, hC0']
  · intro x hx
    exact hCA (G x) hx.2
  · intro x hx
    have hmem : x ∈ j '' K.space ↔ G x ∈ G '' (j '' K.space ∩ G.source) := by
      constructor
      · intro hjx
        exact ⟨x, ⟨hjx, hx.1⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyG⟩, hyx⟩
        exact G.injOn hyG hx.1 hyx ▸ hy
    exact hmem.trans (hCS (G x) hx.2)
  · intro i
    have hc := (aTW V3 _).mp (lV i)
    have yI : k7 (((e i).symm.trans G).trans C)
        (((e i).symm.trans G).trans C).source := hC.comp hc.1
    have yQ : k7 (C.symm.trans (G.symm.trans (e i)))
        (C.symm.trans (G.symm.trans (e i))).source := hc.2.comp hCi
    constructor
    · simpa only [F, OpenPartialHomeomorph.trans_assoc] using yI
    · simpa only [F, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using yQ
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Rims" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem acxf (K : SimplicialComplex ℝ (V1 × V2))
    (hK : K.space = Rims) {a : Finset (V1 × V2)} (ha : a ∈ K.faces) :
    a.card ≤ 2 := by
  classical
  let J := aK2.aSn a7i
  have hJ := aK2.bew a7i
  have hJs : J.space = sphere (0 : V2) 1 :=
    (aK2.a69 a7i).trans
      bD9
  have rgx {b : Finset V2} (hb : b ∈ J.faces) : b.card ≤ 2 := by
    have hint : interior J.space = ∅ := by rw [hJs, interior_sphere']
    simpa only [Module.finrank_fin_fun] using
      J.fsQ hint hb
  have e1N {b : Finset V2} (hb : b ∈ J.faces) :
      Module.finrank ℝ (affineSpan ℝ (b : Set V2)).direction ≤ 1 := by
    have hpos := Finset.card_pos.mpr (J.nonempty_of_mem_faces hb)
    have hcard : b.card = (b.card - 1) + 1 := by omega
    rw [J.bzb hb hcard]
    have hbound := rgx hb
    omega
  let copy (b : Bool) : V2 →ᴬ[ℝ] (V1 × V2) :=
    (ContinuousAffineMap.const ℝ V2 (endpoint b)).prod (ContinuousAffineMap.id ℝ V2)
  let nf1 (b : Bool) (c : Finset V2) : Qj ℝ (V1 × V2) :=
    (affineSpan ℝ (c : Set V2)).map (copy b).toAffineMap
  let pool : Set (Qj ℝ (V1 × V2)) := ⋃ b : Bool, nf1 b '' J.faces
  have dJu : pool.Finite := Set.finite_iUnion fun b => hJ.image (nf1 b)
  let T := dJu.toFinset
  apply K.cLB T (d := 1) ?_ ?_ ha
  · intro L hL
    obtain ⟨b, c, hc, rfl⟩ := mem_iUnion.mp (dJu.mem_toFinset.mp hL)
    change Module.finrank ℝ
      ((affineSpan ℝ (c : Set V2)).map (copy b).toAffineMap).direction ≤ 1
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (e1N hc)
  · intro x hx
    have aLw := hK.subset hx
    obtain ⟨b, hb⟩ := (ehS x.1).mp aLw.1
    obtain ⟨c, hc, hxc⟩ := J.mem_space_iff.mp (hJs.symm.subset aLw.2)
    refine ⟨nf1 b c, dJu.mem_toFinset.mpr
      (mem_iUnion.mpr ⟨b, c, hc, rfl⟩), ?_⟩
    exact ⟨x.2, convexHull_subset_affineSpan (s := (c : Set V2)) hxc,
      Prod.ext hb.symm rfl⟩
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qb U] [Qc ℝ U]
  [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acw7
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    {n : ℕ} (order : Fin n → K.faces) (horder : Function.Bijective order)
    (aeP : ∀ i k, (order k).val ⊂ (order i).val → k < i)
    (zW : ∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces)
    (P : ℕ → SimplicialComplex ℝ V)
    (hP : ∀ k, P k ≤ K ∧
      (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a})
    (hsucc : ∀ i : Fin n, (P (i.val + 1)).space = (P i.val).space ∪
      convexHull ℝ ((order i).val : Set V))
    (boundary : Fin n → Bool)
    (fq : ∀ i, boundary i = true ↔ (order i).val ∈ A.faces)
    (Q : Fin n → Qa t.Carrier V3)
    (B : Fin n → Qa s.Carrier V3)
    (J : Fin n → SimplicialComplex ℝ V3)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ jz V3)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ jz V3)
    (hval : ∀ i z, Q i z = B i (step.projection (step.inclusion z)))
    (hmaps : ∀ i, MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (U : K.faces → Set t.Carrier) (hUQ : ∀ i, U (order i) ⊆ (Q i).source)
    {R wS : Set M} {a3C : Set V}
    (states : ℕ → c5B t K U R wS a3C)
    (motions : ∀ i : Fin n,
      bjO step K (P i.val) (P (i.val + 1)) (states i.val).map
        (Q i) (B i) (J i) U R wS (boundary i))
    (bW0 : ∀ i : Fin n,
      (states (i.val + 1)).map = (motions i).ambient 1 ∘ (states i.val).map)
    (aBd : ∀ i k, i ≤ k → k ≤ n →
      EqOn (states k).map (states i).map (P i).space)
    (hcell : ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
      (convexHull ℝ (a.val : Set V))) :
    ∃ (L : SimplicialComplex ℝ (V × V)) (G : SimplicialComplex ℝ V)
      (H : L.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion ((states n).map z.1)) =
          step.projection (step.inclusion ((states n).map z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ K.space ∧ ∃ y ∈ K.space, x ≠ y ∧
        step.projection (step.inclusion ((states n).map x)) =
          step.projection (step.inclusion ((states n).map y))} ∧
      (∀ a ∈ L.faces, a.card ≤ 2) ∧ (∀ a ∈ G.faces, a.card ≤ 2) ∧
      H.f8 ∧ H.symm.f8 ∧ ∀ z : L.space, (H z : V) = z.val.1 := by
  obtain ⟨T, hT, hcover⟩ := step.acxC hK cwQ A bXi
    order horder aeP zW P hP hsucc boundary fq Q B J hQ hB hval hmaps
    U hUQ states motions bW0 aBd hcell
  obtain ⟨L, G, H, hL, hG, hLs, hGs, hH, hHi, anh⟩ :=
    step.acxB K hK (states n).bnz (states n).embedding
  have b7P : ∀ z ∈ L.space, ∃ A' ∈ T, z ∈ A' := by
    intro z hz
    have h := hLs.subset hz
    exact hcover z h.1 h.2.1 h.2.2.2 h.2.2.1
  have aIs : ∀ a ∈ L.faces, a.card ≤ 2 :=
    fun a ha => L.cLB T hT b7P ha
  let first : V × V →ᴬ[ℝ] V := (ContinuousLinearMap.fst ℝ V V).toContinuousAffineMap
  have fO := (L.wY first).afb hL
  obtain ⟨T', hT', asK⟩ :=
    fO.mXt (C := L.space) Subset.rfl T hT b7P
  have eAH : ∀ x ∈ G.space, ∃ A' ∈ T', x ∈ A' := by
    intro x hx
    obtain ⟨hxK, y, hyK, hne, hxy⟩ := hGs.subset hx
    exact asK x ⟨(x, y), hLs.symm.subset ⟨hxK, hyK, hxy, hne⟩, rfl⟩
  have hGcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
    fun a ha => G.cLB T' hT' eAH ha
  exact ⟨L, G, H, hL, hG, hLs, hGs, aIs, hGcard, hH, hHi, anh⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qb U] [Qc ℝ U]
  [Qb V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.mOU
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qa t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qa s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (cQ : boundary = true ∨ face.card ≤ 2 ∨ old.val.card ≤ 2) :
    {w : V3 | w ∈ motion.coordinates.map 1 '' motion.source.space ∧
      w ∉ motion.bQZ.space ∧ w ∈ (motion.targets old).space}.Finite := by
  obtain ⟨T, hT, hcover⟩ :=
    motion.iQM hK hK₀ n8 hsucc hj hQ cwQ A bXi old hmarked
  have hzero (L : Qj ℝ V3) (hL : L ∈ T) :
      Module.finrank ℝ L.direction = 0 :=
    cQ.elim (hT L hL).2.2.1 (hT L hL).2.2.2
  have hfinite : (⋃ L ∈ (T : Set (Qj ℝ V3)), (L : Set V3)).Finite :=
    T.finite_toSet.biUnion fun L hL => L.q0x (hzero L hL)
  apply hfinite.subset
  intro w hw
  obtain ⟨L, hL, hwL⟩ := hcover w hw.1 hw.2.1 hw.2.2
  exact mem_iUnion₂.mpr ⟨L, hL, hwL⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem mZd
    {V E X : Type*} [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X]
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    {D : Set V} (hPD : ∀ i, (P i).space ⊆ D)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (bSo : D ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (dhq : fF tau iG)
    (cWp : InjOn tau iG) (cEV : MapsTo tau iG K.space)
    (aer : ∀ i z, z ∈ iG →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1)) :
    ∃ c : Bool → P2 → V,
      (∀ i, fF (c i) source ∧ InjOn (c i) source ∧
        MapsTo (c i) source (P (if i then 1 else 0)).space) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      (∀ i p, p ∈ source → f (c i p) = (g (tau (aIu i p)) : X)) ∧
      InjOn (fun z => (g (tau z) : X)) iG ∧
      D ∩ f ⁻¹' ((fun z => (g (tau z) : X)) '' iG) =
        (c false '' source) ∪ (c true '' source) := by
  classical
  obtain ⟨u, hu, hvalue, cpA, yI, hunique⟩ :=
    kk2 C K F H g hH hg hsep P T M
      (fun _ => f) hinj aKo hPL himage hMK
  choose v hv bvh using fun i => (hu i).1
  let index : Bool → Fin 2 := fun i => if i then 1 else 0
  have hdiag (i : Bool) (p : P2) (hp : p ∈ source) :
      tau (aIu i p) ∈ (M (index i)).space := by
    apply (aer (index i) _ (brU i hp)).mpr
    cases i <;> simp [index, aIu]
  let c : Bool → P2 → V := fun i => v (index i) ∘ tau ∘ aIu i
  have hcv (i : Bool) (p : P2) (hp : p ∈ source) :
      c i p = (u (index i) ⟨tau (aIu i p), hdiag i p hp⟩ : V) :=
    (bvh (index i) ⟨tau (aIu i p), hdiag i p hp⟩).symm
  have hcP (i : Bool) : MapsTo (c i) source (P (index i)).space := by
    intro p hp
    rw [hcv i p hp]
    exact ((aKo _).subset (u _ _).property).1
  have ccw (i : Bool) (p : P2) (hp : p ∈ source) :
      f (c i p) = (g (tau (aIu i p)) : X) := by
    rw [hcv i p hp]
    exact hvalue _ _
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hgi : InjOn (fun z => (g (tau z) : X)) iG := by
    intro z hz w hw he
    apply cWp hz hw
    have hh := congrArg F he
    simpa only [hFg _ (cEV hz), hFg _ (cEV hw)] using hh
  have hci (i : Bool) : InjOn (c i) source := by
    intro p hp q hq he
    have hh := congrArg f he
    rw [ccw i p hp, ccw i q hq] at hh
    have hd := hgi (brU i hp)
      (brU i hq) hh
    exact congrArg (fun z : C3 => (z.2, z.1.1)) hd
  refine ⟨c, fun i => ⟨(hv (index i)).comp
    (dhq.comp (rb4 i) (fun p hp => brU i hp))
      (hdiag i), hci i, hcP i⟩, ?_, ccw, hgi, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact disjoint_left.mp hdisj (hcP false hp) (he ▸ hcP true hq)
  · ext x
    constructor
    · rintro ⟨hxD, z, hz, he⟩
      have hxC : f x ∈ C := he ▸ (g (tau z)).property
      have mZe := bSo ⟨hxD, hxC⟩
      have aMW (i : Bool) (hxP : x ∈ (P (index i)).space) : x ∈ c i '' source := by
        have hxT : x ∈ (T (index i)).space := (aKo _).symm.subset ⟨hxP, hxC⟩
        have hFx : F (f x) = tau z := (congrArg F he).symm.trans (hFg _ (cEV hz))
        have hzM : tau z ∈ (M (index i)).space := by
          rw [← hFx, ← himage]
          exact ⟨x, hxT, rfl⟩
        let p : P2 := (z.2, z.1.1)
        have hp : p ∈ source := ⟨hz.2, hz.1.1⟩
        have hd : aIu i p = z := by
          have hs := (aer (index i) z hz).mp hzM
          cases i <;> norm_num [index] at hs <;>
            exact Prod.ext (Prod.ext rfl hs.symm) rfl
        refine ⟨p, hp, ?_⟩
        apply hinj (index i) (hcP i hp) hxP
        rw [ccw i p hp, hd]
        exact he
      rcases mZe with hx0 | hx1
      · exact Or.inl (aMW false hx0)
      · exact Or.inr (aMW true hx1)
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨hPD 0 (hcP false hp), aIu false p,
          brU false hp, (ccw false p hp).symm⟩
      · exact ⟨hPD 1 (hcP true hp), aIu true p,
          brU true hp, (ccw true p hp).symm⟩
theorem mYN
    {V E X ι : Type*} [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    (e : ι → Qa X (Fin 3 → ℝ))
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    {D : Set V} (hPD : ∀ i, (P i).space ⊆ D)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (bSo : D ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (dhq : fF tau iG)
    (cWp : InjOn tau iG) (cEV : MapsTo tau iG K.space)
    (aer : ∀ i z, z ∈ iG →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1))
    (A : Fin 2 → Set V) (alpha : ∀ i, Icc (0 : ℝ) 1 ≃ₜ A i)
    (hAP : ∀ i, A i ⊆ (P i).space)
    (mJ : ∀ i (t : Icc (0 : ℝ) 1), tau ((0, 0), t) = F (f (alpha i t))) :
    ∃ c : Bool → P2 → V,
      (∀ i, fF (c i) source ∧
        Topology.IsEmbedding (fun p : source => c i p) ∧ MapsTo (c i) source D) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      e5 e (fun z => (g (tau z) : X)) iG ∧
      Topology.IsEmbedding (fun z : iG => (g (tau z) : X)) ∧
      (∀ i p, p ∈ source → f (c i p) = (g (tau (aIu i p)) : X)) ∧
      D ∩ f ⁻¹' ((fun z => (g (tau z) : X)) '' iG) =
        (c false '' source) ∪ (c true '' source) ∧
      (∀ i (t : Icc (0 : ℝ) 1), c i (t, 0) = alpha (if i then 1 else 0) t) ∧
      (∀ i, c i '' arm 0 = A (if i then 1 else 0)) ∧
      ∀ (Z : Set X) (Q : Set V),
        (∀ x ∈ D, f x ∈ Z ↔ x ∈ Q) →
        (∀ z ∈ iG, (g (tau z) : X) ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) →
        ∀ i p, p ∈ source → (c i p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) := by
  obtain ⟨c, hc, hcd, hcv, hti, kL⟩ := mZd
    C K F H g hH hg hsep P T M f hinj aKo hPL himage hMK hPD hdisj
      bSo tau dhq cWp cEV aer
  have aar : e5 e (fun z => (g (tau z) : X)) iG := by
    obtain ⟨J, hJ, hJs, hJa⟩ := dhq
    have hm : MapsTo tau J.space K.space := by simpa only [hJs] using cEV
    have hh := abw.afH J hJ
      (show fF tau J.space from ⟨J, hJ, rfl, hJa⟩) hm
    simpa only [hJs, Function.comp_def] using hh
  have hcompact : Qi source := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace source := isCompact_iff_compactSpace.mp hcompact
  let : CompactSpace iG := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hce (i : Bool) : Topology.IsEmbedding (fun p : source => c i p) :=
    ((hc i).1.continuousOn.domRestrict.isClosedEmbedding (fun p q he =>
      Subtype.ext ((hc i).2.1 p.property q.property he))).isEmbedding
  have hte : Topology.IsEmbedding (fun z : iG => (g (tau z) : X)) :=
    (aar.continuousOn.domRestrict.isClosedEmbedding (fun z w he =>
      Subtype.ext (hti z.property w.property he))).isEmbedding
  have hcD (i : Bool) : MapsTo (c i) source D := fun p hp => hPD _ ((hc i).2.2 hp)
  have hcenter (i : Bool) (t : Icc (0 : ℝ) 1) :
      c i (t, 0) = alpha (if i then 1 else 0) t := by
    have hp : ((t : ℝ), (0 : ℝ)) ∈ source := ⟨t.property, by norm_num⟩
    apply hinj (if i then 1 else 0) ((hc i).2.2 hp) (hAP _ (alpha _ t).property)
    rw [hcv i _ hp]
    have hd : aIu i ((t : ℝ), 0) = (((0, 0), (t : ℝ)) : C3) := by
      cases i <;> simp [aIu]
    rw [hd]
    apply hsep _ (g _).property
    have hz : ((0, 0), (t : ℝ)) ∈ iG := ⟨⟨by norm_num, by norm_num⟩, t.property⟩
    have hgF : F (g (tau ((0, 0), t))) = tau ((0, 0), t) := by
      rw [← hH (g _)]
      have he : g (tau ((0, 0), t)) = H.symm ⟨tau ((0, 0), t), cEV hz⟩ :=
        Subtype.ext (hg ⟨tau ((0, 0), t), cEV hz⟩)
      rw [he, H.apply_symm_apply]
    exact hgF.trans (mJ _ t)
  refine ⟨c, fun i => ⟨(hc i).1, hce i, hcD i⟩, hcd, aar, hte, hcv,
    kL, hcenter, ?_, ?_⟩
  · intro i
    ext x
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      change u = 0 at hu
      subst u
      rw [hcenter i ⟨t, ht⟩]
      exact (alpha _ _).property
    · intro hx
      let t := (alpha (if i then 1 else 0)).symm ⟨x, hx⟩
      refine ⟨(t, 0), ⟨t.property, rfl⟩, ?_⟩
      exact (hcenter i t).trans (congrArg Subtype.val ((alpha _).apply_symm_apply ⟨x, hx⟩))
  · intro Z Q hfQ htQ i p hp
    rw [← hfQ _ (hcD i hp), hcv i p hp, htQ _ (brU i hp)]
    rfl
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acp6
    {X ι : Type*} [Qd X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {L d ε : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hε : 0 ≤ ε) (hεd : ε < 2 * d)
    (τ : C3 → X) (hτ : e5 e τ (_root_.dO.aeU L d))
    (abD : ∀ z ∈ _root_.dO.aeU L d, ∀ w ∈ _root_.dO.aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧ (z.2 : Qf (4 * L)) = (w.2 : Qf (4 * L))) :
    ∃ g : P2 → X,
      Topology.IsEmbedding (fun x : m9 L d ↦ g x) ∧
      e5 e g (m9 L d) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        g (aen L (by linarith) ((s : Qf (4 * L)), u)) =
          τ (b3S d ε (s, u))) ∧
      g '' m9 L d = τ '' (b3S d ε '' rectangle (4 * L) d) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (aen L (by linarith) ((s : Qf (4 * L)), -d)) = τ ((-d, d), s) ∧
        g (aen L (by linarith) ((s : Qf (4 * L)), d)) = τ ((d - ε, d), s)) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hmap := acp7 (L := L) hd hε hεd
  have aa9 := acp8 hd hL ε
  have iUT := aa9
  obtain ⟨K, hK, hKs, _⟩ := iUT
  have hφ : e5 e (τ ∘ b3S d ε) (rectangle (4 * L) d) := by
    have hh := hτ.afH K hK (hKs.symm ▸ aa9)
      (fun _ hx ↦ hmap (hKs.subset hx))
    exact hKs ▸ hh
  have j6 (u : Icc (-d) d) :
      τ (b3S d ε (0, u)) = τ (b3S d ε (4 * L, u)) := by
    apply (abD _ (hmap ⟨⟨le_rfl, by positivity⟩, u.property⟩)
      _ (hmap ⟨⟨by positivity, le_rfl⟩, u.property⟩)).mpr
    exact ⟨rfl, by simp only [b3S, AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : Qf (4 * L) × Icc (-d) d → X := fun p ↦
    AddCircle.liftIco (4 * L) 0 (fun s ↦ τ (b3S d ε (s, p.2))) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : Qf (4 * L)), u) = τ (b3S d ε (s, u)) :=
    AddCircle.gak (j6 u) hs
  have hac : Qk a := by
    apply AddCircle.gVx
      (fun p : ℝ × Icc (-d) d ↦ τ (b3S d ε (p.1, p.2)))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p ↦ ⟨p.1.property, p.2.property⟩), j6]
  have hrep (z : Qf (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : Qf (4 * L)) = z :=
    ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ heq
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at heq
    have hh := (abD _ (hmap ⟨hs, u.property⟩) _ (hmap ⟨ht, v.property⟩)).mp heq
    exact Prod.ext hh.2 (Subtype.ext (acp9 hd hεd hh.1))
  obtain ⟨E, g, hE, hg, hgE, dJw, bDG⟩ :=
    _root_.dO.gah lV hd oT (τ ∘ b3S d ε) hφ a ha
  have himage : g '' m9 L d = τ '' (b3S d ε '' rectangle (4 * L) d) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p := E.symm ⟨x, hx⟩
      obtain ⟨s, hs, hz⟩ := hrep p.1
      have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
      refine ⟨b3S d ε (s, p.2), ⟨(s, p.2), ⟨hs, p.2.property⟩, rfl⟩, ?_⟩
      have hv := hgE p
      rw [hp] at hv
      rw [hv]
      exact (ha s hs p.2).symm.trans (congrArg a (Prod.ext hz rfl))
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : Qf (4 * L) × Icc (-d) d := ((p.1 : Qf (4 * L)), ⟨p.2, hp.2⟩)
      exact ⟨E q, (E q).property, (hgE q).trans (ha p.1 hp.1 q.2)⟩
  refine ⟨g, bDG (hac.isClosedEmbedding hai).isEmbedding, hg, dJw, himage, ?_⟩
  intro s hs
  have hm := dJw s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
  have hp := dJw s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
  simpa only [Function.comp_apply, acqa d ε s hd.ne', acqb d ε s hd.ne']
    using And.intro hm hp
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aH2
theorem rzB
    {X ι : Type*} [Qd X]
    {e : ι → Qa X (Fin 3 → ℝ)} {A B : Set X} {y : X}
    (C : aes e A B y false)
    (W : Set X) (hW : IsOpen W) (hyW : y ∈ W) :
    ∃ T : Qa X (Fin 3 → ℝ), y ∈ T.source ∧ T.source ⊆ W ∧
      (∀ i, (e i).symm.trans T ∈ jz (Fin 3 → ℝ)) ∧
      (∀ z ∈ T.source, z ∈ A ↔ T z 0 = 0) ∧
      (∀ z ∈ T.source, z ∈ B ↔ T z 1 = 0) := by
  let Q := C.chart.trans (C.coordinates.trans cVP.toHomeomorph.toOpenPartialHomeomorph)
  let T := Q.restrOpen W hW
  have hsource {z : X} (hz : z ∈ T.source) :
      z ∈ C.chart.source ∧ C.chart z ∈ C.coordinates.source := ⟨hz.1.1,hz.1.2.1⟩
  refine ⟨T,⟨⟨C.a3y,C.bnt,mem_univ _⟩,hyW⟩,
    fun _ hz => hz.2,?_,?_,?_⟩
  · intro i
    apply (amL _).mpr
    have jU := (adV
      cVP.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp
      C.bwO
    have h := jU.comp (C.compatible i).1
    exact h.mono ((e i).symm.trans T).open_source
      (fun z hz => ⟨⟨hz.1,(hsource hz.2).1⟩,(hsource hz.2).2,mem_univ _⟩)
  · intro z hz
    change z ∈ A ↔ (C.coordinates (C.chart z)).2 = 0
    have hh := C.bnu (C.chart z) (hsource hz).2
    rw [C.chart.left_inv (hsource hz).1] at hh
    simpa only [Bool.false_eq_true, false_implies, and_true] using hh
  · intro z hz
    change z ∈ B ↔ (C.coordinates (C.chart z)).1.1 = 0
    have hh := C.bpz (C.chart z) (hsource hz).2
    rw [C.chart.left_inv (hsource hz).1] at hh
    simpa only [Bool.false_eq_true, false_implies, and_true] using hh
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aciO
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} (he : j3 e R)
    (F : Bool → Set X) (hF : ∀ b, F b ⊆ frontier R)
    (aRc : ∀ b, IsOpen ((Subtype.val : frontier R → X) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (f : C(source, R)) (gamma : ∀ b, C(Q2, F b))
    (hpair : ∀ (b : Bool) (u : Q2),
      (f ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩ : X) =
        (gamma b u : X)) :
    ∃ (g : (V1 × V2) → X) (a : C(source, R)),
      e5 e g source ∧ (∀ x : source, g x = (a x : X)) ∧
      ∃ bzi : ∀ b, C(Q2, F b),
        (∀ (b : Bool) (u : Q2), g (endpoint b, u) = (bzi b u : X)) ∧
        ∀ b, Nonempty ((gamma b).Homotopy (bzi b)) := by
  classical
  obtain ⟨K, hK, hKs⟩ := dIE
  let : CompactSpace source := isCompact_iff_compactSpace.mp
    (hKs ▸ K.adC hK)
  let inc (b : Bool) : C(Q2, source) :=
    ⟨fun u => ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  let B : Set source := {x | (x : V1 × V2).1 ∈ sphere (0 : V1) 1}
  have hB : Qi B :=
    (isClosed_sphere.preimage (continuous_fst.comp continuous_subtype_val)).isCompact
  have hBF : MapsTo (fun x : source => (f x : X)) B (F false ∪ F true) := by
    intro x hx
    obtain ⟨b, hb⟩ := (ehS (x : V1 × V2).1).mp hx
    let u : Q2 := ⟨(x : V1 × V2).2, x.property.2⟩
    have aciP : x = inc b u := Subtype.ext (Prod.ext hb rfl)
    rw [aciP]
    change (f (inc b u) : X) ∈ F false ∪ F true
    rw [show (f (inc b u) : X) = (gamma b u : X) from hpair b u]
    cases b
    · exact Or.inl (gamma false u).property
    · exact Or.inr (gamma true u).property
  obtain ⟨g, a, hg, hga, H, hH⟩ := he.q0s
    source ⟨K, hK, hKs⟩ (inc false ajf) f B hB (F false ∪ F true)
    (union_subset (hF false) (hF true))
    ((aRc false).union (aRc true)) hBF
  have hclopen (b : Bool) : IsClopen
      ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b) := by
    let inclusion : C(↥(F false ∪ F true), frontier R) :=
      ContinuousMap.inclusion (union_subset (hF false) (hF true))
    have hopen (b : Bool) : IsOpen
        ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b) :=
      (aRc b).preimage inclusion.continuous
    have hcompl : ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b)ᶜ =
        (Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F (!b) := by
      ext x
      change ((x : X) ∉ F b) ↔ (x : X) ∈ F (!b)
      cases b
      · exact ⟨fun hn ↦ x.property.resolve_left hn,
          fun hx hn ↦ disjoint_left.mp hdis hn hx⟩
      · exact ⟨fun hn ↦ x.property.resolve_right hn,
          fun hx hn ↦ disjoint_left.mp hdis hx hn⟩
    exact ⟨isOpen_compl_iff.mp (hcompl.symm ▸ hopen (!b)), hopen b⟩
  have b8U (b : Bool) (u : Q2) (t : unitInterval) : (H (t, inc b u) : X) ∈ F b := by
    have cW (s : unitInterval) : (H (s, inc b u) : X) ∈ F false ∪ F true :=
      hH s (inc b u) (aOb b)
    let trace : C(unitInterval, ↥(F false ∪ F true)) :=
      ⟨fun s => ⟨H (s, inc b u), cW s⟩,
        (continuous_subtype_val.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
    have hzero : trace 0 ∈ (Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b := by
      change (H (0, inc b u) : X) ∈ F b
      rw [H.apply_zero]
      rw [show (f (inc b u) : X) = (gamma b u : X) from hpair b u]
      exact (gamma b u).property
    have hall := ((hclopen b).preimage trace.continuous).eq_univ ⟨0, hzero⟩
    exact (show t ∈ trace ⁻¹' ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b) from
      hall.symm ▸ mem_univ t)
  have haF (b : Bool) (u : Q2) : (a (inc b u) : X) ∈ F b := by
    simpa only [H.apply_one] using b8U b u 1
  let bzi (b : Bool) : C(Q2, F b) :=
    ⟨fun u => ⟨a (inc b u), haF b u⟩,
      (continuous_subtype_val.comp (a.continuous.comp (inc b).continuous)).subtype_mk _⟩
  refine ⟨g, a, hg, hga, bzi, ?_, ?_⟩
  · intro b u
    exact hga (inc b u)
  · intro b
    refine ⟨{
      toFun := fun z => ⟨H (z.1, inc b z.2), b8U b z.2 z.1⟩
      continuous_toFun := (continuous_subtype_val.comp
        (H.continuous.comp (continuous_fst.prodMk
          ((inc b).continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro u
      apply Subtype.ext
      change (H (0, inc b u) : X) = (gamma b u : X)
      rw [H.apply_zero]
      exact hpair b u
    · intro u
      apply Subtype.ext
      exact congrArg (fun x : R => (x : X)) (H.apply_one (inc b u))
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem ruM
    {X : Type*} [Qd X] {R S₀ S₁ : Set X}
    (hS₀ : S₀ ⊆ frontier R) (hdis : Disjoint S₀ S₁)
    (g : (V1 × V2) → X)
    (kZ : ∀ x : source, g x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (hfalse : ∀ z : Q2, g (endpoint false, z) ∈ S₀)
    (aRU : ∀ z : Q2, g (endpoint true, z) ∈ S₁) :
    g '' source ∩ S₀ = range (fun z : Q2 => g (endpoint false, z)) := by
  apply Subset.antisymm
  · rintro x ⟨⟨y, hy, rfl⟩, hx⟩
    obtain ⟨b, hb⟩ := (ehS y.1).mp
      ((kZ ⟨y, hy⟩).mp (hS₀ hx))
    have hpair : y = (endpoint b, y.2) := Prod.ext hb rfl
    cases b
    · exact ⟨⟨y.2, hy.2⟩, congrArg g hpair.symm⟩
    · exfalso
      apply disjoint_left.mp hdis hx
      rw [hpair]
      exact aRU ⟨y.2, hy.2⟩
  · rintro x ⟨z, rfl⟩
    exact ⟨⟨(endpoint false, z),
      ⟨sphere_subset_closedBall (aOb false), z.property⟩, rfl⟩, hfalse z⟩
theorem acc3
    {X : Type*} [Qd X] {R S₀ S₁ : Set X}
    (hS₀ : S₀ ⊆ frontier R) (hdis : Disjoint S₀ S₁)
    (g : Bool → (V1 × V2) → X)
    (kZ : ∀ b, ∀ x : source,
      g b x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (hfalse : ∀ b (z : Q2), g b (endpoint false, z) ∈ S₀)
    (aRU : ∀ b (z : Q2), g b (endpoint true, z) ∈ S₁) :
    (g false '' source ∩ g true '' source) ∩ S₀ =
      range (fun z : Q2 => g false (endpoint false, z)) ∩
        range (fun z : Q2 => g true (endpoint false, z)) := by
  rw [← ruM hS₀ hdis (g false)
    (kZ false) (hfalse false) (aRU false),
    ← ruM hS₀ hdis (g true)
      (kZ true) (hfalse true) (aRU true)]
  ext x
  simp only [mem_inter_iff]
  tauto
theorem acc4
    {C X : Type*} [Qd C] [Qd X] {R S₀ S₁ : Set X}
    (hS₀ : S₀ ⊆ frontier R) (hdis : Disjoint S₀ S₁)
    (h : (C × C) ≃ₜ S₀) (q : Bool → Q2 ≃ₜ C) (a : C)
    (g : Bool → (V1 × V2) → X)
    (kZ : ∀ b, ∀ x : source,
      g b x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1)
    (hfalse : ∀ z : Q2, g false (endpoint false, z) = (h (q false z, a) : X))
    (aRU : ∀ z : Q2, g true (endpoint false, z) = (h (a, q true z) : X))
    (abZ : ∀ b (z : Q2), g b (endpoint true, z) ∈ S₁) :
    (g false '' source ∩ g true '' source) ∩ S₀ = {(h (a, a) : X)} := by
  have hmarked (b : Bool) (z : Q2) : g b (endpoint false, z) ∈ S₀ := by
    cases b
    · rw [hfalse]
      exact (h _).property
    · rw [aRU]
      exact (h _).property
  rw [acc3 hS₀ hdis g kZ hmarked abZ]
  exact (ruK h q a
    (fun b z => g b (endpoint false, z)) hfalse aRU).1
end PoincareMT.aY.dO.afx
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
private theorem ruw
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    [Fintype K.vertices] (hconn : IsConnected K.space) {n : ℕ}
    (hbound : Module.finrank (ZMod 2)
      (LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex).dualMap) ≤ n) :
    K.aiu ≤ 1 + (n : ℤ) := by
  classical
  let A := K.lJ.toPreAbstractSimplicialComplex
  change Module.finrank (ZMod 2) (LinearMap.ker (ak5 A).dualMap) ≤ n at hbound
  have r7 := K.bns hK hconn
  have h0 := (apR A).finrank_range_add_finrank_ker
  rw [K.lJ.f9e r7, Module.finrank_pi] at h0
  have h1 := (apR A).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    Module.finrank_pi] at h1
  have h2 := (ak5 A).dualMap.finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq, Module.finrank_pi] at h2
  have hTZ : LinearMap.range (ak5 A).dualMap ≤
      LinearMap.ker (apR A).dualMap := by
    rintro _ ⟨c, rfl⟩
    apply LinearMap.ext
    intro f
    change c (ak5 A (apR A f)) = 0
    rw [dgW, map_zero]
  have hle := Submodule.finrank_mono hTZ
  rw [K.dut]
  change (Nat.card K.vertices : ℤ) - Nat.card (Edge A) + Nat.card (Triangle A) ≤ _
  simp only [Nat.card_eq_fintype_card]
  omega
theorem acb9
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard ≤ 2)
    (fq : ∃ s ∈ K.faces, s.card = 2 ∧
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 1) :
    K.aiu ≤ 1 := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let A := K.lJ.toPreAbstractSimplicialComplex
  have htri := K.eCE
    (K.eCF hK
      (fun s hs => by
        obtain ⟨t, ht, htc, hst⟩ := hpure s hs
        exact ⟨t, ht, hst, htc⟩)
      hconn (fun v hv => by simpa only [K.aYo] using abz v hv))
  have hle (e : Edge A) : (azV A e).card ≤ 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have hone : ∃ e : Edge A, (azV A e).card = 1 := by
    obtain ⟨s, hs, hsc, hc⟩ := fq
    let eg : Edge K.toPreAbstractSimplicialComplex := ⟨s, hs, hsc⟩
    let ev : Edge A := (K.aFD 2).symm eg
    refine ⟨ev, ?_⟩
    rw [K.cwO]
    change {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧
      ((K.aFD 2).symm eg).val.map (Function.Embedding.subtype _) ⊆ t}.ncard = 1
    rw [K.bQX]
    exact hc
  have htop := mVO A hle htri.preconnected hone
  simpa using K.ruw hK hconn (n := 0) htop.le
theorem accc
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hconn : IsConnected K.space)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      let n := {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard
      n = 1 ∨ n = 2) :
    ∃ r : ℕ, K.aiu = 2 - (r : ℤ) ∧
      ((∃ s ∈ K.faces, s.card = 2 ∧
        {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 1) → 0 < r) ∧
      (r = 0 → ∃ H : K.space ≃ₜ frontier (aoI.aqr 1), H.f8) := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let B : Prop := ∃ s ∈ K.faces, s.card = 2 ∧
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 1
  have hone (hB : B) : K.aiu ≤ 1 :=
    K.acb9 hK hpure hconn abz
      (fun s hs hsc => by rcases k9 s hs hsc with h | h <;> omega) hB
  have htwo (hB : ¬ B) (s : Finset E) (hs : s ∈ K.faces) (hsc : s.card = 2) :
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 :=
    (k9 s hs hsc).resolve_left (fun h => hB ⟨s, hs, hsc, h⟩)
  have hcount : K.aiu ≤ 2 := by
    by_cases hB : B
    · exact (hone hB).trans (by norm_num)
    · let A := K.lJ.toPreAbstractSimplicialComplex
      have htri := K.eCE
        (K.eCF hK
          (fun s hs => by
            obtain ⟨t, ht, htc, hst⟩ := hpure s hs
            exact ⟨t, ht, hst, htc⟩)
          hconn (fun v hv => by simpa only [K.aYo] using abz v hv))
      have htop := kjT A (fun e => by
        rw [K.cwO]
        exact htwo hB _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)) htri
      simpa using K.ruw hK hconn (n := 1) htop.le
  let r := (2 - K.aiu).toNat
  have hr : (r : ℤ) = 2 - K.aiu := Int.toNat_of_nonneg (by omega)
  refine ⟨r, by omega, ?_, ?_⟩
  · intro hB
    have := hone hB
    omega
  · intro hz
    have hc : K.aiu = 2 := by omega
    have hB : ¬ B := by intro h; have := hone h; omega
    exact K.iTJ hK hpure (htwo hB) abz hconn hc
theorem accd
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ v ∈ K.vertices, IsConnected (K.link v).space)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      let n := {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard
      n = 1 ∨ n = 2) :
    ∃ r : K.lJ.pZ.ConnectedComponent → ℕ, ∀ C,
      (K.abX C).aiu = 2 - (r C : ℤ) ∧
      ((∃ s ∈ (K.abX C).faces, s.card = 2 ∧
        {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 1) → 0 < r C) ∧
      (r C = 0 → ∃ H : (K.abX C).space ≃ₜ
        frontier (aoI.aqr 1), H.f8) := by
  classical
  have hex (C : K.lJ.pZ.ConnectedComponent) :=
    (K.abX C).accc
      (hK.subset (K.aqj C)) (by
        intro s hs
        obtain ⟨t, ht, htc, hst⟩ := hpure s hs.1
        exact ⟨t, K.cc8 C hs ht hst, htc, hst⟩)
      (K.bD4 C).isConnected (by
        intro v hv
        rw [← SimplicialComplex.aYo,
          K.cVQ C hv, SimplicialComplex.aYo]
        exact abz v (K.aqj C hv)) (by
        intro s hs hsc
        rw [K.cEA C hs 3]
        exact k9 s hs.1 hsc)
  choose r hr fq aaW using hex
  refine ⟨r, fun C => ⟨hr C, ?_, aaW C⟩⟩
  rintro ⟨s, hs, hsc, hc⟩
  apply fq C
  refine ⟨s, hs, hsc, ?_⟩
  rwa [K.cEA C hs 3]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.rhJ
    {s : Set E} {T : Set F} {e : s ≃ₜ frontier T} (he : e.f8)
    (hT : Qi T) (bun : Convex ℝ T) (bqc : (interior T).Nonempty)
    (ci4 : Module.finrank ℝ F = 3) (ciK : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : Qi C) (a3t : Convex ℝ C) (hKC : K.space = C)
    {p : E} (hpC : p ∈ interior C) (hps : p ∈ s)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hpA : A p = 0)
    (hmin : ∀ x ∈ s, 0 ≤ A x) (hzero : s ∩ {x | A x = 0} = {p})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Ioo (0 : ℝ) ε, ∃ d : Set E,
      c8 (ℝ × ℝ) d (s ∩ {x | A x = β}) ∧
      (∀ x ∈ d, A x = β) ∧ d ∩ s = s ∩ {x | A x = β} ∧
      c8 ((ℝ × ℝ) × ℝ) (convexJoin ℝ {p} d)
        (d ∪ (s ∩ {x | A x ≤ β})) ∧
      convexJoin ℝ {p} d ∩ s = s ∩ {x | A x ≤ β} ∧
      convexJoin ℝ {p} d ⊆ {x | A x ∈ Icc 0 β} ∧
      d ⊆ interior C ∧ convexJoin ℝ {p} d ⊆ interior C ∧
      c8 ((ℝ × ℝ) × ℝ)
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ interior (convexJoin ℝ {p} d) ×ˢ {1})
        ((d ∪ (s ∩ {x | A x ≤ β})) ×ˢ {(1 : ℝ)}) := by
  classical
  let τ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hτp : τ p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have eaJ : τ.symm 0 = p := by rw [← hτp, τ.symm_apply_apply]
  have ju (x : E) : A.linear (τ x) = A x := by
    have h := A.linearMap_vsub x p
    change A.linear (x - p) = A x - A p at h
    rw [hpA, sub_zero] at h
    change A.linear (-p + x) = A x
    simpa only [sub_eq_add_neg, add_comm] using h
  let s' := τ '' s
  let C' := τ '' C
  let e' : s' ≃ₜ frontier T := (τ.toHomeomorph.image s).symm.trans e
  have he' : e'.f8 := by
    obtain ⟨f, hf, hfe⟩ := he
    refine ⟨f ∘ τ.symm, hf.b72 τ.symm, ?_⟩
    intro x
    exact hfe ((τ.toHomeomorph.image s).symm x)
  let hτK := K.wY τ.toContinuousAffineMap
  let J := hτK.afc τ.injective.injOn
  have hJ : J.faces.Finite := hτK.apx τ.injective.injOn hK
  have hJC : J.space = C' := by
    rw [hτK.akX τ.injective.injOn, hKC]
    rfl
  have hC' : Qi C' := hC.image τ.continuous
  have abRu : Convex ℝ C' := a3t.affine_image τ.toAffineEquiv.toAffineMap
  have hC'0 : (0 : E) ∈ interior C' := by
    exact (τ.toHomeomorph.image_interior C).subset ⟨p, hpC, hτp⟩
  have h0s' : (0 : E) ∈ s' := ⟨p, hps, hτp⟩
  have hmin' : ∀ x ∈ s', 0 ≤ A.linear x := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ju]
    exact hmin x hx
  have adi (U : Set ℝ) :
      τ '' (s ∩ A ⁻¹' U) = s' ∩ A.linear ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      change A.linear (τ x) ∈ U
      rw [ju]
      exact hx.2
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change A x ∈ U
      rw [← ju]
      exact hy
  have hzero' : s' ∩ {x | A.linear x = 0} = {0} := by
    have hsec : τ '' (s ∩ {x | A x = 0}) = s' ∩ {x | A.linear x = 0} :=
      adi {0}
    rw [← hsec, hzero, image_singleton, hτp]
  have wL (U : Set E) : τ.symm '' (τ '' U) = U := by
    rw [image_image]
    simp only [τ.symm_apply_apply, image_id']
  have rmA (U : Set ℝ) :
      τ.symm '' (s' ∩ A.linear ⁻¹' U) = s ∩ A ⁻¹' U := by
    rw [← adi U, wL]
  have rmB : τ.symm '' C' = C := wL C
  have rmC : τ.symm '' interior C' = interior C :=
    (τ.symm.toHomeomorph.image_interior C').trans (congrArg interior rmB)
  obtain ⟨β, hβ, d', hd', abRx, abRy, bkM, bcj, dyr, hd'C,
      abRA, mEU⟩ :=
    he'.abO7 hT bun bqc ci4 ciK
      J hJ hC' abRu hJC hC'0 h0s' A.linear hA hmin' hzero' hε
  let d := τ.symm '' d'
  have rmD : τ.symm '' (s' ∩ {x | A.linear x = β}) = s ∩ {x | A x = β} :=
    rmA {β}
  have rmE : τ.symm '' (s' ∩ {x | A.linear x ≤ β}) = s ∩ {x | A x ≤ β} :=
    rmA (Iic β)
  have iZj : τ.symm '' convexJoin ℝ {0} d' = convexJoin ℝ {p} d := by
    change τ.symm.toAffineEquiv.toAffineMap '' convexJoin ℝ {0} d' = _
    rw [AffineMap.gQU, image_singleton]
    change convexJoin ℝ {τ.symm 0} d = convexJoin ℝ {p} d
    rw [eaJ]
  have rmF : τ.symm '' (d' ∪ (s' ∩ {x | A.linear x ≤ β})) =
      d ∪ (s ∩ {x | A x ≤ β}) := by
    rw [image_union, rmE]
  have hd := hd'.affine_image τ.symm.toContinuousAffineMap τ.symm.injective.injOn
  change c8 (ℝ × ℝ) d (τ.symm '' (s' ∩ {x | A.linear x = β})) at hd
  rw [rmD] at hd
  have aiW : ∀ x ∈ d, A x = β := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← ju, τ.apply_symm_apply]
    exact abRx x hx
  have cnE : d ∩ s = s ∩ {x | A x = β} := by
    have h := congrArg (fun U : Set E => τ.symm '' U) abRy
    rw [image_inter τ.symm.injective, wL s, rmD] at h
    exact h
  have hball := bkM.affine_image τ.symm.toContinuousAffineMap τ.symm.injective.injOn
  change c8 ((ℝ × ℝ) × ℝ) (τ.symm '' convexJoin ℝ {0} d')
    (τ.symm '' (d' ∪ (s' ∩ {x | A.linear x ≤ β}))) at hball
  rw [iZj, rmF] at hball
  have kS : convexJoin ℝ {p} d ∩ s = s ∩ {x | A x ≤ β} := by
    have h := congrArg (fun U : Set E => τ.symm '' U) bcj
    rw [image_inter τ.symm.injective, iZj, wL s, rmE] at h
    exact h
  have sW : convexJoin ℝ {p} d ⊆ {x | A x ∈ Icc 0 β} := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := iZj.symm.subset hy
    change A (τ.symm x) ∈ Icc 0 β
    rw [← ju, τ.apply_symm_apply]
    exact dyr hx
  have hdC : d ⊆ interior C := by
    rw [← rmC]
    exact image_mono hd'C
  have m4g : convexJoin ℝ {p} d ⊆ interior C := by
    rw [← iZj, ← rmC]
    exact image_mono abRA
  have ayC := mEU.rmG τ.symm
  rw [rmB, iZj, rmF] at ayC
  exact ⟨β, hβ, d, hd, aiW, cnE, hball, kS, sW, hdC, m4g,
    ayC⟩
end Homeomorph
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
theorem abGh {E : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) {S : Set E}
    (b : Cube ≃ₜ S) (hb : b.f8) (z : Cube)
    (H : Qa V2 V2) (hzH : (z : V2) ∈ H.source)
    (hHz : H z = 0)
    (hHi : k7 H.symm H.target)
    (B : V2 →ₗ[ℝ] ℝ) (hB : B ≠ 0)
    (kF : ∀ x ∈ H.source, x ∈ Cube ↔ 0 ≤ B (H x))
    (fq : ∀ x ∈ H.source, x ∈ sphere (0 : V2) 1 ↔ B (H x) = 0)
    (G : Qa E E) (hzG : (b z : E) ∈ G.source)
    (hGz : G (b z) = 0)
    (hG : k7 G G.source)
    (hGi : k7 G.symm G.target)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (mo : ∀ x : Cube, (b x : E) ∈ G.source → 0 ≤ A (G (b x)))
    (hzero : ∀ x : Cube, (b x : E) ∈ G.source →
      (A (G (b x)) = 0 ↔ (x : V2) ∈ sphere (0 : V2) 1)) :
    ∃ K : Qa E ((ℝ × ℝ) × ℝ),
      (b z : E) ∈ K.source ∧ K.source ⊆ G.source ∧
      K.target = interior (alF.box 1) ∧
      k7 K K.source ∧
      k7 K.symm K.target ∧ K (b z) = 0 ∧
      (∀ x ∈ K.source, 0 ≤ A (G x) ↔ 0 ≤ (K x).1.1) ∧
      ∀ x ∈ K.source, x ∈ S ↔ 0 ≤ (K x).1.1 ∧ (K x).2 = 0 := by
  classical
  obtain ⟨u, hu, hbu⟩ := hb
  obtain ⟨v, T, hT, abGO, hv, hvu⟩ := hu.dYf
  have hvb (x : Cube) : v x = (b x : E) := (hvu x.property).trans (hbu x).symm
  let P := T ∩ v ⁻¹' G.source
  have hP : IsOpen P := hv.continuousOn.isOpen_inter_preimage hT G.open_source
  have hzP : (z : V2) ∈ P := ⟨abGO z.property, by
    change v z ∈ G.source
    rw [hvb]
    exact hzG⟩
  let W := H.target ∩ H.symm ⁻¹' P
  have hW : IsOpen W := H.isOpen_inter_preimage_symm hP
  have iYB : H.symm 0 = (z : V2) :=
    (congrArg H.symm hHz.symm).trans (H.left_inv hzH)
  have h0W : (0 : V2) ∈ W := by
    refine ⟨hHz ▸ H.map_source hzH, ?_⟩
    change H.symm 0 ∈ P
    rwa [iYB]
  let f : V2 → E := fun x => G (v (H.symm x))
  have hbase : k7 (v ∘ H.symm) W :=
    (hv.mono hP inter_subset_left).comp hHi
  have bmT : k7 f W :=
    (hG.comp hbase).mono hW (fun x hx => ⟨hx, hx.2.2⟩)
  obtain ⟨C, L, _, hC, _, h0C, hCW, _, hrep, _, _⟩ :=
    hW.knq h0W (ContinuousLinearEquiv.refl ℝ V2)
  let Q := C ∩ {x | 0 ≤ B x}
  have bGq : Qi Q := hC.inter_right
    (isClosed_le continuous_const B.continuous_of_finiteDimensional)
  let forms : Finset (V2 →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (L i).toAffineMap - AffineMap.const ℝ V2 1)
  have cmr : C = {x | ∀ a ∈ forms, a x ≤ 0} := by
    rw [hrep]
    ext x
    simp only [forms, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_sub,
      Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply, sub_nonpos]
  have iYC : Q = {x | ∀ a ∈ insert (-B.toAffineMap) forms, a x ≤ 0} := by
    ext x
    simp only [Q, mem_inter_iff, cmr, mem_ofPred_eq, Finset.mem_insert,
      forall_eq_or_imp]
    change ((∀ a ∈ forms, a x ≤ 0) ∧ 0 ≤ B x) ↔
      (-B x ≤ 0 ∧ ∀ a ∈ forms, a x ≤ 0)
    rw [neg_nonpos, and_comm]
  obtain ⟨J, hJ, hJQ⟩ := bGq.b3f _ iYC
  have hQW : Q ⊆ W := fun _ hx => hCW hx.1
  have hf : fF f Q := by
    rw [← hJQ]
    exact bmT.afb J hJ (hJQ.subset.trans hQW)
  have yQ (x : V2) (hx : x ∈ Q) : H.symm x ∈ Cube := by
    apply (kF (H.symm x) (H.map_target (hQW hx).1)).mpr
    rw [H.right_inv (hQW hx).1]
    exact hx.2
  have hvalue (x : V2) (hx : x ∈ Q) :
      f x = G (b ⟨H.symm x, yQ x hx⟩) := by
    change G (v (H.symm x)) = _
    rw [hvb ⟨H.symm x, yQ x hx⟩]
  have htarget (x : V2) (hx : x ∈ Q) :
      (b ⟨H.symm x, yQ x hx⟩ : E) ∈ G.source := by
    rw [← hvb]
    exact (hQW hx).2.2
  have hinj : InjOn f Q := by
    intro x hx y hy hxy
    have fxB : v (H.symm x) = v (H.symm y) :=
      G.injOn (hQW hx).2.2 (hQW hy).2.2 hxy
    rw [hvb ⟨H.symm x, yQ x hx⟩, hvb ⟨H.symm y, yQ y hy⟩] at fxB
    have hi := congrArg Subtype.val (b.injective (Subtype.ext fxB))
    have hh := congrArg H hi
    simpa only [H.right_inv (hQW hx).1, H.right_inv (hQW hy).1] using hh
  have hf0 : f 0 = 0 := by
    change G (v (H.symm 0)) = 0
    rw [iYB, hvb z, hGz]
  have h0Q : (0 : V2) ∈ Q := ⟨interior_subset h0C, by
    change 0 ≤ B (0 : V2)
    rw [map_zero]⟩
  have iYs (x : V2) (hx : x ∈ Q) : 0 ≤ A (f x) := by
    rw [hvalue x hx]
    exact mo _ (htarget x hx)
  have hfzero (x : V2) (hx : x ∈ Q) : A (f x) = 0 ↔ B x = 0 := by
    rw [hvalue x hx, hzero _ (htarget x hx),
      fq (H.symm x) (H.map_target (hQW hx).1), H.right_inv (hQW hx).1]
  let O := H.source ∩ H ⁻¹' interior C
  have hO : IsOpen O := H.isOpen_inter_preimage isOpen_interior
  have hzO : (z : V2) ∈ O := ⟨hzH, by
    change H z ∈ interior C
    rw [hHz]
    exact h0C⟩
  let Db : Set S := b.symm ⁻¹' ((Subtype.val : Cube → V2) ⁻¹' O)
  have hDb : IsOpen Db := (hO.preimage continuous_subtype_val).preimage b.symm.continuous
  obtain ⟨V0, hV0, riS⟩ := isOpen_induced_iff.mp hDb
  have eOY : (b z : E) ∈ V0 := by
    change b z ∈ (Subtype.val : S → E) ⁻¹' V0
    rw [riS]
    change (b.symm (b z) : V2) ∈ O
    rw [b.symm_apply_apply]
    exact hzO
  let V := G.target ∩ G.symm ⁻¹' V0
  have hV : IsOpen V := G.isOpen_inter_preimage_symm hV0
  have h0V : (0 : E) ∈ V := by
    refine ⟨hGz ▸ G.map_source hzG, ?_⟩
    change G.symm 0 ∈ V0
    rw [← hGz, G.left_inv hzG]
    exact eOY
  let S' := G '' (S ∩ G.source)
  have kL : S' ∩ V = (f '' Q) ∩ V := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxV⟩
      have mVm : y ∈ V0 := by
        have h := hxV.2
        change G.symm (G y) ∈ V0 at h
        rwa [G.left_inv hy.2] at h
      let t : Cube := b.symm ⟨y, hy.1⟩
      have htO : (t : V2) ∈ O := by
        have ht : (⟨y, hy.1⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' V0 := mVm
        rwa [riS] at ht
      have htQ : H t ∈ Q := ⟨interior_subset htO.2, (kF t htO.1).mp t.property⟩
      refine ⟨⟨H t, htQ, ?_⟩, hxV⟩
      change G (v (H.symm (H t))) = G y
      rw [H.left_inv htO.1, hvb t]
      exact congrArg G (congrArg Subtype.val (b.apply_symm_apply ⟨y, hy.1⟩))
    · rintro ⟨⟨y, hy, rfl⟩, hxV⟩
      refine ⟨?_, hxV⟩
      exact ⟨b ⟨H.symm y, yQ y hy⟩,
        ⟨(b ⟨H.symm y, yQ y hy⟩).property, htarget y hy⟩, (hvalue y hy).symm⟩
  obtain ⟨K, h0K, hKV, hKt, hK, hKi, hK0, hKA, hKS⟩ :=
    riq hdim hf hinj hf0 h0Q B hB
      (fun _ hx => hx.2) isOpen_interior h0C
      (fun _ hx => ⟨fun h => h.2, fun h => ⟨interior_subset hx, h⟩⟩)
      A hA iYs hfzero hV h0V kL
  let F := G.trans K
  have hFs : (b z : E) ∈ F.source := ⟨hzG, by
    change G (b z) ∈ K.source
    rw [hGz]
    exact h0K⟩
  have hFt : F.target = K.target := by
    apply inter_eq_left.mpr
    intro x hx
    exact (hKV (K.map_target hx)).1
  refine ⟨F, hFs, inter_subset_left, hFt.trans hKt, hK.comp hG,
    hGi.comp hKi, ?_, ?_, ?_⟩
  · change K (G (b z)) = 0
    rw [hGz, hK0]
  · intro x hx
    exact hKA (G x) hx.2
  · intro x hx
    have hmem : x ∈ S ↔ G x ∈ S' := by
      constructor
      · intro hs
        exact ⟨x, ⟨hs, hx.1⟩, rfl⟩
      · rintro ⟨y, hy, heq⟩
        exact G.injOn hy.2 hx.1 heq ▸ hy.1
    exact hmem.trans (hKS (G x) hx.2)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qb E] [Qc ℝ E]
  [Qh E] {R D : Set E} {b : Cube ≃ₜ D}
structure cdk
    (T : aqk R D b) (c : E ≃ᴬ[ℝ] V) where
  labels : cjl T c
  agreement : ∀ s ∈ T.disk.faces, ∀ p q : T.disk.vertices,
    (p : E) ∈ s → (q : E) ∈ s →
      T.ad3 s ∩ {x | 0 ≤ labels.height p x} =
        T.ad3 s ∩ {x | 0 ≤ labels.height q x}
theorem aqk.abGE
    [FiniteDimensional ℝ E] (T : aqk R D b)
    (hb : b.f8)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (c : E ≃ᴬ[ℝ] V) : Nonempty (cdk T c) := by
  obtain ⟨O⟩ := T.abFe hb c
  refine ⟨⟨O, ?_⟩⟩
  intro s hs p q hps hqs
  have hbound := T.cE2 hs
  have hpos := Finset.card_pos.mpr (T.disk.nonempty_of_mem_faces hs)
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with hcard | hcard | hcard
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hp : (p : E) = x := by simpa only [hx, Finset.mem_singleton] using hps
    have hq : (q : E) = x := by simpa only [hx, Finset.mem_singleton] using hqs
    have hpq : p = q := Subtype.ext (hp.trans hq.symm)
    rw [hpq]
  · exact O.abE4 kZ p q hs hcard hps hqs
  · exact O.abGF p q hs hcard hps hqs
variable {T : aqk R D b} {c : E ≃ᴬ[ℝ] V}
theorem cdk.gW3
    (C : cdk T c) {s : Finset E}
    (hs : s ∈ T.disk.faces) (p q : T.disk.vertices)
    (hps : (p : E) ∈ s) (hqs : (q : E) ∈ s) :
    T.ad3 s ∩ {x | C.labels.height p x ≤ 0} =
      T.ad3 s ∩ {x | C.labels.height q x ≤ 0} := by
  have h := C.agreement s hs p q hps hqs
  have hpS := T.ei2 p hps
  have hqS := T.ei2 q hqs
  apply Subset.antisymm
  · intro x hx
    refine ⟨hx.1, ?_⟩
    by_contra hn
    have hqpos : 0 < C.labels.height q x := lt_of_not_ge hn
    have hpzero : C.labels.height p x = 0 :=
      le_antisymm hx.2 (h.symm.subset ⟨hx.1, hqpos.le⟩).2
    have hxD := (C.labels.height_eq_zero_iff p (hpS hx.1) hx.1.2).mp hpzero
    exact (ne_of_gt hqpos) ((C.labels.height_eq_zero_iff q (hqS hx.1) hx.1.2).mpr hxD)
  · intro x hx
    refine ⟨hx.1, ?_⟩
    by_contra hn
    have hppos : 0 < C.labels.height p x := lt_of_not_ge hn
    have ajO : C.labels.height q x = 0 :=
      le_antisymm hx.2 (h.subset ⟨hx.1, hppos.le⟩).2
    have hxD := (C.labels.height_eq_zero_iff q (hqS hx.1) hx.1.2).mp ajO
    exact (ne_of_gt hppos) ((C.labels.height_eq_zero_iff p (hpS hx.1) hx.1.2).mpr hxD)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  {R D : Set E} {b : Cube ≃ₜ D}
omit [FiniteDimensional ℝ E] in
theorem aqk.gbs
    (T : aqk R D b) (p : T.disk.vertices)
    (w : ℝ) (hw : w ≠ 0) :
    ∃ (boundary : Bool) (g : E → V),
      (T.aiQ p).n9 g ∧ InjOn g (T.aiQ p).space ∧
      g p = 0 ∧ (0 : V) ∈ interior (g '' (T.aiQ p).space) ∧
      (∀ x, (g x).2 = w * ((T.aB3 p).chart x).2) ∧
      (∀ x ∈ (T.aiQ p).space,
        x ∈ R ↔ (boundary = true → 0 ≤ (g x).1.1)) ∧
      (∀ x ∈ (T.aiQ p).space,
        x ∈ D ↔ (boundary = true → 0 ≤ (g x).1.1) ∧ (g x).2 = 0) ∧
      ∀ x ∈ (T.aiQ p).space,
        x ∈ frontier R ↔ boundary = true ∧ (g x).1.1 = 0 := by
  classical
  let N := T.aiQ p
  let H := (T.aB3 p).chart
  obtain ⟨_, hpN, _, hNS, f, hf, hfi, hfp, hint, zF⟩ :=
    T.dhH p
  have hpH : (p : E) ∈ H.source := hNS (N.vertices_subset_space hpN)
  have hpD : (p : E) ∈ D := T.beI.subset
    (T.disk.vertices_subset_space p.property)
  have hpzero : (H p).2 = 0 := by
    rcases (T.aB3 p).model with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact (hd p hpH).mp hpD
    · exact ((hd p hpH).mp hpD).2
  let S : V ≃L[ℝ] V :=
    ((LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ w hw)).toContinuousLinearEquiv
  let g : E → V := fun x => S (f x)
  have hg : N.n9 g := hf.postcomp S.toContinuousLinearMap.toContinuousAffineMap
  have hgi : InjOn g N.space := by
    intro x hx y hy he
    exact hfi hx hy (S.injective he)
  have hgp : g p = 0 := by simp only [g, hfp, map_zero]
  have hgint : (0 : V) ∈ interior (g '' N.space) := by
    have hopen : IsOpen (S '' interior (f '' N.space)) :=
      S.toHomeomorph.isOpenMap _ isOpen_interior
    have hsub : S '' interior (f '' N.space) ⊆ g '' N.space := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      exact ⟨x, hx, rfl⟩
    exact interior_maximal hsub hopen ⟨0, hint, S.map_zero⟩
  have hnormal (x : E) : (g x).2 = w * (H x).2 := by
    change w * (f x).2 = w * (H x).2
    rw [zF]
    change w * ((H x).2 - (H p).2) = w * (H x).2
    rw [hpzero, sub_zero]
  have dAZ (x : E) : (g x).2 = 0 ↔ (H x).2 = 0 := by
    rw [hnormal]
    exact mul_eq_zero.trans (or_iff_right hw)
  have fO (x : E) : (g x).1.1 = (H x).1.1 - (H p).1.1 := by
    change (f x).1.1 = _
    rw [zF]
    rfl
  by_cases hpF : (p : E) ∈ frontier R
  · have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨kF, _⟩
      · exact False.elim (hpF.2 (lU hpH))
      · exact kF
    have aj9 : ∀ x ∈ H.source, x ∈ D ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
      rcases (T.aB3 p).model with ⟨lU, _⟩ | ⟨_, aj9⟩
      · exact False.elim (hpF.2 (lU hpH))
      · exact aj9
    let ell : V →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : V →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have cW := H.aN7 ell.toContinuousAffineMap hell kF
    have erZ : (H p).1.1 = 0 := (cW.apply_mem_iff hpH).mpr hpF
    have a1l (x : E) : (g x).1.1 = (H x).1.1 := by
      rw [fO, erZ, sub_zero]
    refine ⟨true, g, hg, hgi, hgp, hgint, hnormal, ?_, ?_, ?_⟩
    · intro x hx
      simpa only [true_implies, a1l] using kF x (hNS hx)
    · intro x hx
      simpa only [true_implies, a1l, dAZ] using aj9 x (hNS hx)
    · intro x hx
      have h := (cW.apply_mem_iff (hNS hx)).symm
      change x ∈ frontier R ↔ (H x).1.1 = 0 at h
      simpa only [true_and, a1l] using h
  · have bYT : N.space ⊆ interior R := T.m3I p hpF
    have hNR : N.space ⊆ R := bYT.trans interior_subset
    have iYr (x : E) (hx : x ∈ N.space) : x ∈ D ↔ (H x).2 = 0 := by
      rcases (T.aB3 p).model with ⟨_, hd⟩ | ⟨hr, hd⟩
      · exact hd x (hNS hx)
      · have hR := (hr x (hNS hx)).mp (hNR hx)
        simpa only [hR, true_and] using hd x (hNS hx)
    refine ⟨false, g, hg, hgi, hgp, hgint, hnormal, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Bool.false_eq_true, false_implies, iff_true]
      exact hNR hx
    · intro x hx
      simpa only [Bool.false_eq_true, false_implies, true_and, dAZ]
        using iYr x hx
    · intro x hx
      simp only [Bool.false_eq_true, false_and, iff_false]
      exact fun hF => hF.2 (bYT hx)
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abEu
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite)
    (hA : InjOn A K.vertices)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    ∃ W : aIv E,
      W.carrier = K.space ∧ W.height = A ∧
      Function.support W.aDx ⊆ A '' K.vertices ∧
      (A '' K.vertices).Finite ∧
      (∀ x ∈ W.carrier, A x ∉ A '' K.vertices →
        x ∈ closure (W.carrier ∩ {y | A y < A x}) ∧
          x ∈ closure (W.carrier ∩ {y | A x < A y})) ∧
      W.bRc ∧ W.bwY := by
  obtain ⟨W, hWK, hWA, hsupport, hfinite, ajv, ajQ⟩ :=
    K.abEv A hK hA hpure k9
  refine ⟨W, hWK, hWA, hsupport, hfinite, ajv, ajQ, ?_⟩
  exact W.abEw K hK hWK (hWA.symm ▸ hA)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.afP
local notation "V" => ((ℝ × ℝ) × ℝ)
theorem q0p {E : Type*}
    [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlocal : ∀ x : K.space, ∃ d q : Set E,
      c8 (ℝ × ℝ) d q ∧ d ⊆ K.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q)))
    {p : E} (hp : p ∈ K.space) :
    ∃ H : Qa E V, p ∈ H.source ∧ H p = 0 ∧
      H.target = interior (alF.box 1) ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      ∀ x ∈ H.source, x ∈ K.space ↔ (H x).2 = 0 := by
  classical
  obtain ⟨T, hT, hTK, _, ac6⟩ :=
    K.m57 hK hlocal (0 : E →ᵃ[ℝ] ℝ)
  have dgn : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hpure : ∀ s ∈ T.faces, ∃ t ∈ T.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := T.gRE
      hT ac6 s hs
    exact ⟨t, ht, by simpa only [dgn] using htc, hst⟩
  have k9 : ∀ s ∈ T.faces, s.card = 2 →
      {t : Finset E | t ∈ T.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    have ace := T.gRF hT ac6 s hs
      (hsc.trans dgn.symm)
    rw [T.a7d, hsc] at ace
    exact ace
  have abz : ∀ x ∈ T.vertices, IsConnected (T.link x).space := by
    intro x hx
    have ace := T.iQg hT ac6 {x} hx
      (by simp [dgn])
    simpa only [SimplicialComplex.aYo] using ace
  let τ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hτp : τ p = 0 := by change -p + p = 0; exact neg_add_cancel p
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  obtain ⟨M, C, L, J, _, hT0, _, hM, hMT, dZ0, b3d, cWH,
    hconn, hC, hcv, cac, _, hdisj, ab8, _, hL, hrep, hJ, hJC, _⟩ :=
    T.rlb hT hpure k9 abz
      (hTK.aaN.symm ▸ hp) τ hτp isOpen_univ (mem_univ p) coords
  have dgl : M.space = τ '' K.space := by
    rw [hMT, hT0, hTK.aaN]
  obtain ⟨n, P, hPi, hPe, hPb⟩ :=
    M.iRq hM b3d cWH 0 hconn
  obtain ⟨N, Q, hQi, hQe, hQb⟩ :=
    M.knp hM P hPe hPi hPb
      hC hcv cac hdisj L hL hrep
  have bb6 : ((M.jZ 0).space ∩ frontier C).Nonempty := by
    rw [← hQb]
    exact ⟨Q 0, Q.aWK 0⟩
  have hcone : M.space ∩ C = convexJoin ℝ {0} (Q.boundary ℝ) := by
    rw [hQb, M.gQA hC hcv cac hdisj bb6]
    exact ab8
  have hint : interior M.space = ∅ := by
    apply M.kcN hM
    intro s hs
    obtain ⟨t, _, htc, hst⟩ := b3d s hs
    rw [hdim]
    exact (Finset.card_le_card hst).trans_eq htc
  obtain ⟨a, ha⟩ := M.m37 hint
    (M.vertices_subset_space dZ0) hC hcv cac
  have hQC : Q.boundary ℝ ⊆ frontier C := hQb.subset.trans inter_subset_right
  have haQ : (a : E) ∉ Q.boundary ℝ := fun hx => ha (hQb.subset hx).1
  obtain ⟨d₀, d₁, hd₀, hd₁, hcover, hinter, _⟩ :=
    J.gRk hJ hC hcv ⟨0, cac⟩ hJC hdim Q hQe hQi hQC a haQ
  obtain ⟨H, hHs, hHt, apQ, dgK, hH0, hHS⟩ :=
    m39 hdim hC hcv cac hd₀ hd₁ hcover hinter hcone
  let B := τ.toHomeomorph.toOpenPartialHomeomorph.trans H
  have hpB : p ∈ B.source := by
    change p ∈ (univ : Set E) ∧ τ p ∈ H.source
    exact ⟨mem_univ p, by rw [hτp, hHs]; exact cac⟩
  have hBt : B.target = interior (alF.box 1) := by
    change H.target ∩ H.symm ⁻¹' (univ : Set E) = _
    simp only [preimage_univ, inter_univ, hHt]
  have aXD : k7 B B.source :=
    apQ.comp (adV τ.toContinuousAffineMap isOpen_univ)
  have mMq : k7 B.symm B.target :=
    (adV τ.symm.toContinuousAffineMap isOpen_univ).comp dgK
  refine ⟨B, hpB, ?_, hBt, aXD, mMq, ?_⟩
  · change H (τ p) = 0
    rw [hτp, hH0]
  · intro x hx
    have hτx : τ x ∈ M.space ↔ x ∈ K.space := by
      rw [dgl]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact τ.injective heq ▸ hy
      · intro h
        exact mem_image_of_mem τ h
    exact hτx.symm.trans (hHS (τ x) hx.2)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem knM {R D : Set E} {b : D2 ≃ₜ D}
    (P : bRe R b) (hb : b.f8)
    (F : (V2 × ℝ) → E) (hF : fF F (Q2 ×ˢ I))
    (awv : InjOn F (Q2 ×ˢ I))
    (bDQ : MapsTo F (Q2 ×ˢ I) (frontier R))
    (hcenter : ∀ x ∈ Q2, F (x, 0) = P.map (x, 0))
    {w : ℝ} (hw : 0 < w) (biW : w ≤ 1 / 4)
    (sW : MapsTo F (Q2 ×ˢ Icc (-w) w)
      (P.map '' (D2 ×ˢ Ioo (-1 : ℝ) 1)))
    (kH : MapsTo F (Q2 ×ˢ Icc 0 w) (P.map '' (Q2 ×ˢ Ico (0 : ℝ) 1))) :
    ∃ f : (V2 × ℝ) → E,
      fF f (D2 ×ˢ Icc 0 w) ∧
      InjOn f (D2 ×ˢ Icc 0 w) ∧
      MapsTo f (D2 ×ˢ Icc 0 w) (P.map '' (D2 ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ x : D2, f ((x : V2), 0) = b x) ∧
      (∀ x ∈ Q2, ∀ t ∈ Icc 0 w, f (x, t) = F (x, t)) ∧
      ∀ p ∈ D2 ×ˢ Icc 0 w, f p ∈ frontier R ↔ p.1 ∈ Q2 := by
  let side := Q2 ×ˢ Icc (0 : ℝ) w
  let base := D2 ×ˢ ({0} : Set ℝ)
  let mark := base ∪ side
  let aA7 := D2 ×ˢ ({w} : Set ℝ)
  let bzh := Q2 ×ˢ ({w} : Set ℝ)
  let C := P.map '' (D2 ×ˢ Icc (0 : ℝ) 1)
  let S := P.map '' ((Q2 ×ˢ Icc (0 : ℝ) 1) ∪ (D2 ×ˢ ({0, 1} : Set ℝ)))
  let G := D ∪ F '' side
  obtain ⟨H, hH, bWF, eg4, aRy, hG⟩ :=
    abMX P hb F hF awv bDQ hcenter hw biW sW
  have hC : c8 (V2 × ℝ) C S :=
    P.abK2 zero_lt_one (by norm_num) le_rfl
  have hDS : D ⊆ S := by
    rw [← P.m5u]
    apply image_mono
    exact fun p hp => Or.inr ⟨hp.1, Or.inl hp.2⟩
  have hGS : G ⊆ S := by
    apply union_subset hDS
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, he⟩ := kH hp
    exact ⟨z, Or.inl ⟨hz.1, hz.2.1, hz.2.2.le⟩, he⟩
  have hout : (S \ G).Nonempty := by
    let z : V2 × ℝ := (0, 1)
    have hzD : (0 : V2) ∈ D2 := mem_closedBall_self zero_le_one
    have hz : z ∈ D2 ×ˢ Icc (-1 : ℝ) 1 := ⟨hzD, by norm_num [z]⟩
    refine ⟨P.map z, ⟨z, Or.inr ⟨hzD, Or.inr rfl⟩, rfl⟩, ?_⟩
    rintro (hD | dyr)
    · obtain ⟨p, hp, he⟩ := P.m5u.symm.subset hD
      have hp0 : p.2 = 0 := hp.2
      have hpC : p ∈ D2 ×ˢ Icc (-1 : ℝ) 1 := ⟨hp.1, by rw [hp0]; norm_num⟩
      have a5m := P.injective hpC hz he
      have ht := congrArg Prod.snd a5m
      change p.2 = 1 at ht
      linarith
    · obtain ⟨p, hp, he⟩ := dyr
      obtain ⟨q, hq, hqe⟩ := kH hp
      have hqC : q ∈ D2 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨sphere_subset_closedBall hq.1, by linarith [hq.2.1], hq.2.2.le⟩
      have hqz := P.injective hqC hz (hqe.trans he)
      have ht := congrArg Prod.snd hqz
      change q.2 = 1 at ht
      linarith [hq.2.2]
  have hinter : aA7 ∩ mark = bzh := by
    ext p
    constructor
    · rintro ⟨hp, hb | hs⟩
      · have hpw : p.2 = w := hp.2
        have hp0 : p.2 = 0 := hb.2
        exact False.elim (hw.ne' (hpw.symm.trans hp0))
      · exact ⟨hs.1, hp.2⟩
    · intro hp
      have hpw : p.2 = w := hp.2
      exact ⟨⟨sphere_subset_closedBall hp.1, hp.2⟩,
        Or.inr ⟨hp.1, by rw [hpw]; exact ⟨hw.le, le_rfl⟩⟩⟩
  have j6 : c8 (ℝ × ℝ) aA7 bzh :=
    (rk8 hw).2.2
  obtain ⟨f, hf, hfi, hfm, hfH, kS⟩ :=
    (abK4 hw).abLV hC
      (by simp [Module.finrank_prod]) j6 hG hGS hout hinter H hH aRy
  have bo8 (x : D2) : f ((x : V2), 0) = b x := by
    have hx : ((x : V2), (0 : ℝ)) ∈ mark := Or.inl ⟨x.property, rfl⟩
    exact (hfH ⟨_, hx⟩).trans (bWF x hx)
  have bKu (p : V2 × ℝ) (hp : p ∈ side) : f p = F p :=
    (hfH ⟨p, Or.inr hp⟩).trans (eg4 p hp)
  refine ⟨f, hf, hfi, hfm, bo8, fun x hx t ht => bKu (x, t) ⟨hx, ht⟩, ?_⟩
  intro p hp
  constructor
  · intro ah0
    have hpS := P.abK3 (u := 0) (v := 1) (by norm_num) le_rfl
      ⟨hfm hp, ah0⟩
    rcases (kS p hp).mp hpS with aVK | c5S
    · have ht : p.2 = 0 := aVK.2
      have hpe : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
      rw [hpe, bo8 ⟨p.1, hp.1⟩, ← P.central ⟨p.1, hp.1⟩] at ah0
      exact (P.proper (p.1, 0) ⟨hp.1, by norm_num⟩).mp ah0
    · exact c5S.1
  · intro hpQ
    rw [bKu p ⟨hpQ, hp.2⟩]
    exact bDQ ⟨hpQ, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
end PoincareMT.aY.afP
end
section
open Set Geometry alF bc6
namespace Geometry
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abPJ
    {F S d : Set E} (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0)
    (hdim : Module.finrank ℝ E = 3)
    (a08 disk : Bool × Bool → Set E) (p : Bool → E)
    (hp : p false ≠ p true)
    (aPM : ∀ i, c8 ℝ (a08 i) {p false, p true})
    (cxh : Pairwise (fun i j => a08 i ∩ a08 j = {p false, p true}))
    (aSZ : ∀ i, c8 (ℝ × ℝ) (disk i)
      (a08 (false, i.2) ∪ a08 (true, i.1)))
    (kS : ∀ i, disk i ∩ (⋃ k, a08 k) =
      a08 (false, i.2) ∪ a08 (true, i.1))
    (hpair : Pairwise (fun i j => disk i ∩ disk j ⊆ ⋃ k, a08 k))
    (oL : (⋃ i, disk i) = F)
    (duH : a08 (false, false) ∪ a08 (false, true) =
      F ∩ {x | A x = 0})
    (ace : ∀ i : Bool, a08 (true, i) = (F ∩ S) ∩ {x | bHh i (A x)})
    (iZe : ∀ i : Bool, disk (i, false) ∪ disk (i, true) =
      F ∩ {x | bHh i (A x)})
    (hd : c8 (ℝ × ℝ) d (S ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (ψ : Bool → (ℝ × ℝ) → E) (hinj : ∀ j, Function.Injective (ψ j))
    (aV4 : ∀ j, ψ j 0 = p j) (r : Bool → ℝ) (hr : ∀ j, 0 < r j)
    (ju : ∀ j x, A (ψ j x) = x.1)
    (axH : ∀ (i : Bool × Bool) (j : Bool),
      cjn (ψ j) F S (⋃ k, a08 k) (p j) (p (!j)) A
        (if i.1 then -r j else r j) (if i.2 then -r j else r j))
    (δ : Bool → ℝ) (hδ : ∀ j, 0 < δ j)
    (kH : ∀ j z, |z| ≤ δ j → (ψ j (0, z) ∈ d ↔ 0 ≤ z))
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (fO : ∀ j x, (L j (ψ j x)).1.1 = x.1)
    (hlast : ∀ j x, (L j (ψ j x)).2 = x.2)
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {D : Set ((ℝ × ℝ) × ℝ)} (hD : Qi D) (brQ : Convex ℝ D)
    (hKD : K.space = D) (asP : (0 : (ℝ × ℝ) × ℝ) ∈ interior D)
    (σ : Bool → ℝ) (bKs : σ false < 0) (a6u : 0 < σ true)
    (hLp : ∀ j, L j (p j) = ((0, σ j), 0))
    (hpD : ∀ j, L j (p j) ∈ frontier D)
    (m6K : ∀ j, L j '' (ψ j '' base (r j)) ⊆ frontier D)
    (hdis : Disjoint (ψ false '' base (r false)) (ψ true '' base (r true)))
    (bc2 : Disjoint (L false '' (ψ false '' base (r false)))
      (L true '' (ψ true '' base (r true)))) :
    ∃ H : F ≃ₜ frontier D, H.f8 ∧
      (∀ i j (x : F), (x : E) ∈ ψ j '' c5P (r j) i →
        (H x : (ℝ × ℝ) × ℝ) = L j x) ∧
      (∀ x : F, 0 ≤ A x ↔ 0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      (∀ x : F, A x ≤ 0 ↔ (H x : (ℝ × ℝ) × ℝ).1.1 ≤ 0) ∧
      ∀ x : F, (x : E) ∈ S ↔ (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  obtain ⟨j, _, _, ae0⟩ := abPK A hA hdim
    hd aiW a08 p hp aPM cxh duH ace ψ hinj aV4 r hr
    (fun k => axH (false, true) k) (fun k => axH (false, false) k) δ hδ kH
  obtain ⟨cjo, dJU, _, _, _, r7, k4X, abPL, mYt, bcj,
    aT8, evh, e22, abPM, aJ1⟩ :=
    abPN a08 disk (p false) (p true) A
      aPM cxh aSZ kS hpair oL ace iZe ψ r j
      (fun k => (ae0 k).1) (fun k => (ae0 k).2)
  have m6L (i : Bool × Bool) (k : Bool) :
      cjn (ψ k) F S (⋃ l, cjo l) (p k) (p (!k)) A
        (if i.1 then -r k else r k) (if i.2 then -r k else r k) := by
    rw [r7]
    exact axH i k
  have rmc (k : Bool) : ((0, σ k), 0) ∈ frontier D := hLp k ▸ hpD k
  obtain ⟨m6D, m6E, kop, _, _, _, _⟩ :=
    K.abPO hK hD brQ hKD asP
      bKs a6u (rmc false) (rmc true)
  have abPP (i : Bool × Bool) :
      c8 ℝ (arc (frontier D) i) {L false (p false), L true (p true)} := by
    simpa only [hLp false, hLp true] using m6D i
  have abPQ : Pairwise (fun i k =>
      arc (frontier D) i ∩ arc (frontier D) k = {L false (p false), L true (p true)}) := by
    simpa only [hLp false, hLp true] using m6E
  have abPR : L false (p false) ≠ L true (p true) := by
    intro heq
    have hscalar := congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) heq
    have hsig : σ false = σ true := by simpa only [hLp false, hLp true] using hscalar
    exact (ne_of_lt (bKs.trans a6u)) hsig
  have hsign (i k : Bool) : bHh i (if i then -r k else r k) := by
    cases i
    · exact (hr k).le
    · exact neg_nonpos.mpr (hr k).le
  have bGD (i : Bool × Bool) (k : Bool) :
      m6F (ψ k) (L k) (frontier D) (p k)
        (if i.1 then -r k else r k) (if i.2 then -r k else r k) i := by
    apply (axH i k).abPS (L k) (frontier D)
      (fO k) (hlast k) ?_ i (hsign i.1 k) (hsign i.2 k)
    apply Subset.trans (image_mono (image_mono ?_)) (m6K k)
    change c5P (r k) i ⊆ base (r k)
    rw [m6I (hr k).le]
    exact subset_iUnion (c5P (r k)) i
  obtain ⟨H, hH, aas, _, _, hpos, hneg, adH⟩ :=
    abPj cjo dJU p ψ r hr L A hp abPR
      k4X abPL mYt bcj aT8 evh e22 abPM
      abPP abPQ kop ju m6L bGD aJ1 hdis bc2
  exact ⟨H, hH, aas, hpos, hneg, adH⟩
end Geometry
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qb E] [Qc ℝ E]
def bY7 (S C : Set E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ frontier U = S ∧
    closure U ⊆ interior C ∧
    c8 ((ℝ × ℝ) × ℝ) (closure U) S ∧
    c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) (S ×ˢ {1})
variable [FiniteDimensional ℝ E]
theorem bY7.abSk {b c d rim C : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b rim)
    (hc : c8 (ℝ × ℝ) c rim)
    (hd : c8 (ℝ × ℝ) d rim)
    (hbc : b ∩ c = rim) (hbd : b ∩ d = rim) (hcd : c ∩ d = rim)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (aiW : d ⊆ {x | A x = a})
    (H G : E ≃ₜ E)
    (hH : ∀ K : SimplicialComplex ℝ E, K.faces.Finite →
      fF (H : E → E) K.space)
    (hG : ∀ K : SimplicialComplex ℝ E, K.faces.Finite →
      fF (G : E → E) K.space)
    (hHC : H '' C = C) (hGC : G '' C = C)
    (hleft : bY7 (H '' (b ∪ d)) C)
    (hright : bY7 (G '' (c ∪ d)) C)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hC : Qi C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hKC : K.space = C) : bY7 (b ∪ c) C := by
  obtain ⟨U, hU, _, hUf, hUC, hUB, hUE⟩ := hleft
  obtain ⟨V, hV, _, hVf, hVC, hVB, hVE⟩ := hright
  exact abSa hdim hb hc hd hbc hbd hcd
    A v hv aiW H G hH hG hHC hGC hU hV hUC hVC hUf hVf hUB hVB hUE hVE
    K hK hC hcv hne hKC
end Set
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable local instance afxl :
    Ql cZ (bDO F T hT P) :=
  f5a F T hT P
local instance afxm : IsManifold (𝓡 3) ∞ (bDO F T hT P) :=
  mAO F T hT P
noncomputable def mBB (j : ciE F T hT) :
    Qa (bDO F T hT P) cZ :=
  Poincare.Gluing.a9K
    (fun j => (a9x F T hT j : Set cZ))
    (fun j => (a9x F T hT j).isOpen) (dXh F T hT P) j
theorem aafB (j : ciE F T hT) :
    (mBB F T hT P j).target = a9x F T hT j :=
  Poincare.Gluing.dju _ _ _ j
theorem qJf (j : ciE F T hT)
    (x : a9x F T hT j) :
    (mBB F T hT P j).symm x.val = bue F T hT P j x :=
  Poincare.Gluing.d2p _ _ _ j x.property
noncomputable def cUQ (i : Fin (F.event T hT).w6) :
    ahm (aN6 F T hT P) := by
  let e := mBB F T hT P (.inr i)
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (bDO F T hT P) :=
    IsManifold.subset_maximalAtlas ⟨Sum.inr i, rfl⟩
  have ht : e.target = Metric.ball 0 2 := aafB F T hT P (.inr i)
  have hs : e.symm '' Metric.ball 0 2 = e.source := by
    rw [← ht]
    exact e.symm.image_source_eq_target
  refine {
    map := e.symm
    inverse := e
    agA := ?_
    yF := ?_
    tA := ?_
    z7 := ?_
    open_embedding := ?_ }
  · rw [← ht]
    exact contMDiffOn_symm_of_mem_maximalAtlas he
  · rw [hs]
    exact contMDiffOn_of_mem_maximalAtlas he
  · intro x hx
    exact e.right_inv (ht.symm ▸ hx)
  · intro q hq
    exact e.left_inv (hs ▸ hq)
  · have heq : (fun x : Metric.ball (0 : cZ) 2 => e.symm x.val) =
        bue F T hT P (.inr i) :=
      funext (qJf F T hT P (.inr i))
    rw [heq]
    exact gQg F T hT P (.inr i)
theorem gP0 (i : Fin (F.event T hT).w6) (x : auW) :
    (cUQ F T hT P i).map x.val = bue F T hT P (.inr i) x :=
  qJf F T hT P (.inr i) x
theorem mBz (i : Fin (F.event T hT).w6) :
    (cUQ F T hT P i).closedBall = bue F T hT P (.inr i) ''
      {x : auW | ‖x.val‖ ≤ 1} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    let z : auW := ⟨x, by
      change dist x 0 < 2
      rw [dist_zero_right]
      linarith⟩
    exact ⟨z, hnorm, (gP0 F T hT P i z).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.val, ?_, gP0 F T hT P i x⟩
    change ‖x.val‖ ≤ (1 : ℝ) at hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
theorem aab0 (i : Fin (F.event T hT).w6)
    (x : auW) (hx : 1 < ‖x.val‖) :
    (cUQ F T hT P i).map x.val =
      azT F T hT P ((P i).aL8 x) := by
  rw [gP0]
  exact (gQh F T hT P i x hx).symm
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem mAP (i : Fin (F.event T hT).w6)
    (x : auW) :
    ConnectedComponents.mk (bue F T hT P (.inr i) x) =
      ConnectedComponents.mk (azT F T hT P (P i).bDM) := by
  let : ConnectedSpace auW := qG6
  have hconnected := isConnected_range
    (gQg F T hT P (.inr i)).continuous
  have hpoint : azT F T hT P (P i).bDM =
      bue F T hT P (.inr i) f5i := by
    apply gQh F T hT P i f5i
    rw [qI0]
    norm_num
  apply ConnectedComponents.coe_eq_coe'.mpr
  apply hconnected.subset_connectedComponent ?_ (Set.mem_range_self x)
  rw [hpoint]
  exact Set.mem_range_self _
noncomputable def gPS :
    ConnectedComponents (azS F T hT) ≃ₜ
      ConnectedComponents (bDO F T hT P) where
  toFun := (f5b F T hT P).continuous.connectedComponentsMap
  invFun := (qI1 F T hT P).connectedComponentsLift
  left_inv := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact aafm F T hT P x
  right_inv := by
    intro c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    induction q using Quotient.inductionOn with
    | h a =>
        rcases a with ⟨j, x⟩
        cases j with
        | inl y =>
            change ConnectedComponents.mk
              (azT F T hT P (a8g F T hT P (.inl y) x)) =
                ConnectedComponents.mk (bue F T hT P (.inl y) x)
            rw [dHC]
        | inr i =>
            exact (mAP F T hT P i x).symm
  continuous_toFun :=
    (f5b F T hT P).continuous.connectedComponentsMap_continuous
  continuous_invFun :=
    (qI1 F T hT P).connectedComponentsLift_continuous
theorem kaK (x : azS F T hT) :
    gPS F T hT P (ConnectedComponents.mk x) =
      ConnectedComponents.mk (azT F T hT P x) := rfl
theorem qHo (x : azS F T hT) :
    azT F T hT P ⁻¹'
      connectedComponent (azT F T hT P x) = connectedComponent x := by
  ext y
  constructor
  · intro hy
    apply ConnectedComponents.coe_eq_coe'.mp
    apply (gPS F T hT P).injective
    exact ConnectedComponents.coe_eq_coe'.mpr hy
  · intro hy
    apply ConnectedComponents.coe_eq_coe'.mp
    exact congrArg (gPS F T hT P)
      (ConnectedComponents.coe_eq_coe'.mpr hy)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable local instance afxk :
    Ql cZ (bDO F T hT P) :=
  f5a F T hT P
theorem qJc (j : ciE F T hT) :
    letI := (a9x F T hT j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (bue F T hT P j) :=
  Poincare.Gluing.cxX
    (fun j => (a9x F T hT j : Set cZ))
    (fun j => (a9x F T hT j).isOpen) (dXh F T hT P)
    (kav _ _ _ (gQi F T hT P)) j
theorem qJd :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (azT F T hT P) := by
  intro y
  letI : Nonempty (a9x F T hT (.inl y)) :=
    gQj F T hT (.inl y)
  letI := (a9x F T hT (.inl y)).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let z : a9x F T hT (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  let e := a8g F T hT P (.inl y)
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3)
      (a9x F T hT (.inl y)) (azS F T hT) ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (gQi F T hT P (.inl y)).1
    contMDiffOn_invFun := (gQi F T hT P (.inl y)).2 }
  have hd : Qm (𝓡 3) (𝓡 3) ∞ e z :=
    d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (by change z ∈ e.source; rw [eZR]; exact Set.mem_univ _)
  have heq : azT F T hT P ∘ e = bue F T hT P (.inl y) :=
    funext (dHC F T hT P y)
  have hf : Qm (𝓡 3) (𝓡 3) ∞ (azT F T hT P ∘ e) z := by
    rw [heq]
    exact qJc F T hT P (.inl y) z
  have h := hd.of_comp hf
  change IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (azT F T hT P)
    (a8g F T hT P (.inl y) z) at h
  rwa [eBg] at h
theorem mAR :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (azT F T hT P) :=
  (qJd F T hT P).contMDiff
noncomputable def dfM (q : bDO F T hT P) :
    azS F T hT := by
  classical
  exact if h : ∃ y, azT F T hT P y = q then Classical.choose h
    else a8g F T hT P q.out.1 q.out.2
theorem gP2 (y : azS F T hT) :
    dfM F T hT P (azT F T hT P y) = y := by
  classical
  have h : ∃ z, azT F T hT P z = azT F T hT P y := ⟨y, rfl⟩
  unfold dfM
  rw [dif_pos h]
  exact (f5b F T hT P).injective (Classical.choose_spec h)
theorem gP1 {q : bDO F T hT P}
    (hq : q ∈ Set.range (azT F T hT P)) :
    azT F T hT P (dfM F T hT P q) = q := by
  obtain ⟨y, rfl⟩ := hq
  rw [gP2]
theorem qI9 :
    Qn (𝓡 3) (𝓡 3) ∞ (dfM F T hT P)
      (Set.range (azT F T hT P)) := by
  rintro q ⟨y, rfl⟩
  let h := qJd F T hT P y
  apply ContMDiffAt.contMDiffWithinAt
  apply h.localInverse_contMDiffAt.congr_of_eventuallyEq
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with z hz
  have heq := gP2 F T hT P (h.localInverse z)
  rw [h.localInverse_right_inv hz] at heq
  exact heq
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier]
namespace auV
variable {i : Fin (F.event T hT).w6} (P : auV F T hT i)
theorem qG9 :
  Subtype.val '' P.aL8.target =
      P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rw [P.f48]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, P.gPY hy⟩, hy, rfl⟩
theorem aabB :
    IsConnected (P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  rw [← P.qG9]
  exact P.qHa.image _ continuous_subtype_val.continuousOn
theorem qF1 :
    P.bDM.val ∈ P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  have h := P.qHb
  rwa [P.f48] at h
theorem mzR :
    (P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) ∩
        (F.event T hT).acuᶜ =
      P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  ext y
  constructor
  · rintro ⟨⟨⟨z, s⟩, hs, rfl⟩, hy⟩
    have hpos : 0 < s := by
      by_contra h
      rcases lt_or_eq_of_le (le_of_not_gt h) with hneg | hzero
      · exact hy (interior_subset (P.eZE
          ⟨(z, s), ⟨Set.mem_univ _, hs.2.1, hneg⟩, rfl⟩))
      · subst s
        have hf : P.collar (z, 0) ∈ frontier (F.event T hT).acu := by
          rw [(F.event T hT).bm0]
          apply Set.mem_iUnion.mpr
          refine ⟨i, ?_⟩
          rw [← P.eA4]
          exact ⟨(z, 0), by simp, rfl⟩
        exact hy ((F.event T hT).bq8.isClosed.frontier_subset hf)
    exact ⟨(z, s), ⟨Set.mem_univ _, hpos, hs.2.2⟩, rfl⟩
  · intro hy
    have hsub : (Set.univ : Set aZ) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
      fun z hz => ⟨hz.1, neg_one_lt_zero.trans hz.2.1, hz.2.2⟩
    exact ⟨Set.image_mono hsub hy, P.gPY hy⟩
theorem aabC (z : aZ) :
    P.collar (z, 0) ∈ closure (P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  let V : Set e8 := Set.univ ×ˢ Set.Ioo (0 : ℝ) (1 / 2)
  have hclosure : closure V = Set.univ ×ˢ Set.Icc (0 : ℝ) (1 / 2) := by
    dsimp only [V]
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
  have hsub : closure V ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    rw [hclosure]
    intro p hp
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hzero : (z, 0) ∈ closure V := by
    rw [hclosure]
    exact ⟨Set.mem_univ z, le_rfl, by norm_num⟩
  have himage : P.collar (z, 0) ∈ closure (P.collar '' V) :=
    (P.b7v.continuousOn_toFun.mono hsub).image_closure
      (Set.mem_image_of_mem _ hzero)
  apply closure_mono (Set.image_mono ?_) himage
  intro p hp
  exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
theorem qHc (x : azS F T hT)
    (agN : ConnectedComponents.mk P.bDM = ConnectedComponents.mk x) :
    P.collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) ⊆
      connectedComponentIn (F.event T hT).acuᶜ x.val := by
  rw [← P.qG9, connectedComponentIn_eq_image
    (show x.val ∈ (F.event T hT).acuᶜ from x.property)]
  apply Set.image_mono
  intro y hy
  exact ConnectedComponents.coe_eq_coe'.mp ((P.kaG hy).trans agN)
theorem mAI (x : azS F T hT)
    (z : aZ) :
    P.collar (z, 0) ∈ closure (connectedComponentIn (F.event T hT).acuᶜ x.val) ↔
      ConnectedComponents.mk P.bDM = ConnectedComponents.mk x := by
  constructor
  · intro hz
    let U := P.collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
    have hU : IsOpen U := P.b7v.open_target
    have hzU : P.collar (z, 0) ∈ U := ⟨(z, 0), by simp, rfl⟩
    have hconnected : IsPreconnected (U ∩ (F.event T hT).acuᶜ) := by
      rw [P.mzR]
      exact P.aabB.isPreconnected
    have hsub := qHd hconnected
      (mem_closure_iff.mp hz U hU hzU)
    have hx : P.bDM.val ∈
        connectedComponentIn (F.event T hT).acuᶜ x.val := by
      apply hsub
      rw [P.mzR]
      exact P.qF1
    rw [connectedComponentIn_eq_image
      (show x.val ∈ (F.event T hT).acuᶜ from x.property)] at hx
    obtain ⟨y, hy, heq⟩ := hx
    have heq' : y = P.bDM := Subtype.ext heq
    rw [heq'] at hy
    exact ConnectedComponents.coe_eq_coe'.mpr hy
  · intro agN
    exact closure_mono (P.qHc x agN)
      (P.aabC z)
end auV
variable (F T hT) (P : ∀ i, auV F T hT i)
theorem aabD (x : azS F T hT) :
    frontier (connectedComponentIn (F.event T hT).acuᶜ x.val) =
      ⋃ i : {i : Fin (F.event T hT).w6 //
          ConnectedComponents.mk (P i).bDM = ConnectedComponents.mk x},
        (F.event T hT).aaA.inverse ''
          ((F.event T hT).vP i.val).b9.lK := by
  let : LocallyConnectedSpace (F.slice (F.event T hT).kQ).carrier :=
    ChartedSpace.locallyConnectedSpace cZ _
  have hO := (F.event T hT).bq8.isClosed.isOpen_compl
  ext y
  constructor
  · intro hy
    have hf := aabE hO x.property hy
    rw [frontier_compl, (F.event T hT).bm0] at hf
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    have agN : ConnectedComponents.mk (P i).bDM = ConnectedComponents.mk x := by
      rw [← (P i).eA4] at hi
      obtain ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩ := hi
      have hs0 : s = 0 := hs
      subst s
      exact ((P i).mAI x z).mp (frontier_subset_closure hy)
    exact Set.mem_iUnion.mpr ⟨⟨i, agN⟩, hi⟩
  · intro hy
    obtain ⟨⟨i, hi⟩, hy⟩ := Set.mem_iUnion.mp hy
    have hret : y ∈ (F.event T hT).acu := by
      apply (F.event T hT).bq8.isClosed.frontier_subset
      rw [(F.event T hT).bm0]
      exact Set.mem_iUnion.mpr ⟨i, hy⟩
    rw [hO.connectedComponentIn.frontier_eq]
    refine ⟨?_, fun hyC => connectedComponentIn_subset _ _ hyC hret⟩
    rw [← (P i).eA4] at hy
    obtain ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩ := hy
    have hs0 : s = 0 := hs
    subst s
    exact ((P i).mAI x z).mpr hi
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def aafK
    {A B : l5.{u}} {m n k : ℕ}
    (rB : Fin m → B.carrier)
    (UB : aAF (fun i => av7 B (rB i)) B)
    (iHa : ∀ i, UB.region i = connectedComponent (rB i))
    (hB : Qi (Set.univ : Set B.carrier))
    (D : Fin n → l5.{u})
    (bhY : ∀ i, Qi (Set.univ : Set (D i).carrier))
    (efH : ∀ i, IsConnected (Set.univ : Set (D i).carrier))
    (efI : ∀ i,
      Nonempty (aYj (D i)) ∨ Nonempty (a4J (D i)))
    (beta : Fin k → Qg (𝓡 2) (𝓡 2) aZ aZ ∞)
    (S : aAG
      (Fin.append (Fin.append (fun i => av7 B (rB i)) D)
        (fun j => bwE.{u} (beta j))) A) :
    a8b A B := by
  classical
  let iLG : Fin n → iGH := fun i =>
    if Nonempty (aYj (D i)) then .gNA else .f2z
  let kind : Fin ((m + n) + k) → iGH :=
    Fin.append (Fin.append (fun _ => .awG) iLG) (fun _ => .gNA)
  have hnon (i : Fin n) : iLG i ≠ .awG := by
    dsimp only [iLG]
    split <;> decide
  have dV8 : ∀ i, kind i = .awG →
      ∃ j : Fin m, i = Fin.castAdd k (Fin.castAdd n j) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j _
        exact ⟨j, rfl⟩
      · intro j hj
        exact (hnon j (by simpa only [kind, Fin.append_left, Fin.append_right] using hj)).elim
    · intro j hj
      simp only [kind, Fin.append_right] at hj
      cases hj
  refine {
    a4D := (m + n) + k
    piece := Fin.append (Fin.append (fun i => av7 B (rB i)) D)
      (fun j => bwE.{u} (beta j))
    dQu := ?_
    dGD := ?_
    kind := kind
    bA8 := Fin.append (Fin.append UB.region (fun _ => ∅)) (fun _ => ∅)
    awG := ?_
    c3e := ?_
    ede := ?_
    fqy := ?_
    bundles := ?_
    fqz := ?_
    reconstruction := S }
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        rw [Fin.append_left, Fin.append_left]
        exact kad B hB (rB j)
      · intro j
        rw [Fin.append_left, Fin.append_right]
        exact bhY j
    · intro j
      rw [Fin.append_right]
      exact aahx (beta j)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        rw [Fin.append_left, Fin.append_left]
        exact eA1 B (rB j)
      · intro j
        rw [Fin.append_left, Fin.append_right]
        exact efH j
    · intro j
      rw [Fin.append_right]
      exact aahy (beta j)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j _
        rw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
        exact UB.identify j
      · intro j hj
        exact (hnon j (by simpa only [kind, Fin.append_left, Fin.append_right] using hj)).elim
    · intro j hj
      simp only [kind, Fin.append_right] at hj
      cases hj
  · intro i hi
    obtain ⟨j, rfl⟩ := dV8 i hi
    exact ⟨rB j, by simpa only [Fin.append_left] using iHa j⟩
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ i, UB.region i := UB.cover.symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨Fin.castAdd k (Fin.castAdd n i), by simp only [kind, Fin.append_left]⟩, ?_⟩
    simpa only [Fin.append_left] using hi
  · intro i j hij hi hj
    obtain ⟨i', rfl⟩ := dV8 i hi
    obtain ⟨j', rfl⟩ := dV8 j hj
    simpa only [Fin.append_left] using UB.pairwise_disjoint i' j'
      (fun h => hij (congrArg (fun l => Fin.castAdd k (Fin.castAdd n l)) h))
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        simp only [kind, Fin.append_left] at hj
        cases hj
      · intro j hj
        simp only [kind, Fin.append_left, Fin.append_right] at hj ⊢
        by_cases hb : Nonempty (aYj (D j))
        · exact hb
        · simp [iLG, hb] at hj
    · intro j _
      simpa only [Fin.append_right] using
        (⟨aahz (beta j)⟩ : Nonempty (aYj
          (bwE.{u} (beta j))))
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j hj
        simp only [kind, Fin.append_left] at hj
        cases hj
      · intro j hj
        simp only [kind, Fin.append_left, Fin.append_right] at hj ⊢
        have hb : ¬ Nonempty (aYj (D j)) := by
          intro hb
          simp [iLG, hb] at hj
        exact (efI j).resolve_left hb
    · intro j hj
      simp only [kind, Fin.append_right] at hj
      cases hj
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
noncomputable local instance afw8 :
    Ql cZ (by9 F T hT P S) :=
  fr9 F T hT P S
local instance afw9 : IsManifold (𝓡 3) ∞ (by9 F T hT P S) :=
  qF9 F T hT P S
noncomputable def mAm (j : cLl F T hT P S) :
    Qa (by9 F T hT P S) cZ :=
  Poincare.Gluing.a9K
    (fun j => (blE F T hT P S j : Set cZ))
    (fun j => (blE F T hT P S j).isOpen) (dXa F T hT P S) j
theorem z90 (j : cLl F T hT P S) :
    (mAm F T hT P S j).target = blE F T hT P S j :=
  Poincare.Gluing.dju _ _ _ j
theorem qGa (j : cLl F T hT P S)
    (x : blE F T hT P S j) :
    (mAm F T hT P S j).symm x.val = a5Z F T hT P S j x :=
  Poincare.Gluing.d2p _ _ _ j x.property
noncomputable def bYv (a : S × Bool) :
    ahm (aN5 F T hT P S) := by
  let e := mAm F T hT P S (.inr a)
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (by9 F T hT P S) :=
    IsManifold.subset_maximalAtlas ⟨Sum.inr a, rfl⟩
  have ht : e.target = Metric.ball 0 2 := z90 F T hT P S (.inr a)
  have hs : e.symm '' Metric.ball 0 2 = e.source := by
    rw [← ht]
    exact e.symm.image_source_eq_target
  refine {
    map := e.symm
    inverse := e
    agA := ?_
    yF := ?_
    tA := ?_
    z7 := ?_
    open_embedding := ?_ }
  · rw [← ht]
    exact contMDiffOn_symm_of_mem_maximalAtlas he
  · rw [hs]
    exact contMDiffOn_of_mem_maximalAtlas he
  · intro x hx
    exact e.right_inv (ht.symm ▸ hx)
  · intro q hq
    exact e.left_inv (hs ▸ hq)
  · have heq : (fun x : Metric.ball (0 : cZ) 2 => e.symm x.val) =
        a5Z F T hT P S (.inr a) :=
      funext (qGa F T hT P S (.inr a))
    rw [heq]
    exact f4Z F T hT P S (.inr a)
theorem iKR (a : S × Bool) (x : auW) :
    (bYv F T hT P S a).map x.val = a5Z F T hT P S (.inr a) x :=
  qGa F T hT P S (.inr a) x
theorem kat (a : S × Bool) :
    (bYv F T hT P S a).closedBall = a5Z F T hT P S (.inr a) ''
      {x : auW | ‖x.val‖ ≤ 1} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    let z : auW := ⟨x, by
      change dist x 0 < 2
      rw [dist_zero_right]
      linarith⟩
    exact ⟨z, hnorm, (iKR F T hT P S a z).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.val, ?_, iKR F T hT P S a x⟩
    change ‖x.val‖ ≤ (1 : ℝ) at hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
theorem mAl (a : S × Bool) (x : auW) (hx : 1 < ‖x.val‖) :
    (bYv F T hT P S a).map x.val =
      aNk F T hT P S (aL9 F T hT P S a x) := by
  rw [iKR]
  exact (gPQ F T hT P S a x hx).symm
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
noncomputable local instance afxa :
    Ql cZ (by9 F T hT P S) :=
  fr9 F T hT P S
theorem iKS (j : cLl F T hT P S) :
    letI := (blE F T hT P S j).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (a5Z F T hT P S j) :=
  Poincare.Gluing.cxX
    (fun j => (blE F T hT P S j : Set cZ))
    (fun j => (blE F T hT P S j).isOpen) (dXa F T hT P S)
    (kav _ _ _ (gPR F T hT P S)) j
theorem iKT :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (aNk F T hT P S) := by
  intro y
  letI : Nonempty (blE F T hT P S (.inl y)) :=
    fsa F T hT P S (.inl y)
  letI := (blE F T hT P S
    (.inl y)).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let z : blE F T hT P S (.inl y) :=
    ⟨chartAt cZ y y,
      (chartAt cZ y).map_source (mem_chart_source _ y)⟩
  let e := a9w F T hT P S (.inl y)
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3)
      (blE F T hT P S (.inl y)) (aEE F T hT P S) ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := (gPR F T hT P S (.inl y)).1
    contMDiffOn_invFun := (gPR F T hT P S (.inl y)).2 }
  have hd : Qm (𝓡 3) (𝓡 3) ∞ e z :=
    d.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (by
      change z ∈ e.source
      rw [eZF]
      exact Set.mem_univ _)
  have heq : aNk F T hT P S ∘ e =
      a5Z F T hT P S (.inl y) :=
    funext (cLk F T hT P S y)
  have hf : Qm (𝓡 3) (𝓡 3) ∞ (aNk F T hT P S ∘ e) z := by
    rw [heq]
    exact iKS F T hT P S (.inl y) z
  have h := hd.of_comp hf
  change IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (aNk F T hT P S)
    (a9w F T hT P S (.inl y) z) at h
  rwa [eA9] at h
theorem qF6 :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (aNk F T hT P S) :=
  (iKT F T hT P S).contMDiff
noncomputable def f4X (q : by9 F T hT P S) :
    aEE F T hT P S := by
  classical
  exact if h : ∃ y, aNk F T hT P S y = q then Classical.choose h
    else a9w F T hT P S q.out.1 q.out.2
theorem iKQ (y : aEE F T hT P S) :
    f4X F T hT P S (aNk F T hT P S y) = y := by
  classical
  have h : ∃ z, aNk F T hT P S z = aNk F T hT P S y := ⟨y, rfl⟩
  unfold f4X
  rw [dif_pos h]
  exact (dHr F T hT P S).injective (Classical.choose_spec h)
theorem qF5 {q : by9 F T hT P S}
    (hq : q ∈ Set.range (aNk F T hT P S)) :
    aNk F T hT P S (f4X F T hT P S q) = q := by
  obtain ⟨y, rfl⟩ := hq
  rw [iKQ]
theorem qF4 :
    Qn (𝓡 3) (𝓡 3) ∞ (f4X F T hT P S)
      (Set.range (aNk F T hT P S)) := by
  rintro q ⟨y, rfl⟩
  let h := iKT F T hT P S y
  apply ContMDiffAt.contMDiffWithinAt
  apply h.localInverse_contMDiffAt.congr_of_eventuallyEq
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with z hz
  have heq := iKQ F T hT P S (h.localInverse z)
  rw [h.localInverse_right_inv hz] at heq
  exact heq
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
def cwf : TopologicalSpace.Opens (F.slice T).carrier :=
  ⟨(⋃ i, ((F.event T hT).caps i).carrier)ᶜ,
    (isClosed_iUnion_of_finite fun i =>
      ((F.event T hT).caps i).cBG.isClosed).isOpen_compl⟩
namespace auV
variable {F T hT} {i : Fin (F.event T hT).w6}
  (P : auV F T hT i)
theorem aaf1 (z : aZ) (s : ℝ)
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    P.ball.map ((1 - s) • z.val) = (F.event T hT).abT.map (P.collar (z, s)) := by
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Set.mem_univ _, hs.1, hs.2.trans zero_lt_one⟩
  have hneg := mAZ ((F.event T hT).ah7 i)
    P.anr P.bQE P.ccL (z := z) hs P.fsk
    (gQm _ P.radius_pos P.fsk)
  have hret := (F.event T hT).cJr i _ hneg
  rw [kaR _ P.anr P.bQE P.ccL hz] at hret
  have hrad : bni P.radius P.width P.anr P.bQE
      ((1 - s) • z.val) = bM8 P.radius P.width (z, s) := by
    rw [gPV P.anr P.bQE z (1 - s) (by linarith [hs.2])]
    congr 1
    dsimp [bM8]
    ring
  change (iLy F T hT i P.radius P.width P.anr P.bQE P.kbd).map
    ((1 - s) • z.val) = _
  rw [qJo, hrad, hret]
  rfl
theorem aaf2 {x : cZ} (hx : 1 < ‖x‖ ∧ ‖x‖ < 2) :
    P.ball.map x ∈ cwf F T hT := by
  have hs : 1 - ‖x‖ ∈ Set.Ioo (-1 : ℝ) 0 := by
    constructor <;> linarith [hx.1, hx.2]
  have h := P.aaf1 (aAq x) (1 - ‖x‖) hs
  rw [show 1 - (1 - ‖x‖) = ‖x‖ by ring, cLi] at h
  rw [h]
  change _ ∈ (⋃ j, ((F.event T hT).caps j).carrier)ᶜ
  rw [← kaX]
  exact Set.mem_image_of_mem _ (P.eZE
    ⟨(aAq x, 1 - ‖x‖), ⟨Set.mem_univ _, hs⟩, rfl⟩)
theorem iLz {x : cZ}
    (hx : x ∈ Metric.ball (0 : cZ) 2) :
    P.ball.map x ∈ cwf F T hT ↔ 1 < ‖x‖ := by
  constructor
  · intro hy
    by_contra h
    have hcap : P.ball.map x ∈ ((F.event T hT).caps i).carrier := by
      rw [← P.mBH]
      exact ⟨x, by simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h, rfl⟩
    exact hy (Set.mem_iUnion.mpr ⟨i, hcap⟩)
  · intro h
    exact P.aaf2 ⟨h, by simpa only [Metric.mem_ball, dist_zero_right] using hx⟩
theorem qJp : IsOpen (P.ball.map '' Metric.ball (0 : cZ) 2) := by
  have h := P.ball.open_embedding.isOpen_range
  change IsOpen (Set.range (P.ball.map ∘
    (Subtype.val : Metric.ball (0 : cZ) 2 → cZ))) at h
  simpa only [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using h
end auV
end PoincareMT.M38
end
