/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.IsLocalHomeomorph
import PoincareCore.Part173
import PoincareCore.Part172
import PoincareCore.Part174
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => BorelSpace
local notation:max "Qn" => Continuous
local notation:max "Qo" => IsContinuousRiemannianBundle
local notation:max "Qp" => PreconnectedSpace
local notation:max "Qq" => ConnectedSpace
local notation:max "Qr" => DecidableEq
local notation:max "Qs" => ContDiffOn
local notation:max "Qt" => Diffeomorph
local notation:max "Qu" => NoncompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xXp
    {F : uO.{u}} {T accuracy : ℝ}
    {E : awo F T} (horn : apt E accuracy)
    {x : (E.extended.slice T).carrier} (hx : x ∈ horn.carrier)
    {r : ℝ} (fq : ∀ y ∈ horn.aa4,
      ENNReal.ofReal r ≤ (E.extended.metric T).edist x y) :
    (E.extended.metric T).ball x r ⊆ horn.carrier := by
  intro y hy
  obtain ⟨gamma, hzero, hone, kN, _, hball⟩ :=
    (E.extended.metric T).cY5 x y hy
  have hpre := isPreconnected_Icc.image gamma kN.continuousOn
  have nZ : (gamma '' Icc (0 : ℝ) 1 ∩ horn.carrier).Nonempty :=
    ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, hzero⟩, hx⟩
  have kO : Disjoint (gamma '' Icc (0 : ℝ) 1) horn.aa4 := by
    apply disjoint_left.mpr
    rintro z ⟨t, ht, rfl⟩ hz
    exact not_lt_of_ge (fq _ hz) (hball ht)
  exact jV7 horn hpre nZ kO
    ⟨1, ⟨zero_le_one, le_rfl⟩, hone⟩
theorem xXq {K B : ℝ} (hK : 0 < K) (hB : 0 < B) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {F : uO.{u}} {T : ℝ}
        {M : Type u} [Qb M]
        [Qg (Qa ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qi M] [Qm M]
        [T2Space M] [T3Space M] [SecondCountableTopology M],
        ∀ (_hM04 : kD.{u}) (H : zX F T M)
          (E : awo F T),
          H.r₀⁻¹ ^ 2 < K → H.awW = B →
          ∀ {accuracy : ℝ} (horn : apt E accuracy),
            (∀ y ∈ horn.aa4, (E.extended.connection T).aF y ≤ K) →
            ∀ x ∈ horn.carrier, 2 * K ≤ (E.extended.connection T).aF x →
              (E.extended.metric T).ball x d ⊆ horn.carrier := by
  obtain ⟨d, hd, hdist⟩ := xXn.{u} hK hB
  refine ⟨d, hd, ?_⟩
  intro F T M _ _ _ _ _ _ _ _ jo H E aix hconstant accuracy horn fq x hx tW
  apply xXp horn hx
  intro y hy
  apply hdist (E.extended.connection T) ?_ x y tW (fq y hy)
  intro z hz v hv
  simpa only [hconstant] using pQ8 jo H E z
    (aix.trans_le hz) v hv
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qg (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qh (𝓡 3) ∞ (M k)] [∀ k, Qi (M k)]
  [∀ k, Qm (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
  (H : ∀ k, zX (F k) (T k) (M k))
  (Q : ∀ k, arM (H k))
  (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
  (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
  (hdiv : Tendsto (fun k =>
    ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
theorem gIW
    (jo : kD.{u}) {K B : ℝ} {accuracy : ℕ → ℝ}
    (hK : 0 < K) (hB : 0 < B)
    (aix : ∀ k, (H k).r₀⁻¹ ^ 2 < K)
    (hconstant : ∀ k, (H k).awW = B)
    (horn : ∀ k, apt (Q k).extension (accuracy k))
    (hx : ∀ k, x k ∈ (horn k).carrier)
    (fq : ∀ k, ∀ y ∈ (horn k).aa4,
      ((Q k).extension.extended.connection (T k)).aF y ≤ K) :
    ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in atTop,
      (a10 H Q x hpos hdiv).aj2 k A ⊆ (horn k).carrier := by
  obtain ⟨d, hd, bSo⟩ := xXq.{u} hK hB
  intro A _
  have cQ : Tendsto (fun k => A /
      Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hdiv)).const_mul A
  filter_upwards [hdiv.eventually (eventually_ge_atTop (2 * K)),
    cQ.eventually (gt_mem_nhds hd)] with k tW aao
  have lU := bSo jo (H k) (Q k).extension (aix k)
    (hconstant k) (horn k) (fq k) (x k) (hx k) tW
  intro y hy
  apply lU
  exact lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal aao.le)
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
section Reindex
variable (S : aew.{u}) (phi : ℕ → ℕ) (jw : StrictMono phi)
def dU7 : aew.{u} where
  flow k := S.flow (phi k)
  base k := S.base (phi k)
  aez k := S.aez (phi k)
  bts := S.bts.comp jw.tendsto_atTop
@[simp] theorem afks (k : ℕ) :
    (dU7 S phi jw).flow k = S.flow (phi k) := rfl
@[simp] theorem afkt (k : ℕ) :
    (dU7 S phi jw).base k = S.base (phi k) := rfl
@[simp] theorem afku (k : ℕ) :
    (dU7 S phi jw).scale k = S.scale (phi k) := rfl
@[simp] theorem afkv (k : ℕ) (A : ℝ) :
    (dU7 S phi jw).aj2 k A = S.aj2 (phi k) A := rfl
def xVb {epsilon C kappa r₀ mu : ℝ}
    (H : bf6 S epsilon C kappa r₀ mu) :
    bf6 (dU7 S phi jw) epsilon C kappa r₀ mu where
  epsilon_pos := H.epsilon_pos
  C_pos := H.C_pos
  aqS := H.aqS
  radius_pos := H.radius_pos
  branch k := H.branch (phi k)
  canonical k := H.canonical (phi k)
  awW := H.awW
  bGd := H.bGd
  lM6_bound k := H.lM6_bound (phi k)
  dp1 k := H.dp1 (phi k)
  bXL A hA := jw.tendsto_atTop.eventually (H.bXL A hA)
  asd_at_zero A hA := jw.tendsto_atTop.eventually (H.asd_at_zero A hA)
  cJD := H.cJD
  eTU A hA := jw.tendsto_atTop.eventually (H.eTU A hA)
end Reindex
section Terminal
end Terminal
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.aEd
private theorem xZe
    {f : n6 → ℝ} {x : n6}
    (hf : Ql ℝ ∞ f x) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i : Fin 3,
      ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ f y (oK i)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ 3 * C := by
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hev (i : Fin 3) :
      (iteratedFDeriv ℝ m (fderiv ℝ f) x v) (oK i) =
        iteratedFDeriv ℝ m (fun y => fderiv ℝ f y (oK i)) x v := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (oK i)).iteratedFDeriv_comp_left
      (hf.fderiv_right (m := ∞) (by simp)) (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)
    exact (congrArg (fun T => T v) h).symm
  have h := cAB
    (iteratedFDeriv ℝ m (fderiv ℝ f) x v)
    (show 0 ≤ C * ∏ i, ‖v i‖ by positivity) (fun i => by
      rw [hev i]
      exact (ContinuousMultilinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hb i) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  exact h.trans_eq (by ring)
private theorem im9
    {f g : n6 → ℝ} {x : n6}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x)
    (m : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (aO6 : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (bq4 : ∀ j, j ≤ m → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ m * A * B := by
  have h := dDl hf hg m
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (aO6 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (by positivity))
        (bq4 (m - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ m * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose m
private theorem fjY
    {ι : Type*} [Fintype ι] {f : ι → n6 → ℝ}
    {x : n6} (hf : ∀ i, Ql ℝ ∞ (f i) x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ i, f i y) x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m (f i) x‖ := by
  have heq := iteratedFDeriv_sum_apply (u := Finset.univ) (n := m)
    (fun i _ => (hf i).of_le (by exact_mod_cast le_top))
  have hfun : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    simp only [Finset.sum_apply]
  rw [hfun, heq]
  exact norm_sum_le _ _
theorem xZf (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : aZ) (s : ℝ) (a b d : Fin 3)
      (j : ℕ), j ≤ m →
      ‖iteratedFDeriv ℝ j (fun p => akc 0
        (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)‖ ≤ C := by
  classical
  let q₀ : aZ := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩
  let A : Fin (m + 1) × Fin 3 × Fin 3 × Fin 3 → ℝ := fun a =>
    ‖iteratedFDeriv ℝ a.1.val (fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q₀) p a.2.1 a.2.2.1 a.2.2.2) 0‖
  refine ⟨1 + ∑ a, A a, by positivity, ?_⟩
  intro q s a b d j hj
  have ht := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := fun p => akc 0
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) j (0, s) 0
  simp only [fTl, zero_add] at ht
  rw [← ht, fgO 0 q₀ q]
  exact (Finset.single_le_sum (f := A) (fun _ _ => norm_nonneg _) (Finset.mem_univ
    (⟨j, Nat.lt_succ_of_le hj⟩, a, b, d))).trans (le_add_of_nonneg_left zero_le_one)
private theorem pRx
    (q : aZ) {B : abl} {x : n6}
    (hB : ∀ a b : Fin 3, Ql ℝ ∞ (fun y =>
      vh B (chartAt (Qa ℝ (Fin 2)) q) y a b -
        ab6 0 (chartAt (Qa ℝ (Fin 2)) q) y a b) x)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Ql ℝ ∞ (fun y => abt 0
      (chartAt (Qa ℝ (Fin 2)) q) B k y a) x := by
  induction k with
  | zero => exact hB (a 0) (a 1)
  | succ k ih =>
    exact (((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply contDiffAt_const).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (bqS (by norm_num) q j (a 0) (a i.succ)).contDiffAt.mul
          (ih (Function.update (fun l => a l.succ) i j)))
theorem xZg (K m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qg (Qa ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qi M] [Qm M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), K ≤ ⌊N.epsilon⁻¹⌋₊ →
      ∀ j : ℕ, j ≤ m → ∀ k : ℕ, k + j ≤ K →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ a : Fin (2 + k) → Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => abt 0
          (chartAt (Qa ℝ (Fin 2)) q) N.azh k y a) (0, s)‖ ≤
          C * N.epsilon := by
  classical
  induction m with
  | zero =>
    refine ⟨(2 : ℝ) ^ (2 + K), by positivity, ?_⟩
    intro M _ _ _ _ _ _ _ g N hK j hj k hk q s hs a
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (N.fTg q hs
      (by omega) a).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) N.epsilon_pos.le)
  | succ m ih =>
    obtain ⟨C, hC, hCb⟩ := ih
    obtain ⟨D, hD, hDb⟩ := xZf m
    let A : ℝ := C + ((2 + K : ℕ) : ℝ) * 3 * (2 : ℝ) ^ m * D * C
    have hA : 0 < A := by dsimp [A]; positivity
    refine ⟨C + 3 * A, by positivity, ?_⟩
    intro M _ _ _ _ _ _ _ g N hK j hj k hk q s hs a
    have hε := N.epsilon_pos
    by_cases hjm : j ≤ m
    · exact (hCb N hK j hjm k hk q hs a).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) N.epsilon_pos.le)
    have hjEq : j = m + 1 := by omega
    subst j
    let c := chartAt (Qa ℝ (Fin 2)) q
    let T := fun (b : Fin (2 + k) → Fin 3) y =>
      abt 0 c N.azh k y b
    have yJ (b d : Fin 3) : Ql ℝ ∞ (fun y =>
        vh N.azh c y b d -
          ab6 0 c y b d) (0, s) := by
      apply ((N.esV.1 q b d).contDiffAt ?_).sub
        (a22 0 q b d).contDiffAt
      rw [bfL]
      exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs⟩
    have hTs (b : Fin (2 + k) → Fin 3) : Ql ℝ ∞ (T b) (0, s) :=
      pRx q yJ k b
    have hTb (l : ℕ) (hl : l ≤ m) (b : Fin (2 + k) → Fin 3) :
        ‖iteratedFDeriv ℝ l (T b) (0, s)‖ ≤ C * N.epsilon :=
      hCb N hK l hl k (by omega) q hs b
    have hd (i : Fin 3) :
        ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ (T a) y
          (oK i)) (0, s)‖ ≤ A * N.epsilon := by
      let F := fun (b : Fin (2 + k)) (d : Fin 3) y =>
        akc 0 c y d i (a b) * T (Function.update a b d) y
      have hFs (b : Fin (2 + k)) (d : Fin 3) : Ql ℝ ∞ (F b d) (0, s) :=
        (bqS (by norm_num) q d i (a b)).contDiffAt.mul (hTs _)
      have hFb (b : Fin (2 + k)) (d : Fin 3) :
          ‖iteratedFDeriv ℝ m (F b d) (0, s)‖ ≤ (2 : ℝ) ^ m * D * (C * N.epsilon) :=
        im9
          (bqS (by norm_num) q d i (a b)).contDiffAt
          (hTs _) m hD.le (hDb q s d i (a b)) (fun l hl => hTb l hl _)
      have hsum : ‖iteratedFDeriv ℝ m (fun y => ∑ b, ∑ d, F b d y) (0, s)‖ ≤
          ((2 + K : ℕ) : ℝ) * 3 * ((2 : ℝ) ^ m * D * (C * N.epsilon)) := by
        calc
          _ ≤ ∑ b, ‖iteratedFDeriv ℝ m (fun y => ∑ d, F b d y) (0, s)‖ :=
            fjY (fun b => ContDiffAt.sum fun d _ => hFs b d) m
          _ ≤ ∑ b, ∑ d, ‖iteratedFDeriv ℝ m (F b d) (0, s)‖ :=
            Finset.sum_le_sum fun b _ => fjY (hFs b) m
          _ ≤ ∑ _b : Fin (2 + k), ∑ _d : Fin 3,
              (2 : ℝ) ^ m * D * (C * N.epsilon) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d _ => hFb b d
          _ = ((2 + k : ℕ) : ℝ) * 3 * ((2 : ℝ) ^ m * D * (C * N.epsilon)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          _ ≤ _ := by
            gcongr
            omega
      let V := fun y => abt 0 c N.azh
        (k + 1) y (Fin.cons i a)
      have hVs : Ql ℝ ∞ V (0, s) :=
        pRx q yJ (k + 1) (Fin.cons i a)
      have hVb : ‖iteratedFDeriv ℝ m V (0, s)‖ ≤ C * N.epsilon :=
        hCb N hK m le_rfl (k + 1) (by omega) q hs (Fin.cons i a)
      have hrec : (fun y => fderiv ℝ (T a) y (oK i)) =
          V + fun y => ∑ b, ∑ d, F b d y := by
        funext y
        dsimp [V, T, F, abt, awk]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hrec, iteratedFDeriv_add_apply (hVs.of_le (by exact_mod_cast le_top))
        ((ContDiffAt.sum fun b _ => ContDiffAt.sum fun d _ => hFs b d).of_le
          (by exact_mod_cast le_top))]
      exact (norm_add_le _ _).trans ((add_le_add hVb hsum).trans_eq (by dsimp [A]; ring))
    have hbound := xZe (hTs a) m
      (show 0 ≤ A * N.epsilon by positivity) hd
    exact hbound.trans (by nlinarith [mul_pos hC N.epsilon_pos])
end PoincareMT.aEd
namespace PoincareMT.d9
theorem xZh (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qg (Qa ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qi M] [Qm M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), K ≤ ⌊N.epsilon⁻¹⌋₊ →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ r : ℕ, r ≤ K → ∀ i j : Fin 3,
        ‖iteratedFDeriv ℝ r (fun p =>
          vh N.azh
            (chartAt (Qa ℝ (Fin 2)) q) p i j -
          ab6 0 (chartAt (Qa ℝ (Fin 2)) q) p i j) (0, s)‖ ≤
            C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := aEd.xZg.{u} K K
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g N hK q s hs r hr i j
  exact hbound N hK r hr 0 (by simpa using hr) q hs ![i, j]
theorem xZi (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qg (Qa ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qi M] [Qm M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), K ≤ ⌊N.epsilon⁻¹⌋₊ →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ r : ℕ, r ≤ K → ∀ i j : Fin 3,
        ‖iteratedFDeriv ℝ r (fun x =>
          N.bv2 q s x
              (afE i) (afE j) -
            aYb x
              (afE i) (afE j)) 0‖ ≤
            C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := xZh.{u} K
  let T := (RiemannianMetric.alu 2).symm
  let A := max 1 ‖T.toContinuousLinearMap‖
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨C * A ^ K, mul_pos hC (pow_pos (lt_of_lt_of_le zero_lt_one hA) _), ?_⟩
  intro M _ _ _ _ _ _ _ g N hK q s hs r hr i j
  have hε := N.epsilon_pos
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
  have h := Poincare.Analysis.Calculus.fgZ
    T (fun p => E ((0, s) + p)) r 0
  simp only [map_zero, iteratedFDeriv_comp_add_left, add_zero] at h
  have hpow : ‖T.toContinuousLinearMap‖ ^ r ≤ A ^ K :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) r).trans
      (pow_le_pow_right₀ hA hr)
  exact h.trans ((mul_le_mul (hbound N hK q hs r hr i j) hpow
    (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by ring))
theorem xZj :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qg (Qa ℝ (Fin 3)) M]
      [Qh (𝓡 3) ∞ M] [Qi M] [Qm M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g), N.epsilon ≤ 1 / 4 →
      ∀ (q : aZ) {s : ℝ}, s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ r : ℕ, r ≤ 4 → ∀ i j : Fin 3,
        ‖iteratedFDeriv ℝ r (fun x =>
          N.bv2 q s x
              (afE i) (afE j) -
            aYb x
              (afE i) (afE j)) 0‖ ≤
            C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := xZi.{u} 4
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g N cQ
  apply hbound N
  apply (Nat.le_floor_iff (inv_nonneg.mpr N.epsilon_pos.le)).mpr
  norm_num only [Nat.cast_ofNat]
  rw [← one_div, le_div_iff₀ N.epsilon_pos]
  linarith
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bF2
theorem fTb {ε δ : ℝ} (a s : ℝ) {B : abl}
    (hB : akJ ε B)
    (bJa : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (hsub : MapsTo (fun t : ℝ => a * t + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹)) :
    akJ δ (pullback a s B) := by
  intro q i j
  simp only [fkk a s B bJa]
  apply contDiffOn_const.mul
  apply (hB q i j).comp ?_ (fun p hp => ⟨hp.1, hsub hp.2⟩)
  exact (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)).contDiffOn
theorem jWI {ε δ : ℝ} (c a s : ℝ) {B : abl}
    (hB : akJ ε B)
    (bJa : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (hsub : MapsTo (fun t : ℝ => a * t + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹)) :
    akJ δ (fun z v w => c * pullback a s B z v w) := by
  intro q i j
  exact contDiffOn_const.mul (fTb a s hB bJa hsub q i j)
theorem x3T {ε δ c a : ℝ}
    (ha : 0 < a) (bTa : a ≤ 1) (hca : c * a ^ 2 = 1) (s : ℝ)
    (B : abl) (hB : akJ ε B)
    (bJa : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (hsub : MapsTo (fun t : ℝ => a * t + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹))
    (order : ℕ) (z : e8) (hz : z.2 ∈ Ioo (-δ⁻¹) δ⁻¹)
    {θ : ℝ} (hθ : 0 < θ) :
    θ * ah1 0 (fun z v w => c * pullback a s B z v w)
        order z ≤
      θ * (1 + θ) * (2 * (c - 1) ^ 2) +
        (1 + θ) * c ^ 2 * ah1 0 B order (space a s z) := by
  have hs := jWI c a s hB bJa hsub
  have hm : akJ δ
      (fun z v w => c * pullback a s (ada 0) z v w) := by
    rw [l5w hca]
    intro q i j
    exact (a22 _ q i j).contDiffOn
  have heq : bmS.cJc 0
      (fun z v w => c * pullback a s B z v w)
      (fun z v w => c * pullback a s (ada 0) z v w) =
        fob c a s B := by
    funext z v w
    dsimp only [bmS.cJc, fob]
    ring
  have hh := bmS.fjZ
    (by norm_num : (0 : ℝ) < 1) _ _ hs hm order z hz hθ
  rw [heq, pS9 hca (by norm_num : (0 : ℝ) ≠ 1)] at hh
  simp only [sub_zero, mul_one, div_one] at hh
  apply hh.trans
  apply add_le_add_right
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (x3X c a s ha bTa B bJa order z)
    (show 0 ≤ 1 + θ by linarith)
end PoincareMT.bF2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.nD
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qg (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qh (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qi L.carrier.carrier := L.carrier.measurableSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qm L.carrier.carrier := L.carrier.borelSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    T2Space L.carrier.carrier := L.carrier.t2Space
private local instance {J : Set ℝ} {L : akC.{u} J} :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} {L : akC.{u} J} :
    SecondCountableTopology L.carrier.carrier := L.carrier.abd
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qq L.carrier.carrier := L.connectedSpace
theorem wOK
    (L : akC.{u} (acV ⊤)) {kappa delta : ℝ}
    (A : cS4 L kappa)
    (N : amh A.certificate.solution 0 delta) (hcenter : N.center = L.base) :
    ∃ N' : d9 (L.flow.metric 0), N'.center = L.base ∧ N'.epsilon = delta ∧
      aiP N'.epsilon (Ioc (-1 : ℝ) 0)
        (fun s => oP (L.flow.metric s) N'.cO) := by
  let S := A.certificate.solution
  have hpair : (⟨S.flow.metric 0, S.flow.connection 0⟩ :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g) =
      ⟨L.flow.metric 0, L.flow.connection 0⟩ :=
    Sigma.ext (A.certificate.ahN 0 le_rfl) (A.a9U 0 le_rfl)
  have hscalar := congrArg (fun gd :
      Σ g : RiemannianMetric 3 L.carrier.carrier, aO g =>
      gd.2.aF L.base) hpair
  change (S.flow.connection 0).aF L.base =
    (L.flow.connection 0).aF L.base at hscalar
  rw [L.bC9] at hscalar
  have lNc : (S.flow.connection 0).aF N.center = 1 := by
    rw [hcenter]
    exact hscalar
  let N' := N.adU.iro (A.certificate.ahN 0 le_rfl)
  obtain ⟨hepsilon, baI, apV⟩ :=
    N.adU.psc (A.certificate.ahN 0 le_rfl)
  refine ⟨N', baI.trans (N.bhz.trans hcenter),
    hepsilon.trans N.aZU, ?_⟩
  rw [hepsilon, N.aZU]
  apply N.aj0.congr_cylinder
  intro s hs z _ v w
  rw [lNc, div_one, zero_add, one_mul, A.certificate.ahN s hs.2, apV]
variable {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [T3Space M] [Qi M] [Qm M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
theorem wOL
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop)
    (C : ab9
      (bo4 (G) p mo aG4) (acV ⊤))
    {kappa delta epsilon : ℝ} (A : cS4 C.limit kappa)
    (N : amh A.certificate.solution 0 delta)
    (hcenter : N.center = C.limit.base) (hepsilon : 0 < epsilon)
    (irs : epsilon < 1 / 2) (hdelta : delta ≤ epsilon / 4) :
    ∀ᶠ k : ℕ in atTop,
      ∃ Ns : zS (G) (p (C.subsequence k)).1 epsilon,
        Ns.center = (p (C.subsequence k)).2 := by
  obtain ⟨N', baI, byk, lZ⟩ :=
    wOK C.limit A N hcenter
  have hJ : UniqueDiffOn ℝ (acV ⊤) := by
    rw [A.domain_eq]
    exact uniqueDiffOn_Iic _
  have hJI : Icc (-1 : ℝ) 0 ⊆ acV ⊤ := by
    rw [A.domain_eq]
    exact fun _ hs => hs.2
  exact wOM R p mo aG4 C
    hJ hJI N' baI hepsilon irs (byk.trans_le hdelta) lZ
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
variable {n : ℕ} {I : mO}
  {F : bY n (Qa ℝ (Fin n)) I.domain}
set_option backward.isDefEq.respectTransparency false in
theorem w1v
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    {T aUx tau : ℝ} (L : an6 F T aUx) (hT : T ∈ I.domain)
    (kB : 0 < tau) (hmax : tau ≤ aUx) (p : Qa ℝ (Fin n))
    (E : acB (aY6 R asq) T
      (R.product.amx.tol9 (⟨T, hT⟩, p))) :
    ∃ Z, (Z, Real.sqrt tau) ∈ E.domain := by
  obtain ⟨q, hq0, _, aKC⟩ := L.lQY 0 tau le_rfl kB hmax p p
  obtain ⟨A⟩ := L.fNH 0 tau le_rfl kB hmax q
    (L.d7X 0 tau le_rfl kB hmax q aKC)
  obtain ⟨Z, hZ⟩ := wSt (lQW R asq q)
    (lQV R asq q A.path) (jQF R asq q A.path)
    (fun _ hs W => w1s R asq q A hs W)
  let xq : (aY6 R asq).Point :=
    R.product.amx.tol9
      (⟨T - 0, q.agF 0 ⟨le_rfl, q.ordered.le⟩⟩, q.curve 0)
  have H : ∃ (Z : (aY6 R asq).Horizontal xq)
      (y : (aY6 R asq).Point),
      Nonempty (aIj (aY6 R asq)
        T tau xq y Z) := ⟨Z, _, hZ⟩
  have hx : xq = R.product.amx.tol9 (⟨T, hT⟩, p) := by
    apply congrArg R.product.amx.tol9
    exact Prod.ext (Subtype.ext (sub_zero T)) hq0
  rw [hx] at H
  obtain ⟨Z, y, hy⟩ := H
  refine ⟨Z, (E.dnr Z (Real.sqrt tau) (Real.sqrt_pos.mpr kB)).mpr ?_⟩
  simpa only [Real.sq_sqrt kB.le] using (show ∃ y,
    Nonempty (aIj (aY6 R asq)
      T tau (R.product.amx.tol9 (⟨T, hT⟩, p)) y Z) from ⟨y, hy⟩)
theorem w1w
    (R : asF F.metric I)
    (asq : a0G R.aIM)
    (C : gzv (aY6 R asq))
    {T aUx tau : ℝ} (L : an6 F T aUx) (hT : T ∈ I.domain)
    (kB : 0 < tau) (hmax : tau ≤ aUx) (p : Qa ℝ (Fin n)) :
    ∃ E : acB (aY6 R asq) T
      (R.product.amx.tol9 (⟨T, hT⟩, p)),
      Nonempty (alT (aY6 R asq) T tau
        (R.product.amx.tol9 (⟨T, hT⟩, p)) E) := by
  have hbase : (aY6 R asq).e9.rW
      (R.product.amx.tol9 (⟨T, hT⟩, p)) = T :=
    R.product.amx.asE _
  obtain ⟨E⟩ := C.family T _ hbase
  exact ⟨E, C.stable T tau _ hbase kB E
    (w1v R asq L hT kB hmax p E)⟩
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem g71
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qq M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ y : M, ∀ u v : Qe (𝓡 n) y,
      -K ≤ D.oH y u v)
    (p x : M) (hpx : p ≠ x) :
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ rho y) ∧
      g.inner x (D.gradient rho x) (D.gradient rho x) = 1 ∧
      ∀ w : Qe (𝓡 n) x,
        D.k8 rho x w w ≤
          (4 / (3 * (g.edist p x).toReal) + K * (g.edist p x).toReal / 4) *
            g.inner x w w := by
  obtain ⟨ε, γ, R, L, e, v, B, hε, hγ, hγ0, hγ1, bgH, hR, hdR,
      hL, hnorm, he, he0, hed, ads, hv, hv0, hx, aB7, hsplit,
      hleft, hmin, hi, hvB, hBU, heB, hB, hBi, hzero, ceo, arJ⟩ :=
    g.jfC D hcomplete p x hpx
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  have hxB : B v = x := (heB hvB).symm.trans hx
  have hxmem : x ∈ B.target := hxB ▸ B.map_source hvB
  have eHR := ceo.contMDiffAt (B.open_target.mem_nhds hxmem)
  have kJl : ‖B.symm x‖ = (1 - 1 / 4) * (g.edist p x).toReal := by
    rw [show B.symm x = v by rw [← hxB, B.left_inv hvB]]
    exact aB7
  refine ⟨B.target, (fun y => (1 / 4) * (g.edist p x).toReal + ‖B.symm y‖),
    B.open_target, hxmem, contMDiffOn_const.add ceo, ?_, arJ, ?_, ?_⟩
  · dsimp only
    rw [kJl]
    ring
  · rw [D.d2Q (eHR.mdifferentiableAt (by simp))]
    have h := g.jgk D B heB hB hBi hvB hv0
      (g.djP D he hnorm (fun w hw => (ads w hw).1) v hv)
    rw [hx] at h
    exact h
  · intro w
    rw [D.e82 eHR]
    have h := g.tuq D hK hsec he hnorm
      (fun z hz => (ads z hz).1) B heB hB hBi hv hvB hv0 hmin
      (show TangentSpace (𝓡 n) (e v) from w)
    rw [hx, aB7] at h
    convert h using 1
    ring
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem kNF
    {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qq M]
    [Qg (Qa ℝ (Fin (m + 1))) M]
    [Qh (𝓡 (m + 1)) ∞ M]
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ y : M, ∀ v : Qe (𝓡 (m + 1)) y,
      -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.e4 y v v)
    (p x : M) (hpx : p ≠ x) :
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ rho y) ∧
      g.inner x (D.gradient rho x) (D.gradient rho x) = 1 ∧
      D.laplacian rho x ≤
        2 * (m : ℝ) / (g.edist p x).toReal + (m : ℝ) * k := by
  have akF : 0 < g.edist p x := by
    let : Bundle.RiemannianBundle (Qe (𝓡 (m + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qo (Qa ℝ (Fin (m + 1)))
        (Qe (𝓡 (m + 1)) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) M
    exact edist_pos.mpr hpx
  have hr : 0 < (g.edist p x).toReal :=
    ENNReal.toReal_pos akF.ne' (g.edist_ne_top p x)
  let R := (g.edist p x).toReal + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hcomplete p x
  obtain ⟨L, e, hL, he, he0, hed, hrad⟩ :=
    g.fGW hcomplete (γ (1 / 4)) hR
  have ow := fun w hw => (hrad w hw).1
  have oM := fun w hw t ht => ((hrad w hw).2 t ht).1
  obtain ⟨v, hv, hnorm, hx, hsplit, hmatch⟩ := g.oab
    hε hγ hγ0 hγ1 hmin (by dsimp [R]; linarith) L e hL he0 hed ow
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; positivity)
  have epb := he.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (show (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ Metric.ball 0 R by simpa using hR))
  have oC := gqi
    (epb.mdifferentiableAt (by simp)) he0 hed
  have wL : e ((-1 / 3 : ℝ) • v) = p := by
    have h := (hmatch (-1 / 3) (by norm_num)).self_of_nhds
    norm_num only [show (3 / 4 : ℝ) * (-1 / 3) + 1 / 4 = 0 by ring] at h
    simpa only [neg_div] using h.trans hγ0
  have fGX : g.edist (e ((-1 / 3 : ℝ) • v)) (e v) =
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖v‖) := by
    rw [wL, hx, hnorm, show (4 / 3 : ℝ) * ((3 / 4) * (g.edist p x).toReal) =
      (g.edist p x).toReal by ring, ENNReal.ofReal_toReal (g.edist_ne_top p x)]
  have j6 := g.oac
    D he oC ow oM hv hv0 fGX
  have gqj : g.edist (γ (1 / 4)) (e v) = ENNReal.ofReal ‖v‖ := by
    have h := hmin (1 / 4) (by norm_num) 1 (by norm_num)
    rw [hγ1] at h
    rw [hx, h, hnorm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
      ENNReal.ofReal_toReal (g.edist_ne_top p x)]
    norm_num
  have hi := g.kT9 D he he0 oC
    ow oM hv hv0 gqj j6
  have hbound : ∀ w ∈ Metric.ball 0 R,
      g.edist (γ (1 / 4)) (e w) ≤ ENNReal.ofReal ‖w‖ := by
    intro w hw
    simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
      ((hrad w hw).2 1 (by simp)).2
  exact g.tqO D hm p (γ (1 / 4)) x he
    (g.bZM (γ (1 / 4)) epb he0 hed hL)
    ow hbound hk m5 hv hv0 hx hsplit (by rw [hnorm]; linarith) hi
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
private theorem jfB {r : ℝ → ℝ} {t : ℝ}
    (hr : Ql ℝ 2 r t) :
    deriv (deriv (fun s => r s ^ 2)) t =
      2 * deriv r t ^ 2 + 2 * r t * deriv (deriv r) t := by
  have fO : deriv (fun s => r s ^ 2) =ᶠ[𝓝 t]
      (fun s => 2 * r s * deriv r s) := by
    filter_upwards [hr.eventually (by norm_num)] with s hs
    convert! ((hs.differentiableAt (by norm_num)).hasDerivAt.pow 2).deriv using 1
    simp
  have hrd : DifferentiableAt ℝ (deriv r) t :=
    (hr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd := (((hr.differentiableAt (by norm_num)).hasDerivAt.const_mul 2).mul
    hrd.hasDerivAt).deriv
  change deriv (fun s => 2 * r s * deriv r s) t =
    2 * deriv r t * deriv r t + 2 * r t * deriv (deriv r) t at hd
  rw [fO.deriv_eq, hd]
  ring
private theorem txX {r : ℝ → ℝ} {t l C : ℝ}
    (hr : Ql ℝ 2 r t) (hrpos : 0 < r t) (hl : 0 ≤ l)
    (hbound : deriv (deriv (fun s => r s ^ 2)) t ≤ 2 * C) :
    deriv (deriv (fun s => (l + r s) ^ 2)) t ≤ 2 * (1 + l / r t) * C := by
  rw [jfB hr] at hbound
  have hshift := jfB ((contDiffAt_const (c := l)).add hr)
  simp only [deriv_const_add'] at hshift
  rw [hshift]
  apply (mul_le_mul_iff_of_pos_right hrpos).mp
  have heq : (2 * (1 + l / r t) * C) * r t = 2 * (r t + l) * C := by
    field_simp [ne_of_gt hrpos]
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hbound (add_nonneg hrpos.le hl)
  nlinarith [mul_nonneg hl (sq_nonneg (deriv r t))]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem txY
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    {e : Qa ℝ (Fin n) → M} {R l : ℝ} (hl : 0 ≤ l)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v)) {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : Qf (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hBi : Qj (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0) (hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    {γ : ℝ → M} {I : Set ℝ} {t : ℝ}
    (hγ : g.og γ I) (ht : t ∈ I) (hx : e v = γ t) :
    deriv (deriv (fun s => (l + ‖B.symm (γ s)‖) ^ 2)) t ≤
      2 * (1 + l / ‖v‖) *
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
  let u := B.symm ∘ γ
  have hxB : B v = γ t := (heB hvB).symm.trans hx
  have htB : γ t ∈ B.target := hxB ▸ B.map_source hvB
  have hut : u t = v := by dsimp [u]; rw [← hxB, B.left_inv hvB]
  have hγt := Conjugate.Realization.aVh hγ ht
  have hu : Ql ℝ ∞ u t := contMDiffAt_iff_contDiffAt.mp
    ((hBi.contMDiffAt (B.open_target.mem_nhds htB)).comp t hγt)
  have r8 : (e ∘ u) =ᶠ[𝓝 t] γ := by
    filter_upwards [hγt.continuousAt.preimage_mem_nhds (B.open_target.mem_nhds htB)] with s hs
    change e (B.symm (γ s)) = γ s
    rw [heB (B.map_target hs), B.right_inv hs]
  have het : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (u t) := by
    rw [hut]
    exact he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)
  have hit : (mfderiv (𝓡 n) (𝓡 n) e (u t)).IsInvertible := hut ▸ hi
  have azn := g.nPq het hit.bijective hu hγ ht r8
  have hbound := g7r.txW g D hsec he hnorm ads
    (hut ▸ hv) (hut ▸ hv0) hit.bijective (hut ▸ hmin)
    (hu.of_le (by norm_cast)) azn
  rw [g.nPr (het.mdifferentiableAt (by simp))
    (hu.differentiableAt (by simp)) r8] at hbound
  have hr : Ql ℝ 2 (fun s => ‖u s‖) t :=
    ((contDiffAt_norm ℝ (hut ▸ hv0)).comp t hu).of_le (by norm_cast)
  have h := txX hr (by rw [hut]; exact norm_pos_iff.mpr hv0) hl hbound
  rw [hut] at h
  exact h
variable [T3Space M] [Qq M]
theorem txZ
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p : M) {γ : ℝ → M} {I : Set ℝ} {t δ : ℝ}
    (hγ : g.og γ I) (ht : t ∈ I) (hpx : p ≠ γ t)
    (hδ : 0 < δ) (aqE : δ ≤ 1 / 2) :
    ∃ u : ℝ → ℝ, Ql ℝ 2 u t ∧
      u t = (g.edist p (γ t)).toReal ^ 2 ∧
      (∀ᶠ s in 𝓝 t, (g.edist p (γ s)).toReal ^ 2 ≤ u s) ∧
      deriv (deriv u) t ≤ 2 / (1 - δ) *
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
  obtain ⟨ε, η, R, L, e, v, B, hε, hη, hη0, hη1, bRU, hR, hdR,
      hL, hnorm, he, he0, hed, ads, hv, hv0, hx, aB7, hsplit,
      hleft, hmin, hi, hvB, hBU, heB, hB, hBi, hzero, ceo, arJ⟩ :=
    g.jfC D hcomplete p (γ t) hpx hδ aqE
  let d := (g.edist p (γ t)).toReal
  have hd : 0 < d := by
    have := norm_pos_iff.mpr hv0
    rw [aB7] at this
    dsimp [d]
    nlinarith [ENNReal.toReal_nonneg (a := g.edist p (γ t))]
  have hxB : B v = γ t := (heB hvB).symm.trans hx
  have htB : γ t ∈ B.target := hxB ▸ B.map_source hvB
  have hγt := Conjugate.Realization.aVh hγ ht
  have fDb : ‖B.symm (γ t)‖ = (1 - δ) * d := by
    rw [← hxB, B.left_inv hvB]
    exact aB7
  let u : ℝ → ℝ := fun s => (δ * d + ‖B.symm (γ s)‖) ^ 2
  have hu : Ql ℝ 2 u t := by
    have hr := (ceo.contMDiffAt (B.open_target.mem_nhds htB)).comp t hγt
    exact ((contDiffAt_const.add (contMDiffAt_iff_contDiffAt.mp hr)).pow 2).of_le
      (by norm_cast)
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · dsimp [u]
    rw [fDb]
    change (δ * d + (1 - δ) * d) ^ 2 = d ^ 2
    ring
  · filter_upwards [hγt.continuousAt.preimage_mem_nhds
      (B.open_target.mem_nhds htB)] with s hs
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (arJ (γ s) hs) 2
  · have hi1 : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
      have h := hi 1 (by simp)
      rw [one_smul] at h
      exact h
    have h := g.txY D hsec
      (mul_nonneg hδ.le hd.le) he hnorm (fun w hw => (ads w hw).1)
      B heB hBi hv hvB hv0 hi1 hmin hγ ht hx
    have hcoef : 2 * (1 + δ * d / ‖v‖) = 2 / (1 - δ) := by
      rw [aB7]
      change 2 * (1 + δ * d / ((1 - δ) * d)) = 2 / (1 - δ)
      field_simp [ne_of_gt hd, show 1 - δ ≠ 0 by linarith]
      ring
    rw [hcoef] at h
    exact h
theorem nQm
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (p : M) {γ : ℝ → M} {I : Set ℝ} {t : ℝ}
    (hγ : g.og γ I) (ht : t ∈ I) (hpx : p ≠ γ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, Ql ℝ 2 u t ∧
      u t = (g.edist p (γ t)).toReal ^ 2 ∧
      (∀ᶠ s in 𝓝 t, (g.edist p (γ s)).toReal ^ 2 ≤ u s) ∧
      deriv (deriv u) t ≤ 2 *
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) + ε := by
  let C := g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
  have hC : 0 ≤ C := by
    by_cases hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = 0
    · simp [C, hv]
    · exact (g.pos _ _ hv).le
  let δ := min (1 / 4 : ℝ) (ε / (4 * (C + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have bOb : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : δ * (4 * (C + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp (min_le_right _ _)
  obtain ⟨u, hu, ayF, arJ, hbound⟩ :=
    g.txZ D hcomplete hsec p hγ ht hpx
      hδ (by linarith)
  refine ⟨u, hu, ayF, arJ, hbound.trans ?_⟩
  change 2 / (1 - δ) * C ≤ 2 * C + ε
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0 < 1 - δ)).mpr
  nlinarith [mul_nonneg hC hδ.le, mul_le_mul_of_nonneg_left bOb hε.le]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qq M] [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
omit [T3Space M] [Qq M] in
private theorem txR {g : RiemannianMetric n M} {γ : ℝ → M}
    (hγ : g.og γ (Icc 0 1)) :
    ∃ ε : ℝ, 0 < ε ∧ g.og γ (Ioo (-ε) (1 + ε)) := by
  obtain ⟨U, hU, h0U, hγU⟩ := hγ.eJj (by simp : (0 : ℝ) ∈ Icc 0 1)
  obtain ⟨V, hV, h1V, hγV⟩ := hγ.eJj (by simp : (1 : ℝ) ∈ Icc 0 1)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h1V)
  refine ⟨min r s, lt_min hr hs, fun t ht => ?_⟩
  by_cases h0 : t < 0
  · apply hγU t (hrU ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]
    linarith [min_le_left r s, ht.1]
  by_cases h1 : 1 < t
  · apply hγV t (hsV ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]
    linarith [min_le_right r s, ht.2]
  exact hγ t ⟨le_of_not_gt h0, le_of_not_gt h1⟩
theorem n91
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) {γ : ℝ → M}
    (hγ : g.og γ (Icc 0 1)) (hneq : γ 0 ≠ γ 1)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist (γ 0) (γ 1)) :
    ∃ (R : ℝ) (e : Qa ℝ (Fin n) → M)
      (v : Qa ℝ (Fin n))
      (B : Qf (Qa ℝ (Fin n)) M),
      Qj (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R) ∧
      (∀ a b, g.c7 e 0 a b = inner ℝ a b) ∧
      (∀ w ∈ Metric.ball 0 R,
        g.og (fun r : ℝ => e (r • w))
          {r : ℝ | r • w ∈ Metric.ball 0 R}) ∧
      v ∈ Metric.ball 0 R ∧ v ≠ 0 ∧ e v = γ 1 ∧
      ‖v‖ = (g.edist (γ 0) (γ 1)).toReal / 2 ∧
      ((fun r : ℝ => e (r • v)) =ᶠ[𝓝 1] (fun r => γ (r / 2 + 1 / 2))) ∧
      v ∈ B.source ∧ EqOn e B B.source ∧
      Qj (𝓡 n) (𝓡 n) ∞ B.symm B.target ∧
      (∀ y ∈ B.target,
        (g.edist (γ 0) y).toReal ≤
          (g.edist (γ 0) (γ 1)).toReal / 2 + ‖B.symm y‖) := by
  obtain ⟨ε, hε, txS⟩ := txR hγ
  let d := (g.edist (γ 0) (γ 1)).toReal
  let R := d + 1
  have hd : 0 < d := by
    let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qo (Qa ℝ (Fin n))
        (Qe (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    exact ENNReal.toReal_pos (edist_pos.mpr hneq).ne' (g.edist_ne_top _ _)
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨L, e, hL, he, he0, hed, ads⟩ :=
    g.fGW hcomplete (γ (1 / 2)) hR
  have ow := fun w hw => (ads w hw).1
  obtain ⟨v, hv, aB7, hx, hsplit, hmatch⟩ :=
    g.ocm hε txS rfl rfl hmin
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
      (by dsimp [R, d]; linarith) L e hL he0 hed ow
  have fDv : ‖v‖ = d / 2 := by
    convert! aB7 using 1
    ring
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [fDv]; positivity)
  have epb := he.contMDiffAt (Metric.isOpen_ball.mem_nhds
    (show (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R by simpa using hR))
  have hnorm := g.bZM (γ (1 / 2))
    epb he0 hed hL
  have oC := gqi
    (epb.mdifferentiableAt (by simp)) he0 hed
  have wL : e ((-1 : ℝ) • v) = γ 0 := by
    have h := (hmatch (-1) (by norm_num)).self_of_nhds
    norm_num at h
    simpa only [neg_one_smul] using h
  have fGX : g.edist (e ((-1 : ℝ) • v)) (e v) = ENNReal.ofReal ((1 + 1) * ‖v‖) := by
    rw [wL, hx, fDv]
    have heq : (1 + 1 : ℝ) * (d / 2) = d := by ring
    rw [heq, ENNReal.ofReal_toReal (g.edist_ne_top _ _)]
  have hi := g.ock
    D he oC ow (fun w hw t ht => ((ads w hw).2 t ht).1)
    hv hv0 (by norm_num : (0 : ℝ) < 1) le_rfl fGX
  obtain ⟨B, hvB, hBU, heB, hB, hBi, hzero, ceo⟩ :=
    jnp Metric.isOpen_ball he hv hv0 hi
  refine ⟨R, e, v, B, he, hnorm, ow, hv, hv0, hx, fDv, ?_, hvB, heB, hBi, ?_⟩
  · convert! hmatch 1 (by norm_num) using 1
    funext r
    congr 1
    ring
  · intro y hy
    have hleft : (g.edist (γ 0) (γ (1 / 2))).toReal = d / 2 := by
      linarith [hsplit]
    apply kUa g (γ 0) (γ (1 / 2))
      (B := B) (e := e) (R := R) (left := d / 2) ?_ hBU heB hleft hy
    intro w hw
    simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
      ((ads w hw).2 1 (by simp)).2
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
open Poincare.aCt
theorem obz
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    {p : M} {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {e : EuclideanSpace ℝ (Fin n) → M}
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (e (t • v))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ ∧
        g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : TangentSpace (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {t s : ℝ} (ht : t ∈ Ioo 0 R) (hs : s ∈ Ioo 0 R) (hts : t ≤ s) :
    let S := aC2 (fun v => g.edist p (e v)) R
    let T := aVz S R
    let F := fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) *
      (S \ T).indicator (fun x => ENNReal.ofReal (g.zR e x))
        (r • (θ : EuclideanSpace ℝ (Fin n)))
    F s * ENNReal.ofReal (aI6 κ t ^ (n - 1)) ≤
      F t * ENNReal.ofReal (aI6 κ s ^ (n - 1)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace
    (EuclideanSpace ℝ (Fin n)) M
  by_cases hn1 : n = 1
  · subst n
    simpa only [Nat.sub_self, pow_zero, ENNReal.ofReal_one, one_mul, mul_one] using
      (tus g p he
        (fun v hv t ht => ((ow v hv).2 t ht).1)
        (fun v hv t ht => ((ow v hv).2 t ht).2) θ) ht hs hts
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  dsimp only
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  change (ENNReal.ofReal (s ^ m) * (S \ T).indicator _ (s • (θ : EuclideanSpace ℝ (Fin (m + 1))))) * _ ≤
    (ENNReal.ofReal (t ^ m) * (S \ T).indicator _ (t • (θ : EuclideanSpace ℝ (Fin (m + 1))))) * _
  by_cases hsS : s • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T
  · have ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S := by
      intro v hv a ha0 ha1
      exact hIk g he hv
        (fun u hu => ((ow v hv.1).2 u hu).1)
        (fun u hu => ((ow v hv.1).2 u hu).2) a ha0 ha1
    have htS : t • (θ : EuclideanSpace ℝ (Fin (m + 1))) ∈ S \ T := by
      have h := obq ab8 hsS
        (div_pos ht.1 hs.1) ((div_le_one hs.1).mpr hts)
      simpa only [smul_smul, div_mul_cancel₀ _ hs.1.ne'] using h
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
    have hreal := g.tu7 D hm hR hκ hL he he0 hed
      (fun v hv => (ow v hv).1)
      (fun v hv t ht => ((ow v hv).2 t ht).1)
      (fun v hv t ht => ((ow v hv).2 t ht).2)
      (by simpa only [Nat.cast_succ, add_sub_cancel_right, neg_mul] using m5)
      θ hθ ht hs hts hsS
    simpa only [Nat.succ_sub_one, indicator_of_mem hsS, indicator_of_mem htS,
      ENNReal.ofReal_mul' (pow_nonneg (d4P hκ ht.1).le m),
      ENNReal.ofReal_mul' (pow_nonneg (d4P hκ hs.1).le m),
      ENNReal.ofReal_mul (pow_nonneg hs.1.le m),
      ENNReal.ofReal_mul (pow_nonneg ht.1.le m)] using ENNReal.ofReal_le_ofReal hreal
  · simp only [indicator_of_notMem hsS, mul_zero, zero_mul, zero_le]
theorem trd
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    {p : M} {R κ : ℝ} (hR : 0 < R) (hκ : 0 ≤ κ)
    {L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)}
    {e : Qa ℝ (Fin n) → M}
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t | t • v ∈ Metric.ball 0 R} ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (e (t • v))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖ ∧
        g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (m5 : ∀ x ∈ g.ball p R, ∀ v : Qe (𝓡 n) x,
      -(((n : ℝ) - 1) * κ) * g.inner x v v ≤ D.e4 x v v)
    (θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1) :
    AntitoneOn (fun t : ℝ =>
      (t ^ (n - 1) *
        (aC2 (fun v => g.edist p (e v)) R \
          aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
          (g.zR e) (t • (θ : Qa ℝ (Fin n)))) /
        aI6 κ t ^ (n - 1)) (Ioo 0 R) := by
  classical
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  let ρ := (S \ T).indicator (g.zR e)
  have hρ (v) : 0 ≤ ρ v := by
    by_cases hv : v ∈ S \ T
    · simpa only [ρ, indicator_of_mem hv] using
        (show 0 ≤ g.zR e v from Real.sqrt_nonneg _)
    · simp only [ρ, indicator_of_notMem hv, le_refl]
  have hof (v) : ENNReal.ofReal (ρ v) =
      (S \ T).indicator (fun x => ENNReal.ofReal (g.zR e x)) v := by
    by_cases hv : v ∈ S \ T <;> simp [ρ, hv]
  intro t ht s hs hts
  apply (div_le_div_iff₀ (pow_pos (d4P hκ hs.1) _)
    (pow_pos (d4P hκ ht.1) _)).mpr
  change (s ^ (n - 1) * ρ (s • (θ : EuclideanSpace ℝ (Fin n)))) *
      aI6 κ t ^ (n - 1) ≤
    (t ^ (n - 1) * ρ (t • (θ : Qa ℝ (Fin n)))) * aI6 κ s ^ (n - 1)
  have hc := g.obz D hn hR hκ hL he he0 hed ow m5 θ ht hs hts
  change (ENNReal.ofReal (s ^ (n - 1)) * _ ) * _ ≤
    (ENNReal.ofReal (t ^ (n - 1)) * _ ) * _ at hc
  have htρ : 0 ≤ t ^ (n - 1) * ρ (t • (θ : Qa ℝ (Fin n))) :=
    mul_nonneg (pow_nonneg ht.1.le _) (hρ _)
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg htρ (pow_nonneg (d2E hκ hs.1.le) _))).mp
  simpa only [ENNReal.ofReal_mul' (pow_nonneg (d2E hκ ht.1.le) (n - 1)),
    ENNReal.ofReal_mul' (pow_nonneg (d2E hκ hs.1.le) (n - 1)),
    ENNReal.ofReal_mul (pow_nonneg ht.1.le (n - 1)),
    ENNReal.ofReal_mul (pow_nonneg hs.1.le (n - 1)), hof] using hc
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Poincare.Riemannian.aVo
open scoped ContDiff Topology Manifold
namespace PoincareMT.abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sZx
    (n m : ℕ) (r : ℝ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
      (∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w) →
      (∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
        aaZ g.jd (t • x) x x = 0) →
      (∀ l ≤ m, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        D.aah l x ≤ C l) →
      ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ m g.jd x‖ ≤ B := by
  obtain ⟨A, B, K, hA, hB, hK, hbound⟩ :=
    sZy n r C hC m m le_rfl
  refine ⟨n * bB8 m (fun _ => A) (fun _ => A),
    mul_nonneg (Nat.cast_nonneg _) (eJp ..), ?_⟩
  intro g D h0 ow kq x hx
  have hΓ : ContDiff ℝ ∞ (aaZ g.jd) := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => aOg (g.afL y)
      (g.akx y)
  obtain ⟨T, hT, _, hTv, hTi, _⟩ := jjJ hΓ
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := (hbound g D b h0 ow T hT hTi hTv kq).2.1
  exact nZe D b h0 hT hTi hTv m (fun _ => A) x
    (fun q hq a u => h q hq a u x hx)
end PoincareMT.abq
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem sZd
    (n : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ {M : Type*} [Qb M]
        [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
        (g : RiemannianMetric n M) (D : aO g)
        (e : Qa ℝ (Fin n) → M),
      Qj (𝓡 n) (𝓡 n) ∞ e (ball 0 R) →
      (∀ x ∈ ball 0 R, (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible) →
      (∀ v w, g.c7 e 0 v w = inner ℝ v w) →
      (∀ x ∈ ball 0 R, ∀ w, g.c7 e x x w = inner ℝ x w) →
      (∀ m, ∀ x ∈ ball 0 R, D.aah m (e x) ≤ C m) →
      ∀ m, ∀ x ∈ closedBall (0 : Qa ℝ (Fin n)) ρ,
        ‖iteratedFDeriv ℝ m (g.c7 e) x‖ ≤ B m := by
  let r := (ρ + R) / 2
  let s := (r + R) / 2
  have hρr : ρ < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hr : 0 < r := hρ.trans hρr
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  obtain ⟨B, hB, hbound⟩ := sZe n r C hC
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ g D e he hi h0 afr kq
  have hcoeff : Qs ℝ ∞ (g.c7 e) (ball 0 R) :=
    fun x hx => (g.aii
      (he.contMDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  obtain ⟨gE, DE, heq, hG⟩ := fa2 hr hrs hsR
    (g.c7 e) hcoeff (fun x _ v w => g.symm (e x) _ _)
    (fun x hx v hv => by
      apply g.pos (e x)
      intro hz
      apply hv
      apply (hi x hx).injective
      rw [map_zero]
      convert! hz using 1) afr
  have d7 (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) (v w) :
      gE.inner x v w = g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x w) :=
    congrArg (fun A => A v w) (heq x (ball_subset_closedBall hx))
  have he' := he.mono (ball_subset_ball hrR.le)
  have hi' := fun x hx => hi x (ball_subset_ball hrR.le hx)
  have bl8 (m : ℕ) (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) :
      DE.aah m x ≤ C m := by
    rw [DE.ckG D isOpen_ball he' hi' d7 m hx]
    exact kq m x (ball_subset_ball hrR.le hx)
  have hzero (v w : Qa ℝ (Fin n)) : gE.inner 0 v w = inner ℝ v w := by
    have h := congrArg (fun A => A v w) (heq 0 (mem_closedBall_self hr.le))
    exact h.trans (h0 v w)
  have ow (x : Qa ℝ (Fin n)) (t : ℝ) :
      aaZ gE.jd (t • x) x x = 0 :=
    fE8
      (contDiff_iff_contDiffAt.mpr gE.afL)
      gE.akx gE.symm hG x t
  intro m x hx
  have hxr : x ∈ ball (0 : Qa ℝ (Fin n)) r :=
    lt_of_le_of_lt hx hρr
  have acP : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [isOpen_ball.mem_nhds hxr] with y hy
    exact heq y (ball_subset_closedBall hy)
  rw [← (acP.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  exact hbound gE DE hzero ow bl8 m x hxr
end PoincareMT.abq
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qi M] [Qm M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω1 Ω2 : Set M}
  (D : aO g)
omit [NeZero n] in
private theorem tmJ (hΩ2 : MeasurableSet Ω2)
    (h12 : Ω1 ⊆ Ω2) (φ : aep D Ω1) (F : M → ℝ) :
    (∫ y in Ω2, F y * φ y ∂g.e6) =
      ∫ y in Ω1, F y * φ y ∂g.e6 := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ2 h12
  intro y hy
  have hφ : φ y = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hy.2 (φ.support_subset h))
  simp only [hφ, mul_zero]
private theorem tmL
    (S1 : Poincare.Manifold.auB n Ω1)
    (S2 : Poincare.Manifold.auB n Ω2)
    (h12 : Ω1 ⊆ Ω2) (φ1 : aep D Ω1) (φ2 : aep D Ω2)
    (kTh : ∀ x : M, φ1 x = φ2 x) (hφ : ∀ x : M, 0 ≤ φ1 x)
    (t : ℝ) (ht : 0 < t) (x : M) (hx : x ∈ Ω1) :
    av1 D S1 0 t ht (toDomainL2 D Ω1 (φ1 : aeI D Ω1)) x ≤
      av1 D S2 0 t ht (toDomainL2 D Ω2 (φ2 : aeI D Ω2)) x := by
  obtain ⟨F1, hF1, jm5, c8y⟩ := hC9 D S1 φ1
  obtain ⟨F2, hF2, n8N, dlf⟩ := hC9 D S2 φ2
  have hc1 : Qn (fun p : M × ℝ => F1 p.2 p.1) :=
    continuous_eval.comp ((hF1.comp continuous_snd).prodMk continuous_fst)
  have hc2 : Qn (fun p : M × ℝ => F2 p.2 p.1) :=
    continuous_eval.comp ((hF2.comp continuous_snd).prodMk continuous_fst)
  have fq (y : M) (_hy : y ∈ closure Ω1) (hyo : y ∉ Ω1)
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : F1 s y ≤ F2 s y := by
    by_cases hsp : 0 < s
    · rw [c8y s hsp, dlf s hsp,
        crP D S1 0 hsp,
        crP D S2 0 hsp,
        eKj D S1 0 s hsp _ y hyo]
      exact kS0 D S2 φ2
        (fun z => by rw [← kTh z]; exact hφ z) s hsp y
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hsp) hs.1
      rw [hs0, jm5, n8N, kTh]
  have acM := n8C D S1.isOpen S1.isCompact_closure
    (F := fun y s => F1 s y) (G := fun y s => F2 s y)
    (F' := fun y s => D.laplacian (F1 s : M → ℝ) y)
    (G' := fun y s => D.laplacian (F2 s : M → ℝ) y)
    (a := 0) (b := t) hc1.continuousOn hc2.continuousOn
    (fun s hs => jmW D S1 φ1 F1 c8y s hs.1)
    (fun s hs => (jmW D S2 φ2 F2 dlf s hs.1).mono h12)
    (fun y hy s hs =>
      (jmX D S1 φ1 F1 c8y s hs.1 y hy).hasDerivWithinAt)
    (fun y hy s hs =>
      (jmX D S2 φ2 F2 dlf s hs.1 y (h12 hy)).hasDerivWithinAt)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fq
    (fun y _ => by rw [jm5, n8N, kTh])
  have h := acM x (subset_closure hx) t ⟨ht.le, le_rfl⟩
  rw [c8y t ht, dlf t ht,
    crP D S1 0 ht,
    crP D S2 0 ht] at h
  exact h
theorem tlK
    (S1 : Poincare.Manifold.auB n Ω1)
    (S2 : Poincare.Manifold.auB n Ω2)
    (h12 : Ω1 ⊆ Ω2) (t : ℝ) (ht : 0 < t)
    (x y : M) (hx : x ∈ Ω1) (hy : y ∈ Ω1) :
    aEs D S1 t ht x y ≤ aEs D S2 t ht x y := by
  let K1 : M → ℝ := aEs D S1 t ht x
  let K2 : M → ℝ := aEs D S2 t ht x
  have hK1 : Qn K1 := by
    simpa only [K1, Function.comp_def, id_eq] using
      (d4N D S1 t ht).comp
        (continuous_const.prodMk continuous_id)
  have hK2 : Qn K2 := by
    simpa only [K2, Function.comp_def, id_eq] using
      (d4N D S2 t ht).comp
        (continuous_const.prodMk continuous_id)
  have hdiff : ∀ z ∈ Ω1, 0 ≤ K2 z - K1 z := by
    apply n8L (D := D) S1.isOpen (hK2.sub hK1)
    intro φ hφ
    let φ2 : aep D Ω2 :=
      ⟨(φ : M → ℝ), φ.smooth, φ.hasCompactSupport, φ.support_subset.trans h12⟩
    have hcomp := tmL D S1 S2 h12 φ φ2 (fun _ => rfl) hφ t ht x hx
    rw [← fbS D S1 t ht x φ,
      ← fbS D S2 t ht x φ2] at hcomp
    change (∫ z in Ω1, K1 z * φ z ∂g.e6) ≤
      ∫ z in Ω2, K2 z * φ z ∂g.e6 at hcomp
    rw [tmJ D S2.isOpen.measurableSet h12 φ K2] at hcomp
    have hi1 : Integrable (fun z => K1 z * φ z) (g.e6.restrict Ω1) :=
      ((hK1.mul φ.smooth.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).restrict
    have hi2 : Integrable (fun z => K2 z * φ z) (g.e6.restrict Ω1) :=
      ((hK2.mul φ.smooth.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left).restrict
    change 0 ≤ ∫ z in Ω1, (K2 z - K1 z) * φ z ∂g.e6
    simp_rw [sub_mul]
    rw [integral_sub hi2 hi1]
    exact sub_nonneg.mpr hcomp
  exact sub_nonneg.mp (hdiff y hy)
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qi M] [Qm M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem dN6 (D : aO g)
    (S : Poincare.Manifold.auB n Ω)
    (t : ℝ) (ht : 0 < t) (x y : M) :
    0 ≤ aEs D S t ht x y := by
  by_cases hy : y ∈ Ω
  · have hcont : Qn (aEs D S t ht x) := by
      simpa only [Function.comp_def, id_eq] using
        (d4N D S t ht).comp
          (continuous_const.prodMk (continuous_id : Qn (id : M → M)))
    apply n8L (D := D) S.isOpen hcont _ y hy
    intro φ hφ
    rw [fbS D S t ht x φ]
    exact Boundary.kS0 D S φ hφ t ht x
  · rw [jmS D S t ht x y (Or.inr hy)]
end PoincareMT.aO.Dirichlet
end
end
section
open Set
open Filter
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [T3Space M] [Qp M]
  [Qu M]
namespace RiemannianMetric
variable (g : RiemannianMetric n M) (D : aO g)
structure dyD where
  toFun : M → ℝ → ℝ
  smooth : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun p : M × ℝ ↦ toFun p.1 p.2) (univ ×ˢ Ioi 0)
  n7o : ∀ (t : ℝ), 0 < t → ∀ x : M,
    HasDerivAt (fun s ↦ toFun x s)
      (D.laplacian (fun y ↦ toFun y t) x) t
namespace dyD
variable {g : RiemannianMetric n M} {D : aO g}
lemma tg5 (F : dyD g D) {t : ℝ} (ht : 0 < t) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ F.toFun x t) := by
  exact fGy F.smooth ht
omit [Qu M] in
lemma n7p (F : dyD g D) {u : M → ℝ} {A R t : ℝ}
    (hA : 0 ≤ A) (ht : 0 < t)
    (hvalue : ∀ x, |F.toFun x t - u x| ≤ A)
    (oR : ∀ x (v : Qe (𝓡 n) x),
      |mvfderiv (𝓡 n) (fun y ↦ F.toFun y t) x v| ≤ A * g.cV x v)
    (x y : M) (hdist : (g.edist y x).toReal ≤ R) :
    |F.toFun y t - u x| ≤ (A + 1) * R + A := by
  let B : ℝ≥0 := ⟨A + 1, by linarith⟩
  have hB : 0 < B := by change 0 < A + 1; linarith
  have ckC : ∀ z v,
      |mvfderiv (𝓡 n) (fun w ↦ F.toFun w t) z v| ≤ B * g.cV z v := by
    intro z v
    exact (oR z v).trans (mul_le_mul_of_nonneg_right
      (by change A ≤ A + 1; linarith) (Real.sqrt_nonneg _))
  have hinc := g.dyE
    (fGy F.smooth ht |>.of_le (by norm_cast)) hB ckC y x
  calc
    |F.toFun y t - u x| ≤ |F.toFun y t - F.toFun x t| + |F.toFun x t - u x| :=
      abs_sub_le _ _ _
    _ ≤ (A + 1) * (g.edist y x).toReal + A := add_le_add hinc (hvalue x)
    _ ≤ (A + 1) * R + A := add_le_add
      (mul_le_mul_of_nonneg_left hdist (show 0 ≤ A + 1 by linarith)) le_rfl
omit [T3Space M] [Qp M] [Qu M] in
lemma n7q (F : dyD g D)
    {N : Type*} [Qb N]
    [Qg (Qa ℝ (Fin n)) N] [Qh (𝓡 n) ∞ N]
    {h : RiemannianMetric n N} (D' : aO h)
    {f : N → M} {x : N} {t : ℝ} (ht : 0 < t) (c : ℝ)
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qe (𝓡 n) y,
      h.inner y a b = g.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b)) :
    HasDerivAt (fun s ↦ F.toFun (f x) s - c)
      (D'.laplacian (fun y ↦ F.toFun (f y) t - c) x) t := by
  have sO := fGy F.smooth ht
  have hshift : D.laplacian (fun y ↦ F.toFun y t - c) (f x) =
      D.laplacian (fun y ↦ F.toFun y t) (f x) := by
    simp only [aO.laplacian, sub_eq_add_neg]
    simp_rw [D.n7r (sO.mdifferentiable (by simp))]
  have hpull := D'.b89 D hf hinv d7
    ((sO (f x)).sub (contMDiffAt_const (c := c)))
  change D'.laplacian (fun y ↦ F.toFun (f y) t - c) x = _ at hpull
  rw [hpull, hshift]
  exact (F.n7o t ht (f x)).sub_const c
omit [T3Space M] [Qp M] [Qu M] in
lemma tg6 (F : dyD g D)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    {t A b : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hb : 0 ≤ b) (c : ℝ)
    (he : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e x)
    (oR : ∀ v : Qe (𝓡 n) (e x),
      |mvfderiv (𝓡 n) (fun y ↦ F.toFun y t) (e x) v| ≤ A * g.cV (e x) v)
    (d7 : ∀ v : Qa ℝ (Fin n),
      g.c7 e x v v ≤ b * ‖v‖ ^ 2) :
    ‖fderiv ℝ (fun y ↦ F.toFun (e y) t - c) x‖ ≤ A * Real.sqrt b := by
  rw [fderiv_sub_const]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA (Real.sqrt_nonneg _))
  intro v
  have hs := (fGy F.smooth ht) (e x)
  have hd := mvfderiv_comp_apply x (hs.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp)) v
  have hnorm : g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤
      Real.sqrt b * ‖v‖ := by
    have aMg : g.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤
        b * ‖v‖ ^ 2 := by
      exact d7 v
    have h := Real.sqrt_le_sqrt aMg
    simpa only [c7, cV, Real.sqrt_mul hb,
      Real.sqrt_sq (norm_nonneg v)] using h
  have h := (oR (mfderiv (𝓡 n) (𝓡 n) e x v)).trans
    (mul_le_mul_of_nonneg_left hnorm hA)
  have hd' : fderiv ℝ (fun y ↦ F.toFun (e y) t) x v =
      mvfderiv (𝓡 n) (fun y ↦ F.toFun y t) (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) := by
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
      ContinuousLinearMap.comp_apply] at hd
    convert! hd using 1
  rw [hd', Real.norm_eq_abs]
  simpa only [mul_assoc] using h
end dyD
theorem tg7
    {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin 1)) M] [Qh (𝓡 1) ∞ M]
    [T3Space M] [Qp M]
    (g : RiemannianMetric 1 M) (D : aO g) (hcomplete : mC g)
    (F : dyD g D) (u : M → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hvalue : ∀ t, 0 < t → t ≤ 1 → ∀ x, |F.toFun x t - u x| ≤ A)
    (oR : ∀ t, 0 < t → t ≤ 1 → ∀ x (v : Qe (𝓡 1) x),
      |mvfderiv (𝓡 1) (fun y ↦ F.toFun y t) x v| ≤ A * g.cV x v)
    (p : M) :
    ∃ e : Qa ℝ (Fin 1) → M,
      e 0 = p ∧ Qj (𝓡 1) (𝓡 1) ∞ e (Metric.ball 0 2) ∧
      (∀ x ∈ Metric.ball 0 2, ∀ v w : Qa ℝ (Fin 1),
        g.c7 e x v w = inner ℝ v w) ∧
      Qs ℝ ∞ (fun z : Qa ℝ (Fin 1) × ℝ ↦
        F.toFun (e z.1) z.2 - u p) (Metric.ball 0 2 ×ˢ Ioi 0) ∧
      ∀ x ∈ Metric.ball 0 2, ∀ t, 0 < t →
        HasDerivAt (fun s ↦ F.toFun (e x) s - u p)
          (fderiv ℝ (fderiv ℝ (fun y ↦ F.toFun (e y) t - u p)) x
            (EuclideanSpace.basisFun (Fin 1) ℝ 0)
            (EuclideanSpace.basisFun (Fin 1) ℝ 0)) t ∧
        (t ≤ 1 → |F.toFun (e x) t - u p| ≤ 3 * A + 2) := by
  obtain ⟨e, he, hep, d7, hdist⟩ :=
    g.s0O hcomplete p (by norm_num : (0 : ℝ) < 2)
  let gE := aFI 1
  let DE := gE.a6k
  have hsmooth : Qj ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : Qa ℝ (Fin 1) × ℝ ↦ F.toFun (e z.1) z.2 - u p)
      (Metric.ball 0 2 ×ˢ Ioi 0) := by
    apply ContMDiffOn.sub _ contMDiffOn_const
    have hmap : Qj ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : Qa ℝ (Fin 1) × ℝ ↦ (e z.1, z.2))
        (Metric.ball 0 2 ×ˢ Ioi 0) :=
      (he.comp contMDiffOn_fst (fun z hz ↦ hz.1)).prodMk contMDiffOn_snd
    exact F.smooth.comp hmap (fun z hz ↦ ⟨mem_univ _, hz.2⟩)
  simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsmooth
  refine ⟨e, hep, he, d7, contMDiffOn_iff_contDiffOn.mp hsmooth, ?_⟩
  intro x hx t ht
  have cd9 := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 1) (𝓡 1) e y).IsInvertible := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact g.nZZ (d7 y hy)
  have hpull : ∀ᶠ y in 𝓝 x, ∀ v w : Qe (𝓡 1) y,
      gE.inner y v w = g.inner (e y)
        (mfderiv (𝓡 1) (𝓡 1) e y v) (mfderiv (𝓡 1) (𝓡 1) e y w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy v w
    exact (d7 y hy v w).symm
  have sO : Ql ℝ ∞ (fun y ↦ F.toFun (e y) t - u p) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((fGy F.smooth ht) (e x)).comp x cd9 |>.sub contMDiffAt_const)
  constructor
  · have alz := F.n7q DE ht (u p) cd9 hinv hpull
    rw [DE.nR1 sO, Fin.sum_univ_one] at alz
    exact alz
  · intro ht1
    have hd : (g.edist (e x) p).toReal ≤ 2 := by
      have heq : g.edist (e x) p = g.edist p (e x) := by
        let : Bundle.RiemannianBundle (Qe (𝓡 1) : M → Type _) :=
          ⟨g.toRiemannianMetric⟩
        exact Manifold.riemannianEDist_comm
      rw [heq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdist x hx)).trans
        (by simpa only [ENNReal.toReal_ofReal (norm_nonneg x)] using
          (show ‖x‖ ≤ 2 from (mem_ball_zero_iff.mp hx).le))
    have hb := F.n7p hA ht (hvalue t ht ht1) (oR t ht ht1) p (e x) hd
    nlinarith
end RiemannianMetric
namespace aO
variable {g : RiemannianMetric n M} (D : aO g)
set_option backward.isDefEq.respectTransparency false in
set_option maxSynthPendingDepth 8 in
theorem tg8
    (hn : 1 ≤ n) {r a b G A : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hab : a ≤ b)
    (hG : 0 ≤ G) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qa ℝ (Fin n)) M]
        [Qh (𝓡 n) ∞ M] [T3Space M] [Qp M]
        (g : RiemannianMetric n M) (D : aO g)
        (h : RiemannianMetric n (Qa ℝ (Fin n))) (Dh : aO h)
        (e : Qa ℝ (Fin n) → M),
        Qj (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 (r * 2)) →
        (∀ x ∈ Metric.ball 0 (r * 2), (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible) →
        (∀ x ∈ Metric.ball 0 (r * 2), h.jd x = g.c7 e x) →
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ v : Qa ℝ (Fin n),
          a * ‖v‖ ^ 2 ≤ h.inner x v v ∧ h.inner x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 (r * 2), ‖fderiv ℝ h.jd x‖ ≤ G) →
        (∀ x ∈ Metric.ball 0 (r * 2), ∀ i : Fin n,
          Dh.laplacian (fun y : Qa ℝ (Fin n) ↦ y i) x = 0) →
        ∀ (F : RiemannianMetric.dyD g D) (u : M → ℝ),
          (∀ t, 0 < t → t ≤ 1 → ∀ x, |F.toFun x t - u x| ≤ A) →
          (∀ t, 0 < t → t ≤ 1 → ∀ x (v : Qe (𝓡 n) x),
            |mvfderiv (𝓡 n) (fun y ↦ F.toFun y t) x v| ≤ A * g.cV x v) →
          ∀ v w : Qe (𝓡 n) (e 0),
            |D.k8 (fun y ↦ F.toFun y 1) (e 0) v w| ≤
              C * g.cV (e 0) v * g.cV (e 0) w := by
  obtain ⟨C, hC, aWf⟩ :=
    tg4 n hn hr ha hab hG
  let B := (A + 1) * (Real.sqrt b * (r * 2)) + A
  let Q := (C * B + A * Real.sqrt b * ((3 / (2 * a)) * G)) / a
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q + 1, by linarith, ?_⟩
  intro M _ _ _ _ _ g D h Dh e he hinv d7 hell hderiv ai3 F u hvalue oR v w
  have hzero : (0 : Qa ℝ (Fin n)) ∈ Metric.ball 0 (r * 2) :=
    Metric.mem_ball_self (by positivity)
  have hdist (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (r * 2)) :
      (g.edist (e x) (e 0)).toReal ≤ Real.sqrt b * (r * 2) := by
    have hd := g.toReal_edist_le_of_pullback_upper Metric.isOpen_ball (convex_ball _ _)
      he (ha.le.trans hab) (fun z hz v ↦ by
        rw [← d7 z hz]
        exact (hell z hz v).2) hx hzero
    exact hd.trans (mul_le_mul_of_nonneg_left (le_of_lt hx) (Real.sqrt_nonneg _))
  have hpull (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (r * 2)) :
      ∀ᶠ y in 𝓝 x, ∀ v w : Qe (𝓡 n) y,
        h.inner y v w = g.inner (e y)
          (mfderiv (𝓡 n) (𝓡 n) e y v) (mfderiv (𝓡 n) (𝓡 n) e y w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy v w
    exact congrArg (fun L ↦ L v w) (d7 y hy)
  have hi (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (r * 2)) :
      ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact hinv y hy
  have hsmooth : Qs ℝ ∞
      (fun z : Qa ℝ (Fin n) × ℝ ↦ F.toFun (e z.1) z.2 - u (e 0))
      (Metric.ball 0 (r * 2) ×ˢ Ioo 0 2) := by
    have hs : Qj ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : Qa ℝ (Fin n) × ℝ ↦ F.toFun (e z.1) z.2 - u (e 0))
        (Metric.ball 0 (r * 2) ×ˢ Ioo 0 2) := by
      apply ContMDiffOn.sub _ contMDiffOn_const
      exact F.smooth.comp
        ((he.comp contMDiffOn_fst (fun z hz ↦ hz.1)).prodMk contMDiffOn_snd)
        (fun z hz ↦ ⟨mem_univ _, hz.2.1⟩)
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
    exact contMDiffOn_iff_contDiffOn.mp hs
  have kJ := aWf h Dh hell hderiv ai3 B hB
    (fun z ↦ F.toFun (e z.1) z.2 - u (e 0)) hsmooth
    (fun x hx t ht ↦ F.n7q Dh ht.1 (u (e 0))
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)) (hi x hx) (hpull x hx))
    (fun x hx t ht ↦ F.n7p hA ht.1 (hvalue t ht.1 ht.2)
      (oR t ht.1 ht.2) (e 0) (e x) (hdist x hx))
  have cd9 := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hzero)
  have fO := F.tg6 (by norm_num : (0 : ℝ) < 1)
    hA (ha.le.trans hab) (u (e 0)) cd9 (oR 1 (by norm_num) le_rfl (e 0))
    (fun v ↦ by
      rw [← d7 0 hzero]
      exact (hell 0 hzero v).2)
  have hbound := Dh.nSz D (u (e 0))
    cd9 (hi 0 hzero) (hpull 0 hzero)
    ((fGy F.smooth (by norm_num : (0 : ℝ) < 1)) (e 0))
    ha (fun v ↦ (hell 0 hzero v).1) fO kJ (hderiv 0 hzero) v w
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [Q]; linarith) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))
theorem tg9
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qa ℝ (Fin 1)) M]
        [Qh (𝓡 1) ∞ M] [T3Space M] [Qp M]
        (g : RiemannianMetric 1 M) (D : aO g),
        mC g →
        ∀ (F : RiemannianMetric.dyD g D) (u : M → ℝ),
          (∀ t, 0 < t → t ≤ 1 → ∀ x, |F.toFun x t - u x| ≤ A) →
          (∀ t, 0 < t → t ≤ 1 → ∀ x (v : Qe (𝓡 1) x),
            |mvfderiv (𝓡 1) (fun y ↦ F.toFun y t) x v| ≤ A * g.cV x v) →
          ∀ x (v w : Qe (𝓡 1) x),
            |D.k8 (fun y ↦ F.toFun y 1) x v w| ≤
              C * g.cV x v * g.cV x w := by
  obtain ⟨C, hC, aWf⟩ :=
    Poincare.acI.Interior.n7s
      1 (by decide) 1 1 0 (by norm_num) le_rfl le_rfl
  refine ⟨C * (3 * A + 2), mul_pos hC (by linarith), ?_⟩
  intro M _ _ _ _ _ g D hcomplete F u hvalue oR p v w
  obtain ⟨e, hep, he, d7, hsmooth, alz⟩ :=
    g.tg7 D hcomplete F u hA hvalue oR p
  let a : Qa ℝ (Fin 1) →
      Qa ℝ (Fin 1) →L[ℝ] Qa ℝ (Fin 1) :=
    fun _ ↦ ContinuousLinearMap.id ℝ _
  have kJ := aWf a contDiffOn_const
    (by intro x hx v w; rfl)
    (by intro x hx v; simp [a])
    (by intro x hx y hy; simp [a])
    (3 * A + 2) (by linarith)
    (fun z ↦ F.toFun (e z.1) z.2 - u p)
    (hsmooth.mono (by intro z hz; exact ⟨hz.1, hz.2.1⟩))
    (by
      intro x hx t ht
      simpa [a, Fin.sum_univ_one] using (alz x hx t ht.1).1)
    (by intro x hx t ht; exact (alz x hx t ht.1).2 ht.2)
  let gE := RiemannianMetric.aFI 1
  let DE := gE.a6k
  have hzero : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball 0 2 := by simp
  have cd9 := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hzero)
  have hinv : ∀ᶠ y in 𝓝 (0 : Qa ℝ (Fin 1)),
      (mfderiv (𝓡 1) (𝓡 1) e y).IsInvertible := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzero] with y hy
    exact g.nZZ (d7 y hy)
  have hpull : ∀ᶠ y in 𝓝 (0 : Qa ℝ (Fin 1)),
      ∀ v w : Qe (𝓡 1) y,
      gE.inner y v w = g.inner (e y)
        (mfderiv (𝓡 1) (𝓡 1) e y v) (mfderiv (𝓡 1) (𝓡 1) e y w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzero] with y hy v w
    exact (d7 y hy v w).symm
  have sO := fGy F.smooth (by norm_num : (0 : ℝ) < 1)
  have jU : Ql ℝ ∞ (fun y ↦ F.toFun (e y) 1) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((sO (e 0)).comp 0 cd9)
  have hshift : fderiv ℝ (fun y ↦ F.toFun (e y) 1 - u p) =
      fderiv ℝ (fun y ↦ F.toFun (e y) 1) := by
    funext y
    exact fderiv_sub_const (u p)
  rw [hshift] at kJ
  have hb : ∀ v w : Qe (𝓡 1) (e 0),
      |D.k8 (fun y ↦ F.toFun y 1) (e 0) v w| ≤
        (C * (3 * A + 2)) * g.cV (e 0) v * g.cV (e 0) w := by
    apply DE.kKG D cd9 hinv hpull (sO (e 0))
    intro v w
    change |DE.k8 (fun y ↦ F.toFun (e y) 1) 0 v w| ≤
      (C * (3 * A + 2)) * gE.cV 0 v * gE.cV 0 w
    rw [DE.kKi jU v w]
    rw [RiemannianMetric.dMG (0 : EuclideanSpace ℝ (Fin 1)) v,
      RiemannianMetric.dMG (0 : EuclideanSpace ℝ (Fin 1)) w]
    exact kJ v w
  subst p
  exact hb v w
set_option backward.isDefEq.respectTransparency false in
theorem tha
    {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : Type u} [Qb M]
        [Qg (Qa ℝ (Fin n)) M]
        [Qh (𝓡 n) ∞ M] [T3Space M] [Qp M]
        [Qu M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g →
        ∀ (F : RiemannianMetric.dyD g D) (u : M → ℝ),
          Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
          (∀ x (v w : Qe (𝓡 n) x),
            |D.oH x v w| ≤ K) →
          (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ x : M,
            |F.toFun x t - u x| ≤ A) →
          (∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ x (v : Qe (𝓡 n) x),
            |mvfderiv (𝓡 n) (fun y ↦ F.toFun y t) x v| ≤
              A * g.cV x v) →
          ∀ x (v w : Qe (𝓡 n) x),
            |D.k8 (fun y ↦ F.toFun y 1) x v w| ≤
              C * g.cV x v * g.cV x w := by
  by_cases hn0 : n = 0
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    intro M _ _ _ _ _ _ g D
    have hdim := n7t (M := M) (n := 0)
    omega
  by_cases hn1 : n = 1
  · subst n
    obtain ⟨C, hC, hbound⟩ := tg9 hA
    refine ⟨C, hC, ?_⟩
    intro M _ _ _ _ _ _ g D hcomplete F u _ _ hvalue oR
    exact hbound g D hcomplete F u hvalue oR
  have hn : 2 ≤ n := by omega
  obtain ⟨r, B, H, hr, hB, hH, hlift⟩ :=
    RiemannianMetric.kL2 hn hK
  have am1 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  obtain ⟨C, hC, hbound⟩ := tg8
    (show 1 ≤ n by omega) hr (inv_pos.mpr am1)
    ((inv_le_one_of_one_le₀ hB).trans hB) hH.le hA
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ g D hcomplete F u _ hsec hvalue oR p v w
  obtain ⟨L⟩ := hlift g D hcomplete hsec p
  have hb := hbound g D L.h L.D' L.e
    (by simpa only [mul_comm r 2] using L.he)
    (by simpa only [mul_comm r 2] using L.hlocal)
    (by simpa only [mul_comm r 2] using L.bEK)
    (by
      simpa +instances only [mul_comm r 2, RiemannianMetric.jd]
        using! L.aBS)
    (by simpa only [mul_comm r 2] using L.hderiv)
    (by simpa only [mul_comm r 2] using L.c7H)
    F u hvalue oR
  have hep := L.he0
  rw [hep] at hb
  exact hb v w
end aO
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qi M] [Qm M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qp M] {g : RiemannianMetric n M} {Ω : Set M}
theorem tkD
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (hc : mC g) {t : ℝ} (ht : 0 < t) (x y : M) (r : ℝ) :
    (∫ z in g.ball x r, ∫ w in g.ball y r,
      aC1 D S t z w ∂g.e6 ∂g.e6) ≤
      Real.sqrt (g.e6.real (g.ball x r)) *
        Real.sqrt (g.e6.real (g.ball y r)) *
          Real.exp (-(max ((g.edist x y).toReal - 2 * r) 0) ^ 2 / (16 * t)) := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hball (p : M) : MeasurableSet (g.ball p r) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  apply tkE ht
  intro a ha ε hε
  obtain ⟨ψ, hψ, oR, hx, hy⟩ := D.tkF
    (r := r) x y hε ha
  apply tkG D S
    (hball x) (hball y) (g.cF4 hc x r).ne
    (g.cF4 hc y r).ne ψ hψ (2 * a) (by positivity) ?_ hx hy ht
  intro z _
  exact (Real.sqrt_le_iff).mp (oR z) |>.2
end PoincareMT.aO.Dirichlet
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace Poincare.Analysis.Calculus
theorem fGD
    {E F G H : Type*} [Qc E] [Qd ℝ E]
    [Qc F] [Qd ℝ F]
    [Qc G] [Qd ℝ G]
    [Qc H] [Qd ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {x : E}
    (hf : Ql ℝ ∞ f x) (hg : Ql ℝ ∞ g x) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
        ‖iteratedFDeriv ℝ l f x‖ * ‖iteratedFDeriv ℝ (m - l) g x‖ := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (m : ℕ∞ω)) (by exact_mod_cast le_top) (by simp)
  obtain ⟨v, hv, hvo, hxv⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hfs.mono (fun _ hy => (hv hy).1)) (hgt.mono (fun _ hy => (hv hy).2))
    hvo.uniqueDiffOn hxv (le_refl (m : ℕ∞ω))
  simpa only [iteratedFDerivWithin_of_isOpen _ hvo hxv] using h
end Poincare.Analysis.Calculus
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qi M] [Qm M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem jmM
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k)
      (-a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure (k + 1) t) t :=
  Poincare.Analysis.Dirichlet.Spectral.jmN
    (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure)
    (fGE D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure) k ht
theorem kSP
    (D : aO g) (S : Poincare.Manifold.auB n Ω) (k : ℕ) :
    Qs ℝ ∞
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k) (Ioi 0) := by
  let P := a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure
  have hall : ∀ m : ℕ, ∀ j : ℕ, Qs ℝ m (P j) (Ioi 0) := by
    intro m
    induction m with
    | zero =>
      intro j
      simp only [Nat.cast_zero, contDiffOn_zero]
      exact fun t ht => (jmM D S j ht).continuousAt.continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun t ht => (jmM D S j ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      exact (ih (j + 1)).neg.congr (fun t ht => (jmM D S j ht).deriv)
  exact contDiffOn_infty.mpr (fun m => hall m k)
theorem tkl
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (j k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k) t =
      (-1 : ℝ) ^ j • a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure (k + j) t := by
  let P := a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure
  change iteratedDeriv j (P k) t = (-1 : ℝ) ^ j • P (k + j) t
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv j (P k) =ᶠ[𝓝 t] fun s => (-1 : ℝ) ^ j • P (k + j) s := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih hs
      rw [heq.deriv_eq]
      have hd := ((jmM D S (k + j) ht).const_smul
        ((-1 : ℝ) ^ j)).deriv
      convert! hd using 1
      simp only [P, pow_succ, Nat.add_assoc, mul_smul, neg_smul, one_smul, smul_neg]
theorem tj9
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (j k : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    ‖iteratedFDeriv ℝ j (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k) t‖ ≤ (k + j).factorial / a ^ (k + j) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    tkl D S j k (ha.trans_le hat),
    norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (n8e D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure (k + j) (ha.trans_le hat)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos ha _)
      (pow_le_pow_left₀ ha.le hat _))
theorem tkm
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (k j : ℕ) (t : ℝ) (ht : 0 < t)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (hxΩ : e x ∈ Ω)
    (v : Fin j → Qa ℝ (Fin n))
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    inner ℝ
      (iteratedFDeriv ℝ j
        (fun z => aOk (av1 D S k t ht) (e z)) x v) f =
      iteratedFDeriv ℝ j (fun z => av1 D S k t ht f (e z)) x v := by
  have hrow : Ql ℝ ∞
      (fun z => aOk (av1 D S k t ht) (e z)) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((jmL D S k t ht).contMDiffAt
        (S.isOpen.mem_nhds hxΩ)).comp x (he.contMDiffAt (e.open_source.mem_nhds hx)))
  let l : Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] ℝ := innerSL ℝ f
  have h := l.iteratedFDeriv_comp_left (n := ∞) hrow (i := j) (by exact_mod_cast le_top)
  have heq : l ∘
      (fun z => aOk (av1 D S k t ht) (e z)) =
      fun z => av1 D S k t ht f (e z) := by
    funext z
    simpa only [l, Function.comp_apply, innerSL_apply_apply, real_inner_comm] using
      cGS (av1 D S k t ht) (e z) f
  rw [heq] at h
  have hh := (congrArg (fun A => A v) h).symm
  change inner ℝ f
      (iteratedFDeriv ℝ j
        (fun z => aOk (av1 D S k t ht) (e z)) x v) = _ at hh
  rw [real_inner_comm] at hh
  exact hh
theorem tko
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qj (𝓡 n) (𝓡 n) ∞ e e.source)
    (k j : ℕ) (t : ℝ) (ht : 0 < t)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) (hxΩ : e x ∈ Ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hscalar : ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
      ‖iteratedFDeriv ℝ j (fun z => av1 D S k t ht f (e z)) x‖ ≤ C * ‖f‖) :
    ‖iteratedFDeriv ℝ j
      (fun z => aOk (av1 D S k t ht) (e z)) x‖ ≤ C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  let z := iteratedFDeriv ℝ j
    (fun z => aOk (av1 D S k t ht) (e z)) x v
  have hpair : ‖inner ℝ z z‖ ≤ C * ‖z‖ * ∏ i, ‖v i‖ := by
    rw [tkm D S e he k j t ht hx hxΩ v z]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hscalar z) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  rw [real_inner_self_eq_norm_sq, norm_pow, norm_norm] at hpair
  change ‖z‖ ≤ C * ∏ i, ‖v i‖
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · have hzpos := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    nlinarith
theorem tkp
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    (k : ℕ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : M) :
    aOk (av1 D S k (s + t) (add_pos hs ht)) x =
      a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 t
        (aOk (av1 D S k s hs) x) := by
  rw [d4K D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure ht]
  apply ext_inner_right ℝ
  intro f
  rw [cGS, fGF D S k s t hs ht]
  rw [(hA8 D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure t.toNNReal).isSymmetric.apply_clm]
  exact (cGS (av1 D S k s hs) x _).symm
theorem tka
    (D : aO g) (S : Poincare.Manifold.auB n Ω)
    {a t : ℝ} (ha : 0 < a) (hat : 2 * a < t) (x y : M) :
    aC1 D S t x y =
      inner ℝ (aOk (av1 D S 0 a ha) x)
        (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
          S.isOpen S.isCompact_closure 0 (t - 2 * a)
          (aOk (av1 D S 0 a ha) y)) := by
  have ht : 0 < t := lt_trans (by positivity) hat
  have hta : 0 < t - a := by linarith
  have tkq : 0 < t - 2 * a := sub_pos.mpr hat
  have hsplit : t = a + (t - a) := by ring
  rw [cfb D S ht]
  have hk := jmO D S a (t - a) ha hta x y
  have hr := tkp D S 0 a
    (t - 2 * a) ha tkq y
  have har : a + (t - 2 * a) = t - a := by ring
  simp only [har] at hr
  simpa only [← hsplit, hr] using hk
end PoincareMT.aO.Dirichlet
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open Proofs.lT
theorem nRl
    {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
    [Qg lQ M] [Qh (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (hcompact : IsCompact (univ : Set M))
    {Lambda epsilon : ℝ} (aA9 : 0 ≤ Lambda) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ γ₀ γ₁ : yW (M := M),
      (∀ z : q9, g.edist (γ₁ z) (γ₀ z) < ENNReal.ofReal delta) →
      ayZ g γ₁ + ayZ g γ₀ ≤ Lambda →
      ∀ D : aok g γ₀, (∀ z : q9, D.map z = γ₀ z) →
        ∃ D' : aok g γ₁,
          (∀ z : q9, D'.map z = γ₁ z) ∧ D'.area < D.area + epsilon := by
  obtain ⟨C, U, B, _, _, hB, h0, h1, _, hC, hp, hq, cQ⟩ :=
    nRm g hcompact
  obtain ⟨H, hH, aDT⟩ := jgx
  have hcoef : 0 ≤ H * B * Lambda := mul_nonneg (mul_nonneg hH hB) aA9
  have hden : 0 < H * B * Lambda + 1 := by linarith
  let A := epsilon / (H * B * Lambda + 1)
  have hA : 0 < A := div_pos hepsilon hden
  have aUe : H * A * B * Lambda < epsilon := by
    have heq : A * (H * B * Lambda + 1) = epsilon := div_mul_cancel₀ _ hden.ne'
    nlinarith [heq]
  obtain ⟨delta, hdelta, cOy⟩ := cQ A hA
  refine ⟨delta, hdelta, ?_⟩
  intro γ₀ γ₁ lZ uj D hD
  have hpair (z : q9) := (cOy (γ₁ z) (γ₀ z) (lZ z)).1
  have l7 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : q9,
      ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (s, γ₁ z, γ₀ z) :=
    fun s hs z => hC (s, γ₁ z, γ₀ z) ⟨hs, hpair z⟩
  have nRn (t : ℝ) : g.edist (qo γ₁ t) (qo γ₀ t) <
      ENNReal.ofReal delta := by
    let z : q9 := ⟨lO t, amC t⟩
    have heq (γ : yW (M := M)) : qo γ t = γ z := γ.boundary z
    rw [heq γ₁, heq γ₀]
    exact lZ z
  have hpU (t : ℝ) := (cOy _ _ (nRn t)).1
  have aeW := sF1 g C γ₀ γ₁ l7 hA.le hB hH
    (fun s hs t => ((cOy _ _ (nRn t)).2 s hs).le)
    (fun s hs t v => hp (s, qo γ₁ t, qo γ₀ t) ⟨hs, hpU t⟩ v)
    (fun s hs t v => hq (s, qo γ₁ t, qo γ₀ t) ⟨hs, hpU t⟩ v)
    aDT
  obtain ⟨D', hD', hsum⟩ := sF2 g D hD C h0
    (fun z => h1 (γ₁ z, γ₀ z) (hpair z)) l7
  refine ⟨D', hD', ?_⟩
  rw [hsum]
  have fCv := aeW.trans
    (mul_le_mul_of_nonneg_left uj (mul_nonneg (mul_nonneg hH hA.le) hB))
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qc (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qd ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qc (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qd ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qc ((E × E) →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qd ℝ ((E × E) →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qc ((E × E) →L[ℝ] (E × E) →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance {E : Type*} [Qc E] [Qd ℝ E] :
    Qd ℝ ((E × E) →L[ℝ] (E × E) →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def jiA {E : Type*} [Qc E] [Qd ℝ E]
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    (E × E) →L[ℝ] (E × E) →L[ℝ] E →L[ℝ] ℝ :=
  let T := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    D.flip
  T.bilinearComp (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.fst ℝ E E) +
    T.bilinearComp (ContinuousLinearMap.snd ℝ E E) (ContinuousLinearMap.snd ℝ E E)
theorem nWe
    {P E : Type*} [Qc P] [Qd ℝ P]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {s : Set P} {B : P → E →L[ℝ] E →L[ℝ] ℝ} {k : WithTop ℕ∞}
    (hB : Qs ℝ k B s) : Qs ℝ k (fun x => bu3 (B x)) s := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  change ContDiffOn ℝ k (fun x => B x v.1 w.1 + B x v.2 w.2) s
  exact ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
    ((hB.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
theorem nWf
    {P E : Type*} [Qc P] [Qd ℝ P]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {s : Set P} {D : P → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {k : WithTop ℕ∞}
    (hD : Qs ℝ k D s) :
    Qs ℝ k (fun x => jiA (D x)) s := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  apply contDiffOn_clm_apply.mpr
  intro a
  change ContDiffOn ℝ k (fun x => D x a v.1 w.1 + D x a v.2 w.2) s
  exact (((hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply
    contDiffOn_const).add (((hD.clm_apply contDiffOn_const).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)
def aZp {n : ℕ} {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (x : aW × Qa ℝ (Fin n))
    (q : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    (Qa ℝ (Fin n) × Qa ℝ (Fin n)) →L[ℝ] ℝ :=
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  alG x.1 • bVX
    ((alG x.1)⁻¹ • bu3 (G x.2)) 1 alpha q
def bsB {n : ℕ} {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (x : aW × Qa ℝ (Fin n))
    (q : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] ℝ :=
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  dM5 ((alG x.1)⁻¹ • bu3 (G x.2))
    (jiA (fderiv ℝ G x.2)) 1 alpha q
theorem kM5
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW) (u : EuclideanSpace ℝ (Fin n))
    (q v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    aZp g b alpha (z, u) q v =
      2 * alpha * (1 + (G u q.1 q.1 + G u q.2 q.2) / alG z) ^ (alpha - 1) *
        (G u q.1 v.1 + G u q.2 v.2) := by
  have aq3 : alG z ≠ 0 := by dsimp [alG]; positivity
  change alG z * (2 * alpha *
      (1 + (alG z)⁻¹ *
        (g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.1 q.1 +
          g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.2 q.2)) ^
        (alpha - 1) * ((alG z)⁻¹ *
        (g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.1 v.1 +
          g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.2 v.2))) = _
  rw [show (alG z)⁻¹ *
    (g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.1 q.1 +
      g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.2 q.2) =
    (g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.1 q.1 +
      g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.2 q.2) /
      alG z by rw [div_eq_mul_inv, mul_comm]]
  field_simp
theorem sTb
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) (alpha : ℝ)
    (z : aW) (u : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    bsB g b alpha (z, u) q v =
      -(alpha * (1 + (G u q.1 q.1 + G u q.2 q.2) / alG z) ^ (alpha - 1)) *
        (fderiv ℝ G u v q.1 q.1 + fderiv ℝ G u v q.2 q.2) := by
  dsimp only
  change (-alpha * (1 + (alG z)⁻¹ *
      (g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.1 q.1 +
        g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm u q.2 q.2)) ^
      (alpha - 1)) * _ = _
  rw [neg_mul]
  congr 3
  rw [div_eq_mul_inv, mul_comm]
theorem aRJ.jiB
    {n : ℕ} {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (z : aW)
    (v : Qa ℝ (Fin n) × Qa ℝ (Fin n)) :
    aZp g b alpha (z, u z) (V 0 z, V 1 z) v =
      ∑ a : Fin n, (S.asX a 0 z * v.1 a + S.asX a 1 z * v.2 a) := by
  rw [Finset.sum_add_distrib, S.nWg, S.nWg,
    kM5]
  simp only [aRJ.faG, Fin.sum_univ_two]
  ring
theorem aRJ.kM6
    {n : ℕ} {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (z : aW)
    (v : Qa ℝ (Fin n)) :
    bsB g b alpha (z, u z) (V 0 z, V 1 z) v =
      ∑ a : Fin n, S.bHV a z * v a := by
  rw [S.sTc, sTb]
  simp only [aRJ.faG, Fin.sum_univ_two]
set_option maxHeartbeats 800000 in
theorem nWh
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha)
    (center : aW) {R : ℝ} (_hR : 0 ≤ R)
    (u0 : EuclideanSpace ℝ (Fin n)) (radius : ℝ)
    (hrange : closedBall u0 radius ⊆ (extChartAt (𝓡 n) b).target) :
    let K := closedBall center R ×ˢ closedBall u0 radius
    ∃ nu C : ℝ, 0 < nu ∧ 0 < C ∧ ∀ x ∈ K,
      (∀ q r, nu * ((1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)) *
          ‖q - r‖ ^ 2 ≤
        (aZp g b alpha x q - aZp g b alpha x r) (q - r)) ∧
      (∀ q r, ‖aZp g b alpha x q - aZp g b alpha x r‖ ≤
        C * ((1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)) * ‖q - r‖) ∧
      (∀ q r, ‖bsB g b alpha x q - bsB g b alpha x r‖ ≤
        C * ((1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) +
          (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) * ‖q - r‖) ∧
      ∀ y ∈ K, ∀ q,
        ‖aZp g b alpha y q - aZp g b alpha x q‖ ≤
          C * (1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) * ‖y - x‖ ∧
        ‖bsB g b alpha y q - bsB g b alpha x q‖ ≤
          C * (1 + ‖q‖ ^ 2) ^ alpha * ‖y - x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let K := closedBall center R ×ˢ closedBall u0 radius
  let G := g.c7 (chartAt E b).symm
  let B (x : aW × E) := (alG x.1)⁻¹ • bu3 (G x.2)
  let D (x : aW × E) := jiA (fderiv ℝ G x.2)
  let a (x : aW × E) := alG x.1
  have hK : IsCompact K := (isCompact_closedBall center R).prod (isCompact_closedBall u0 radius)
  have hconv : Convex ℝ K := (convex_closedBall center R).prod (convex_closedBall u0 radius)
  have aq3 (z : aW) : 0 < alG z := by dsimp [alG]; positivity
  have kMT (z : aW) : alG z ≤ 1 := by
    unfold alG
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  have nWi : ContDiff ℝ ∞ alG := by
    unfold alG
    exact contDiff_const.div (((contDiff_norm_sq ℝ).add contDiff_const).pow 2)
      (fun z => by positivity)
  have hG : ContDiffOn ℝ ∞ G (extChartAt (𝓡 n) b).target := g.apf b
  have hDG : ContDiffOn ℝ ∞ (fderiv ℝ G) (extChartAt (𝓡 n) b).target :=
    hG.fderiv_of_isOpen (isOpen_extChartAt_target b) (by simp)
  have hB (x : aW × E) (hx : x ∈ K) : ContDiffAt ℝ 1 B x := by
    have hm : ContDiffAt ℝ 1 (fun y => bu3 (G y)) x.2 :=
      ((nWe hG).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (hrange hx.2))).of_le (by simp)
    exact (((nWi.contDiffAt.inv (aq3 x.1).ne').of_le (by simp)).comp _
      contDiffAt_fst).smul (hm.comp _ contDiffAt_snd)
  have hD (x : aW × E) (hx : x ∈ K) : ContDiffAt ℝ 1 D x :=
    (((nWf hDG).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (hrange hx.2))).of_le (by simp)).comp _ contDiffAt_snd
  have ha' (x : aW × E) : ContDiffAt ℝ 1 a x :=
    (nWi.contDiffAt.of_le (by simp)).comp _ contDiffAt_fst
  obtain ⟨k0, _, hk0, _, _, _, hkG⟩ :=
    cOI g b (isCompact_closedBall u0 radius) hrange
  let k := min 1 k0
  have hk : 0 < k := lt_min zero_lt_one hk0
  have mo (x : aW × E) (hx : x ∈ K) :
      k ≤ (1 : ℝ) ∧ ∀ q : E × E, k * ‖q‖ ^ 2 ≤ B x q q := by
    refine ⟨min_le_left _ _, fun q => ?_⟩
    have hp := gnl (G x.2) hk0.le (hkG x.2 hx.2) q
    have hinv : 1 ≤ (alG x.1)⁻¹ := (one_le_inv₀ (aq3 x.1)).mpr (kMT x.1)
    change k * ‖q‖ ^ 2 ≤ (alG x.1)⁻¹ * bu3 (G x.2) q q
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 k0) (sq_nonneg _)).trans hp).trans
      (le_mul_of_one_le_left ((mul_nonneg hk0.le (sq_nonneg _)).trans hp) hinv)
  obtain ⟨CF, hCF, hf⟩ := sSV hK hconv B (fun _ => 1) a alpha hk
    hB (fun _ _ => contDiffAt_const) (fun x _ => ha' x) mo
  obtain ⟨CS, hCS, hs⟩ := sSY hK hconv B D (fun _ => 1)
    (fun _ => 1) alpha hk hB hD (fun _ _ => contDiffAt_const)
    (fun _ _ => contDiffAt_const) mo
  let a0 := 16 / (((‖center‖ + R) ^ 2 + 4) ^ 2)
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have sTe (z : aW) (hz : z ∈ closedBall center R) : a0 ≤ alG z := by
    have hn : ‖z‖ ≤ ‖center‖ + R := by
      have hn := norm_le_norm_sub_add z center
      have hz' : ‖z - center‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hz
      linarith
    dsimp only [a0, alG]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  let nu := a0 * (alpha * k * k ^ (alpha - 1))
  have hnu : 0 < nu := by dsimp [nu]; positivity
  have hfs (x : aW × E) (hx : x ∈ K) (q : E × E) :
      DifferentiableAt ℝ (aZp g b alpha x) q ∧
        ‖fderiv ℝ (aZp g b alpha x) q‖ ≤ CF * (1 + ‖q‖ ^ 2) ^ (alpha - 1) := by
    obtain ⟨t, ht, hu, hb, _⟩ := hf q
    have hp : t ^ (1 - 2 * alpha + 1) = (1 + ‖q‖ ^ 2) ^ (alpha - 1) := by
      rw [jiy ht hu]
      congr 1
      ring
    exact hp ▸ hb x hx
  have hss (x : aW × E) (hx : x ∈ K) (q : E × E) :
      DifferentiableAt ℝ (bsB g b alpha x) q ∧
        ‖fderiv ℝ (bsB g b alpha x) q‖ ≤
          CS * (1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) := by
    obtain ⟨t, ht, hu, hb, _⟩ := hs q
    have hp : t ^ (-2 * alpha + 1) = (1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) := by
      rw [jiy ht hu]
      congr 1
      ring
    have heq : (fun w => (1 : ℝ) • dM5 (B x) (D x) 1 alpha w) =
        bsB g b alpha x := by
      funext w
      simp only [one_smul]
      rfl
    have h := hb x hx
    rw [heq, hp] at h
    exact h
  refine ⟨nu, CF + CS, hnu, add_pos hCF hCS, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro q r
    have hsymm (v w : E × E) : B x v w = B x w v := by
      change (alG x.1)⁻¹ * (G x.2 v.1 w.1 + G x.2 v.2 w.2) =
        (alG x.1)⁻¹ * (G x.2 w.1 v.1 + G x.2 w.2 v.2)
      congr 1
      exact congrArg₂ (fun a b : ℝ => a + b) (g.symm _ _ _) (g.symm _ _ _)
    have hm := mul_le_mul_of_nonneg_left
      (sS3 (B x) hk (mo x hx).1 ha (mo x hx).2 hsymm q r)
      (aq3 x.1).le
    have hl := mul_le_mul_of_nonneg_right (sTe x.1 hx.1)
      (show 0 ≤ (alpha * k * k ^ (alpha - 1)) *
        ((1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)) * ‖q - r‖ ^ 2 by positivity)
    change nu * _ * _ ≤ _
    dsimp only [aZp]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    dsimp only [nu] at ⊢
    simp only [sub_apply] at hm
    change _ ≤ _ at hm
    dsimp only [B] at hm
    nlinarith
  · intro q r
    have h := nWc _ (fun z => (hfs x hx z).1) hCF.le
      (by linarith : 0 ≤ alpha - 1) (fun z => (hfs x hx z).2) q r
    exact h.trans (by gcongr; linarith)
  · intro q r
    have h := nWc _ (fun z => (hss x hx z).1) hCS.le
      (by linarith : 0 ≤ alpha - 1 / 2) (fun z => (hss x hx z).2) q r
    exact h.trans (by gcongr; linarith)
  · intro y hy q
    obtain ⟨t, ht, hu, _, hb⟩ := hf q
    obtain ⟨s, hs', hv, _, hd⟩ := hs q
    have hp : t ^ (1 - 2 * alpha) = (1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) := by
      rw [jiy ht hu]
      congr 1
      ring
    have hq : s ^ (-2 * alpha) = (1 + ‖q‖ ^ 2) ^ alpha := by
      rw [jiy hs' hv]
      congr 1
      ring
    have hf' := hb x hx y hy
    have hs' := hd x hx y hy
    rw [hp] at hf'
    simp only [one_smul, hq] at hs'
    exact ⟨hf'.trans (by gcongr; linarith), hs'.trans (by gcongr; linarith)⟩
set_option maxHeartbeats 1000000 in
theorem aRJ.sTf
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → EuclideanSpace ℝ (Fin n)}
    {V : Fin 2 → aW → EuclideanSpace ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (ha : 1 ≤ alpha) :
    ∃ radius nu C : ℝ, 0 < radius ∧ 0 < nu ∧ 0 < C ∧
      closedBall (u center) radius ⊆ (extChartAt (𝓡 n) b).target ∧
      (∀ delta : ℝ, 0 < delta → ∃ fEB : ℝ, 0 < fEB ∧ fEB < R ∧
        MapsTo u (closedBall center fEB) (ball (u center) (min delta (radius / 2)))) ∧
      ∀ x ∈ closedBall center R ×ˢ closedBall (u center) radius,
      ∀ y ∈ closedBall center R ×ˢ closedBall (u center) radius,
      ∀ q r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∀ w : EuclideanSpace ℝ (Fin n), ∀ h : ℝ, h ≠ 0 →
        ‖y - x‖ ≤ |h| * (1 + ‖w‖) →
        let d := h⁻¹ • (q - r)
        let W := (1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)
        let H := (1 + ‖q‖ ^ 2) ^ alpha + (1 + ‖r‖ ^ 2) ^ alpha
        let P := h⁻¹ • (aZp g b alpha y q - aZp g b alpha y r)
        let A := h⁻¹ • (aZp g b alpha y r - aZp g b alpha x r)
        let B := h⁻¹ •
          (bsB g b alpha y q - bsB g b alpha y r)
        let D := h⁻¹ •
          (bsB g b alpha y r - bsB g b alpha x r)
        0 ≤ W ∧ 0 ≤ H ∧ nu * W * ‖d‖ ^ 2 ≤ P d ∧
          ‖P‖ ≤ C * W * ‖d‖ ∧
          ‖A‖ ^ 2 ≤ C ^ 2 * W * H * (1 + ‖w‖ ^ 2) ∧
          ‖B‖ ^ 2 ≤ C ^ 2 * W * H * ‖d‖ ^ 2 ∧
          ‖D‖ ≤ C * H * (1 + ‖w‖) := by
  obtain ⟨radius, _, _, hr, _, _, hrange, _, cri⟩ := S.nWj
  obtain ⟨nu, C, hnu, hC, hbounds⟩ :=
    nWh g b ha center S.radius_pos.le (u center) radius hrange
  refine ⟨radius, nu, 2 * C, hr, hnu, by positivity, hrange, cri, ?_⟩
  intro x hx y hy q r w h hh hbase
  let d := h⁻¹ • (q - r)
  let W := (1 + ‖q‖ ^ 2) ^ (alpha - 1) + (1 + ‖r‖ ^ 2) ^ (alpha - 1)
  let H := (1 + ‖q‖ ^ 2) ^ alpha + (1 + ‖r‖ ^ 2) ^ alpha
  let P := h⁻¹ • (aZp g b alpha y q - aZp g b alpha y r)
  let A := h⁻¹ • (aZp g b alpha y r - aZp g b alpha x r)
  let B := h⁻¹ • (bsB g b alpha y q - bsB g b alpha y r)
  let D := h⁻¹ • (bsB g b alpha y r - bsB g b alpha x r)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcancel : |h⁻¹| * |h| = 1 := by simp [abs_inv, hh]
  have hd : ‖d‖ = |h⁻¹| * ‖q - r‖ := by simp [d, norm_smul]
  have hmono : nu * W * ‖d‖ ^ 2 ≤ P d := by
    have hm := mul_le_mul_of_nonneg_left ((hbounds y hy).1 q r) (sq_nonneg h⁻¹)
    simpa only [d, P, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      smul_apply, map_smul, smul_eq_mul] using
      (show nu * W * (h⁻¹ ^ 2 * ‖q - r‖ ^ 2) ≤ h⁻¹ * (h⁻¹ *
        (aZp g b alpha y q - aZp g b alpha y r) (q - r)) by
        dsimp only [W] at ⊢
        nlinarith)
  have hP : ‖P‖ ≤ C * W * ‖d‖ := by
    calc
      ‖P‖ = |h⁻¹| * ‖aZp g b alpha y q - aZp g b alpha y r‖ :=
        by simp [P, norm_smul]
      _ ≤ |h⁻¹| * (C * W * ‖q - r‖) :=
        mul_le_mul_of_nonneg_left ((hbounds y hy).2.1 q r) (abs_nonneg _)
      _ = _ := by rw [hd]; ring
  have hA : ‖A‖ ≤ C * (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2) * (1 + ‖w‖) := by
    calc
      ‖A‖ = |h⁻¹| * ‖aZp g b alpha y r - aZp g b alpha x r‖ :=
        by simp [A, norm_smul]
      _ ≤ |h⁻¹| * (C * (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2) * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left ((hbounds x hx).2.2.2 y hy r).1 (abs_nonneg _)
      _ ≤ |h⁻¹| * (C * (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2) * (|h| * (1 + ‖w‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbase (by positivity)) (abs_nonneg _)
      _ = _ := by
        calc
          _ = (|h⁻¹| * |h|) * (C * (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2) * (1 + ‖w‖)) := by ring
          _ = _ := by rw [hcancel, one_mul]
  have hB : ‖B‖ ≤ C * ((1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) +
      (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) * ‖d‖ := by
    calc
      ‖B‖ = |h⁻¹| *
          ‖bsB g b alpha y q - bsB g b alpha y r‖ :=
        by simp [B, norm_smul]
      _ ≤ |h⁻¹| * (C * ((1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) +
          (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) * ‖q - r‖) :=
        mul_le_mul_of_nonneg_left ((hbounds y hy).2.2.1 q r) (abs_nonneg _)
      _ = _ := by rw [hd]; ring
  have hD : ‖D‖ ≤ C * H * (1 + ‖w‖) := by
    have hb := ((hbounds x hx).2.2.2 y hy r).2
    have ht := mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left hbase (by positivity))) (abs_nonneg h⁻¹)
    have he : |h⁻¹| * (C * (1 + ‖r‖ ^ 2) ^ alpha * (|h| * (1 + ‖w‖))) =
        C * (1 + ‖r‖ ^ 2) ^ alpha * (1 + ‖w‖) := by
      calc
        _ = (|h⁻¹| * |h|) * (C * (1 + ‖r‖ ^ 2) ^ alpha * (1 + ‖w‖)) := by ring
        _ = _ := by rw [hcancel, one_mul]
    rw [he] at ht
    rw [show ‖D‖ = |h⁻¹| *
      ‖bsB g b alpha y r - bsB g b alpha x r‖ by
      simp [D, norm_smul]]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _)) hC.le)
      (by positivity))
  have ad7 := sS5 alpha q r
  change ((1 + ‖q‖ ^ 2) ^ (alpha - 1 / 2) + (1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) ^ 2 ≤
      2 * W * H ∧ ((1 + ‖r‖ ^ 2) ^ (alpha - 1 / 2)) ^ 2 ≤ W * H at ad7
  have c7T : ‖A‖ ^ 2 ≤ (2 * C) ^ 2 * W * H * (1 + ‖w‖ ^ 2) := by
    have ha' := pow_le_pow_left₀ (norm_nonneg A) hA 2
    have hw : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (‖w‖ - 1)]
    have ht := mul_le_mul ad7.2 hw (sq_nonneg _) (mul_nonneg hW hH)
    have hm := mul_le_mul_of_nonneg_left ht (sq_nonneg C)
    nlinarith [show 0 ≤ C ^ 2 * W * H * (1 + ‖w‖ ^ 2) by positivity]
  have b9g : ‖B‖ ^ 2 ≤ (2 * C) ^ 2 * W * H * ‖d‖ ^ 2 := by
    have hb' := pow_le_pow_left₀ (norm_nonneg B) hB 2
    have hm := mul_le_mul_of_nonneg_left ad7.1 (by positivity : 0 ≤ C ^ 2 * ‖d‖ ^ 2)
    nlinarith [show 0 ≤ C ^ 2 * W * H * ‖d‖ ^ 2 by positivity]
  exact ⟨hW, hH, hmono, hP.trans (by nlinarith [show 0 ≤ C * W * ‖d‖ by positivity]),
    c7T, b9g, hD.trans (by nlinarith [show 0 ≤ C * H * (1 + ‖w‖) by positivity])⟩
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Uniformity
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction ENNReal
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
namespace q6
theorem kM0
    (g : RiemannianMetric n M) (alpha : ℝ) (p : aZ) (b : M)
    (f : aZ → M) (hf : Qk (𝓡 2) (𝓡 n) ∞ f)
    (hn : ¬ aFp f)
    (rho : aZ → ℝ) (jD : Qk (𝓡 2) 𝓘(ℝ) ∞ rho)
    (hrange : ∀ x, rho x ∈ Icc 0 1)
    (G : aW → Qa ℝ (Fin n)) (hG : ContDiff ℝ ∞ G)
    {U : Set aZ} (hU : IsOpen U)
    (hUs : U ⊆ (chartAt aW p).source) (hsupp : tsupport rho ⊆ U)
    (hfU : MapsTo f U (chartAt (Qa ℝ (Fin n)) b).source)
    {K : Set (Qa ℝ (Fin n))} (hK : Convex ℝ K)
    (hKt : K ⊆ (chartAt (Qa ℝ (Fin n)) b).target)
    (hfK : MapsTo ((chartAt (Qa ℝ (Fin n)) b) ∘ f) U K)
    (hGK : MapsTo (G ∘ (chartAt aW p)) U K) :
    ∃ F : aZ → M, Qk (𝓡 2) (𝓡 n) ∞ F ∧
      ¬ aFp F ∧
      sInf (bZV g alpha) ≤ aMi g alpha F ∧
      (∀ x ∈ U, F x ∈ (chartAt (Qa ℝ (Fin n)) b).source ∧
        (chartAt (Qa ℝ (Fin n)) b) (F x) =
          (1 - rho x) • (chartAt (Qa ℝ (Fin n)) b) (f x) +
            rho x • G ((chartAt aW p) x)) ∧
      ∀ x ∉ tsupport rho, F =ᶠ[𝓝 x] f := by
  let s := chartAt aW p
  let c := chartAt (Qa ℝ (Fin n)) b
  have hvalid (t : unitInterval) (x : aZ) (hx : x ∈ U) :
      c (f x) + (t : ℝ) • M40.bB1 s c rho f G x ∈ c.target := by
    have ha : 0 ≤ (t : ℝ) * rho x := mul_nonneg t.property.1 (hrange x).1
    have hb : (t : ℝ) * rho x ≤ 1 := by
      calc
        _ ≤ 1 * rho x := mul_le_mul_of_nonneg_right t.property.2 (hrange x).1
        _ ≤ 1 := by simpa only [one_mul] using (hrange x).2
    have hid : c (f x) + (t : ℝ) • M40.bB1 s c rho f G x =
        (1 - (t : ℝ) * rho x) • c (f x) + ((t : ℝ) * rho x) • G (s x) := by
      dsimp only [M40.bB1]
      module
    rw [hid]
    exact hKt (hK (hfK hx) (hGK hx) (sub_nonneg.mpr hb) ha (by ring))
  let F := M40.cre s c U rho f G
  have hF : Qk (𝓡 2) (𝓡 n) ∞ F := fun x =>
    M40.gmT s c hU hUs jD hG
      contMDiffOn_chart contMDiffOn_chart contMDiffOn_chart_symm hsupp hfU
      (fun x hx => by simpa using hvalid 1 x hx) (hf x)
  have hhom : (⟨f, hf.continuous⟩ : C(aZ, M)).Homotopic
      ⟨F, hF.continuous⟩ :=
    ⟨M40.gmU s c hU hUs rho ⟨f, hf.continuous⟩ G
      jD.continuous hG.continuous hsupp hfU hvalid⟩
  have hnF : ¬ aFp F := by
    rintro ⟨_, x, hx⟩
    exact hn ⟨hf.continuous, x, hhom.trans hx⟩
  refine ⟨F, hF, hnF, csInf_le (jhi g alpha)
    ⟨F, hF, hnF, rfl⟩, ?_, ?_⟩
  · intro x hx
    have hmem : (1 - rho x) • c (f x) + rho x • G (s x) ∈ c.target :=
      hKt (hK (hfK hx) (hGK hx) (sub_nonneg.mpr (hrange x).2) (hrange x).1 (by ring))
    have heq : F x = c.symm ((1 - rho x) • c (f x) + rho x • G (s x)) := by
      rw [show F x = c.symm (M40.aVn rho (c ∘ f) (G ∘ s) x) from
        M40.gmV s c U rho f G hx]
      congr 1
      dsimp only [M40.aVn, Function.comp_apply]
      module
    exact ⟨heq ▸ c.map_target hmem, by rw [heq, c.right_inv hmem]⟩
  · exact fun x hx => M40.enQ s c U rho f G hfU hx
theorem sSA
    (g : RiemannianMetric n M) {alpha : ℝ} (ha : 0 ≤ alpha) (p : aZ)
    (f F : aZ → M) (hf : Qk (𝓡 2) (𝓡 n) ∞ f)
    (hF : Qk (𝓡 2) (𝓡 n) ∞ F) {S : Set aW} (hS : MeasurableSet S)
    (hfix : ∀ z ∉ S, F ∘ (chartAt aW p).symm =ᶠ[𝓝 z]
      f ∘ (chartAt aW p).symm) :
    aMi g alpha F - aMi g alpha f =
      ∫ z in S, bu4 g alpha p F z -
        bu4 g alpha p f z := by
  obtain ⟨hfi, hfeq⟩ := gnn g ha p f hf
  obtain ⟨hFi, hFeq⟩ := gnn g ha p F hF
  rw [hfeq, hFeq, ← integral_sub hFi hfi, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ S
  · simp only [indicator_of_mem hz]
  · rw [indicator_of_notMem hz]
    apply sub_eq_zero.mpr
    dsimp only [bu4]
    rw [fEp g (hfix z hz)]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sSh
    (g : RiemannianMetric n M) {alpha R a C D L d s delta : ℝ}
    (ha : 1 ≤ alpha) (ha0 : 0 < a) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hd : 0 ≤ d) (hs : 0 < s) (p : aZ) (b : M)
    (rho : aZ → ℝ) (jD : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ rho)
    (hrange : ∀ x, rho x ∈ Icc 0 (1 / 2))
    (hsupp : tsupport rho ⊆ (chartAt aW p).source ∩
      (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) R)
    (e : M → EuclideanSpace ℝ (Fin n)) (he : ContMDiff (𝓡 n) (𝓡 n) ∞ e)
    (f₁ f₂ : aZ → M)
    (hf₁ : ContMDiff (𝓡 2) (𝓡 n) ∞ f₁) (hf₂ : ContMDiff (𝓡 2) (𝓡 n) ∞ f₂)
    (hn₁ : ¬ aFp f₁) (hn₂ : ¬ aFp f₂)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKt : K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) b).target)
    (fEy : ∀ x ∈ (chartAt aW p).source ∩
      (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) R,
      f₁ x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) b).source ∧
        e (f₁ x) = (chartAt (EuclideanSpace ℝ (Fin n)) b) (f₁ x) ∧ e (f₁ x) ∈ K)
    (fEz : ∀ x ∈ (chartAt aW p).source ∩
      (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) R,
      f₂ x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) b).source ∧
        e (f₂ x) = (chartAt (EuclideanSpace ℝ (Fin n)) b) (f₂ x) ∧ e (f₂ x) ∈ K)
    (d7 : ∀ y ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤
      g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm y v v)
    (hnorm : ∀ y ∈ K,
      ‖g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm y‖ ≤ C)
    (aE5 : ∀ y ∈ K, ∀ w ∈ K, ‖y - w‖ ≤ delta →
      ‖g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm y -
        g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm w‖ ≤ d / 2)
    (lZ : ∀ z ∈ Metric.ball ((chartAt aW p) p) R,
      ‖e (f₁ ((chartAt aW p).symm z)) - e (f₂ ((chartAt aW p).symm z))‖ ≤
        min s delta)
    (j8 : ∀ z ∈ Metric.ball ((chartAt aW p) p) R,
      ‖fderiv ℝ (rho ∘ (chartAt aW p).symm) z‖ ≤ D)
    (aiL : ∀ z ∈ Metric.ball ((chartAt aW p) p) R,
      (16 / (‖z‖ ^ 2 + 4) ^ 2) ^ (1 - alpha) ≤ L) :
    let T := (1 + d / a) ^ alpha
    let S := (1 + s) ^ (2 * alpha)
    (a / 4) ^ alpha * (∫ z in Metric.ball ((chartAt aW p) p) R,
      rho ((chartAt aW p).symm z) *
        ‖aWe (e ∘ f₁ ∘ (chartAt aW p).symm) z -
          aWe (e ∘ f₂ ∘ (chartAt aW p).symm) z‖ ^ (2 * alpha)) ≤
      T ^ 2 * S * (aMi g alpha f₁ + aMi g alpha f₂) -
        2 * sInf (bZV g alpha) +
        2 * T * S * s * (1 + 2 * C * D ^ 2) ^ alpha * L *
          (volume (Metric.ball ((chartAt aW p) p) R)).toReal := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) b
  let cs := chartAt aW p
  let O := Metric.ball (cs p) R
  let U := cs.source ∩ cs ⁻¹' O
  let u₁ := e ∘ f₁ ∘ cs.symm
  let u₂ := e ∘ f₂ ∘ cs.symm
  let eta := rho ∘ cs.symm
  let v₁ := fun z => (1 - eta z) • u₁ z + eta z • u₂ z
  let v₂ := fun z => (1 - eta z) • u₂ z + eta z • u₁ z
  let B := fun y => bu3 (g.c7 c.symm y)
  let T := (1 + d / a) ^ alpha
  let S := (1 + s) ^ (2 * alpha)
  let Q := T ^ 2 * S
  let err := 2 * T * S * s * (1 + 2 * C * D ^ 2) ^ alpha * L
  let gap := fun z => eta z *
    ‖aWe u₁ z - aWe u₂ z‖ ^ (2 * alpha)
  have hU : IsOpen U := cs.isOpen_inter_preimage Metric.isOpen_ball
  have hcs (z : aW) : z ∈ cs.target := d3D p ▸ mem_univ z
  have hx (z : aW) (hz : z ∈ O) : cs.symm z ∈ U :=
    ⟨cs.map_target (hcs z), by simpa only [mem_preimage, cs.right_inv (hcs z)] using hz⟩
  have hu₁ : ContDiff ℝ ∞ u₁ := contMDiff_iff_contDiff.mp
    (he.comp (hf₁.comp (aTh p)))
  have hu₂ : ContDiff ℝ ∞ u₂ := contMDiff_iff_contDiff.mp
    (he.comp (hf₂.comp (aTh p)))
  have jh : ContDiff ℝ ∞ eta := contMDiff_iff_contDiff.mp (jD.comp (aTh p))
  have jiu (x : aZ) : rho x ∈ Icc 0 1 :=
    ⟨(hrange x).1, by have := (hrange x).2; linarith⟩
  have g9G : MapsTo (c ∘ f₁) U K := fun x hx => by
    change c (f₁ x) ∈ K
    rw [← (fEy x hx).2.1]
    exact (fEy x hx).2.2
  have g9H : MapsTo (c ∘ f₂) U K := fun x hx => by
    change c (f₂ x) ∈ K
    rw [← (fEz x hx).2.1]
    exact (fEz x hx).2.2
  have ho₁ : MapsTo (u₁ ∘ cs) U K := fun x hx => by
    simpa only [u₁, Function.comp_apply, cs.left_inv hx.1] using (fEy x hx).2.2
  have ho₂ : MapsTo (u₂ ∘ cs) U K := fun x hx => by
    simpa only [u₂, Function.comp_apply, cs.left_inv hx.1] using (fEz x hx).2.2
  obtain ⟨F₁, hF₁, _, g9I, hval₁, eIR⟩ := kM0 g alpha p b
    f₁ hf₁ hn₁ rho jD jiu u₂ hu₂ hU (fun _ h => h.1) hsupp
      (fun x hx => (fEy x hx).1) hK hKt g9G ho₂
  obtain ⟨F₂, hF₂, _, g9J, hval₂, fEA⟩ := kM0 g alpha p b
    f₂ hf₂ hn₂ rho jD jiu u₁ hu₁ hU (fun _ h => h.1) hsupp
      (fun x hx => (fEz x hx).1) hK hKt g9H ho₁
  have hB (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ K) (v) : a * ‖v‖ ^ 2 ≤ B y v v :=
    gnl _ ha0.le (d7 y hy) v
  have hBn (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ K) : ‖B y‖ ≤ 2 * C := by
    exact (nVQ _).trans
      (mul_le_mul_of_nonneg_left (hnorm y hy) (by norm_num))
  have eIS (y w : EuclideanSpace ℝ (Fin n)) (hy : y ∈ K) (hw : w ∈ K)
      (hh : ‖y - w‖ ≤ delta) : ‖B y - B w‖ ≤ d :=
    (sR1 _ _).trans (by have := aE5 y hy w hw hh; linarith)
  have hT : 1 ≤ T := Real.one_le_rpow
    (by have := div_nonneg hd ha0.le; linarith) (by linarith)
  have hS : 1 ≤ S := Real.one_le_rpow (by linarith) (by linarith)
  have hQ : 1 ≤ Q := by
    have ht2 : 1 ≤ T ^ 2 := by nlinarith [sq_nonneg (T - 1)]
    have hm := mul_le_mul_of_nonneg_left hS (sq_nonneg T)
    dsimp only [Q]
    nlinarith
  have hpoint (z : aW) (hz : z ∈ O) :
      bu4 g alpha p F₁ z + bu4 g alpha p F₂ z +
        (a / 4) ^ alpha * gap z ≤ Q * (bu4 g alpha p f₁ z +
          bu4 g alpha p f₂ z) + err := by
    have hzU := hx z hz
    have h₁ := fEy _ hzU
    have h₂ := fEz _ hzU
    have en4 : u₁ z ∈ K := h₁.2.2
    have jiw : u₂ z ∈ K := h₂.2.2
    have ht : eta z ∈ Icc 0 (1 / 2) := hrange _
    have ht1 : eta z ≤ 1 := by linarith [ht.2]
    have nV0 : v₁ z ∈ K := hK en4 jiw (sub_nonneg.mpr ht1) ht.1 (by ring)
    have nV1 : v₂ z ∈ K := hK jiw en4 (sub_nonneg.mpr ht1) ht.1 (by ring)
    have hdist : ‖u₂ z - u₁ z‖ ≤ min s delta := by rw [norm_sub_rev]; exact lZ z hz
    have hd₁ : ‖v₁ z - u₁ z‖ ≤ delta := by
      have heq : v₁ z - u₁ z = eta z • (u₂ z - u₁ z) := by dsimp only [v₁]; module
      rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hdist.trans (min_le_right _ _))
    have hd₂ : ‖v₂ z - u₁ z‖ ≤ delta := by
      have heq : v₂ z - u₁ z = (1 - eta z) • (u₂ z - u₁ z) := by dsimp only [v₂]; module
      rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
      exact (mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1 - eta z ≤ 1) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hdist.trans (min_le_right _ _))
    let q := (fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 2) ℝ 0) • (u₂ z - u₁ z),
      fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 2) ℝ 1) • (u₂ z - u₁ z))
    have hq : ‖q‖ ≤ s * D := by
      have hcol (i : Fin 2) : ‖fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ D := by
        have hle : ‖fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ ‖fderiv ℝ eta z‖ :=
          by simpa using (fderiv ℝ eta z).le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ i)
        exact hle.trans (j8 z hz)
      apply max_le <;> rw [norm_smul]
      all_goals exact (mul_le_mul (hcol _) (hdist.trans (min_le_left _ _))
        (norm_nonneg _) hD).trans_eq (mul_comm D s)
    have sSB := nVT (jh.differentiable (by simp) z)
      (hu₁.differentiable (by simp) z) (hu₂.differentiable (by simp) z)
    have sSC : aWe v₂ z =
        (1 - eta z) • aWe u₂ z + eta z • aWe u₁ z - q := by
      rw [nVT (jh.differentiable (by simp) z)
        (hu₂.differentiable (by simp) z) (hu₁.differentiable (by simp) z)]
      dsimp only [q]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd] <;> module
    have hden (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
        (v : aW → EuclideanSpace ℝ (Fin n)) (lC : f (cs.symm z) ∈ c.source)
        (hv : c ∘ f ∘ cs.symm =ᶠ[𝓝 z] v) :
        bu4 g alpha p f z = (16 / (‖z‖ ^ 2 + 4) ^ 2) ^ (1 - alpha) *
          a8K (B (v z)) (16 / (‖z‖ ^ 2 + 4) ^ 2) alpha
            (aWe v z) := by
      rw [kMW g alpha p b f hf z
        (by simpa only [extChartAt_source] using lC)]
      change _ * a8K (B ((c ∘ f ∘ cs.symm) z)) _ _ _ = _
      rw [hv.self_of_nhds]
      have hderiv : fderiv ℝ ((extChartAt (𝓡 n) b) ∘ f ∘ (chartAt aW p).symm) z =
          fderiv ℝ v z := hv.fderiv_eq
      simp only [aWe, hderiv]
    have sSD : c ∘ f₁ ∘ cs.symm =ᶠ[𝓝 z] u₁ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact (fEy _ (hx y hy)).2.1.symm
    have sSE : c ∘ f₂ ∘ cs.symm =ᶠ[𝓝 z] u₂ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact (fEz _ (hx y hy)).2.1.symm
    have sSF : c ∘ F₁ ∘ cs.symm =ᶠ[𝓝 z] v₁ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      have hh := (hval₁ _ (hx y hy)).2
      change c (F₁ (cs.symm y)) = (1 - rho (cs.symm y)) • c (f₁ (cs.symm y)) +
        rho (cs.symm y) • u₂ (cs (cs.symm y)) at hh
      rw [cs.right_inv (hcs y), ← (fEy _ (hx y hy)).2.1] at hh
      exact hh
    have sSG : c ∘ F₂ ∘ cs.symm =ᶠ[𝓝 z] v₂ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      have hh := (hval₂ _ (hx y hy)).2
      change c (F₂ (cs.symm y)) = (1 - rho (cs.symm y)) • c (f₂ (cs.symm y)) +
        rho (cs.symm y) • u₁ (cs (cs.symm y)) at hh
      rw [cs.right_inv (hcs y), ← (fEz _ (hx y hy)).2.1] at hh
      exact hh
    have hl : 0 < (16 : ℝ) / (‖z‖ ^ 2 + 4) ^ 2 := by positivity
    have hl1 : (16 : ℝ) / (‖z‖ ^ 2 + 4) ^ 2 ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith [sq_nonneg ‖z‖, sq_nonneg (‖z‖ ^ 2)]
    have hw := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by linarith : 1 - alpha ≤ 0)
    have h := sR8 (B (u₁ z)) (B (u₁ z)) (B (u₂ z))
      (B (v₁ z)) (B (v₂ z)) ⟨hl.le, hl1⟩ ha ha0 hd hs ht (by positivity) hD hw (aiL z hz)
      (hB _ en4) (hB _ en4) (hB _ jiw)
      (fun v => (mul_nonneg ha0.le (sq_nonneg _)).trans (hB _ nV0 v))
      (fun v => (mul_nonneg ha0.le (sq_nonneg _)).trans (hB _ nV1 v))
      (eIS _ _ en4 en4 (by
        have hh := (norm_nonneg _).trans ((lZ z hz).trans (min_le_right _ _))
        simpa only [sub_self, norm_zero] using hh))
      (eIS _ _ en4 jiw ((lZ z hz).trans (min_le_right _ _)))
      (eIS _ _ nV0 en4 hd₁) (eIS _ _ nV1 en4 hd₂) (hBn _ en4)
      (aWe u₁ z) (aWe u₂ z) q hq
    rw [hden F₁ hF₁ v₁ (hval₁ _ hzU).1 sSF, hden F₂ hF₂ v₂ (hval₂ _ hzU).1 sSG,
      hden f₁ hf₁ u₁ h₁.1 sSD, hden f₂ hf₂ u₂ h₂.1 sSE, sSB, sSC]
    simpa only [gap, Q, err, T, S, mul_assoc] using h
  obtain ⟨bK5, sSH⟩ :=
    gnn g (alpha := alpha) (by linarith) p f₁ hf₁
  obtain ⟨kM1, sSI⟩ :=
    gnn g (alpha := alpha) (by linarith) p f₂ hf₂
  obtain ⟨kM2, sSJ⟩ :=
    gnn g (alpha := alpha) (by linarith) p F₁ hF₁
  obtain ⟨kM3, sSK⟩ :=
    gnn g (alpha := alpha) (by linarith) p F₂ hF₂
  have a6j (u : aW → EuclideanSpace ℝ (Fin n)) (hu : ContDiff ℝ ∞ u) :
      Continuous (aWe u) :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).prodMk
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have o8 : Continuous gap := jh.continuous.mul
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 * alpha)).comp
      ((a6j u₁ hu₁).sub (a6j u₂ hu₂)).norm)
  have hgi : IntegrableOn gap O :=
    (o8.continuousOn.integrableOn_compact (isCompact_closedBall (cs p) R)).mono_set
      Metric.ball_subset_closedBall
  have hei : IntegrableOn (fun _ : aW => err) O :=
    integrableOn_const (by exact measure_ball_lt_top.ne)
  have hnonneg (f : aZ → M) (z : aW) :
      0 ≤ bu4 g alpha p f z := by
    dsimp only [bu4]
    exact mul_nonneg (Real.rpow_nonneg (by
      have := ckr g (f ∘ cs.symm) z; positivity) _) (by positivity)
  have ahv : ∀ z, bu4 g alpha p F₁ z +
      bu4 g alpha p F₂ z +
      (a / 4) ^ alpha * O.indicator gap z ≤ Q * (bu4 g alpha p f₁ z +
        bu4 g alpha p f₂ z) + O.indicator (fun _ => err) z := by
    intro z
    by_cases hz : z ∈ O
    · simpa only [indicator_of_mem hz] using hpoint z hz
    · have hnot : cs.symm z ∉ tsupport rho := by
        intro h
        have hh := (hsupp h).2
        change cs (cs.symm z) ∈ O at hh
        apply hz
        simpa only [cs.right_inv (hcs z)] using hh
      have heq₁ := fEp g
        ((eIR _ hnot).comp_tendsto ((aTh p).continuous.continuousAt (x := z)))
      have heq₂ := fEp g
        ((fEA _ hnot).comp_tendsto ((aTh p).continuous.continuousAt (x := z)))
      have hd₁ : bu4 g alpha p F₁ z =
          bu4 g alpha p f₁ z := by
        dsimp only [bu4]; rw [heq₁]
      have hd₂ : bu4 g alpha p F₂ z =
          bu4 g alpha p f₂ z := by
        dsimp only [bu4]; rw [heq₂]
      simp only [indicator_of_notMem hz, mul_zero, add_zero, hd₁, hd₂]
      exact le_mul_of_one_le_left (add_nonneg (hnonneg f₁ z) (hnonneg f₂ z)) hQ
  have d3S := hgi.integrable_indicator Metric.isOpen_ball.measurableSet
  have nV2 := hei.integrable_indicator Metric.isOpen_ball.measurableSet
  have hi := integral_mono ((kM2.add kM3).add (d3S.const_mul _))
    (((bK5.add kM1).const_mul Q).add nV2) ahv
  have hleft := integral_add (kM2.add kM3) (d3S.const_mul ((a / 4) ^ alpha))
  have hright := integral_add ((bK5.add kM1).const_mul Q) nV2
  simp only [Pi.add_apply] at hi hleft hright
  rw [hleft, integral_add kM2 kM3, hright, integral_const_mul, integral_const_mul,
    integral_add bK5 kM1, integral_indicator Metric.isOpen_ball.measurableSet,
    integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const,
    smul_eq_mul, ← sSH, ← sSI, ← sSJ, ← sSK] at hi
  change _ ≤ _
  change aMi g alpha F₁ + aMi g alpha F₂ +
    (a / 4) ^ alpha * (∫ z in O, gap z) ≤ Q * (_ + _) + _ at hi
  dsimp only [Q, err, gap, eta, u₁, u₂, O, T, S, cs] at hi
  simp only [Function.comp_apply, Measure.real] at hi
  nlinarith only [hi, g9I, g9J]
theorem sRW
    (g : RiemannianMetric n M) {alpha R : ℝ} (ha : 0 ≤ alpha)
    (p : aZ) (b : M) (t : ℝ)
    (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (hn : ¬ aFp f)
    (e : M → EuclideanSpace ℝ (Fin n)) (he : ContMDiff (𝓡 n) (𝓡 n) ∞ e)
    (phi : aW → EuclideanSpace ℝ (Fin n)) (jw : ContDiff ℝ ∞ phi)
    (hcompact : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ Metric.ball ((chartAt aW p) p) R)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKt : K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) b).target)
    (jU : ∀ x ∈ (chartAt aW p).source ∩
      (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) R,
      f x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) b).source ∧
        e (f x) = (chartAt (EuclideanSpace ℝ (Fin n)) b) (f x) ∧ e (f x) ∈ K)
    (aRK : ∀ z ∈ Metric.ball ((chartAt aW p) p) R,
      e (f ((chartAt aW p).symm z)) + t • phi z ∈ K) :
    let cs := chartAt aW p
    let u := e ∘ f ∘ cs.symm
    let B := fun y => bu3
      (g.c7 (extChartAt (𝓡 n) b).symm y)
    let lambda := fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2
    let den := fun w z => lambda z ^ (1 - alpha) *
      a8K (B (w z)) (lambda z) alpha (aWe w z)
    sInf (bZV g alpha) - aMi g alpha f ≤
      ∫ z in Metric.ball (cs p) R, den (fun y => u y + t • phi y) z - den u z := by
  let cs := chartAt aW p
  let c := chartAt (EuclideanSpace ℝ (Fin n)) b
  let O := Metric.ball (cs p) R
  let U := cs.source ∩ cs ⁻¹' O
  have hU : IsOpen U := cs.isOpen_inter_preimage Metric.isOpen_ball
  have hcs (z : aW) : z ∈ cs.target := d3D p ▸ mem_univ z
  have hx (z : aW) (hz : z ∈ O) : cs.symm z ∈ U :=
    ⟨cs.map_target (hcs z), by simpa only [mem_preimage, cs.right_inv (hcs z)] using hz⟩
  let S := cs.symm '' tsupport phi
  have hS : IsCompact S := hcompact.image (aTh p).continuous
  have hSU : S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hx z (hsub hz)
  obtain ⟨nV3, hzero, hone, hrange⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2) hU.isClosed_compl hS.isClosed
      (by exact disjoint_compl_left_iff.mpr hSU) (n := ⊤)
  let rho : aZ → ℝ := nV3
  have jD : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ rho := nV3.contMDiff
  have hsupp : tsupport rho ⊆ U := by
    intro x hxS
    by_contra hxU
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (hzero.filter_mono (nhds_le_nhdsSet hxU))) hxS
  have bu5 (z : aW) (hz : phi z ≠ 0) : rho (cs.symm z) = 1 :=
    hone.self_of_nhdsSet _ ⟨z, subset_tsupport phi hz, rfl⟩
  let u := e ∘ f ∘ cs.symm
  let v := fun z => u z + t • phi z
  let B := fun y => bu3
    (g.c7 (extChartAt (𝓡 n) b).symm y)
  let lambda := fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2
  let den := fun w z => lambda z ^ (1 - alpha) *
    a8K (B (w z)) (lambda z) alpha (aWe w z)
  have hu : ContDiff ℝ ∞ u := contMDiff_iff_contDiff.mp
    (he.comp (hf.comp (aTh p)))
  have hv : ContDiff ℝ ∞ v := hu.add (jw.const_smul t)
  have hmap : MapsTo (c ∘ f) U K := by
    intro x hx
    change c (f x) ∈ K
    rw [← (jU x hx).2.1]
    exact (jU x hx).2.2
  have hnew : MapsTo (v ∘ cs) U K := by
    intro x hx
    have hh := aRK (cs x) hx.2
    change e (f (cs.symm (cs x))) + t • phi (cs x) ∈ K at hh
    rw [cs.left_inv hx.1] at hh
    change e (f (cs.symm (cs x))) + t • phi (cs x) ∈ K
    rw [cs.left_inv hx.1]
    exact hh
  obtain ⟨F, hF, _, hmin, hval, hfix⟩ := kM0 g alpha p b f hf hn
    rho jD hrange v hv hU (fun _ hx => hx.1) hsupp (fun x hx => (jU x hx).1)
      hK hKt hmap hnew
  have sSL (z : aW) (hz : z ∈ O) : c (F (cs.symm z)) = v z := by
    have hh := (hval _ (hx z hz)).2
    change c (F (cs.symm z)) = (1 - rho (cs.symm z)) • c (f (cs.symm z)) +
      rho (cs.symm z) • v (cs (cs.symm z)) at hh
    rw [cs.right_inv (hcs z), ← (jU _ (hx z hz)).2.1] at hh
    rw [hh]
    by_cases hp : phi z = 0
    · dsimp only [v, u, Function.comp_apply]
      rw [hp]
      module
    · rw [bu5 z hp]
      simp only [sub_self, zero_smul, one_smul, zero_add]
  have hden (F' : aZ → M) (hF' : ContMDiff (𝓡 2) (𝓡 n) ∞ F')
      (w : aW → EuclideanSpace ℝ (Fin n)) (z : aW)
      (hz : F' (cs.symm z) ∈ c.source) (hw : c ∘ F' ∘ cs.symm =ᶠ[𝓝 z] w) :
      bu4 g alpha p F' z = den w z := by
    rw [kMW g alpha p b F' hF' z
      (by simpa only [extChartAt_source] using hz)]
    change _ * a8K (B ((c ∘ F' ∘ cs.symm) z)) _ _ _ = _
    rw [hw.self_of_nhds]
    have hd : fderiv ℝ ((extChartAt (𝓡 n) b) ∘ F' ∘ (chartAt aW p).symm) z =
        fderiv ℝ w z :=
      hw.fderiv_eq
    simp only [den, lambda, aWe, hd]
  have cYt (z : aW) (hz : z ∉ O) : F ∘ cs.symm =ᶠ[𝓝 z] f ∘ cs.symm := by
    apply (hfix (cs.symm z) ?_).comp_tendsto (aTh p).continuous.continuousAt
    intro hmem
    have hh := (hsupp hmem).2
    apply hz
    change cs (cs.symm z) ∈ O at hh
    simpa only [cs.right_inv (hcs z)] using hh
  have hdiff := sSA g ha p f F hf hF
    Metric.isOpen_ball.measurableSet cYt
  have heq : (∫ z in O, bu4 g alpha p F z -
      bu4 g alpha p f z) = ∫ z in O, den v z - den u z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [hden F hF v z (hval _ (hx z hz)).1 (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy using sSL y hy),
      hden f hf u z (jU _ (hx z hz)).1 (by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy using
          (jU _ (hx y hy)).2.1.symm)]
  rw [heq] at hdiff
  change _ ≤ ∫ z in O, den v z - den u z
  linarith
end q6
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Uniformity
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction ENNReal
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
namespace q6
theorem sSj [T2Space M]
    (f : ℕ → C(aZ, M)) (f0 : C(aZ, M))
    (hlim : Tendsto f atTop (𝓝 f0)) (p : aZ) :
    let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
    let s := chartAt aW p
    ∃ (e : M → EuclideanSpace ℝ (Fin n)) (r R : ℝ),
      ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧ 0 < r ∧ 0 < R ∧
      Metric.closedBall (c (f0 p)) r ⊆ c.target ∧
      (∀ z ∈ Metric.closedBall (s p) R,
        f0 (s.symm z) ∈ c.source ∧ c (f0 (s.symm z)) ∈ Metric.ball (c (f0 p)) r ∧
          e =ᶠ[𝓝 (f0 (s.symm z))] c) ∧
      ∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall (s p) R,
        f j (s.symm z) ∈ c.source ∧ c (f j (s.symm z)) ∈ Metric.ball (c (f0 p)) r ∧
          e =ᶠ[𝓝 (f j (s.symm z))] c := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
  let s := chartAt aW p
  let b : SmoothBumpFunction (𝓡 n) (f0 p) := Classical.choice inferInstance
  let e : M → EuclideanSpace ℝ (Fin n) := fun x => b x • c x
  let W := interior {x : M | b x = 1} ∩ c.source
  have hW : IsOpen W := isOpen_interior.inter c.open_source
  have hbW : f0 p ∈ W := ⟨mem_interior_iff_mem_nhds.mpr b.eventuallyEq_one,
    mem_chart_source _ _⟩
  have hcb : c (f0 p) ∈ c.target := c.map_source (mem_chart_source _ _)
  have iJ : ∀ᶠ y in 𝓝 (c (f0 p)), y ∈ c.target ∧ c.symm y ∈ W := by
    have hc : ContinuousAt c.symm (c (f0 p)) := c.symm.continuousAt hcb
    have hx : c.symm (c (f0 p)) ∈ W := by rwa [c.left_inv (mem_chart_source _ _)]
    filter_upwards [c.open_target.mem_nhds hcb,
      hc.preimage_mem_nhds (hW.mem_nhds hx)] with y hy hyW
    exact ⟨hy, hyW⟩
  obtain ⟨a, ha, haB⟩ := Metric.mem_nhds_iff.mp iJ
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hball (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Metric.closedBall (c (f0 p)) r) :
      y ∈ c.target ∧ c.symm y ∈ W :=
    haB ((Metric.mem_closedBall.mp hy).trans_lt (by dsimp [r]; linarith))
  let V := c.source ∩ c ⁻¹' Metric.ball (c (f0 p)) r
  have hV : IsOpen V := c.isOpen_inter_preimage Metric.isOpen_ball
  have hbV : f0 p ∈ V := ⟨mem_chart_source _ _, Metric.mem_ball_self hr⟩
  have adX {x : M} (hx : x ∈ V) :
      x ∈ c.source ∧ c x ∈ Metric.ball (c (f0 p)) r ∧ e =ᶠ[𝓝 x] c := by
    have hxW : x ∈ W := by
      have h := (hball (c x) (Metric.ball_subset_closedBall hx.2)).2
      rwa [c.left_inv hx.1] at h
    refine ⟨hx.1, hx.2, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hxW.1] with y hy
    have hyb : b y = 1 := interior_subset (s := {x : M | b x = 1}) hy
    simp only [e, hyb, one_smul]
  have hst : s.target = univ := by
    let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
    change (stereographic' 2 (-p)).target = univ
    simp
  have hs : Continuous s.symm := continuousOn_univ.mp (hst ▸ s.symm.continuousOn)
  have hsp : s.symm (s p) = p := s.left_inv (mem_chart_source _ _)
  have hsource : ∀ᶠ z in 𝓝 (s p), f0 (s.symm z) ∈ V := by
    have h := ((f0.continuous.comp hs).continuousAt (x := s p)).preimage_mem_nhds
      (show V ∈ 𝓝 (f0 (s.symm (s p))) by rw [hsp]; exact hV.mem_nhds hbV)
    exact h
  obtain ⟨A, hA, hAB⟩ := Metric.mem_nhds_iff.mp hsource
  let R := A / 2
  have hR : 0 < R := half_pos hA
  have hlocal : MapsTo (f0 ∘ s.symm) (Metric.closedBall (s p) R) V := by
    intro z hz
    exact hAB ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [R]; linarith))
  have htail : ∀ᶠ j in atTop, MapsTo (f j) (s.symm '' Metric.closedBall (s p) R) V :=
    hlim (ContinuousMap.eventually_mapsTo ((isCompact_closedBall _ _).image hs) hV
      (by rintro _ ⟨z, hz, rfl⟩; exact hlocal hz))
  refine ⟨e, r, R, b.contMDiff_smul contMDiffOn_chart, hr, hR,
    fun y hy => (hball y hy).1, fun z hz => adX (hlocal hz), ?_⟩
  exact htail.mono fun j hj z hz => adX (hj ⟨z, hz, rfl⟩)
theorem sSm
    [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C)
    (f0 : C(aZ, M))
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : M → F) (he : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ e) (p : aZ) (R : ℝ) :
    let S := Metric.ball ((chartAt aW p) p) R
    let u := fun j => e ∘ f j ∘ (chartAt aW p).symm
    let u0 := e ∘ f0 ∘ (chartAt aW p).symm
    ∃ (V : Fin 2 → Lp F 2 (volume.restrict S)) (k : ℕ → ℕ)
      (hd : ∀ j i, MemLp (fun z => fderiv ℝ (u j) z
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) 2 (volume.restrict S)),
      StrictMono k ∧
      (∀ i, Poincare.Analysis.Sobolev.bgM.aLL
        (fun j => (hd (k j) i).toLp (fun z => fderiv ℝ (u (k j)) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i))) (V i)) ∧
      (∀ i, MemLp (fun z => V i z) (ENNReal.ofReal (2 * alpha)) (volume.restrict S)) ∧
      ∀ i (phi : aW → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
        tsupport phi ⊆ S → (∫ z in S, phi z • V i z) =
          -(∫ z in S, fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 2) ℝ i) • u0 z) := by
  let : UniformSpace M := uniformSpaceOfCompactR1
  dsimp only
  let S := Metric.ball ((chartAt aW p) p) R
  let u := fun j => e ∘ f j ∘ (chartAt aW p).symm
  let u0 := e ∘ f0 ∘ (chartAt aW p).symm
  let mu := volume.restrict S
  let : IsFiniteMeasure mu := ⟨by
    change volume.restrict S univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hu (j : ℕ) : ContDiff ℝ ∞ (u j) :=
    contMDiff_iff_contDiff.mp (he.comp ((hf j).comp (aTh p)))
  have hu0 : Continuous u0 := he.continuous.comp
    (f0.continuous.comp (aTh p).continuous)
  obtain ⟨A, hA⟩ := (isCompact_range he.continuous).isBounded.exists_norm_le
  have hA0 : 0 ≤ A := (norm_nonneg (e (f0 p))).trans (hA _ (mem_range_self _))
  have hmU (j : ℕ) : MemLp (u j) 2 mu :=
    MemLp.of_bound (hu j).continuous.aestronglyMeasurable A
      (Eventually.of_forall fun z => hA _ (mem_range_self _))
  have hm0 : MemLp u0 2 mu := MemLp.of_bound hu0.aestronglyMeasurable A
    (Eventually.of_forall fun z => hA _ (mem_range_self _))
  have fEx (j : ℕ) : ‖(hmU j).toLp (u j)‖ ≤
      (measureUnivNNReal mu : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * A := by
    apply Lp.norm_le_of_ae_bound hA0
    filter_upwards [(hmU j).coeFn_toLp] with z hz
    rw [hz]
    exact hA _ (mem_range_self _)
  obtain ⟨B, hB, hb⟩ := nVW g e he
  let T := (B * C) ^ (2 : ℝ)⁻¹
  have hC0 : 0 ≤ C := (g9F g alpha (f 0)).trans (hbound 0)
  have hT : 0 ≤ T := Real.rpow_nonneg (mul_nonneg hB hC0) _
  have hD (j : ℕ) : MemLp (fun z => fderiv ℝ (u j) z) 2 volume ∧
      (eLpNorm (fun z => fderiv ℝ (u j) z) 2 volume).toReal ≤ T := by
    obtain ⟨hm, hnorm, _⟩ := hb 1 le_rfl (f j) (hf j) p
    have zQ : aMi g 1 (f j) ≤ C := by
      rw [kLi g (f j) (hf j)]
      exact (nTz g ha (f j) (hf j)).trans (hbound j)
    simp only [mul_one, ENNReal.ofReal_ofNat, Real.rpow_one] at hm hnorm
    refine ⟨hm, hnorm.trans ?_⟩
    exact Real.rpow_le_rpow
      (mul_nonneg hB (g9F g 1 (f j)))
      (mul_le_mul_of_nonneg_left zQ hB) (by norm_num)
  have hcol (j : ℕ) (i : Fin 2) (z : aW) :
      ‖fderiv ℝ (u j) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ ‖fderiv ℝ (u j) z‖ := by
    simpa using (fderiv ℝ (u j) z).le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hd (j : ℕ) (i : Fin 2) : MemLp (fun z => fderiv ℝ (u j) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) 2 mu := by
    apply ((hD j).1.restrict S).mono
      (((hu j).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    exact Eventually.of_forall (hcol j i)
  have hdnorm (j : ℕ) (i : Fin 2) : ‖(hd j i).toLp (fun z => fderiv ℝ (u j) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i))‖ ≤ T := by
    rw [Lp.norm_toLp]
    apply (ENNReal.toReal_mono (hD j).1.eLpNorm_ne_top ?_).trans (hD j).2
    exact (eLpNorm_mono_ae (Eventually.of_forall (hcol j i))).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  obtain ⟨v, V, k, hk, hv, hV, af3, _, _⟩ :=
    Poincare.Analysis.Sobolev.bgM.sSz Metric.isOpen_ball u
      (fun j => (hu j).contDiffOn.of_le (by simp)) (EuclideanSpace.basisFun (Fin 2) ℝ)
      hmU hd fEx (B := 2 * T ^ 2) (fun j => by
        rw [Fin.sum_univ_two]
        have h0 := sq_le_sq₀ (norm_nonneg _) hT |>.mpr (hdnorm j 0)
        have h1 := sq_le_sq₀ (norm_nonneg _) hT |>.mpr (hdnorm j 1)
        linarith)
  have hfun : TendstoUniformly f f0 atTop := tendstoUniformlyOn_univ.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim univ isCompact_univ)
  have kH2 := CompactSpace.uniformContinuous_of_continuous he.continuous
  have heU := kH2.comp_tendstoUniformly hfun
  have huU : TendstoUniformly u u0 atTop := heU.comp (chartAt aW p).symm
  have hs := Poincare.Analysis.Sobolev.bgM.nVZ
    Metric.isOpen_ball.measurableSet hmU hm0 huU.tendstoUniformlyOn
  have hv0 := Poincare.Analysis.Sobolev.bgM.jis
    (hs.comp hk.tendsto_atTop) hv
  have ceK (i : Fin 2) : MemLp (fun z => V i z) (ENNReal.ofReal (2 * alpha)) mu := by
    have hap : 0 < 2 * alpha := by linarith
    apply (nVS (show 1 ≤ 2 * alpha by linarith)
      (mul_nonneg (Real.rpow_nonneg hB alpha) hC0) (hV i) ?_).1
    intro j
    obtain ⟨hmem, _, aoK⟩ := hb alpha ha (f (k j)) (hf (k j)) p
    have hint : Integrable (fun z => ‖fderiv ℝ (u (k j)) z‖ ^ (2 * alpha)) volume := by
      have hi := (integrable_norm_rpow_iff hmem.1
        (ENNReal.ofReal_pos.mpr hap).ne' ENNReal.ofReal_ne_top).mpr hmem
      simpa only [ENNReal.toReal_ofReal hap.le] using hi
    calc
      (∫⁻ z, ENNReal.ofReal (‖(hd (k j) i).toLp
          (fun z => fderiv ℝ (u (k j)) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) z‖ ^
            (2 * alpha)) ∂mu) =
          ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (u (k j)) z
            (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ (2 * alpha)) ∂mu := by
        apply lintegral_congr_ae
        filter_upwards [(hd (k j) i).coeFn_toLp] with z hz
        rw [hz]
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (u (k j)) z‖ ^ (2 * alpha)) ∂mu :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (norm_nonneg _) (hcol (k j) i z) hap.le)
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (u (k j)) z‖ ^ (2 * alpha)) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ z, ‖fderiv ℝ (u (k j)) z‖ ^ (2 * alpha)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)).symm
      _ ≤ ENNReal.ofReal (B ^ alpha * C) := ENNReal.ofReal_le_ofReal
        (aoK.trans (mul_le_mul_of_nonneg_left (hbound (k j)) (Real.rpow_nonneg hB _)))
  refine ⟨V, k, hd, hk, hV, ceK, fun i phi jw hc hsub => ?_⟩
  rw [af3 i phi jw hc hsub, hv0]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm0.coeFn_toLp] with z hz
  rw [hz]
end q6
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace
noncomputable section
namespace PoincareMT.q6
local instance : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
def dxF (p : aZ) : aZ :=
  ⟨(ℝ ∙ aF6.val)ᗮ.reflection p.val, by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using p.property⟩
theorem kLr :
    Qk (𝓡 2) (𝓡 2) ∞ dxF := by
  exact (((ℝ ∙ aF6.val)ᗮ.reflection.toContinuousLinearMap.contDiff).contMDiff.comp
    contMDiff_coe_sphere).codRestrict_sphere _
def dMP (R : ℝ) (z : aW) : aZ :=
  dxF (aeJ ((4 / R ^ 2) • z))
theorem jhy (R : ℝ) : Qk (𝓡 2) (𝓡 2) ∞ (dMP R) :=
  kLr.comp (bds.comp
    (((4 / R ^ 2) • ContinuousLinearMap.id ℝ aW).contDiff.contMDiff))
theorem nTD {z : aW} (hz : z ≠ 0) :
    dxF (aeJ z) =
      aeJ ((4 / ‖z‖ ^ 2) • z) := by
  let U : (ℝ ∙ aF6.val)ᗮ ≃ₗᵢ[ℝ] aW :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (ne_zero_of_mem_unit_sphere aF6)).repr
  let L := (ℝ ∙ aF6.val)ᗮ.reflection
  have u7 (x : aW) : (aeJ x).val =
      (4 / (‖x‖ ^ 2 + 4)) • (U.symm x : lQ) +
        ((‖x‖ ^ 2 - 4) / (‖x‖ ^ 2 + 4)) • aF6.val := by
    change ((stereographic' 2 aF6).symm x : lQ) = _
    rw [stereographic'_symm_apply]
    change (‖(U.symm x : lQ)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) •
      (U.symm x : lQ) + (‖(U.symm x : lQ)‖ ^ 2 + 4)⁻¹ •
        (‖(U.symm x : lQ)‖ ^ 2 - 4) • aF6.val = _
    have hn : ‖(U.symm x : lQ)‖ = ‖x‖ := U.symm.norm_map x
    rw [hn]
    simp only [smul_smul, div_eq_mul_inv]
    congr 2 <;> ring
  have adH (x : aW) : L (U.symm x : lQ) = (U.symm x : lQ) :=
    Submodule.reflection_mem_subspace_eq_self (U.symm x).property
  have bdt : L aF6.val = -aF6.val :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hn : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  let s := 4 / ‖z‖ ^ 2
  have hs : 0 < s := div_pos (by norm_num) hn
  have hnorm : ‖s • z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  have fO : 4 / (‖z‖ ^ 2 + 4) = 4 / (s ^ 2 * ‖z‖ ^ 2 + 4) * s := by
    dsimp only [s]
    field_simp
    ring
  have hlast : -((‖z‖ ^ 2 - 4) / (‖z‖ ^ 2 + 4)) =
      (s ^ 2 * ‖z‖ ^ 2 - 4) / (s ^ 2 * ‖z‖ ^ 2 + 4) := by
    dsimp only [s]
    field_simp
    ring
  apply Subtype.ext
  change L (aeJ z).val = (aeJ (s • z)).val
  rw [u7, map_add, map_smul, map_smul, adH, bdt, u7,
    hnorm, map_smul, Submodule.coe_smul_of_tower, smul_smul]
  rw [smul_neg, ← neg_smul, fO, hlast]
theorem nTP {R : ℝ} (hR : 0 < R)
    {z : aW} (hz : z ≠ 0) :
    dMP R z = aeJ ((R ^ 2 / ‖z‖ ^ 2) • z) := by
  have hs : 0 < 4 / R ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hR)
  rw [dMP, nTD (smul_ne_zero hs.ne' hz),
    norm_smul, Real.norm_of_nonneg hs.le, smul_smul]
  congr 2
  field_simp
theorem sLf {R : ℝ} (hR : 0 < R)
    {z : aW} (hz : ‖z‖ = R) : dMP R z = aeJ z := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne hR.ne')
  rw [nTP hR hz0, hz, div_self (pow_ne_zero 2 hR.ne'), one_smul]
section Area
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
open scoped Bundle in
theorem gmN (g : RiemannianMetric n M)
    {f : aW → M} {k : aW → aW} {z : aW}
    (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f (k z)) (hk : DifferentiableAt ℝ k z) :
    abV g (f ∘ k) z =
      |(fderiv ℝ k z).det| * abV g f (k z) := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let A := fderiv ℝ k z
  let D := mfderiv (𝓡 2) (𝓡 n) f (k z)
  let u := D (e 0)
  let v := D (e 1)
  have aeW (F : aW → M) (x : aW) :
      abV g F x = Proofs.lT.bOf
        (mfderiv (𝓡 2) (𝓡 n) F x (e 0)) (mfderiv (𝓡 2) (𝓡 n) F x (e 1)) := by
    let u' := mfderiv (𝓡 2) (𝓡 n) F x (e 0)
    let v' := mfderiv (𝓡 2) (𝓡 n) F x (e 1)
    unfold abV xZ Proofs.lT.bOf
    dsimp only
    erw [Matrix.det_fin_two]
    change Real.sqrt (max 0 (inner ℝ u' u' * inner ℝ v' v' -
      inner ℝ u' v' * inner ℝ v' u')) = _
    rw [real_inner_comm v' u', pow_two]
  have hrep (w : aW) : D w = w 0 • u + w 1 • v := by
    have hw : w = w 0 • e 0 + w 1 • e 1 := by
      simpa only [e, Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using (e.sum_repr w).symm
    calc
      D w = D (w 0 • e 0 + w 1 • e 1) := congrArg D hw
      _ = _ := by rw [map_add, map_smul, map_smul]
  have hd : A.det = (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, e, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    ring
  rw [aeW, aeW, mfderiv_comp z hf hk.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    mfderiv_eq_fderiv]
  change Proofs.lT.bOf (D (A (e 0))) (D (A (e 1))) = _
  rw [hrep, hrep, Proofs.lT.gl6, hd]
private theorem sLg {R : ℝ} (hR : 0 < R) :
    EuclideanGeometry.inversion (0 : aW) R '' (ball 0 R \ {0}) =
      (closedBall (0 : aW) R)ᶜ := by
  have hnorm (z : aW) : ‖EuclideanGeometry.inversion 0 R z‖ = R ^ 2 / ‖z‖ := by
    simpa only [dist_zero_right] using EuclideanGeometry.dist_inversion_center 0 z R
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    have hwr : ‖w‖ < R := mem_ball_zero_iff.mp hw.1
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hnorm]
    exact (lt_div_iff₀ hw0).mpr (by nlinarith only [hwr, hR])
  · intro hz
    have hzr : R < ‖z‖ := by simpa only [mem_compl_iff, mem_closedBall_zero_iff, not_le] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hR.trans hzr)
    refine ⟨EuclideanGeometry.inversion 0 R z, ⟨?_, ?_⟩,
      EuclideanGeometry.inversion_inversion 0 hR.ne' z⟩
    · rw [mem_ball_zero_iff, hnorm]
      exact (div_lt_iff₀ (hR.trans hzr)).mpr (by nlinarith only [hzr, hR])
    · exact fun h => hz0 ((EuclideanGeometry.inversion_eq_center hR.ne').mp h)
theorem sLh (g : RiemannianMetric n M)
    {v : aZ → M} (hv : Qk (𝓡 2) (𝓡 n) 1 v)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (abV g (v ∘ dMP R)) (ball (0 : aW) R) ∧
      IntegrableOn (a3S g v) (closedBall (0 : aW) R)ᶜ ∧
      (∫ z in ball (0 : aW) R, abV g (v ∘ dMP R) z) =
        ∫ z in (closedBall (0 : aW) R)ᶜ, a3S g v z := by
  let k := EuclideanGeometry.inversion (0 : aW) R
  let F := v ∘ aeJ
  let S := ball (0 : aW) R \ {0}
  have hS : MeasurableSet S := measurableSet_ball.diff (measurableSet_singleton _)
  have hk {z : aW} (hz : z ≠ 0) : DifferentiableAt ℝ k z :=
    (EuclideanGeometry.hasFDerivAt_inversion hz).differentiableAt
  have hF : Qk (𝓡 2) (𝓡 n) 1 F :=
    hv.comp (bds.of_le (by simp))
  have hc : Qk (𝓡 2) (𝓡 n) 1 (v ∘ dMP R) :=
    hv.comp ((jhy R).of_le (by simp))
  have hint : IntegrableOn (abV g (v ∘ dMP R)) (ball 0 R) :=
    ((fDR g hc).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) R)).mono_set ball_subset_closedBall
  have heq (z : aW) (hz : z ∈ S) :
      abV g (v ∘ dMP R) z =
        |(fderiv ℝ k z).det| * abV g F (k z) := by
    have acP : (v ∘ dMP R) =ᶠ[𝓝 z] F ∘ k := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz.2] with y hy
      dsimp only [Function.comp_apply, F]
      rw [nTP hR hy]
      congr 2
      simp only [k, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub,
        sub_zero, vadd_eq_add, add_zero, div_pow]
    rw [cOx g acP]
    exact gmN g (hF.mdifferentiable one_ne_zero _) (hk hz.2)
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun z hz => (hk hz.2).hasFDerivAt.hasFDerivWithinAt)
    (EuclideanGeometry.inversion_injective 0 hR.ne').injOn (abV g F)
  have aag : S =ᵐ[volume] ball (0 : aW) R :=
    sdiff_null_ae_eq_self (measure_singleton (0 : aW))
  refine ⟨hint, (fDS g v hv).integrableOn, ?_⟩
  rw [← setIntegral_congr_set aag]
  calc
    _ = ∫ z in S, |(fderiv ℝ k z).det| • abV g F (k z) :=
      setIntegral_congr_fun hS (fun z hz => by simpa only [smul_eq_mul] using heq z hz)
    _ = ∫ z in k '' S, abV g F z := hj.symm
    _ = _ := by rw [sLg hR]; rfl
theorem sLi (g : RiemannianMetric n M)
    {f : aZ → M} (hf : Qk (𝓡 2) (𝓡 n) 1 f) (c : aZ) :
    Integrable (abV g (f ∘ (chartAt aW c).symm)) volume ∧
      (∫ z, abV g (f ∘ (chartAt aW c).symm) z) = aGY g f := by
  let a := -aF6
  let e := chartAt aW c
  let e₀ := chartAt aW a
  let F := f ∘ e.symm
  let F₀ := f ∘ e₀.symm
  let k : aW → aW := e ∘ e₀.symm
  let S := e₀.symm ⁻¹' e.source
  let T := e.symm ⁻¹' e₀.source
  have htarget (p : aZ) (z : aW) : z ∈ (chartAt aW p).target := by
    rw [d3D]
    exact mem_univ z
  have hsource (p : aZ) : (chartAt aW p).source = {-p}ᶜ := by
    change (stereographic' 2 (-p)).source = _
    simp
  have hinv (p : aZ) : Function.Injective (chartAt aW p).symm := by
    intro x y hxy
    have hh := congrArg (chartAt aW p) hxy
    simpa only [(chartAt aW p).right_inv (htarget p x),
      (chartAt aW p).right_inv (htarget p y)] using hh
  have aag (p q : aZ) :
      (chartAt aW p).symm ⁻¹' (chartAt aW q).source =ᵐ[volume] univ := by
    apply ae_eq_univ.mpr
    rw [hsource, preimage_compl, compl_compl]
    exact ((finite_singleton (-q)).preimage (hinv p).injOn).measure_zero volume
  have kLu : S =ᵐ[volume] univ := aag a c
  have nTQ : T =ᵐ[volume] univ := aag c a
  have hSopen : IsOpen S := e.open_source.preimage (aTh a).continuous
  have himage : k '' S = T := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change e.symm (e (e₀.symm w)) ∈ e₀.source
      rw [e.left_inv hw]
      exact e₀.map_target (htarget a w)
    · intro hz
      refine ⟨e₀ (e.symm z), ?_, ?_⟩
      · change e₀.symm (e₀ (e.symm z)) ∈ e.source
        rw [e₀.left_inv hz]
        exact e.map_target (htarget c z)
      · change e (e₀.symm (e₀ (e.symm z))) = z
        rw [e₀.left_inv hz, e.right_inv (htarget c z)]
  have bB0 : InjOn k S := fun _ hx _ hy h => (hinv a) (e.injOn hx hy h)
  have hk (z : aW) (hz : z ∈ S) : DifferentiableAt ℝ k z := by
    have kLv : Qj (𝓡 2) (𝓡 2) ∞ e e.source := contMDiffOn_chart
    have he : ContMDiffAt (𝓡 2) (𝓡 2) ∞ e (e₀.symm z) :=
      kLv.contMDiffAt (e.open_source.mem_nhds hz)
    exact (contMDiffAt_iff_contDiffAt.mp
      (he.comp z ((aTh a) z))).differentiableAt (by simp)
  have hF : ContMDiff (𝓡 2) (𝓡 n) 1 F := hf.comp ((aTh c).of_le (by simp))
  have heq (z : aW) (hz : z ∈ S) :
      abV g F₀ z = |(fderiv ℝ k z).det| • abV g F (k z) := by
    have acP : F₀ =ᶠ[𝓝 z] F ∘ k := by
      filter_upwards [hSopen.mem_nhds hz] with y hy
      change f (e₀.symm y) = f (e.symm (e (e₀.symm y)))
      rw [e.left_inv hy]
    rw [cOx g acP]
    exact gmN g (hF.mdifferentiable one_ne_zero _) (hk z hz)
  have nTR : abV g F₀ = a3S g f := by
    funext z
    change abV g (f ∘ (chartAt aW (-aF6)).symm) z =
      abV g (f ∘ arU.symm) z
    rw [cOB]
  have sLj : Integrable (abV g F₀) volume := by
    rw [nTR]
    exact fDS g f hf
  have aqO : IntegrableOn
      (fun z => |(fderiv ℝ k z).det| • abV g F (k z)) S :=
    sLj.integrableOn.congr_fun (fun z hz => heq z hz) hSopen.measurableSet
  have hint := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hSopen.measurableSet (fun z hz => (hk z hz).hasFDerivAt.hasFDerivWithinAt)
    bB0 (abV g F)).mpr aqO
  rw [himage] at hint
  refine ⟨integrableOn_univ.mp (hint.congr_set_ae nTQ.symm), ?_⟩
  calc
    _ = ∫ z in k '' S, abV g F z := by
      rw [himage, setIntegral_congr_set nTQ, setIntegral_univ]
    _ = ∫ z in S, |(fderiv ℝ k z).det| • abV g F (k z) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hSopen.measurableSet
        (fun z hz => (hk z hz).hasFDerivAt.hasFDerivWithinAt) bB0 _
    _ = ∫ z in S, abV g F₀ z :=
      setIntegral_congr_fun hSopen.measurableSet (fun z hz => (heq z hz).symm)
    _ = _ := by rw [setIntegral_congr_set kLu, setIntegral_univ, nTR]; rfl
end Area
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem g8N (g : RiemannianMetric n M)
    {f : aZ → M} (hf : Qk (𝓡 2) (𝓡 n) 1 f) :
    Qn (aPv g f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := chartAt aW p
  have adH : Qn (agl g (f ∘ e.symm)) :=
    gmx g (hf.comp ((aTh p).of_le (by simp)))
  have xg : Qn (fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2) :=
    continuous_const.div₀ (((continuous_norm.pow 2).add continuous_const).pow 2)
      (fun _ => by positivity)
  have hlocal : ContinuousAt (fun x =>
      agl g (f ∘ e.symm) (e x) / (16 / (‖e x‖ ^ 2 + 4) ^ 2)) p :=
    ((adH.div₀ xg (fun _ => by positivity)).continuousAt).comp
      (e.continuousAt (mem_chart_source aW p))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (mem_chart_source aW p)] with x hx
  rw [enC g f hf p, e.left_inv hx]
  exact (mul_div_cancel_right₀ _
    (show (16 : ℝ) / (‖e x‖ ^ 2 + 4) ^ 2 ≠ 0 by positivity)).symm
theorem kK4 (g : RiemannianMetric n M)
    {f : aZ → M} (hf : Qk (𝓡 2) (𝓡 n) 1 f) :
    aOV g f =
      ∫ p, aPv g f p ∂auC.e6 := by
  rw [g8I _ (g8N g hf)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => nSZ g f hf z
theorem sJl (g : RiemannianMetric n M)
    {f h : aZ → M}
    (hf : Qk (𝓡 2) (𝓡 n) 1 f) (hh : Qk (𝓡 2) (𝓡 n) 1 h)
    (eta : ℝ)
    (hle : ∀ p, aPv g h p ≤ aPv g f p + eta) :
    aOV g h ≤ aOV g f + eta * (4 * Real.pi) := by
  have hfint := (g8N g hf).integrable_of_hasCompactSupport
    (μ := auC.e6)
    (HasCompactSupport.of_compactSpace _)
  have sJm := (g8N g hh).integrable_of_hasCompactSupport
    (μ := auC.e6)
    (HasCompactSupport.of_compactSpace _)
  rw [kK4 g hf, kK4 g hh]
  calc
    _ ≤ ∫ p, aPv g f p + eta ∂auC.e6 :=
      integral_mono sJm (hfint.add (integrable_const eta)) hle
    _ = _ := by
      rw [integral_add hfint (integrable_const eta), integral_const,
        smul_eq_mul, jhj]
      ring
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
noncomputable section
namespace PoincareMT.q6
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "gEucl" => RiemannianMetric.aFI 2
theorem nT2 (D : _root_.PoincareMT.aO gEucl) {R : ℝ} (hR : 0 < R) :
    ckw D (Metric.ball (0 : Plane) R) (4 * R ^ 2) := by
  have h := atf.nT3 D hR
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (by
      intro x _ v
      change 1 * ‖v‖ ^ 2 ≤ (gEucl).inner x v v ∧ (gEucl).inner x v v ≤ 1 * ‖v‖ ^ 2
      simp only [RiemannianMetric.a8E, real_inner_self_eq_norm_sq,
        one_mul, le_refl, and_self])
  convert! h using 1
  norm_num
  ring
theorem sLV (D : _root_.PoincareMT.aO gEucl) {R : ℝ} (hR : 0 < R)
    (F : Lp ℝ 2 (gEucl).e6) :
    ∃ w : aeI D (Metric.ball (0 : Plane) R),
      (∀ v, aIA D (Metric.ball (0 : Plane) R) w v =
        inner ℝ F (toL2 D (Metric.ball (0 : Plane) R) v)) ∧
      ‖toL2 D (Metric.ball (0 : Plane) R) w‖ ≤ 4 * R ^ 2 * ‖F‖ ∧
      aIA D (Metric.ball (0 : Plane) R) w w ≤ 4 * R ^ 2 * ‖F‖ ^ 2 := by
  let O := Metric.ball (0 : Plane) R
  let ell : aeI D O →L[ℝ] ℝ := (innerSL ℝ F).comp (toL2 D O)
  have hP := nT2 D hR
  have hP0 : 0 ≤ 4 * R ^ 2 := by positivity
  let w := fD4 D O hP0 hP ell
  have heq (v : aeI D O) : aIA D O w v = inner ℝ F (toL2 D O v) :=
    jhB hP0 hP ell v
  have zQ : aIA D O w w ≤ ‖F‖ * ‖toL2 D O w‖ := by
    rw [heq]
    exact real_inner_le_norm _ _
  have hL2 : ‖toL2 D O w‖ ≤ 4 * R ^ 2 * ‖F‖ := by
    have hp := nT4 hP w
    have hm := mul_le_mul_of_nonneg_left zQ hP0
    by_cases hz : ‖toL2 D O w‖ = 0
    · rw [hz]
      positivity
    · have hpos : 0 < ‖toL2 D O w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  refine ⟨w, heq, hL2, ?_⟩
  calc
    _ ≤ ‖F‖ * ‖toL2 D O w‖ := zQ
    _ ≤ ‖F‖ * (4 * R ^ 2 * ‖F‖) := mul_le_mul_of_nonneg_left hL2 (norm_nonneg _)
    _ = _ := by ring
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.q6
universe u
variable {M : Type u} [Qb M] [T3Space M] [CompactSpace M]
  [Qg (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
theorem sN2 (g : RiemannianMetric 2 M) : mC g := by
  unfold mC
  let : Bundle.RiemannianBundle (Qe (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin 2))
      (Qe (𝓡 2) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 2) M
  exact complete_of_compact
omit [T3Space M] in
theorem sN3
    (g : RiemannianMetric 2 M) (D : _root_.PoincareMT.aO g) :
    ∃ K : ℝ, 0 < K ∧ ∀ x (v w : Qe (𝓡 2) x),
      |D.oH x v w| ≤ K := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    D.ayr.continuousOn
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro x v w
  by_cases acN : g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 = 0
  · simp only [aO.oH, acN, div_zero, abs_zero]
    positivity
  · rw [D.e8Q x v w acN, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb : |D.aF x| ≤ |C| := by
      exact (Real.norm_eq_abs _ ▸ hC x (mem_univ x)).trans (le_abs_self C)
    calc
      |D.aF x| / 2 ≤ |C| / 2 := div_le_div_of_nonneg_right hb (by norm_num)
      _ ≤ |C| + 1 := by linarith [abs_nonneg C]
theorem sN4
    (g : RiemannianMetric 2 M) (D : _root_.PoincareMT.aO g) (p : M) :
    ∃ r C H : ℝ, 0 < r ∧ 1 ≤ C ∧ 0 < H ∧
      Nonempty (RiemannianMetric.ceD g p r C H) := by
  obtain ⟨K, hK, hsec⟩ := sN3 g D
  obtain ⟨r, C, H, hr, hC, hH, h⟩ :=
    RiemannianMetric.kL2 (by norm_num : 2 ≤ 2) hK
  exact ⟨r, C, H, hr, hC, hH, h g D (sN2 g) hsec p⟩
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace
universe u
namespace PoincareMT.q6
open aO.Dirichlet
variable {n : ℕ} {M : Type u} [Qb M]
  [Qi M] [Qm M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : _root_.PoincareMT.aO g}
theorem nUL (hn : 0 < n)
    {Omega : Set M} (aoV : IsOpen Omega)
    (u : aeI D Omega) (F : Lp ℝ 2 g.e6)
    (f : M → ℝ) (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hF : (F : M → ℝ) =ᵐ[g.e6] f)
    (ayH : ∀ v : aeI D Omega,
      ⟪u, v⟫_ℝ - ⟪toL2 D Omega u, toL2 D Omega v⟫_ℝ = ⟪F, toL2 D Omega v⟫_ℝ) :
    ∃ U : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ U Omega ∧
      U =ᵐ[g.e6.restrict Omega] (toL2 D Omega u : M → ℝ) := by
  apply fDO aoV (toL2 D Omega u)
  intro x hx
  obtain ⟨e, he, hei, K, hK, hKs, O, hO, hOK, xQ, jhY, -⟩ :=
    kKL (n := n) aoV hx
  have hOs := hOK.trans hKs
  let p (i : Fin n) := bR4 (D := D) (Ω := Omega)
    e he hei hK hKs hOK (EuclideanSpace.single i 1) u
  have enB : MemLp (fun y => toL2 D Omega u (e y)) 2 (volume.restrict O) :=
    (g.kKW e he hei (toL2 D Omega u) hK hKs).mono_measure
      (Measure.restrict_mono hOK le_rfl)
  have g8H (i : Fin n) : MemLp (p i) 2 (volume.restrict O) := Lp.memLp (p i)
  have aaj (i : Fin n) (phi : Qa ℝ (Fin n) → ℝ)
      (jw : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ O) :
      (∫ y in O, toL2 D Omega u (e y) * fderiv ℝ phi y (EuclideanSpace.single i 1)) =
        -(∫ y in O, p i y * phi y) :=
    gmp e he hei hK hKs hOK hO u i jw hc hs
  have hdiv (phi : Qa ℝ (Fin n) → ℝ)
      (jw : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) (hs : tsupport phi ⊆ O) :
      (∫ y in O, ∑ i, ∑ j, as3 g e y i j * p j y *
        fderiv ℝ phi y (EuclideanSpace.single i 1)) =
        ∫ y in O, (g.zR e y * f (e y)) * phi y := by
    rw [nTy e he hei hK hKs hOK jhY u F ayH jw hc hs]
    have hFc := (g.e9T e he hei hK hKs hF).filter_mono
      (ae_mono (Measure.restrict_mono hOK le_rfl))
    apply integral_congr_ae
    filter_upwards [hFc] with y hy
    rw [hy]
  obtain ⟨V, hVs, dxw⟩ : ∃ V : Qa ℝ (Fin n) → ℝ,
      Qs ℝ ∞ V O ∧ V =ᵐ[volume.restrict O] (fun y => toL2 D Omega u (e y)) := by
    apply sOq hn hO
      (as3 g e) (fun y => g.zR e y * f (e y))
      (fun y => toL2 D Omega u (e y)) (fun i y => p i y)
    · intro i j
      exact (b4z e he hei i j).mono hOs
    · intro y hy
      apply Matrix.PosDef.of_dotProduct_mulVec_pos
      · ext i j
        change as3 g e y j i = as3 g e y i j
        exact eIf e he hei (hOs hy) j i
      · intro v hv
        have hv' : (WithLp.toLp 2 v : Qa ℝ (Fin n)) ≠ 0 := by
          intro hz
          exact hv (congrArg WithLp.ofLp hz)
        have hpos := eIg (g := g) e he hei (hOs hy)
          (WithLp.toLp 2 v) hv'
        simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
          Finset.mul_sum, PiLp.toLp_apply, mul_left_comm, mul_comm, mul_assoc] using hpos
    · apply ContDiffOn.mul ?_ ((hf.comp_contMDiffOn he).contDiffOn.mono hOs)
      intro y hy
      have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
        ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
      exact (g.aFq
        (he.contMDiffAt (e.open_source.mem_nhds (hOs hy)))
        (hD.mfderiv_injective (hOs hy))).1.contDiffWithinAt
    · intro C _ hCO
      exact enB.mono_measure (Measure.restrict_mono hCO le_rfl)
    · intro i C _ hCO
      exact (g8H i).mono_measure (Measure.restrict_mono hCO le_rfl)
    · exact aaj
    · exact hdiv
  obtain ⟨H, hHs, aXS⟩ := g.kKK
    e he hei hO hOs (toL2 D Omega u) hVs dxw
  exact ⟨e '' O, e.isOpen_image_of_subset_source hO hOs, xQ, jhY, H, hHs, aXS⟩
theorem sOo [CompactSpace M]
    (u : aeI D univ) (F : Lp ℝ 2 g.e6)
    (f : M → ℝ) (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hF : (F : M → ℝ) =ᵐ[g.e6] f)
    (ayH : ∀ v : aeI D univ,
      ⟪u, v⟫_ℝ - ⟪toL2 D univ u, toL2 D univ v⟫_ℝ = ⟪F, toL2 D univ v⟫_ℝ)
    {U : M → ℝ} (hU : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ U)
    (bKY : U =ᵐ[g.e6] (toL2 D univ u : M → ℝ)) :
    ∀ x, -D.laplacian U x = f x := by
  let R := fun x => D.laplacian U x + f x
  have hR : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ R := (D.bBM hU).add hf
  let r : aep D univ :=
    ⟨R, hR, HasCompactSupport.of_compactSpace _, subset_univ _⟩
  have hdom : (toDomainL2 D univ u : M → ℝ) =ᵐ[g.e6] U := by
    have h := toDomainL2_ae u
    simp only [Measure.restrict_univ] at h
    exact h.trans bKY.symm
  have zQ := sOr (MeasurableSet.univ : MeasurableSet
    (univ : Set M)) u r
  simp only [setIntegral_univ] at zQ
  have cOK : ⟪u, (r : aeI D univ)⟫_ℝ =
      (∫ x, r x * U x ∂g.e6) -
        ∫ x, D.laplacian r x * U x ∂g.e6 := by
    rw [zQ]
    calc
      _ = ∫ x, (r x - D.laplacian r x) * U x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [hdom] with x hx
        rw [hx]
      _ = _ := by
        have h1 : Integrable (fun x => r x * U x) g.e6 :=
          (r.smooth.continuous.mul hU.continuous).integrable_of_hasCompactSupport
            r.hasCompactSupport.mul_right
        have h2 : Integrable (fun x => D.laplacian r x * U x) g.e6 :=
          ((D.bir r.smooth).mul hU.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simpa only [Pi.mul_apply, sub_mul] using integral_sub h1 h2
  have hpair := ayH (r : aeI D univ)
  rw [cOK, toL2_coe, ← e9V, ← e9V] at hpair
  have kL4 : (∫ x, r x * toL2 D univ u x ∂g.e6) =
      ∫ x, r x * U x ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [bKY] with x hx
    rw [hx]
  have sOs : (∫ x, r x * F x ∂g.e6) =
      ∫ x, r x * f x ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [hF] with x hx
    rw [hx]
  rw [kL4, sOs] at hpair
  have alh := g8A (D := D)
    r.smooth hU r.hasCompactSupport (HasCompactSupport.of_compactSpace U)
  have hcomm : (∫ x, U x * D.laplacian r x ∂g.e6) =
      ∫ x, D.laplacian r x * U x ∂g.e6 := by
    congr 1
    funext x
    ring
  rw [hcomm] at alh
  have hzero : (∫ x, R x * R x ∂g.e6) = 0 := by
    calc
      _ = ∫ x, r x * D.laplacian U x + r x * f x ∂g.e6 := by
        congr 1
        funext x
        change R x * R x = R x * D.laplacian U x + R x * f x
        dsimp only [R]
        ring
      _ = (∫ x, r x * D.laplacian U x ∂g.e6) +
          ∫ x, r x * f x ∂g.e6 := by
        apply integral_add
        · exact Continuous.integrable_of_hasCompactSupport
            (r.smooth.continuous.mul (D.bir hU)) r.hasCompactSupport.mul_right
        · exact (r.smooth.continuous.mul hf.continuous).integrable_of_hasCompactSupport
            r.hasCompactSupport.mul_right
      _ = 0 := by rw [alh]; linarith
  intro x
  have hRx : R x = 0 := by
    by_contra hRx
    let : g.e6.IsOpenPosMeasure := b9a
    have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := g.e6)
      (hR.continuous.mul hR.continuous)
      ((hR.continuous.mul hR.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun y => mul_self_nonneg (R y)) (x := x) (mul_ne_zero hRx hRx)
    exact hpos.ne' hzero
  change D.laplacian U x + f x = 0 at hRx
  linarith
end PoincareMT.q6
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace CategoryTheory Opposite PoincareMT PoincareMT.akh
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.akh
variable {n : ℕ} {M : Type} [Qb M] [T2Space M] [CompactSpace M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M] [Nonempty M]
theorem nPR
    (g : RiemannianMetric n M)
    (hsec : ∀ (x : M) (u v : Qe (𝓡 n) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1)
    (q : ajl n) :
    ∀ x : ajl n, ∃ U : Opens (TopCat.of (ajl n)), x ∈ U ∧
      ∀ y (hy : y ∈ U),
        Function.Bijective ((cep (ady n) g).germ U y hy) := by
  let : LocallyConnectedSpace (ajl n) :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin n)) _
  obtain ⟨r, hr, abp⟩ := sBE g hsec q
  intro x
  let U : Opens (TopCat.of (ajl n)) :=
    ⟨connectedComponentIn (Metric.ball x (r / 2)) x, Metric.isOpen_ball.connectedComponentIn⟩
  have hUsub : (U : Set (ajl n)) ⊆ Metric.ball x (r / 2) :=
    connectedComponentIn_subset _ _
  have hxU : x ∈ U := mem_connectedComponentIn (Metric.mem_ball_self (half_pos hr))
  refine ⟨U, hxU, fun y hy => ⟨?_, ?_⟩⟩
  · exact sBG (ady n) g U
      isPreconnected_connectedComponentIn y hy
  · intro a
    obtain ⟨V, hyV, s, hs⟩ := (cep (ady n) g).exists_germ_eq a
    obtain ⟨hks, hkm⟩ := d24 (ady n) g s.property
    let k := bZN V s.val
    obtain ⟨F, hpF, hball, hF, hFi, hFm⟩ := abp (k y)
    obtain ⟨f, hf, hfm, hfk⟩ := sBH g V.isOpen hks hkm hyV
      F hpF hF hFi hFm hball
    have hUb : (U : Set (ajl n)) ⊆ Metric.ball y r := by
      intro z hz
      have hz' := hUsub hz
      have hy' := hUsub hy
      rw [Metric.mem_ball] at hz' hy' ⊢
      rw [dist_comm y x] at hy'
      exact (dist_triangle z x y).trans_lt (by linarith)
    let t : (cep (ady n) g).obj (op U) :=
      ⟨fun z => f z, kIr (ady n) g U f
        (hf.mono hUb) (fun z hz => hfm z (hUb hz))⟩
    refine ⟨t, (sBI (ady n) g
      hy hyV t s ?_).trans hs⟩
    have ht : bZN U t.val =ᶠ[𝓝 y] f := by
      filter_upwards [U.isOpen.mem_nhds hy] with z hz
      exact cyo U t.val hz
    exact ht.trans hfk
theorem sBD
    {M : Type} [Qb M] [T2Space M] [CompactSpace M]
    [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M)
    (hsec : ∀ (x : M) (u v : Qe (𝓡 3) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1) (p : M) :
    ∃ f : ajl 3 → M, Qk (𝓡 3) (𝓡 3) ∞ f ∧
      ∀ x (v w : Qe (𝓡 3) x),
        (ady 3).inner x v w = g.inner (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  let : Nonempty M := ⟨p⟩
  let : SimplyConnectedSpace (ajl 3) :=
    Poincare.Topology.eG2 (by norm_num)
  let : LocallyPathConnectedSpace (ajl 3) :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) _
  let q : ajl 3 := ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩
  obtain ⟨F, hp, hFq, hF, hFi, hFm⟩ := kIq g hsec p q
  have hq : q ∈ F.target := hFq ▸ F.map_source hp
  let U : Opens (TopCat.of (ajl 3)) := ⟨F.target, F.open_target⟩
  let s : (cep (ady 3) g).obj (op U) :=
    ⟨fun x => F.symm x, kIr (ady 3) g U F.symm hFi
      (kIp g (ady 3) F hF hFi hFm)⟩
  obtain ⟨t, _⟩ := Poincare.Topology.kIs
    (g7F (ady 3) g)
    (nPR g hsec q) q
    ((cep (ady 3) g).germ U q hq s)
  obtain ⟨ht, htm⟩ := d24 (ady 3) g t.property
  exact ⟨bZN ⊤ t.val, contMDiffOn_univ.mp ht, fun x => htm x (by trivial)⟩
end Poincare.Geometry.Riemannian.akh
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
section Product
variable {n : ℕ} {N M : Type*} [Qb N] [Qb M]
  [T3Space N] [T3Space M] [Qi N] [Qm N]
  [Qi M] [Qm M] [SecondCountableTopology N]
  [Qg (Qa ℝ (Fin n)) N]
  [Qg (Qa ℝ (Fin (n + 1))) M]
  [Qh (𝓡 n) ∞ N] [Qh (𝓡 (n + 1)) ∞ M]
  (h : RiemannianMetric n N) (g : RiemannianMetric (n + 1) M)
  (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
  (d7 : ∀ (z : N × ℝ) (v w : Qe ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
    g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
        h.inner z.1 v.1 w.1 + v.2 * w.2)
include d7
theorem nXB (y : N) (r : ℝ) (hr : 0 < r) :
    g.e6 (g.ball (e (y, 0)) r) ≤
      ENNReal.ofReal (2 * r) * h.e6 (h.ball y r) := by
  have hp := g6n h g e d7
  rw [← hp.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  calc
    (h.e6.prod volume) (e ⁻¹' g.ball (e (y, 0)) r) ≤
        (h.e6.prod volume) (h.ball y r ×ˢ Ioo (-r) r) :=
      measure_mono (nXC g h e d7 y r hr)
    _ = _ := by
      rw [Measure.prod_prod, Real.volume_Ioo, show r - -r = 2 * r by ring, mul_comm]
theorem kNM (y : N) (r κ : ℝ) (hr : 0 < r)
    (jG : ENNReal.ofReal (κ * r ^ (n + 1)) ≤
      g.e6 (g.ball (e (y, 0)) r)) :
    ENNReal.ofReal ((κ / 2) * r ^ n) ≤ h.e6 (h.ball y r) := by
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < 2 * r)) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r),
    show 2 * r * (κ / 2 * r ^ n) = κ * r ^ (n + 1) by rw [pow_succ]; ring]
  exact jG.trans (nXB h g e d7 y r hr)
end Product
theorem nXD
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧ mC h ∧
    ∃ Φ : ℝ → M → M,
      ∃ e : (aty f × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M,
        (∀ x, Φ 0 x = x) ∧
        (∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f)) ∧
        (∀ z, e z = Φ z.2 (aFs f z.1)) ∧
        (∀ (z : aty f × ℝ) (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
          g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
            (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
              h.inner z.1 v.1 w.1 + v.2 * w.2) ∧
        MeasurePreserving e (h.e6.prod volume) g.e6 ∧
        (∀ y r, 0 < r →
          g.e6 (g.ball (e (y, 0)) r) ≤
            ENNReal.ofReal (2 * r) * h.e6 (h.ball y r)) ∧
        (∀ κ : ℝ, 0 < κ →
          (∀ y r, 0 < r → ENNReal.ofReal (κ * r ^ (n + 1)) ≤
            g.e6 (g.ball (e (y, 0)) r)) →
          ∀ y r, 0 < r → ENNReal.ofReal ((κ / 2) * r ^ n) ≤
            h.e6 (h.ball y r)) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  obtain ⟨hne, hconn, hcomplete, Φ, e, h0, hΦ, _, he, _, d7, _, _⟩ :=
    g97 hc hf hu hz
  let : ConnectedSpace (aty f) := hconn
  let : SecondCountableTopology (aty f) := h.secondCountableTopology
  refine ⟨hne, hconn, hcomplete, Φ, e, h0, hΦ, he, d7,
    g6n h g e d7,
    nXB h g e d7, ?_⟩
  intro κ _ jG y r hr
  exact kNM h g e d7 y r κ hr (jG y r hr)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
section tgG
variable (D : aO g) {U : Set S} (hU : IsOpen U)
  {e₁ e₂ f₁ f₂ T W V Z : (x : S) → Qe (𝓡 2) x}
  (he₁ : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
  (he₂ : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
  (hT : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) U)
  (hV : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% V) U)
  (hu₁ : ∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1)
  (hu₂ : ∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1)
  (ho : ∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0)
  {γ : ℝ → S} {φ φ' : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
  (hφ : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
  (hφ' : ContinuousOn φ' (uIcc a b))
  (hγ : ∀ s ∈ φ '' uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ s)
  (hγU : MapsTo γ (φ '' uIcc a b) U)
  (hW : ∀ t ∈ Ioo a b,
    MDifferentiableAt (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% W) (γ (φ t)))
  (heq : ∀ t ∈ Ioo a b,
    (∀ᶠ s in 𝓝 t, W (γ (φ s)) = T (γ (φ s))) ∨
      (∀ᶠ s in 𝓝 t, W (γ (φ s)) = -T (γ (φ s))))
  (aev : ∀ t ∈ Ioo a b,
    V (γ (φ t)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t) 1)
  (hZ : ∀ t ∈ Ioo a b,
    Z (γ (φ t)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ φ) t 1)
  (hdet : ∀ t ∈ Ioo a b,
    g.inner (γ (φ t)) (f₁ (γ (φ t))) (e₁ (γ (φ t))) *
        g.inner (γ (φ t)) (f₂ (γ (φ t))) (e₂ (γ (φ t))) -
      g.inner (γ (φ t)) (f₁ (γ (φ t))) (e₂ (γ (φ t))) *
        g.inner (γ (φ t)) (f₂ (γ (φ t))) (e₁ (γ (φ t))) = δ)
include hU he₁ he₂ hT hV hu₁ hu₂ ho hab hφ hφ' hγ hγU hW heq aev hZ hdet
theorem tgH :
    (∫ t in a..b, D.aLc f₁ f₂ W Z (γ (φ t))) =
      δ * ∫ s in φ a..φ b, D.aLc e₁ e₂ T V (γ s) := by
  have hcont := D.n7g hU he₁ he₂ hT hV
    (fun s hs => (hγ s hs).continuousAt.continuousWithinAt) hγU
  calc
    _ = ∫ t in a..b, δ * (φ' t * D.aLc e₁ e₂ T V (γ (φ t))) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro t ht
      dsimp only
      have ht' : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht
      have himg : φ t ∈ φ '' uIcc a b := ⟨t, ht', rfl⟩
      have hx := hγU himg
      rw [D.tgI e₁ e₂ f₁ f₂ (hγ _ himg)
        (hφ t ht') ((hT.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        (hW t ht) (heq t ht) (aev t ht) (hZ t ht) (hu₁ _ hx) (hu₂ _ hx) (ho _ hx),
        hdet t ht]
    _ = δ * ∫ t in a..b, φ' t * D.aLc e₁ e₂ T V (γ (φ t)) :=
      intervalIntegral.integral_const_mul _ _
    _ = _ := congrArg (δ * ·) (intervalIntegral.integral_deriv_smul_comp' hφ hφ' hcont)
theorem tgJ {c d : ℝ}
    (bOB : (δ = -1 ∧ φ a = c ∧ φ b = d) ∨
      (δ = 1 ∧ φ a = d ∧ φ b = c)) :
    (∫ t in a..b, D.aLc f₁ f₂ W Z (γ (φ t))) +
      (∫ s in c..d, D.aLc e₁ e₂ T V (γ s)) = 0 := by
  rw [D.tgH hU he₁ he₂ hT hV hu₁ hu₂ ho
    hab hφ hφ' hγ hγU hW heq aev hZ hdet]
  rcases bOB with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  · rw [ha, hb, neg_one_mul, neg_add_cancel]
  · rw [ha, hb, one_mul, intervalIntegral.integral_symm d c, add_neg_cancel]
omit heq in
theorem tgj {c d : ℝ}
    (l7 : ∀ t ∈ Ioo a b, Z (γ (φ t)) ≠ 0)
    (cO6 : ∀ t ∈ Ioo a b, T (γ (φ t)) =
      (Real.sqrt (g.inner (γ (φ t)) (V (γ (φ t))) (V (γ (φ t)))))⁻¹ • V (γ (φ t)))
    (hw9 : ∀ t ∈ Ioo a b, W (γ (φ t)) =
      (Real.sqrt (g.inner (γ (φ t)) (Z (γ (φ t))) (Z (γ (φ t)))))⁻¹ • Z (γ (φ t)))
    (bOB : (δ = -1 ∧ φ a = c ∧ φ b = d) ∨
      (δ = 1 ∧ φ a = d ∧ φ b = c)) :
    (∫ t in a..b, D.aLc f₁ f₂ W Z (γ (φ t))) +
      (∫ s in c..d, D.aLc e₁ e₂ T V (γ s)) = 0 := by
  have hsub : Ioo a b ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact Ioo_subset_Icc_self
  have hlocal (t : ℝ) (ht : t ∈ Ioo a b) :=
    tgw isOpen_Ioo
    (fun t ht => hφ t (hsub ht)) (hφ'.mono hsub)
      (fun t ht => hγ _ ⟨t, hsub ht, rfl⟩) aev hZ l7 cO6 hw9 ht
  exact D.tgJ hU he₁ he₂ hT hV hu₁ hu₂ ho
    hab hφ hφ' hγ hγU hW hlocal aev hZ hdet bOB
end tgG
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
noncomputable def agT (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) : ℝ :=
  Real.arccos (g.inner x
    ((Real.sqrt (g.inner x v v))⁻¹ • v)
    ((Real.sqrt (g.inner x w w))⁻¹ • w))
theorem cYY (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) :
    g.agT x v w = g.agT x w v := by
  unfold agT
  rw [g.symm]
theorem b9u (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) {c : ℝ} (hc : 0 < c) :
    g.agT x (c • v) w = g.agT x v w := by
  unfold agT
  rw [g.kSi x v hc]
theorem cPf (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) {c : ℝ} (hc : 0 < c) :
    g.agT x v (c • w) = g.agT x v w := by
  rw [g.cYY, g.b9u x w v hc, g.cYY]
theorem cPh (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) :
    g.agT x (-v) w = Real.pi - g.agT x v w := by
  simp [agT, Real.arccos_neg]
theorem eJQ (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) :
    g.agT x v (-w) = Real.pi - g.agT x v w := by
  rw [g.cYY, g.cPh, g.cYY x w v]
theorem jlS (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) :
    g.agT x (-v) (-w) = g.agT x v w := by
  rw [g.cPh, g.eJQ]
  ring
theorem jlO (g : RiemannianMetric 2 S) (x : S)
    (v w : Qe (𝓡 2) x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hne : a • v + b • w ≠ 0) :
    g.agT x v w = g.agT x v (a • v + b • w) +
      g.agT x (a • v + b • w) w := by
  let : Bundle.RiemannianBundle (Qe (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hang (u z : Qe (𝓡 2) x) :
      g.agT x u z = InnerProductGeometry.angle u z := by
    unfold agT InnerProductGeometry.angle
    change Real.arccos (inner ℝ
      ((Real.sqrt (inner ℝ u u))⁻¹ • u) ((Real.sqrt (inner ℝ z z))⁻¹ • z)) = _
    simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      real_inner_smul_left, inner_smul_right, mul_inv_rev, div_eq_mul_inv]
    congr 1
    ring
  simp only [hang]
  apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hne
  rw [Submodule.mem_span_pair]
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace Poincare.Analysis
private theorem s6V
    {X : Type*} {l : Filter X} {F : X → ℝ} {L : ℝ}
    (h : ∀ K : ℝ≥0, 1 < K → ∀ᶠ x in l,
      L / (K : ℝ) ^ 2 ≤ F x ∧ F x ≤ (K : ℝ) ^ 2 * L) :
    Tendsto F l (𝓝 L) := by
  have hlc : ContinuousAt (fun K : ℝ≥0 => L / (K : ℝ) ^ 2) 1 :=
    continuousAt_const.div (NNReal.continuous_coe.continuousAt.pow 2) (by norm_num)
  have huc : ContinuousAt (fun K : ℝ≥0 => (K : ℝ) ^ 2 * L) 1 := by fun_prop
  have hl : Tendsto (fun K : ℝ≥0 => L / (K : ℝ) ^ 2) (𝓝[>] 1) (𝓝 L) := by
    simpa using hlc.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun K : ℝ≥0 => (K : ℝ) ^ 2 * L) (𝓝[>] 1) (𝓝 L) := by
    simpa using huc.tendsto.mono_left nhdsWithin_le_nhds
  have hright : ∀ᶠ K : ℝ≥0 in 𝓝[>] 1, 1 < K := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨K, hK, hcK⟩ := (hright.and (hl.eventually (lt_mem_nhds hc))).exists
    filter_upwards [h K hK] with x hx
    exact hcK.trans_le hx.1
  · intro c hc
    obtain ⟨K, hK, hKc⟩ := (hright.and (hu.eventually (gt_mem_nhds hc))).exists
    filter_upwards [h K hK] with x hx
    exact hx.2.trans_lt hKc
end Poincare.Analysis
namespace PoincareMT.aO
variable {S : Type*} [Qb S] [Qi S] [Qm S]
  [T3Space S] [CompactSpace S]
  [Qg (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem s6W (D : aO g)
    {f : S → ℝ} (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {p : S}
    (hmin : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p)
    (oR : D.gradient f p = 0) {a : ℝ} (ha : 0 < a)
    (agQ : ∀ v w, D.k8 f p v w = a * g.inner p v w) :
    Tendsto (fun t : ℝ => (g.e6 (f ⁻¹' Ioo (f p) t)).toReal / (t - f p))
      (𝓝[>] f p) (𝓝 (2 * Real.pi / a)) := by
  obtain ⟨e, he0, hep, he, hei, kQn, hdf, aze, hρ⟩ :=
    D.s6X hf oR agQ
  have hbound : ∀ K : ℝ≥0, 1 < K → ∀ᶠ t in 𝓝[>] f p,
      (2 * Real.pi / a) / (K : ℝ) ^ 2 ≤
          (g.e6 {x | f x < t}).toReal / (t - f p) ∧
        (g.e6 {x | f x < t}).toReal / (t - f p) ≤
          (K : ℝ) ^ 2 * (2 * Real.pi / a) := by
    intro K hK
    simpa only [hep] using g.s6Y e he0 he hei hf.continuous
      kQn hdf ha aze hρ (by simpa only [hep] using hmin)
      (by simpa only [hep] using huniq) hK
  have abE := Poincare.Analysis.s6V hbound
  let : NullSingletonClass g.e6 := g.kGO (by norm_num)
  have aKF (t : ℝ) : f ⁻¹' Ioo (f p) t = {x | f x < t} \ {p} := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.2, ?_⟩
      intro hxp
      have fFK : x = p := hxp
      simpa only [fFK, lt_self_iff_false] using hx.1
    · rintro ⟨hxt, hxp⟩
      exact ⟨lt_of_le_of_ne (hmin x) (fun heq => hxp (huniq x heq.symm)), hxt⟩
  convert abE using 1
  funext t
  rw [aKF, measure_sdiff_null (measure_singleton p)]
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aaz
variable {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qi M] [Qm M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
theorem adtV {i : ℤ} (hi : i ∈ C.shape.active)
    {x : M}
    (cW : x ∈ frontier (⋃ j : {j // j ∈ C.shape.active}, (C.b9 j.1).carrier))
    (hclosure : x ∈ closure (C.b9 i).carrier) :
    (i - 1 ∉ C.shape.active ∧
      x ∈ closure ((C.b9 i).region (-ε⁻¹) (-ε⁻¹ / 2))) ∨
    (i + 1 ∉ C.shape.active ∧
      x ∈ closure ((C.b9 i).region (ε⁻¹ / 2) ε⁻¹)) := by
  have hout (j : ℤ) (hj : j ∈ C.shape.active) : x ∉ (C.b9 j).carrier := by
    intro hxj
    have hU := isOpen_iUnion fun k : {k // k ∈ C.shape.active} =>
      (C.b9 k.1).rO
    exact (hU.frontier_eq ▸ cW).2 (mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩)
  have j48 : x ∈ frontier (C.b9 i).carrier := by
    rw [(C.b9 i).rO.frontier_eq]
    exact ⟨hclosure, hout i hi⟩
  have hie : (C.b9 i).epsilon = ε := C.aaX i hi
  have he : 0 < ε⁻¹ := by
    rw [← hie]
    exact inv_pos.mpr (C.b9 i).epsilon_pos
  have j6 := (C.b9 i).l7r
    (a := -ε⁻¹ / 2) (b := ε⁻¹ / 2)
    (by rw [hie]; linarith) (by rw [hie]; linarith) j48
  simp only [hie, mem_union] at j6
  rcases j6 with hneg | hpos
  · refine Or.inl ⟨?_, hneg⟩
    intro hp
    have hn : i - 1 + 1 ∈ C.shape.active := by simpa using hi
    have aG2 := C.aBY (i - 1) hp hn
    have ars := C.aGi (i - 1) hp hn
    simp only [sub_add_cancel] at aG2 ars
    have w7 := (C.b9 (i - 1)).adtY
      (C.b9 i)
      (by simpa only [C.aaX (i - 1) hp] using aG2.1)
      (by simpa only [hie] using aG2.2)
      (by simpa only [C.aaX (i - 1) hp, hie] using ars)
    exact hout (i - 1) hp
      (w7 ⟨by simpa only [hie] using hneg, hout i hi⟩)
  · refine Or.inr ⟨?_, hpos⟩
    intro hn
    have aG2 := C.aBY i hi hn
    have ars := C.aGi i hi hn
    have w7 := (C.b9 i).rWJ
      (C.b9 (i + 1))
      (by simpa only [hie] using aG2.1)
      (by simpa only [C.aaX (i + 1) hn] using aG2.2)
      (by simpa only [hie, C.aaX (i + 1) hn] using ars)
    exact hout (i + 1) hn
      (w7 ⟨by simpa only [hie] using hpos, hout i hi⟩)
end PoincareMT.aaz
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qi M] [Qm M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWB (A B : d9 g)
    (f : aZ → ℝ) (hf : Continuous f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {b s : ℝ} (hb : b ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hbq : b < -A.epsilon⁻¹ / 2) (hsq : s < -B.epsilon⁻¹ / 2)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q => A.cO (q, f q)))
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (ars : A.carrier ∩ B.carrier ⊆
      A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2))
    (U L K S : Set M) (hAU : A.carrier ⊆ U) (hK : IsCompact K)
    (cW : frontier K ⊆ S ∪ range (fun q : aZ => A.cO (q, b)))
    (hdecomp : U = (L ∪ K) ∪ A.region b A.epsilon⁻¹)
    (kO : Disjoint B.carrier S) (dRV : Disjoint B.carrier L)
    (j4 : Disjoint (A.region b A.epsilon⁻¹) K)
    (r : ℝ) (hr : 0 < r)
    (ad6 : ∀ q t, t ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ →
      b - r < t → t ≤ b → A.cO (q, t) ∈ K) :
    let K' := K ∪ A.b6u (fun _ => b) f
    (∀ q, b < f q) ∧
    IsCompact K' ∧
    (frontier K' ⊆ S ∪ range (fun q : aZ => B.cO (q, s))) ∧
    U ∪ B.carrier = (L ∪ K') ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint K' (B.region s B.epsilon⁻¹) ∧
    U ∪ B.carrier = (U \ A.a9l f) ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint (U \ A.a9l f) (B.region s B.epsilon⁻¹) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B.carrier,
      s - δ < (B.dD x).2 →
      (B.dD x).2 ≤ s → x ∈ K' := by
  let K' := K ∪ A.b6u (fun _ => b) f
  have hbf (q : aZ) : b < f q := by
    have hz : (q, f q) ∈ A.acG := ⟨mem_univ _, hdom q⟩
    have hxB : A.cO (q, f q) ∈ B.carrier := by
      have hx : A.cO (q, f q) ∈
          range (fun q : aZ => B.cO (q, s)) := r7.symm ▸ mem_range_self q
      obtain ⟨p, hp⟩ := hx
      rw [← hp]
      exact B.acj ⟨mem_univ _, hs⟩
    have h := (ars ⟨A.acj hz, hxB⟩).1.2.1
    rw [A.aib hz] at h
    exact hbq.trans h
  obtain ⟨kH, hpair, _⟩ := A.jXD B f hf hdom hs hsq r7 hneg ars
  obtain ⟨hK', arA, d, hd, cgE⟩ :=
    A.advr (fun _ => b) f continuous_const hf
      (fun _ => hb) hdom hbf K S hK cW r hr ad6
  have a6D : frontier K' ⊆ S ∪
      range (fun q : aZ => B.cO (q, s)) := by
    rw [r7]
    exact arA
  have bp0 : Disjoint (A.a9l f) K' := by
    apply disjoint_left.mpr
    intro x hx hmem
    rcases hmem with hxK | fPx
    · exact disjoint_left.mp j4
        ⟨hx.1, (hbf _).trans hx.2, (A.aa3 x hx.1).2.2⟩ hxK
    · exact fPx.2.2.not_gt hx.2
  have fPy := A.advs B f hs hsq hneg kH
    K' S hK' a6D kO bp0
  have hKU : K ⊆ U := by rw [hdecomp]; exact subset_union_right.trans subset_union_left
  have hLU : L ⊆ U := by rw [hdecomp]; exact subset_union_left.trans subset_union_left
  have lsk : A.b6u (fun _ => b) f ⊆ U := fun x hx => hAU hx.1
  have hnew : U ∪ B.carrier = (L ∪ K') ∪ B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · rintro (hxU | hxB)
      · rw [hdecomp] at hxU
        rcases hxU with (hxL | hxK) | hxA
        · exact Or.inl (Or.inl hxL)
        · exact Or.inl (Or.inr (Or.inl hxK))
        · have hx : x ∈ (A.carrier \ A.a9l f) ∪ B.region s B.epsilon⁻¹ := by
            rw [← hpair]
            exact Or.inl hxA.1
          rcases hx with hx | hx
          · exact Or.inl (Or.inr (Or.inr ⟨hx.1, hxA.2.1.le,
              le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)⟩))
          · exact Or.inr hx
      · have hx : x ∈ (A.carrier \ A.a9l f) ∪ B.region s B.epsilon⁻¹ := by
          rw [← hpair]
          exact Or.inr hxB
        rcases hx with hx | hx
        · exact Or.inl (Or.inr (Or.inr ⟨hx.1,
            (hbq.trans (ars ⟨hx.1, hxB⟩).1.2.1).le,
            le_of_not_gt (fun h => hx.2 ⟨hx.1, h⟩)⟩))
        · exact Or.inr hx
    · rintro ((hxL | hxK | fPx) | hxB)
      · exact Or.inl (hLU hxL)
      · exact Or.inl (hKU hxK)
      · exact Or.inl (lsk fPx)
      · exact Or.inr hxB.1
  have hAH : A.a9l f ⊆ B.region s B.epsilon⁻¹ := by
    intro x hx
    have hx' : x ∈ (A.carrier \ A.a9l f) ∪ B.region s B.epsilon⁻¹ := by
      rw [← hpair]
      exact Or.inl hx.1
    exact hx'.elim (fun h => False.elim (h.2 hx)) id
  have j8 : U ∪ B.carrier = (U \ A.a9l f) ∪ B.region s B.epsilon⁻¹ := by
    ext x
    constructor
    · intro hx
      have hcov : x ∈ U ∪ B.region s B.epsilon⁻¹ := by
        rcases hx with hx | hx
        · exact Or.inl hx
        · have hx' : x ∈ (A.carrier \ A.a9l f) ∪ B.region s B.epsilon⁻¹ := by
            rw [← hpair]
            exact Or.inr hx
          exact hx'.elim (fun h => Or.inl (hAU h.1)) Or.inr
      rcases hcov with hx | hx
      · by_cases ha : x ∈ A.a9l f
        · exact Or.inr (hAH ha)
        · exact Or.inl ⟨hx, ha⟩
      · exact Or.inr hx
    · exact fun hx => hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hsep : Disjoint (U \ A.a9l f) (B.region s B.epsilon⁻¹) := by
    apply disjoint_left.mpr
    rintro x ⟨hxU, lsl⟩ hxB
    rw [hdecomp] at hxU
    rcases hxU with (hxL | hxK) | hxA
    · exact disjoint_left.mp dRV hxB.1 hxL
    · exact disjoint_left.mp fPy (Or.inl hxK) hxB
    · exact lsl ⟨hxA.1, (kH x ⟨hxA.1, hxB.1⟩).mp hxB.2.1⟩
  refine ⟨hbf, hK', a6D, hnew, fPy, j8, hsep, ?_⟩
  apply A.advt B f hf hdom hs r7 kH K' d hd
  intro x hx nW tW
  have h := cgE (A.dD x).1 (A.dD x).2
    (A.aa3 x hx).2 nW tW
  simpa only [Prod.mk.eta, A.aif hx] using h
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  [Qi M] [Qm M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem advi (N : d9 g) {p x : M}
    (hp : p ∈ N.region (-N.epsilon⁻¹ / 2) (N.epsilon⁻¹ / 2))
    (hx : x ∉ N.region (-(3 / 4 : ℝ) * N.epsilon⁻¹) N.epsilon⁻¹) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8)) ≤
      g.edist p x := by
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hi := inv_pos.mpr N.epsilon_pos
  let s : ℝ := (5 / 8 : ℝ) * N.epsilon⁻¹
  have hs : s ∈ Ioo 0 N.epsilon⁻¹ := by dsimp [s]; constructor <;> linarith
  by_contra h
  have hdist : Manifold.riemannianEDist (𝓡 3) p x <
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * (N.epsilon⁻¹ / 8)) :=
    lt_of_not_ge h
  obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hdist (show (0 : ℝ) < 1 by norm_num)
  have hstart : γ 0 ∈ N.region (-s) s := by
    rw [hγ0]
    refine ⟨hp.1, ?_, ?_⟩ <;> dsimp [s] <;> linarith [hp.2.1, hp.2.2]
  have hout : γ 1 ∉ N.cO '' (univ ×ˢ Icc (-s) s) := by
    rw [hγ1]
    intro hmem
    have h := (N.bPx (neg_lt_neg hs.2) hs.2).mp hmem
    apply hx
    refine ⟨h.1, ?_, ?_⟩ <;> dsimp [s] at h <;> linarith [h.2.1, h.2.2]
  obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
    (show (0 : ℝ) ≤ 1 by norm_num) (neg_lt_neg hs.2) hs.2
    hγ.continuous.continuousOn hstart hout
  have hvalue : N.epsilon⁻¹ / 8 ≤ |(N.dD (γ t)).2 -
      (N.dD (γ 0)).2| := by
    rw [hγ0]
    rcases fq with hneg | hpos
    · rw [hneg]
      have h := le_abs_self (-s - (N.dD p).2)
      have h' := neg_le_abs (-s - (N.dD p).2)
      dsimp [s] at h h'
      linarith [hp.2.1]
    · rw [hpos]
      have h := le_abs_self (s - (N.dD p).2)
      dsimp [s] at h
      linarith [hp.2.2]
  have xg : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  have hax := (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hvalue xg)).trans
    (N.fTj ht.1.le hγ o7)
  exact (not_lt_of_ge (hax.trans (Manifold.pathELength_mono le_rfl ht.2))) uj
theorem advj
    (N : ℕ → d9 g) {ε : ℝ} (hε : ∀ n, (N n).epsilon = ε)
    (U : ℕ → Opens M) (hU : Monotone U)
    (hconnected : IsConnected (⋃ n, (U n : Set M)))
    (F : ∀ n, Qt CylModel (𝓡 3) e8 (U n) ∞)
    (T : ∀ n, Qt CylModel (𝓡 3) e8 (N n).aeb ∞)
    (htail : ∀ n (p : e8), 0 < p.2 → (F n p : M) = T n p)
    (kH : ∀ n (p : e8),
      -(3 / 4 : ℝ) * ε⁻¹ < ((N n).dD (T n p)).2 ↔ 0 < p.2)
    (ars : ∀ n, (N n).carrier ∩ (N (n + 1)).carrier ⊆
      (N n).region (-ε⁻¹ / 2) ε⁻¹ ∩ (N (n + 1)).region (-ε⁻¹) (ε⁻¹ / 2))
    (alI : ∀ n (p : e8), p.2 ≤ 0 →
      ∃ q : e8, q.2 < 0 ∧ (F (n + 1) q : M) = F n p) :
    ∀ x ∈ ⋃ n, (U n : Set M),
      ∃ n, ∃ p : e8, p.2 < 0 ∧ (F n p : M) = x := by
  let L (n : ℕ) : Set M := (fun p : e8 => (F n p : M)) '' {p | p.2 ≤ 0}
  let V (n : ℕ) : Set M := (fun p : e8 => (F n p : M)) '' {p | p.2 < 0}
  let W : Set M := ⋃ n, V n
  have hVL (n : ℕ) : V n ⊆ L n :=
    image_mono fun p (hp : p.2 < 0) => (show p.2 ≤ 0 from hp.le)
  have hLV (n : ℕ) : L n ⊆ V (n + 1) := by
    rintro x ⟨p, hp, rfl⟩
    obtain ⟨q, hq, heq⟩ := alI n p hp
    exact ⟨q, hq, heq⟩
  have ntp : Monotone L := monotone_nat_of_le_succ fun n => (hLV n).trans (hVL (n + 1))
  have hLW (n : ℕ) : L n ⊆ W := (hLV n).trans (subset_iUnion V (n + 1))
  have amu : IsOpen W := isOpen_iUnion fun n =>
    ((U n).isOpenEmbedding'.isOpenMap.comp (F n).toHomeomorph.isOpenMap) _
      (isOpen_lt continuous_snd continuous_const)
  have hWsub : W ⊆ ⋃ n, (U n : Set M) := by
    intro x hx
    obtain ⟨n, p, _, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, (F n p).property⟩
  have ieJ : W.Nonempty := by
    let q := ((N 0).dD (N 0).center).1
    exact ⟨F 0 (q, -1), mem_iUnion.mpr ⟨0, (q, -1), by norm_num, rfl⟩⟩
  have advk (n : ℕ) {y : M} (hy : y ∈ L n) :
      y ∉ (N n).region (-(3 / 4 : ℝ) * ε⁻¹) ε⁻¹ := by
    rintro eSv
    obtain ⟨p, hp, rfl⟩ := hy
    let q := (T n).symm ⟨F n p, eSv.1⟩
    have hTq : (T n q : M) = F n p := congrArg Subtype.val ((T n).apply_symm_apply _)
    have hq : 0 < q.2 := (kH n q).1 (by rw [hTq]; exact eSv.2.1)
    have hFp : F n q = F n p := Subtype.ext ((htail n q hq).trans hTq)
    have heq := (F n).injective hFp
    exact (not_lt_of_ge hp) (heq ▸ hq)
  have hclosed : closure W ∩ (⋃ n, (U n : Set M)) ⊆ W := by
    let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qo (Qa ℝ (Fin 3))
        (Qe (𝓡 3) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
    intro x hx
    by_contra hout
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hx.2
    have hxN (m : ℕ) (hm : k ≤ m) : x ∈ (N m).carrier := by
      let p := (F m).symm ⟨x, hU hm hxk⟩
      have hp : (F m p : M) = x := congrArg Subtype.val ((F m).apply_symm_apply _)
      have hpos : 0 < p.2 := by
        by_contra h
        exact hout (hLW m ⟨p, le_of_not_gt h, hp⟩)
      rw [← hp, htail m p hpos]
      exact (T m p).property
    have kNg (m : ℕ) (hm : k + 1 ≤ m) :
        x ∈ (N m).region (-ε⁻¹ / 2) (ε⁻¹ / 2) := by
      have hnext := ars m ⟨hxN m (by omega), hxN (m + 1) (by omega)⟩
      have heq : m - 1 + 1 = m := by omega
      have aeH := ars (m - 1) ⟨hxN (m - 1) (by omega),
        heq.symm ▸ hxN m (by omega)⟩
      rw [heq] at aeH
      exact ⟨hxN m (by omega), hnext.1.2.1, aeH.2.2.2⟩
    obtain ⟨ρ, hρ, hbound⟩ := rWL
      (N 0).connection ε (isCompact_singleton (x := x))
    have aqp : 0 < ε := hε 0 ▸ (N 0).epsilon_pos
    have hroot : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by
      have cQ := (N 0).aiJ
      rw [hε 0] at cQ
      linarith)
    let R := ENNReal.ofReal (ρ * Real.sqrt (1 - ε) * (ε⁻¹ / 8))
    have hR : 0 < R := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨y, azk, hyW⟩ := mem_closure_iff_nhds.mp hx.1
      (Metric.eball x R) (Metric.eball_mem_nhds x hR)
    obtain ⟨n, hyn⟩ := mem_iUnion.mp hyW
    let m := max n (k + 1)
    have hym : y ∈ L m := ntp (le_max_left _ _) (hVL n hyn)
    have hxm := kNg m (le_max_right _ _)
    have jg : ρ ≤ (N m).scale := hbound (N m) (hε m)
      ⟨x, hxm.1, mem_singleton x⟩
    have jG := (N m).advi
      (by simpa only [hε m] using hxm)
      (by simpa only [hε m] using advk m hym)
    rw [hε m] at jG
    have hle : R ≤ g.edist x y := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans jG
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right jg hroot.le)
        (by positivity)
    change g.edist y x < R at azk
    have hsym : g.edist x y = g.edist y x := Manifold.riemannianEDist_comm
    rw [hsym] at hle
    exact (not_lt_of_ge hle) azk
  have hcover : (⋃ n, (U n : Set M)) ⊆ W ∪ (closure W)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure W
    · exact Or.inl (hclosed ⟨h, hx⟩)
    · exact Or.inr h
  have hdisjoint : Disjoint W (closure W)ᶜ := disjoint_compl_right.mono_left subset_closure
  have hsubset := hconnected.isPreconnected.subset_left_of_subset_union
    amu isClosed_closure.isOpen_compl hdisjoint hcover
    (ieJ.mono fun x hx => ⟨hWsub hx, hx⟩)
  intro x hx
  exact mem_iUnion.mp (hsubset hx)
theorem jXA
    (N : ℕ → d9 g) {ε : ℝ} (hε : ∀ n, (N n).epsilon = ε)
    (U : ℕ → Opens M) (hU : Monotone U)
    (hconnected : IsConnected (⋃ n, (U n : Set M)))
    (F : ∀ n, Qt CylModel (𝓡 3) e8 (U n) ∞)
    (T : ∀ n, Qt CylModel (𝓡 3) e8 (N n).aeb ∞)
    (E : ℕ → Qt CylModel CylModel e8 e8 ∞)
    (htail : ∀ n (p : e8), 0 < p.2 → (F n p : M) = T n p)
    (kH : ∀ n (p : e8),
      -(3 / 4 : ℝ) * ε⁻¹ < ((N n).dD (T n p)).2 ↔ 0 < p.2)
    (ars : ∀ n, (N n).carrier ∩ (N (n + 1)).carrier ⊆
      (N n).region (-ε⁻¹ / 2) ε⁻¹ ∩ (N (n + 1)).region (-ε⁻¹) (ε⁻¹ / 2))
    (alI : ∀ n (p : e8), p.2 ≤ 0 →
      (F (n + 1) ((E n).symm p) : M) = F n p)
    (hE : ∀ n (p : e8), p.2 ≤ 0 → ((E n).symm p).2 < 0) :
    ∃ D : Qt CylModel (𝓡 3) e8 ↥(⨆ n, U n) ∞,
      ∀ p : e8, p.2 ≤ 0 → (D p : M) = F 0 p := by
  have hcover := advj N hε U hU hconnected F T
    htail kH ars (fun n p hp => ⟨(E n).symm p, hE n p hp, alI n p hp⟩)
  obtain ⟨D, _, _, _, fO⟩ := aOB.advl U F E
    alI hE (by
      intro x hx
      have hx' : x ∈ ⋃ n, (U n : Set M) := mem_iUnion.mpr (Opens.mem_iSup.mp hx)
      obtain ⟨n, p, hp, heq⟩ := hcover x hx'
      exact ⟨n, p, hp.le, heq⟩)
  exact ⟨D, fO⟩
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology Pointwise
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zN3
    {v : E3} (hv : ‖v‖ = 1) (c s : Real) (hs : s ≠ 0)
    (A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v)) :
    agE hv c s hs A ''
      ((fun p : S2 => aKu v p • (p : E3)) ''
        {p | inner Real v (p : E3) ≤ 0}) =
    agE hv c (-s) (neg_ne_zero.mpr hs) A ''
      ah3 v := by
  let R := (Hemisphere.Plane v).reflection
  have hR (x : E3) : R x = x - (2 * inner Real v x) • v := by
    change (Real ∙ v)ᗮ.reflection x = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hv]
    module
  have hRh (x : E3) : inner Real v (R x) = -inner Real v x := by
    rw [hR]
    simp [inner_sub_right, inner_smul_right, hv]
    ring
  have hRp (x : E3) : (Hemisphere.Plane v).orthogonalProjectionOnto (R x) =
      (Hemisphere.Plane v).orthogonalProjectionOnto x := by
    rw [hR]
    simp [Hemisphere.Plane]
  let ρ : S2 → S2 := fun p => ⟨R p, by
    rw [mem_sphere_zero_iff_norm, R.norm_map, norm_eq_of_mem_sphere]⟩
  let β : S2 → E3 := fun p => aKu v p • (p : E3)
  have hρh (p : S2) : inner Real v (ρ p : E3) = -inner Real v (p : E3) := hRh p
  have hβρ (p : S2) : β (ρ p) = R (β p) := by
    have heq : aKu v (ρ p) = aKu v p :=
      qt9 v (by rw [hρh, neg_sq])
    change aKu v (ρ p) • R (p : E3) = R (aKu v p • p)
    rw [heq, map_smul]
  have hpoint (p : S2) : agE hv c s hs A (β (ρ p)) =
      agE hv c (-s) (neg_ne_zero.mpr hs) A (β p) := by
    rw [hβρ, bgG, bgG, hRh, hRp]
    congr 2
    ring
  ext y
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change inner Real v (p : E3) ≤ 0 at hp
    refine ⟨β (ρ p), ⟨ρ p, by change 0 ≤ inner Real v (ρ p : E3); rw [hρh]; linarith, rfl⟩, ?_⟩
    have hρρ : ρ (ρ p) = p := Subtype.ext ((Hemisphere.Plane v).reflection_reflection p)
    simpa only [hρρ] using (hpoint (ρ p)).symm
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change 0 ≤ inner Real v (p : E3) at hp
    exact ⟨β (ρ p), ⟨ρ p, by change inner Real v (ρ p : E3) ≤ 0; rw [hρh]; linarith, rfl⟩,
      hpoint p⟩
theorem zN6
    {v : E3} (hv : ‖v‖ = 1) (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2)
    (c : Real) {r b : Real} (hr : 0 < r) (hb : c + 2 * r ^ 2 < b) :
    ∃ A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v),
      (∀ x, A x = r • x) ∧
      ∃ η : Real, 0 < η ∧ ∃ F : Qt (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y, c + 2 * r ^ 2 - η ≤ inner Real v y → F y = y) ∧
        (∃ K : Set E3, IsCompact K ∧ ∀ y ∉ K, F y = y) ∧
        F '' (bYn v c r ∪
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r)) =
          (agE hv (c + 2 * r ^ 2) (-(r ^ 2))
            (neg_ne_zero.mpr (sq_pos_of_pos hr).ne') A '' ah3 v) ∪
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc (c + 2 * r ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let A : (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v) :=
    (LinearEquiv.smulOfNeZero Real (Hemisphere.Plane v) r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  have hA (x : Hemisphere.Plane v) : A x = r • x := rfl
  let d := c + 2 * r ^ 2
  let S := agE hv d (r ^ 2) hr2.ne' A
  let ψ : Real → Real := fun t => d + r ^ 2 * t
  have hS (t : Real) (q : Hemisphere.Plane v) :
      S (t • v + (q : E3)) = ψ t • v + (A q : E3) := by
    have he := (aDg hv).symm_apply_apply (t, q)
    rw [show S (t • v + (q : E3)) = agE hv d (r ^ 2) hr2.ne' A
      (t • v + (q : E3)) from rfl, bgG,
      show inner Real v (t • v + (q : E3)) = t from congrArg Prod.fst he,
      show (Hemisphere.Plane v).orthogonalProjectionOnto (t • v + (q : E3)) = q from
        congrArg Prod.snd he]
  have f3H : A '' sphere (0 : Hemisphere.Plane v) 1 = sphere 0 r := by
    rw [show (A : Hemisphere.Plane v → Hemisphere.Plane v) = (fun x => r • x) from funext hA]
    change r • sphere (0 : Hemisphere.Plane v) 1 = _
    rw [smul_sphere' hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have ipB : Qn ψ := continuous_const.add (continuous_const.mul continuous_id)
  have mtL : StrictMono ψ := by
    intro x y hxy
    dsimp [ψ]
    linarith [mul_lt_mul_of_pos_left hxy hr2]
  have ahM : ψ '' Icc (-2 + (7 / 8 : Real) ^ 2) 0 = Icc (c + (7 * r / 8) ^ 2) d := by
    rw [ipB.image_Icc_of_strictMono mtL]
    congr 1 <;> dsimp [ψ, d] <;> ring
  have a6w : S ''
      ((fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (-2 + (7 / 8 : Real) ^ 2) 0 ×ˢ sphere (0 : Hemisphere.Plane v) 1)) =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (c + (7 * r / 8) ^ 2) d ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩, rfl⟩
      refine ⟨(ψ t, A q), ⟨?_, ?_⟩, (hS t q).symm⟩
      · rw [← ahM]; exact mem_image_of_mem ψ ht
      · rw [← f3H]; exact mem_image_of_mem A hq
    · rintro _ ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
      rw [← ahM] at ht
      rw [← f3H] at hq
      obtain ⟨z, hz, rfl⟩ := ht
      obtain ⟨x, hx, rfl⟩ := hq
      exact ⟨z • v + (x : E3), ⟨(z, x), ⟨hz, hx⟩, rfl⟩, hS z x⟩
  have abK : S '' f3I v = bYn v c r ∪
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (c + (7 * r / 8) ^ 2) d ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
    rw [quD hv, image_union,
      quA hv c hr A hA, a6w]
  obtain ⟨η, F₀, hη, hfix, ⟨K, hK, cDa⟩, hmap⟩ :=
    zNZ hv J
  let F := (S.symm.trans F₀).trans S
  have arE (y : E3) (hy : d - r ^ 2 * η ≤ inner Real v y) : F y = y := by
    have ju := bKP hv d (r ^ 2) hr2.ne' A (S.symm y)
    change inner Real v (S (S.symm y)) = _ at ju
    rw [S.apply_symm_apply] at ju
    change S (F₀ (S.symm y)) = y
    rw [hfix _ (by nlinarith), S.apply_symm_apply]
  let tail := (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
    (Icc d b ×ˢ sphere (0 : Hemisphere.Plane v) r)
  have htail : F '' tail = tail := by
    calc
      _ = id '' tail := by
        apply image_congr
        rintro _ ⟨⟨t, q⟩, ⟨ht, _⟩, rfl⟩
        apply arE
        have hh := congrArg Prod.fst ((aDg hv).symm_apply_apply (t, q))
        change inner Real v (t • v + (q : E3)) = t at hh
        rw [hh]
        nlinarith [ht.1]
      _ = _ := image_id _
  have hsource : bYn v c r ∪
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) =
      S '' f3I v ∪ tail := by
    rw [abK, union_assoc, ← image_union, ← union_prod,
      Icc_union_Icc_eq_Icc (show c + (7 * r / 8) ^ 2 ≤ d by dsimp [d]; nlinarith) hb.le]
  refine ⟨A, hA, r ^ 2 * η, mul_pos hr2 hη, F, arE,
    ⟨S '' K, hK.image S.continuous, ?_⟩, ?_⟩
  · intro y hy
    have hnot : S.symm y ∉ K := fun h => hy ⟨S.symm y, h, S.apply_symm_apply y⟩
    change S (F₀ (S.symm y)) = y
    rw [cDa _ hnot, S.apply_symm_apply]
  · rw [hsource, image_union, htail]
    congr 1
    simp only [F, Diffeomorph.coe_trans, image_image, Function.comp_apply, S.symm_apply_apply]
    change (S ∘ F₀) '' f3I v = _
    rw [image_comp, hmap]
    exact zN3 hv d (r ^ 2) hr2.ne' A
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Manifold.nL4
open Poincare.Geometry.Riemannian.akh
open PoincareMT.RiemannianMetric
private abbrev E1 := Qa Real (Fin 1)
private abbrev S1 := sphere (0 : Qa Real (Fin 2)) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private instance : Fact (Module.finrank Real (Qa Real (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩
theorem qtV
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (U : Opens S2) (hreg : ∀ x ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0)
    (c : Real) (hcompact : IsCompact ((U : Set S2) ∩ h ⁻¹' {c}))
    (p : akZ h U c) :
    letI := ahu hh U hreg 1 c
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) S1
      (Poincare.atD E1 p) ∞) := by
  let := ahu hh U hreg 1 c
  let := alx hh U hreg 1 c
  let C := Poincare.atD E1 p
  let gC := (arI hh U hreg c (ady 2)).aFF p
  let : CompactSpace C := sXa hh U hreg c hcompact p
  obtain ⟨T, hT, A, hA, b8K, ⟨e⟩⟩ :=
    spL gC
  let := A
  let := hA
  exact ⟨(AddCircle.nLM hT b8K).symm.trans e⟩
theorem qtP
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    (U : Opens S2) (hreg : ∀ x ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h x ≠ 0)
    (c : Real) (kL : h ⁻¹' {c} ⊆ (U : Set S2))
    (p : akZ h U c) :
    letI := ahu hh U hreg 1 c
    Nonempty (Diffeomorph (𝓡 1) (𝓡 1) S1
      (Poincare.atD E1 p) ∞) := by
  apply qtV hh U hreg c ?_ p
  rw [inter_eq_right.mpr kL]
  exact (isClosed_singleton.preimage hh.continuous).isCompact
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Nested
private abbrev E2 := Qa Real (Fin 2)
private theorem zyS
    (F : Qt (𝓡 2) (𝓡 2) E2 E2 ∞) (S : Set E2)
    (hfix : ∀ x ∉ S, F x = x) : F '' S = S := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    have he : x = F x := F.injective (hfix (F x) hn).symm
    exact hn (he ▸ hx)
  · intro x hx
    refine ⟨F.symm x, ?_, F.apply_symm_apply x⟩
    by_contra hn
    have he : F.symm x = x := (hfix (F.symm x) hn).symm.trans (F.apply_symm_apply x)
    exact hn (he.symm ▸ hx)
theorem zyT
    (A B : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : A 1 '' closedBall 0 1 ⊆ A 0 '' ball 0 1)
    (hB : B 1 '' closedBall 0 1 ⊆ B 0 '' ball 0 1)
    (R : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 1 < w)
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1))
    (kO : ∀ s ∈ Ioo (-w) w,
      Disjoint ((fun t : Real => R (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
        (((A 0 '' sphere (0 : E2) 1) ∪ (A 1 '' sphere (0 : E2) 1)) ∪
          ((B 0 '' sphere (0 : E2) 1) ∪ (B 1 '' sphere (0 : E2) 1)))) :
    let P := (fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-1) 1 ×ˢ Icc 0 1)
    ∃ K : Set E2, IsCompact K ∧ Disjoint K P ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Φ t x = x) ∧
        (∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧ P ⊆ U ∧ ∀ t, EqOn (Φ t) id U := by
  classical
  let b := (1 + w) / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hbw : b < w := by dsimp [b]; linarith
  have hsub : Icc (-b) b ⊆ Ioo (-w) w :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let P (a : Real) : Set E2 :=
    (fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-a) a ×ˢ Icc 0 1)
  have hPP : P 1 ⊆ P b := image_mono
    (Set.prod_mono (Icc_subset_Icc (by linarith) hb.le) Subset.rfl)
  have zyU (s : Real) (hs : s ∈ Ioo (-w) w) :=
    iG8 (A 0) (A 1) hA
      (R.continuous.comp (by fun_prop : Continuous (fun t : Real =>
        (WithLp.toLp          2 ![s, t] : E2)))).continuousOn
      (by simpa using (u6 0 s hs).1)
      (by simpa using image_mono sphere_subset_closedBall (u6 1 s hs).1)
      ((kO s hs).mono_right subset_union_left)
  have iHa (s : Real) (hs : s ∈ Ioo (-w) w) :=
    iG8 (B 0) (B 1) hB
      (R.continuous.comp (by fun_prop : Continuous (fun t : Real =>
        (WithLp.toLp          2 ![s, t] : E2)))).continuousOn
      (by simpa using (u6 0 s hs).2)
      (by simpa using image_mono sphere_subset_closedBall (u6 1 s hs).2)
      ((kO s hs).mono_right subset_union_right)
  obtain ⟨V₀, hV₀, zyV, mp5, _⟩ :=
    qpF A B hA hB R u6 kO 0
  obtain ⟨V₁, hV₁, zyW, j5V, _⟩ :=
    qpF A B hA hB R u6 kO 1
  obtain ⟨L₀, hL₀, _, zyX, E, hE0, hEs, hEi, ec5, mp6⟩ :=
    qpI (A 0) (B 0) R 0
      (zero_lt_one.trans hb) hbw (by simpa using u6 0)
      V₀ hV₀ (by simpa using zyV) mp5 univ isOpen_univ
      (subset_univ _) (subset_univ _)
  let O := (A 0 '' ball (0 : E2) 1) ∩ (B 0 '' ball (0 : E2) 1)
  have hO : IsOpen O := ((A 0).toHomeomorph.isOpenMap _ isOpen_ball).inter
    ((B 0).toHomeomorph.isOpenMap _ isOpen_ball)
  have htrace : ∀ s ∈ Ioo (-w) w, ∀ t ∈ Ioc (0 : Real) 1,
      R (WithLp.toLp 2 ![s, t]) ∈ O := by
    intro s hs t ht
    by_cases ht1 : t = 1
    · subst t
      exact ⟨hA (by simpa using image_mono sphere_subset_closedBall (u6 1 s hs).1),
        hB (by simpa using image_mono sphere_subset_closedBall (u6 1 s hs).2)⟩
    · exact ⟨(zyU s hs (mem_image_of_mem _ ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩)).1,
        (iHa s hs (mem_image_of_mem _ ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩)).1⟩
  obtain ⟨K₀, hK₀, gNQ, Φ₀, mp7, mp8, mp9, iHb, iHc⟩ :=
    zyP R (zero_lt_one.trans hb) hbw
      hO
      (fun x hx => image_mono ball_subset_closedBall hx.1)
      (fun x hx => image_mono ball_subset_closedBall hx.2)
      htrace hL₀ zyX E hE0 hEs hEi ec5 mp6
  let Q := Φ₀ 1
  let A' := (A 1).trans Q
  have a16 (x : E2) (hx : x ∉ K₀) : Q x = x := iHb 1 x hx
  have hQP (x : E2) (hx : x ∈ P b) : Q x = x :=
    a16 x (fun hk => disjoint_left.mp gNQ hk hx)
  have qpJ (s : Real) (hs : s ∈ Icc (-b) b) :
      R (WithLp.toLp 2 ![s, 1]) ∈ P b :=
    ⟨(s, 1), ⟨hs, by simp⟩, rfl⟩
  have zyY (s : Real) (hs : s ∈ Ioo (-b) b) :
      R (WithLp.toLp 2 ![s, 1]) ∈
        (A' '' sphere (0 : E2) 1) ∩ (B 1 '' sphere (0 : E2) 1) := by
    have h := u6 1 s (hsub (Ioo_subset_Icc_self hs))
    refine ⟨?_, by simpa using h.2⟩
    obtain ⟨x, hx, he⟩ := h.1
    refine ⟨x, hx, ?_⟩
    change Q (A 1 x) = _
    simpa [he] using hQP _ (qpJ s (Ioo_subset_Icc_self hs))
  have dr5 : (fun s : Real => R (WithLp.toLp 2 ![s, 1])) '' Ioo (-b) b ⊆
      V₁ ∩ K₀ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨by simpa using zyW (mem_image_of_mem _ (hsub (Ioo_subset_Icc_self hs))),
      fun hk => disjoint_left.mp gNQ hk (qpJ s (Ioo_subset_Icc_self hs))⟩
  have mqa : (V₁ ∩ K₀ᶜ) ∩ (A' '' closedBall 0 1) =
      (V₁ ∩ K₀ᶜ) ∩ (B 1 '' closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, he⟩
      have hey : A 1 y = x := Q.injective (he.trans (a16 x hx.2).symm)
      exact ⟨hx, (show x ∈ V₁ ∩ (B 1 '' closedBall 0 1) from
        j5V ▸ ⟨hx.1, y, hy, hey⟩).2⟩
    · rintro ⟨hx, hxb⟩
      obtain ⟨y, hy, he⟩ := (show x ∈ V₁ ∩ (A 1 '' closedBall 0 1) from
        j5V.symm ▸ ⟨hx.1, hxb⟩).2
      refine ⟨hx, y, hy, ?_⟩
      change Q (A 1 y) = x
      rw [he, a16 x hx.2]
  have dWd : Q '' (A 0 '' ball 0 1) = B 0 '' ball 0 1 := by
    have hi (D : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) :
        interior (D '' closedBall 0 1) = D '' ball 0 1 := by
      have h := D.toHomeomorph.image_interior (closedBall (0 : E2) 1)
      rw [interior_closedBall _ (by norm_num : (1 : Real) ≠ 0)] at h
      exact h.symm
    rw [← hi, ← hi, ← iHc]
    exact Q.toHomeomorph.image_interior _
  have zyZ : A' '' closedBall 0 1 ⊆ B 0 '' ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact dWd ▸ mem_image_of_mem Q (hA (mem_image_of_mem _ hx))
  have cPS : IsCompact (P 1) :=
    (isCompact_Icc.prod isCompact_Icc).image (R.continuous.comp (by fun_prop))
  have zy0 := (qpE (A 0) (A 1) hA R R.continuous 1
    (fun s hs => by simpa using (u6 0 s (hsub (Icc_subset_Icc (by linarith) hb.le hs))).1)
    (fun s hs => by
      simpa using image_mono sphere_subset_closedBall
        (u6 1 s (hsub (Icc_subset_Icc (by linarith) hb.le hs))).1)
    (fun s hs => (kO s (hsub (Icc_subset_Icc (by linarith) hb.le hs))).mono_right
      subset_union_left)).2.2
  have eYl := (qpE (B 0) (B 1) hB R R.continuous 1
    (fun s hs => by simpa using (u6 0 s (hsub (Icc_subset_Icc (by linarith) hb.le hs))).2)
    (fun s hs => by
      simpa using image_mono sphere_subset_closedBall
        (u6 1 s (hsub (Icc_subset_Icc (by linarith) hb.le hs))).2)
    (fun s hs => (kO s (hsub (Icc_subset_Icc (by linarith) hb.le hs))).mono_right
      subset_union_right)).2.2
  let O₁ := (B 0 '' ball (0 : E2) 1) ∩ (P 1)ᶜ
  have hO₁ : IsOpen O₁ := ((B 0).toHomeomorph.isOpenMap _ isOpen_ball).inter
    cPS.isClosed.isOpen_compl
  obtain ⟨K₁, hK₁, iHd, _, Φ₁, mqb, mqc, mqd, iHe, mqe⟩ :=
    qpI A' (B 1) R 1
      zero_lt_one hb zyY (V₁ ∩ K₀ᶜ) (hV₁.inter hK₀.isClosed.isOpen_compl)
      dr5 mqa O₁ hO₁
      (by
        intro x hx
        refine ⟨zyZ hx.1, ?_⟩
        intro hxP
        obtain ⟨y, hy, he⟩ := hx.1
        have he' : A 1 y = x := Q.injective (he.trans (hQP x (hPP hxP)).symm)
        exact hx.2 (zy0 ▸ (show x ∈ (A 1 '' closedBall 0 1) ∩ P 1 from
          ⟨⟨y, hy, he'⟩, hxP⟩)))
      (by
        intro x hx
        exact ⟨hB hx.1, fun hxP => hx.2 (eYl ▸ ⟨hx.1, hxP⟩)⟩)
  let Φ (t : Real) := (Φ₀ t).trans (Φ₁ t)
  have hKP : Disjoint (K₀ ∪ K₁) (P 1) := disjoint_union_left.mpr
    ⟨gNQ.mono_right hPP, disjoint_left.mpr (fun _ hk hp => (iHd hk).2 hp)⟩
  have hfix (t : Real) (x : E2) (hx : x ∉ K₀ ∪ K₁) : Φ t x = x := by
    change Φ₁ t (Φ₀ t x) = x
    rw [iHb t x (fun h => hx (Or.inl h)), iHe t x (fun h => hx (Or.inr h))]
  refine ⟨K₀ ∪ K₁, hK₀.union hK₁, hKP, Φ, ?_, ?_, ?_, hfix, ?_,
    (K₀ ∪ K₁)ᶜ, (hK₀.union hK₁).isClosed.isOpen_compl,
    (fun _ hp hk => disjoint_left.mp hKP hk hp), fun t x hx => hfix t x hx⟩
  · intro x
    change Φ₁ 0 (Φ₀ 0 x) = x
    rw [mp7, mqb]
  · exact mqc.comp (contDiff_fst.prodMk mp8)
  · exact mp9.comp (contDiff_fst.prodMk mqd)
  · intro i
    change (Φ₁ 1 ∘ Φ₀ 1) '' (A i '' closedBall 0 1) = _
    rw [image_comp]
    fin_cases i
    · change Φ₁ 1 '' (Φ₀ 1 '' (A 0 '' closedBall 0 1)) = B 0 '' closedBall 0 1
      rw [iHc]
      apply zyS
      intro x hx
      exact iHe 1 x (fun hk => hx (image_mono ball_subset_closedBall (iHd hk).1))
    · change Φ₁ 1 '' (Φ₀ 1 '' (A 1 '' closedBall 0 1)) = B 1 '' closedBall 0 1
      simpa only [A', Q, Diffeomorph.coe_trans, image_comp] using mqe
end Poincare.Manifold.kG.akl.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
private instance : LocallyConnectedSpace S2 := ChartedSpace.locallyConnectedSpace E2 S2
theorem zBc
    {C : S1 → S2} (hC : Qk (𝓡 1) (𝓡 2) ∞ C)
    (hCi : Injective C) (hCd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q))
    {K L : Set S2} (hK : IsClosed K) (hL : IsClosed L)
    (aHS : frontier K ⊆ range C) (dGN : frontier L ⊆ range C)
    (qqS : (interior K \ range C).Nonempty)
    (eS3 : (interior L \ range C).Nonempty)
    (hout : ∃ q, q ∉ K ∧ q ∉ L) : K = L := by
  have kZ : K ∪ L ≠ univ := by
    intro heq
    obtain ⟨q, hqK, hqL⟩ := hout
    exact (heq.symm ▸ mem_univ q).elim hqK hqL
  have cW : frontier (K ∪ L) ⊆ range C := by
    intro q hq
    rcases frontier_union_subset K L hq with hk | hl
    · exact aHS hk.1
    · exact dGN hl.2
  have hne : (interior (K ∪ L) \ range C).Nonempty :=
    qqS.mono (fun _ hx => ⟨interior_mono subset_union_left hx.1, hx.2⟩)
  obtain ⟨d, hs, _, _, hc, hb⟩ :=
    iHI hC hCi hCd
      (hK.union hL) kZ cW hne
  have hdis : Disjoint (d '' ball (0 : E2) 1) (range C) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ hxC
    obtain ⟨v, hv, hvu⟩ := hb.symm ▸ hxC
    have heq := d.injOn (hs (sphere_subset_closedBall hv))
      (hs (ball_subset_closedBall hu)) hvu
    rw [heq, mem_sphere_zero_iff_norm] at hv
    have hlt := mem_ball_zero_iff.mp hu
    linarith
  have hconn : IsPreconnected (d '' ball (0 : E2) 1) :=
    isPreconnected_ball.image d (d.continuousOn.mono (ball_subset_closedBall.trans hs))
  have kL (D : Set S2) (hD : IsClosed D) (hDU : D ⊆ K ∪ L)
      (hDf : frontier D ⊆ range C) (hDn : (interior D \ range C).Nonempty) :
      K ∪ L ⊆ D := by
    have nZ : (d '' ball (0 : E2) 1 ∩ interior D).Nonempty := by
      obtain ⟨q, hqi, hqC⟩ := hDn
      obtain ⟨u, hu, rfl⟩ := hc.symm ▸ hDU (interior_subset hqi)
      refine ⟨d u, ⟨u, mem_ball_zero_iff.mpr ?_, rfl⟩, hqi⟩
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hu)
      intro heq
      exact hqC (hb ▸ mem_image_of_mem d (mem_sphere_zero_iff_norm.mpr heq))
    have hin := Poincare.Topology.beV
      hconn (hdis.mono_right hDf) nZ
    rw [← hc, ← bBe.cnm zero_lt_one d hs]
    exact closure_minimal (hin.trans interior_subset) hD
  exact (subset_union_left.trans (kL L hL subset_union_right dGN eS3)).antisymm
    (subset_union_right.trans (kL K hK subset_union_left aHS qqS))
theorem zBd
    {h : S2 → Real} (hh : Qn h) {b : Real}
    {C : S1 → S2} (hC : Qk (𝓡 1) (𝓡 2) ∞ C)
    (hCi : Injective C) (hCd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q))
    (oW : ∀ q, h (C q) = b) (habove : ∃ q, b < h q)
    {p q : S2} (hp : h p < b) (hq : h q < b)
    (ezR : frontier (closure (connectedComponentIn (h ⁻¹' Iio b) p)) ⊆ range C)
    (ihF : frontier (closure (connectedComponentIn (h ⁻¹' Iio b) q)) ⊆ range C) :
    connectedComponentIn (h ⁻¹' Iio b) p = connectedComponentIn (h ⁻¹' Iio b) q ∧
      closure (connectedComponentIn (h ⁻¹' Iio b) p) =
        closure (connectedComponentIn (h ⁻¹' Iio b) q) := by
  let W (z : S2) := connectedComponentIn (h ⁻¹' Iio b) z
  have hopen (z : S2) : IsOpen (W z) := (isOpen_Iio.preimage hh).connectedComponentIn
  have hcl (z : S2) : closure (W z) ⊆ h ⁻¹' Iic b :=
    closure_minimal
      ((connectedComponentIn_subset _ _).trans (fun _ hx => le_of_lt (show h _ < b from hx)))
      (isClosed_Iic.preimage hh)
  have hne (z : S2) (hz : h z < b) : (interior (closure (W z)) \ range C).Nonempty := by
    refine ⟨z, (hopen z).subset_interior_iff.mpr subset_closure (mem_connectedComponentIn hz), ?_⟩
    rintro ⟨u, rfl⟩
    exact (ne_of_lt hz) (oW u)
  have heq : closure (W p) = closure (W q) := by
    apply zBc hC hCi hCd
      isClosed_closure isClosed_closure ezR ihF (hne p hp) (hne q hq)
    obtain ⟨z, hz⟩ := habove
    exact ⟨z, fun hzp => (not_le_of_gt hz) (hcl p hzp),
      fun hzq => (not_le_of_gt hz) (hcl q hzq)⟩
  have hpq : p ∈ W q := by
    have hpc : p ∈ closure (W q) := heq ▸ subset_closure (mem_connectedComponentIn hp)
    by_contra hn
    have hpf : p ∈ frontier (W q) := ⟨hpc, by simpa only [(hopen q).interior_eq] using hn⟩
    have fq := hh.frontier_preimage_subset _
      (Poincare.Topology.gI1
        (isOpen_Iio.preimage hh) q hpf)
    have heqb : h p = b := by
      simpa only [frontier_Iio, mem_preimage, mem_singleton_iff] using fq
    exact (ne_of_lt hp) heqb
  exact ⟨(connectedComponentIn_eq hpq).symm, heq⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qr E] (T : azB E)
theorem iWA (p : (T.marked 2).vertices)
    (ah0 : (p : E) ∈ (T.marked 1).space) :
    c8 P2 ((T.aiQ p).space ∩ (T.marked 1).space)
      (((T.aiQ p).space ∩ (T.marked 1).space) ∩
        ((T.aiQ p).link p).space) := by
  let N := T.aiQ p
  obtain ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hbp, ace, _, _, _, cW⟩ :=
    T.iWB p
  have aRU := hbp.mpr ah0
  have fq (x : N.space) : (x : E) ∈ (T.marked 1).space ↔
      (G x : C3).1.1 = 0 := by
    simpa only [aRU, true_and] using cW x
  let a : P2 →L[ℝ] C3 :=
    { toFun := fun z => ((0, z.1), z.2)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp
      cont := by fun_prop }
  let r : C3 →L[ℝ] P2 :=
    { toFun := fun z => (z.1.2, z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by fun_prop }
  have bzQ : range a = {x : C3 | x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      exact ⟨(x.1.2, x.2), Prod.ext (Prod.ext hx.symm rfl) rfl⟩
  have adi := reA hC hcv hz L hrep
    a.toContinuousAffineMap r.toContinuousAffineMap (fun _ => rfl) rfl
  change c8 P2 (C ∩ range a) (frontier C ∩ range a) at adi
  rw [bzQ] at adi
  obtain ⟨g, hg, ag6⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set C3) (S : Set (E))
      (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : C3) ∈ U ↔ (x : E) ∈ S) :
      g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : E) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [ag6] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← ag6, G.symm_apply_apply]
  have hbody : g '' (C ∩ {x : C3 | x.1.1 = 0}) = N.space ∩ (T.marked 1).space := by
    apply himage _ _ inter_subset_left inter_subset_left
    intro x
    exact ⟨fun hx => ⟨x.property, (fq x).mpr hx.2⟩,
      fun hx => ⟨(G x).property, (fq x).mp hx.2⟩⟩
  have lW : g '' (frontier C ∩ {x : C3 | x.1.1 = 0}) =
      (N.space ∩ (T.marked 1).space) ∩ (N.link p).space := by
    apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
      (inter_subset_left.trans inter_subset_left)
    intro x
    exact ⟨fun hx => ⟨⟨x.property, (fq x).mpr hx.2⟩, (ace x).mpr hx.1⟩,
      fun hx => ⟨(ace x).mp hx.2, (fq x).mp hx.1.2⟩⟩
  have hball := adi.aqT hg inter_subset_left hginj
  simpa only [hbody, lW] using hball
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qr E] (T : azB E)
open Classical in
theorem fw3 (p : (T.marked 2).vertices) :
    c8 P2 (T.aCI {(p : E)})
      (T.ak6 {(p : E)} ∩ (T.marked 2).space) ∧
    ((p : E) ∈ (T.marked 1).space →
      ∃ a z : E, a ≠ z ∧
        c8 ℝ
          (T.aCI {(p : E)} ∩ (T.marked 1).space) {a, z} ∧
        c8 ℝ
          (T.aCI {(p : E)} ∩ ((T.aiQ p).link p).space)
          {a, z} ∧
        (T.aCI {(p : E)} ∩ (T.marked 1).space) ∩
          (T.aCI {(p : E)} ∩ ((T.aiQ p).link p).space) =
            {a, z}) := by
  classical
  let N := T.aiQ p
  let B := T.aCI {(p : E)}
  have hBN : B ⊆ N.space := (T.cpR p).subset.trans inter_subset_left
  have hBD (x : N.space) : (x : E) ∈ B ↔
      (x : E) ∈ (T.marked 2).space := by
    change (x : E) ∈ T.aCI {(p : E)} ↔ _
    rw [T.cpR]
    exact and_iff_right x.property
  obtain ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hbp, ace, _, _, aj9, cW⟩ :=
    T.iWB p
  have hinter (hp : (p : E) ∉ (T.marked 1).space) (x : N.space) :
      ((x : E) ∈ (T.marked 2).space ↔ (G x : C3).2 = 0) ∧
        (x : E) ∉ (T.marked 1).space := by
    have hfalse : boundary ≠ true := fun h => hp (hbp.mp h)
    constructor
    · simpa only [hfalse, Bool.false_eq_true, false_implies, true_and] using aj9 x
    · exact fun h => hfalse ((cW x).mp h).1
  have fq (hp : (p : E) ∈ (T.marked 1).space) (x : N.space) :
      ((x : E) ∈ (T.marked 2).space ↔
        (G x : C3).2 = 0 ∧ 0 ≤ (G x : C3).1.1) ∧
      ((x : E) ∈ (T.marked 1).space ↔ (G x : C3).1.1 = 0) := by
    have aRU := hbp.mpr hp
    constructor
    · simpa only [aRU, true_implies, and_comm] using aj9 x
    · simpa only [aRU, true_and] using cW x
  obtain ⟨kL, aeB, q0, q1, hq, mJ, hcap, nZ⟩ :=
    PoincareMT.aY.afP.m1v hC hcv hz L hrep
  obtain ⟨g, hg, ag6⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [ag6] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set C3) (S : Set (E))
      (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : C3) ∈ U ↔ (x : E) ∈ S) :
      g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : E) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [ag6] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← ag6, G.symm_apply_apply]
  have eiU : frontier C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1} ⊆ C :=
    fun _ hx => hC.isClosed.frontier_subset hx.1
  by_cases ah0 : (p : E) ∈ (T.marked 1).space
  · have hbase : g '' (C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((fq ah0 x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((fq ah0 x).1).mp ((hBD x).mp hx)⟩⟩
    have o9 : g '' (frontier C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1}) =
        B ∩ (N.link p).space := by
      apply himage _ _ eiU (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((fq ah0 x).1).mpr hx.2), (ace x).mpr hx.1⟩
      · intro hx
        exact ⟨(ace x).mp hx.2, ((fq ah0 x).1).mp ((hBD x).mp hx.1)⟩
    have eCa : g '' (C ∩ {x : C3 | x.2 = 0 ∧ x.1.1 = 0}) =
        B ∩ (T.marked 1).space := by
      apply himage _ _ inter_subset_left (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((fq ah0 x).1).mpr ⟨hx.2.1, hx.2.2.ge⟩),
          ((fq ah0 x).2).mpr hx.2.2⟩
      · intro hx
        exact ⟨(G x).property, (((fq ah0 x).1).mp ((hBD x).mp hx.1)).1,
          ((fq ah0 x).2).mp hx.2⟩
    have hball := aeB.aqT hg inter_subset_left hginj
    rw [hbase, image_union, o9, eCa] at hball
    refine ⟨?_, fun _ => ?_⟩
    · rwa [T.cWy]
    · have hq0 : q0 ∈ C := (mJ.1 (by simp)).1
      have hq1 : q1 ∈ C := (mJ.1 (by simp)).1
      refine ⟨g q0, g q1, fun heq => hq (hginj hq0 hq1 heq), ?_, ?_, ?_⟩
      · have h := mJ.aqT hg inter_subset_left hginj
        simpa only [eCa, image_pair] using h
      · have h := hcap.aqT hg eiU hginj
        simpa only [o9, image_pair] using h
      · rw [← eCa, ← o9, ← hginj.image_inter inter_subset_left eiU,
          nZ, image_pair]
  · have hbase : g '' (C ∩ {x : C3 | x.2 = 0}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((hinter ah0 x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((hinter ah0 x).1).mp ((hBD x).mp hx)⟩⟩
    have o9 : g '' (frontier C ∩ {x : C3 | x.2 = 0}) =
        B ∩ (N.link p).space := by
      apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
        (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((hinter ah0 x).1).mpr hx.2), (ace x).mpr hx.1⟩
      · intro hx
        exact ⟨(ace x).mp hx.2, ((hinter ah0 x).1).mp ((hBD x).mp hx.1)⟩
    have m1w : B ∩ (T.marked 1).space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hinter ah0 ⟨x, hBN hx.1⟩).2 hx.2
    have hball := kL.aqT hg inter_subset_left hginj
    rw [hbase, o9] at hball
    refine ⟨?_, fun hp => (ah0 hp).elim⟩
    rwa [T.cWy, m1w, union_empty]
open Classical in
theorem duV (p : (T.marked 2).vertices) :
    c8 P2 (T.aCI {(p : E)})
      (T.ak6 {(p : E)} ∩ (T.marked 2).space) :=
  (T.fw3 p).1
open Classical in
theorem iWD (p : (T.marked 2).vertices)
    (ah0 : (p : E) ∈ (T.marked 1).space) :
    ∃ a z : E, a ≠ z ∧
      c8 ℝ
        (T.aCI {(p : E)} ∩ (T.marked 1).space) {a, z} ∧
      c8 ℝ
        (T.aCI {(p : E)} ∩ ((T.aiQ p).link p).space)
        {a, z} ∧
      (T.aCI {(p : E)} ∩ (T.marked 1).space) ∩
        (T.aCI {(p : E)} ∩ ((T.aiQ p).link p).space) =
          {a, z} :=
  (T.fw3 p).2 ah0
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qr E] (T : azB E)
open Classical in
theorem fwZ (p : (T.marked 2).vertices)
    (w : ℝ) (hw : w ≠ 0) :
    let Z : Set E :=
      {x | 0 ≤ w * (T.chart p x).2}
    c8 C3 (T.ad3 {(p : E)} ∩ Z)
      ((T.ak6 {(p : E)} ∩ Z) ∪
        T.aCI {(p : E)}) ∧
      (((T.ak6 {(p : E)} ∩ Z) ∪
          T.aCI {(p : E)}) \
        T.aCI {(p : E)}).Nonempty := by
  classical
  let N := T.aiQ p
  let Z : Set E :=
    {x | 0 ≤ w * (T.chart p x).2}
  let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
  let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
  obtain ⟨kF, _, hout⟩ := T.m1o p w hw
  have lW : O ∪ C = (T.ak6 {(p : E)} ∩ Z) ∪
      T.aCI {(p : E)} := by
    have hq : T.ak6 {(p : E)} =
        ((N.link p).space ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) := by
      dsimp only [ak6]
      rw [Finset.centroid_singleton]
      rfl
    rw [hq, T.cpR]
    ext x
    change (x ∈ O ∨ x ∈ C) ↔ _
    simp only [O, C, mem_union, mem_inter_iff]
    tauto
  have hball : c8 C3 (T.ad3 {(p : E)} ∩ Z)
      ((T.ak6 {(p : E)} ∩ Z) ∪
        T.aCI {(p : E)}) := by
    change c8 C3 (T.ad3 {(p : E)} ∩ Z)
      (O ∪ C) at kF
    rwa [lW] at kF
  refine ⟨hball, ?_⟩
  obtain ⟨x, hx, hnot⟩ := hout
  refine ⟨x, lW.subset (Or.inl hx), ?_⟩
  intro hxB
  exact hnot (Or.inr ((T.cpR p).subset hxB))
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abA7
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Qr E]
    [Qb X] [Nonempty X]
    {e : ι → Qf X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 2) (hcv : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty)
    (R : SimplicialComplex ℝ E) (hR : R.faces.Finite)
    (L : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (hLR : ∀ s, L s ≤ R)
    (hLS : ∀ s, (L s).space = frontier (convexHull ℝ (s.val.val : Set E)))
    (B : {s : K.faces // s.val.card = 3} → Qf X V3)
    (lV : ∀ s i, (e i).symm.trans (B s) ∈ jz V3)
    (f b : E → X) (A : {s : K.faces // s.val.card = 3} → E →ᴬ[ℝ] V3)
    (bq6 : ∀ s, MapsTo f (convexHull ℝ (s.val.val : Set E)) (B s).source)
    (dw4 : ∀ s, EqOn (B s ∘ f) (A s) (convexHull ℝ (s.val.val : Set E)))
    (hb : ∀ s, (L s).n9 (B s ∘ b))
    (W : {s : K.faces // s.val.card = 3} → Set V3)
    (amu : ∀ s, IsOpen (W s)) (m2D : ∀ s, Convex ℝ (W s))
    (b87 : ∀ s, W s ⊆ (B s).target) (hWY : ∀ s, MapsTo (B s).symm (W s) Y)
    (hfW : ∀ s, MapsTo (A s) (convexHull ℝ (s.val.val : Set E)) (W s))
    (D : C(I × R.space, X))
    (gWK : ∀ s (t : I) (x : (L s).space),
      D (t, ⟨x, zV (hLR s) x.property⟩) ∈ (B s).source ∧
      B s (D (t, ⟨x, zV (hLR s) x.property⟩)) ∈ W s)
    (hD0 : ∀ x : R.space, D (0, x) = f x)
    (hD1 : ∀ x : R.space, D (1, x) = b x) :
    ∃ (C : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
      (T : SimplicialComplex ℝ E) (G : C(I × K.space, X)) (g : E → X),
      T.faces.Finite ∧ T.space = K.space ∧ T.faces = ⋃ s, (C s).faces ∧
      (∀ s, (C s).faces.Finite ∧ (C s).space = convexHull ℝ (s.val.val : Set E) ∧
        L s ≤ C s ∧ C s ≤ T ∧
        (C s).vertices = insert (s.val.val.centroid ℝ id) (L s).vertices ∧
        (∀ z ∈ (L s).faces, insert (s.val.val.centroid ℝ id) z ∈ (C s).faces) ∧
        (∀ z, z ∈ (C s).faces ↔ z.Nonempty ∧
          (z.erase (s.val.val.centroid ℝ id) = ∅ ∨
            z.erase (s.val.val.centroid ℝ id) ∈ (L s).faces)) ∧
        (C s).n9 (B s ∘ g) ∧ g (s.val.val.centroid ℝ id) ∉ F ∧
        EqOn g b (frontier (convexHull ℝ (s.val.val : Set E))) ∧
        ∀ x ∈ (C s).space, g x ∈ (B s).source ∧ B s (g x) ∈ W s ∧ g x ∈ Y) ∧
      (∀ s (t : I) (x : (C s).space) (hx : (x : E) ∈ K.space),
        G (t, ⟨x, hx⟩) ∈ (B s).source ∧ B s (G (t, ⟨x, hx⟩)) ∈ W s ∧
          G (t, ⟨x, hx⟩) ∈ Y) ∧
      (∀ s (t : I) (x : (L s).space) (hx : (x : E) ∈ K.space),
        G (t, ⟨x, hx⟩) = D (t, ⟨x, zV (hLR s) x.property⟩)) ∧
      (∀ x : K.space, G (0, x) = f x) ∧ (∀ x : K.space, G (1, x) = g x) ∧
      e5 e g K.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  let τ := {s : K.faces // s.val.card = 3}
  let S (s : τ) := convexHull ℝ (s.val.val : Set E)
  have hcompact (s : τ) : IsCompact (S s) := s.val.val.finite_toSet.isCompact_convexHull ℝ
  have hcenter (s : τ) : s.val.val.centroid ℝ id ∈ interior (S s) :=
    K.gbE hdim s.val.property s.property
  have m2F (s : τ) : frontier (S s) ⊆ R.space :=
    (hLS s).symm.subset.trans (zV (hLR s))
  let Ds (s : τ) : C(I × frontier (S s), X) :=
    D.comp ⟨fun z => (z.1, ⟨z.2, m2F s z.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have hDs (s : τ) (z : I × frontier (S s)) :
      Ds s z ∈ (B s).source ∧ B s (Ds s z) ∈ W s :=
    gWK s z.1 ⟨z.2, (hLS s).symm.subset z.2.property⟩
  have hex (s : τ) := hN.abA4 hY j8 (B s) (lV s)
    (L s) (hR.subset (hLR s)) (hcompact s) (convex_convexHull ℝ _)
    (s.val.val.centroid ℝ id) (hcenter s) (hLS s) f b (A s) (bq6 s)
    (dw4 s) (hb s) (amu s) (m2D s) (b87 s) (hWY s) (hfW s)
    (Ds s) (fun z => (hDs s z).1) (fun z => (hDs s z).2)
    (fun u => hD0 ⟨u, m2F s u.property⟩)
    (fun u => hD1 ⟨u, m2F s u.property⟩)
  choose C g H hC hCS hLC aeu abA8 q7 jU hPL hoff fq
    abA9 abBa acX hH0 hH1 hHD using hex
  have hinter (s t : τ) (hne : s ≠ t) :
      (C s).space ∩ (C t).space ⊆ (L s).space ∩ (L t).space := by
    rw [hCS s, hCS t, hLS s, hLS t]
    exact K.m2G s.val.property t.val.property
      s.property t.property (fun h => hne (Subtype.ext (Subtype.ext h)))
  have mD : ∀ s t, ∀ u ∈ (C s).faces, ∀ v ∈ (C t).faces,
      convexHull ℝ (u : Set E) ∩ convexHull ℝ (v : Set E) ⊆
        convexHull ℝ ((u : Set E) ∩ v) := by
    intro s t u hu v hv
    by_cases hst : s = t
    · subst t
      exact (C s).inter_subset_convexHull hu hv
    · exact R.abBb (L s) (L t) (C s) (C t)
        (hLR s) (hLR t) (hLC s) (hLC t) (hinter s t hst) hu hv
  let T := c4y C mD
  have hT : T.faces.Finite := kc3 C mD hC
  have hCT (s : τ) : C s ≤ T := kcO C mD s
  have hTS : T.space = K.space := by
    rw [eBK C mD]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact convexHull_subset_space s.val.property ((hCS s).subset hs)
    · intro x hx
      obtain ⟨s, hs, hcard, hxs⟩ := K.kmS hK hcv hne hx
      have hc : s.card = 3 := by omega
      exact mem_iUnion.mpr ⟨⟨⟨s, hs⟩, hc⟩, (hCS _).symm.subset hxs⟩
  let Hs (s : τ) : C(I × (C s).space, X) :=
    (H s).comp ⟨fun z => (z.1, ⟨z.2, (hCS s).subset z.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have aap : ∀ s t (r : I) (x : E) (hs : x ∈ (C s).space) (ht : x ∈ (C t).space),
      Hs s (r, ⟨x, hs⟩) = Hs t (r, ⟨x, ht⟩) := by
    intro s t r x hs ht
    by_cases hst : s = t
    · subst t
      rfl
    · have hx := hinter s t hst ⟨hs, ht⟩
      have hxs := (hLS s).subset hx.1
      have hxt := (hLS t).subset hx.2
      exact (hHD s r ⟨x, hxs⟩).trans (hHD t r ⟨x, hxt⟩).symm
  obtain ⟨G, q, hG, hG1, hq, akv⟩ :=
    T.rgu e hN.cover hN.compatible hT
      C hCT (by rw [eBK C mD]) Hs aap g
      (fun s => (hCS s).symm ▸ hPL s) (fun s x => hH1 s ⟨x, (hCS s).subset x.property⟩)
  let G' : C(I × K.space, X) :=
    G.comp ⟨fun z => (z.1, ⟨z.2, hTS.symm.subset z.2.property⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have clx (s : τ) (r : I) (x : (C s).space) (hx : (x : E) ∈ K.space) :
      G' (r, ⟨x, hx⟩) = Hs s (r, x) := hG s r x
  refine ⟨C, T, G', q, hT, hTS, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨hC s, hCS s, hLC s, hCT s, aeu s, abA8 s, q7 s, ?_, ?_, ?_, ?_⟩
    · exact (jU s).congr (fun x hx => congrArg (B s) (hq s hx).symm)
    · have hcC : s.val.val.centroid ℝ id ∈ (C s).space :=
        (hCS s).symm.subset (interior_subset (hcenter s))
      rw [hq s hcC]
      exact hoff s
    · intro x hx
      exact (hq s ((hCS s).symm.subset ((hcompact s).isClosed.frontier_subset hx))).trans
        (fq s hx)
    · intro x hx
      rw [hq s hx]
      exact abA9 s x ((hCS s).subset hx)
  · intro s r x hx
    rw [clx s r x hx]
    exact abBa s (r, ⟨x, (hCS s).subset x.property⟩)
  · intro s r x hx
    have hxC := zV (hLC s) x.property
    rw [clx s r ⟨x, hxC⟩ hx]
    exact hHD s r ⟨x, (hLS s).subset x.property⟩
  · intro x
    obtain ⟨s, hs⟩ := mem_iUnion.mp
      ((eBK C mD).subset (hTS.symm.subset x.property))
    exact (clx s 0 ⟨x, hs⟩ x.property).trans (hH0 s ⟨x, (hCS s).subset hs⟩)
  · intro x
    exact hG1 ⟨x, hTS.symm.subset x.property⟩
  · exact hTS ▸ akv
end PoincareMT.aY
end
section
open Set Metric Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abBh
    {E X ι κ : Type*} [Qc E] [Qd ℝ E]
    [Qr E] [Qb X] [Finite κ]
    {e : ι → Qf X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (f : E → X) (hfY : MapsTo f K.space Y)
    (a b : κ → K.vertices)
    (alO : ∀ k, {(a k : E), (b k : E)} ∈ K.faces)
    (B : κ → Qf X V3)
    (lV : ∀ k i, (e i).symm.trans (B k) ∈ jz V3)
    (hsource : ∀ k, MapsTo f (K.jZ (a k)).space (B k).source)
    (jU : ∀ k, (K.jZ (a k)).n9 (B k ∘ f))
    (U : κ → Set X) (hU : ∀ k, IsOpen (U k))
    (hfU : ∀ k, MapsTo f (segment ℝ (a k : E) (b k : E)) (U k)) :
    ∃ (p : K.vertices → C(I, X)) (H : κ → C(I × I, X))
      (q : κ → ℝ → X),
      (∀ v, p v 0 = f v) ∧ (∀ v t, p v t ∈ Y) ∧
      (∀ v : K.vertices, f v ∉ F → ∀ t, p v t = f v) ∧
      (∀ v (t : I), 0 < (t : ℝ) → p v t ∉ F) ∧
      (∀ k z, H k z ∈ U k) ∧
      (∀ k t, H k (t, 0) = p (a k) t ∧ H k (t, 1) = p (b k) t) ∧
      (∀ k s, H k (0, s) = f (AffineMap.lineMap (a k : E) (b k : E) (s : ℝ))) ∧
      (∀ k s, H k (1, s) = q k s) ∧
      (∀ k, e5 e (q k) (Icc (0 : ℝ) 1)) ∧
      ∀ k t s, B k (H k (t, s)) =
        AffineMap.lineMap (B k (p (a k) t)) (B k (p (b k) t)) (s : ℝ) := by
  classical
  have n8 (k : κ) : {(a k : E), (b k : E)} ∈ (K.jZ (a k)).faces := by
    refine ⟨alO k, ?_⟩
    simpa only [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] using alO k
  have ab8 (k : κ) : segment ℝ (a k : E) (b k : E) ⊆
      (K.jZ (a k)).space := by
    simpa only [Finset.coe_pair, convexHull_pair] using convexHull_subset_space (n8 k)
  choose A hA using fun k => jU k _ (n8 k)
  have hEq (k : κ) : EqOn (B k ∘ f) (A k) (segment ℝ (a k : E) (b k : E)) := by
    simpa only [Finset.coe_pair, convexHull_pair] using hA k
  have w8 (k : κ) (s : I) :
      B k (f (AffineMap.lineMap (a k : E) (b k : E) (s : ℝ))) =
        AffineMap.lineMap (B k (f (a k))) (B k (f (b k))) (s : ℝ) := by
    rw [show B k (f (AffineMap.lineMap (a k : E) (b k : E) (s : ℝ))) =
      A k (AffineMap.lineMap (a k : E) (b k : E) (s : ℝ)) from
        hEq k (lineMap_mem_segment ℝ _ _ s.property)]
    calc
      A k (AffineMap.lineMap (a k : E) (b k : E) (s : ℝ)) =
          AffineMap.lineMap (A k (a k)) (A k (b k)) (s : ℝ) :=
        (A k).toAffineMap.apply_lineMap _ _ _
      _ = _ := by
        rw [← hEq k (left_mem_segment ℝ _ _), ← hEq k (right_mem_segment ℝ _ _)]
        rfl
  have u6 (k : κ) : segment ℝ (B k (f (a k))) (B k (f (b k))) ⊆
      (B k).target ∩ (B k).symm ⁻¹' U k := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨s, hs, rfl⟩
    rw [← w8 k ⟨s, hs⟩]
    have hm := lineMap_mem_segment ℝ (a k : E) (b k : E) hs
    have hz := hsource k (ab8 k hm)
    exact ⟨(B k).map_source hz, by simpa only [mem_preimage, (B k).left_inv hz] using hfU k hm⟩
  obtain ⟨p, H, hp0, hpY, bM6, c5L, hHU, j6, oA, aae, hPL, hstart⟩ :=
    hN.abBc hY j8 B a b (fun v : K.vertices => f v)
      lV (fun v => hfY (vertices_subset_space v.property)) U hU
      (fun k => hsource k (ab8 k (left_mem_segment ℝ _ _)))
      (fun k => hsource k (ab8 k (right_mem_segment ℝ _ _))) u6
  refine ⟨p, H, fun k => (B k).symm ∘
    AffineMap.lineMap (B k (p (a k) 1)) (B k (p (b k) 1)),
    hp0, hpY, bM6, c5L, hHU, j6, ?_, fun k s => oA k 1 s, hPL, aae⟩
  intro k s
  rw [hstart, ← w8 k s]
  exact (B k).left_inv (hsource k (ab8 k (lineMap_mem_segment ℝ _ _ s.property)))
end PoincareMT.aY
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem re6
    {X ι : Type*} [Qb X]
    (e : ι → Qf X V3) {S : Set X}
    (gamma : C(Q, S))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1) :
    ¬ Nonempty (oG e S) := by
  rintro ⟨sph⟩
  let : SimplyConnectedSpace S := sph.simplyConnectedSpace
  exact anv (Subsingleton.elim _ _)
theorem abxJ
    {X ι σ : Type*} [Qb X]
    (e : ι → Qf X V3) {F : Set X}
    (S : σ → Set X) (hunion : (⋃ i, S i) = F)
    (xO : ∀ i, ∀ x ∈ S i, connectedComponentIn F x = S i)
    (gamma : C(Q, F))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1) :
    ∃ (i : σ) (cWA : C(Q, S i)),
      (∀ u, (gamma u : X) ∈ S i) ∧
      (∀ u, (cWA u : X) = (gamma u : X)) ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map cWA.continuous)) ≠ 1 ∧
      ¬ Nonempty (oG e (S i)) := by
  let : Qq Q :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by simp) 0 zero_le_one)
  have hbase : (gamma dO.ajf : X) ∈ ⋃ i, S i :=
    hunion.symm ▸ (gamma dO.ajf).property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hbase
  let f : Q → X := fun u => gamma u
  have hf : Qn f := continuous_subtype_val.comp gamma.continuous
  have hsub : range f ⊆ F := by
    rintro _ ⟨u, rfl⟩
    exact (gamma u).property
  have hSi : range f ⊆ S i := by
    rw [← xO i _ hi]
    exact (isPreconnected_range hf).subset_connectedComponentIn
      (mem_range_self dO.ajf) hsub
  have ae5 (u : Q) : (gamma u : X) ∈ S i := hSi (mem_range_self u)
  let cWA : C(Q, S i) := ⟨fun u => ⟨gamma u, ae5 u⟩, hf.subtype_mk _⟩
  have hSF : S i ⊆ F := fun _ hx => hunion ▸ mem_iUnion.mpr ⟨i, hx⟩
  have iXt : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map cWA.continuous)) ≠ 1 := by
    intro hzero
    have aag : (dO.acZ.map cWA.continuous).Homotopic
        (Path.refl (cWA dO.ajf)) := Path.Homotopic.Quotient.exact hzero
    have iXs : (dO.acZ.map gamma.continuous).Homotopic
        (Path.refl (gamma dO.ajf)) :=
      aag.map (ContinuousMap.inclusion hSF)
    exact anv (Path.Homotopic.Quotient.eq.mpr iXs)
  exact ⟨i, cWA, ae5, fun _ => rfl, iXt,
    re6 e cWA iXt⟩
theorem abxK
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qr E] [Qb X] [T2Space X]
    {e : ι → Qf X V3}
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    (c : A.lJ.pZ.ConnectedComponent)
    {S : Set X} (himage : S = g '' (A.abX c).space)
    (gamma : C(Q, S))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1)
    (aAI : ℕ)
    (hcount : Nat.card (A.abX c).vertices +
      Nat.card (Triangle
        (A.abX c).lJ.toPreAbstractSimplicialComplex) +
      2 * aAI = Nat.card (Edge
        (A.abX c).lJ.toPreAbstractSimplicialComplex) + 2) :
    0 < aAI := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have kjS : Nat.card (A.abX c).vertices +
      Nat.card (Triangle
        (A.abX c).lJ.toPreAbstractSimplicialComplex) =
      Nat.card (Edge
        (A.abX c).lJ.toPreAbstractSimplicialComplex) + 2 := by
    simpa only [hzero, Nat.mul_zero, Nat.add_zero] using hcount
  have aaW := iXp K A hK hAK hg hgi
    hpure k9 abz c kjS
  rw [← himage] at aaW
  exact re6 e gamma anv aaW
end PoincareMT.aY
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem re5
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qr E] [Qb X] [T2Space X]
    (e : ι → Qf X V3)
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (C : A.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    {S F : Set X} (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    (HC : (A.abX C).space ≃ₜ S) (g : E → X)
    (hHC : ∀ z, (HC z : X) = g z)
    (hg : e5 e g K.space) (hgi : InjOn g K.space) :
    Nonempty (oG e S) ∨
    ∃ (n : ℕ) (P : Polygon E (n + 3)) (a : Q ≃ₜ P.boundary ℝ)
      (d : V2 → E) (gamma : C(Q, F)),
      P.vH ∧ Function.Injective P ∧
      (∀ i, P.aq4 i ∈ (A.abX C).faces) ∧
      P.boundary ℝ ⊆ (A.abX C).space ∧
      a.f8 ∧ fF d Q ∧
      (∀ x : Q, d x = (a x : E)) ∧ d '' Q = P.boundary ℝ ∧
      (∀ x : Q, (gamma x : X) = g (d x)) ∧
      (∀ x : Q, (gamma x : X) ∈ S) ∧
      Topology.IsEmbedding gamma ∧ e5 e (g ∘ d) Q ∧
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 := by
  classical
  let J := A.abX C
  have hA : A.faces.Finite := hK.subset hAK
  have hJK : J ≤ K := (A.aqj C).trans hAK
  have hJ : J.faces.Finite := hK.subset hJK
  have hgJ : e5 e g J.space :=
    hg.afH J hJ
      ((J.wY (ContinuousAffineMap.id ℝ E)).afb hJ)
      (SimplicialComplex.zV hJK)
  by_cases mo : Nat.card J.vertices +
      Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex) <
      Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) + 2
  · exact Or.inr (abxF e A hA C hpure k9
      abz hSF xO HC g hHC hgJ mo)
  · obtain ⟨P, _, _, D, _, _, residual, _, _, hcount⟩ :=
      A.klW hA C hpure k9 abz
    have hzero : Nat.card J.vertices +
        Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex) =
        Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) + 2 := by
      have eCf : Nat.card J.vertices +
          Nat.card (Triangle J.lJ.toPreAbstractSimplicialComplex) +
          residual.card =
          Nat.card (Edge J.lJ.toPreAbstractSimplicialComplex) + 2 := by
        convert! hcount
      omega
    have himage : g '' J.space = S := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [← hHC ⟨z, hz⟩]
        exact (HC ⟨z, hz⟩).property
      · intro hx
        obtain ⟨z, hz⟩ := HC.surjective ⟨x, hx⟩
        exact ⟨z, z.property, (hHC z).symm.trans (congrArg Subtype.val hz)⟩
    rw [← himage]
    exact Or.inl (iXp K A hK hAK hg hgi
      hpure k9 abz C hzero)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qr E] [Qb X]
theorem abCw
    (e : ι → Qf X V3)
    (K J : SimplicialComplex ℝ E) (hJK : J ≤ K) (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g J.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ C : Qf X V3,
      (∀ k, (e k).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)))
    (b : Module.Basis (Fin 3) ℝ V3)
    {s t u : Finset E} (hs : s ∈ J.faces) (ht : t ∈ J.faces) (hu : u ∈ J.faces)
    (hsc : s.card = 2) (htc : t.card = 3) (huc : u.card = 3)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (p r : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (hpt : Finset.univ.image p = t) (hru : Finset.univ.image r = u)
    (i j : Fin 3)
    (hsi : (Finset.univ.erase i).image p = s)
    (hsj : (Finset.univ.erase j).image r = s)
    (horder : p ∘ i.succAbove = r ∘ j.succAbove) :
    ∃ (C : Qf X V3) (ell : V3 →ᴬ[ℝ] ℝ) (n : V3)
      (A D : E →ᴬ[ℝ] V3),
      (∀ k, (e k).symm.trans C ∈ jz V3) ∧
      MapsTo g (convexHull ℝ (range p)) C.source ∧
      MapsTo g (convexHull ℝ (range r)) C.source ∧
      EqOn (C ∘ g) A (convexHull ℝ (range p)) ∧
      EqOn (C ∘ g) D (convexHull ℝ (range r)) ∧
      ell.contLinear n = 1 ∧
      (∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)) ∧
      ((-1 : ℝ) ^ i.val * b.det ![C (g (p 1)) - C (g (p 0)),
        C (g (p 2)) - C (g (p 0)), n]) *
      ((-1 : ℝ) ^ j.val * b.det ![C (g (r 1)) - C (g (r 0)),
        C (g (r 2)) - C (g (r 0)), n]) < 0 := by
  let perm : Fin 3 → Fin 3 := ![i.succAbove 0, i.succAbove 1, i]
  have hperm : Function.Injective perm := by
    fin_cases i <;> decide
  let p' : Fin 3 → E := p ∘ perm
  have hp' : AffineIndependent ℝ p' := hp.comp_embedding ⟨perm, hperm⟩
  have iX1 : p' 0 ∈ s := by
    rw [← hsi]
    exact Finset.mem_image.mpr ⟨i.succAbove 0,
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne i 0, Finset.mem_univ _⟩, rfl⟩
  have hp't (k : Fin 3) : p' k ∈ t := by
    rw [← hpt]
    exact Finset.mem_image.mpr ⟨perm k, Finset.mem_univ _, rfl⟩
  have hsp (x : E) (hx : x ∈ s) : x = p' 0 ∨ x = p' 1 := by
    rw [← hsi] at hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hki := (Finset.mem_erase.mp hk).1
    obtain ⟨a, rfl⟩ := (Fin.exists_succAbove_eq hki)
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨C, ell, n, v, hC, hsource, aWW, hn, kH, hvs, huv, hdet⟩ :=
    abCm e K J hJK g N hgi cW ac6 b
      hs ht hu hsc htc huc hst hsu htu p' hp' iX1 hp't hsp
  have hvj : v = r j := by
    have hvu : v ∈ u := huv.symm ▸ Finset.mem_insert_self _ _
    rw [← hru] at hvu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvu
    by_cases hkj : k = j
    · exact congrArg r hkj
    · exact (hvs (hsj ▸ Finset.mem_image.mpr
        ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, rfl⟩)).elim
  have bcP : t ∈ (J.jZ (p' 0)).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst iX1)] using ht⟩
  have eDr : u ∈ (J.jZ (p' 0)).faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu iX1)] using hu⟩
  have cc5 : convexHull ℝ (range p) ⊆ convexHull ℝ (t : Set E) := by
    apply convexHull_mono
    rintro _ ⟨k, rfl⟩
    rw [← hpt]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have rgX : convexHull ℝ (range r) ⊆ convexHull ℝ (u : Set E) := by
    apply convexHull_mono
    rintro _ ⟨k, rfl⟩
    rw [← hru]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  obtain ⟨A, hA⟩ := aWW t bcP
  obtain ⟨D, hD⟩ := aWW u eDr
  refine ⟨C, ell, n, A, D, hC,
    fun _ hx => hsource ((J.jZ (p' 0)).convexHull_subset_space bcP (cc5 hx)),
    fun _ hx => hsource ((J.jZ (p' 0)).convexHull_subset_space eDr (rgX hx)),
    fun _ hx => hA (cc5 hx), fun _ hx => hD (rgX hx), hn, kH, ?_⟩
  have h0 : p (i.succAbove 0) = r (j.succAbove 0) := congrFun horder 0
  have h1 : p (i.succAbove 1) = r (j.succAbove 1) := congrFun horder 1
  have rgY := rgS b (C ∘ g ∘ p) n i
  have rgZ := rgS b (C ∘ g ∘ r) n j
  dsimp only [Function.comp_apply] at rgY rgZ
  have mDL := congrArg₂ (fun a b : ℝ => a * b) rgY rgZ
  apply lt_of_eq_of_lt mDL.symm
  change b.det ![C (g (p (i.succAbove 1))) - C (g (p (i.succAbove 0))),
    C (g (p i)) - C (g (p (i.succAbove 0))), n] *
    b.det ![C (g (r (j.succAbove 1))) - C (g (r (j.succAbove 0))),
    C (g (r j)) - C (g (r (j.succAbove 0))), n] < 0
  simpa [p', perm, hvj, h0, h1] using hdet
end PoincareMT.aY
end
section
namespace Geometry
def aS3 (s : SignType) : ZMod 2 := if s = 1 then 0 else 1
theorem abCh
    (a b : SignType) (ha : a ≠ 0) (hb : b ≠ 0) (i j : Fin 3)
    (h : (((-1 : SignType) ^ i.val) * a) * (((-1 : SignType) ^ j.val) * b) = -1) :
    (aS3 a + (i.val : ZMod 2)) +
      (aS3 b + (j.val : ZMod 2)) = 1 := by
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [aS3, pow_two] at * <;> decide
theorem abCi
    (a b c : SignType) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (x y : ℝ) (hA : a = c * SignType.sign x) (hB : b = c * SignType.sign y)
    (i j : Fin 3)
    (hprod : ((-1 : ℝ) ^ i.val * x) * ((-1 : ℝ) ^ j.val * y) < 0) :
    (aS3 a + (i.val : ZMod 2)) +
      (aS3 b + (j.val : ZMod 2)) = 1 := by
  have hcc : c * c = 1 := by cases c <;> simp_all
  have hs := sign_neg hprod
  have hm : SignType.sign (-1 : ℝ) = -1 := sign_neg (by norm_num)
  simp only [sign_mul, sign_pow, hm] at hs
  apply abCh a b ha hb i j
  rw [hA, hB]
  calc
    _ = (c * c) * (((-1 : SignType) ^ i.val * SignType.sign x) *
        ((-1 : SignType) ^ j.val * SignType.sign y)) := by ac_rfl
    _ = -1 := by rw [hcc, one_mul, hs]
theorem abCj
    (x y : ℝ) (c : SignType) (hc : c ≠ 0) (i j : Fin 3)
    (hprod : ((-1 : ℝ) ^ i.val * x) * ((-1 : ℝ) ^ j.val * y) < 0) :
    (aS3 (c * SignType.sign x) + (i.val : ZMod 2)) +
      (aS3 (c * SignType.sign y) + (j.val : ZMod 2)) = 1 := by
  have hx : x ≠ 0 := by intro he; simp [he] at hprod
  have hy : y ≠ 0 := by intro he; simp [he] at hprod
  exact abCi _ _ c
    (mul_ne_zero hc (sign_ne_zero.mpr hx)) (mul_ne_zero hc (sign_ne_zero.mpr hy))
    hc x y rfl rfl i j hprod
end Geometry
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qf X V3}
open Classical in
theorem j3.gbK
    {N B F : Set X} (he : j3 e N) (hN : IsCompact N) (bg0 : N.Nonempty)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hFne : F.Nonempty) :
    ∃ (s : Finset N) (phi : X → (s → ℝ × V3))
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : N ≃ₜ K.space) (g : (s → ℝ × V3) → N)
      (HB : A.space ≃ₜ frontier N)
      (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
      (S : Fin n → Set X),
      Qn phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      (∀ t ∈ K.faces, (∀ p ∈ t, p ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = phi '' N ∧ A.space = phi '' frontier N ∧
      (∀ x : N, (H x : s → ℝ × V3) = phi x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ z : A.space, (HB z : X) = (g z : X)) ∧
      (∀ x : frontier N, (HB.symm x : s → ℝ × V3) =
        (H ⟨x, he.closed.frontier_subset x.property⟩ : s → ℝ × V3)) ∧
      (∀ z ∈ K.space, (g z : X) ∈ frontier N ↔ z ∈ A.space) ∧
      (∀ p ∈ K.vertices, ∃ C : Qf X V3,
        (∀ i, (e i).symm.trans C ∈ jz V3) ∧
        MapsTo (fun z => (g z : X)) (K.jZ p).space C.source ∧
        (K.jZ p).n9 (fun z => C (g z)) ∧
        (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y))) ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space) ∧
      0 < n ∧
      (∀ i, S i = (fun z => (g z : X)) '' (A.abX (pick i)).space) ∧
      (⋃ i, S i) = F ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, IsCompact (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        (∀ x ∈ S i, _root_.connectedComponentIn F x = S i) ∧
        e5 e (fun z => (g z : X))
          (A.abX (pick i)).space ∧
        ∃ HC : (A.abX (pick i)).space ≃ₜ S i,
          ∀ z, (HC z : X) = (g z : X)) ∧
      ∀ i, Nat.card (A.abX (pick i)).vertices +
        Nat.card (Triangle
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) =
        Nat.card (Edge
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
            2 →
        Nonempty (oG e (S i)) := by
  classical
  obtain ⟨s, phi, K, A, H, g, HB, jw, aDI, hK, hAK, hA, kL, hKs,
    hAs, hH, hgc, hg, abw, hHB, f3n, fq, ac6, hpure, k9, abz⟩ :=
    he.eiY hN bg0
  obtain ⟨n, pick, S, hn, hS, hunion, hdisjoint, aqt⟩ :=
    abDd K A hK hAK H g hg abw HB hHB
      hB hF hBF cW hFne
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have hinv : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hinv)
  refine ⟨s, phi, K, A, H, g, HB, n, pick, S, jw, aDI, hK, hAK, hA,
    kL, hKs, hAs, hH, hgc, hg, abw, hHB, f3n, fq, ac6,
    hpure, k9, abz, hn, hS, hunion, hdisjoint, aqt, ?_⟩
  intro i hcount
  rw [hS i]
  exact iXp K A hK hAK abw hgi
    hpure k9 abz (pick i) hcount
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem kiT
    {E : Type*} [Qb E] [T2Space E] {T : Set E}
    (c : Ann ≃ₜ T) (B : Bool → Set E) (hB : ∀ b, B b ⊆ T)
    (gamma : ∀ b, Circle ≃ₜ B b)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : P2) = (if b then 1 else -1) ↔ (c x : E) ∈ B b) :
    ∃ q : Bool → Circle ≃ₜ Circle, ∀ (b : Bool) (z : Circle),
      (c (ab3 b (q b z)) : E) = (gamma b z : E) := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  have hF (b : Bool) : ∃ F : Circle ≃ₜ B b,
      ∀ z, (F z : E) = (c (ab3 b z) : E) := by
    let f : Circle → B b := fun z ↦ ⟨c (ab3 b z),
      (lW b _).mp (bcZ b z)⟩
    have hf : Qn f :=
      (continuous_subtype_val.comp (c.continuous.comp (b3t b))).subtype_mk _
    have hfi : Function.Injective f := by
      intro z w h
      have hh : (c (ab3 b z) : E) = (c (ab3 b w) : E) :=
        congrArg (fun y : B b ↦ (y : E)) h
      exact fvv b (c.injective (Subtype.ext hh))
    have hfs : Function.Surjective f := by
      intro y
      let x : Ann := c.symm ⟨y, hB b y.property⟩
      have hx : depth 8 (x : P2) = if b then 1 else -1 := (lW b x).mpr (by
        change (c (c.symm ⟨y, hB b y.property⟩) : E) ∈ B b
        simpa only [c.apply_symm_apply] using y.property)
      obtain ⟨z, hz⟩ := (beC b).symm.subset hx
      refine ⟨z, Subtype.ext ?_⟩
      change (c (ab3 b z) : E) = (y : E)
      rw [hz]
      exact congrArg Subtype.val (c.apply_symm_apply ⟨y, hB b y.property⟩)
    let F : Circle ≃ₜ B b := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f ⟨hfi, hfs⟩) hf
    exact ⟨F, fun _ ↦ rfl⟩
  choose F hFv using hF
  refine ⟨fun b ↦ (gamma b).trans (F b).symm, ?_⟩
  intro b z
  exact (hFv b _).symm.trans (congrArg Subtype.val ((F b).apply_symm_apply (gamma b z)))
theorem mTk
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (c : Ann ≃ₜ T) (hc : c.f8)
    (B : Bool → Set E) (hB : ∀ b, B b ⊆ T) (gamma : ∀ b, Circle ≃ₜ B b)
    (kN : ∀ b, fF
      (fun s : ℝ ↦ (gamma b ((32 * s : ℝ) : Circle) : E)) I)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : P2) = (if b then 1 else -1) ↔ (c x : E) ∈ B b) :
    ∃ q : Bool → Circle ≃ₜ Circle,
      (∀ (b : Bool) (z : Circle),
        (c (ab3 b (q b z)) : E) = (gamma b z : E)) ∧
      ∀ b, fF (fun s : ℝ ↦ aen 8 (by norm_num)
        (q b ((32 * s : ℝ) : Circle), if b then 1 else -1)) I := by
  obtain ⟨q, hq⟩ := kiT c B hB gamma lW
  obtain ⟨g, hg, hgv⟩ := hc.symm
  refine ⟨q, hq, ?_⟩
  intro b
  apply (hg.comp (kN b) (fun s _ ↦ hB b (gamma b _).property)).congr
  intro s _
  change g (gamma b ((32 * s : ℝ) : Circle)) = _
  rw [← hq b ((32 * s : ℝ) : Circle), ← hgv, c.symm_apply_apply]
  rfl
end PoincareMT.aY.dO
end
section
open Set Geometry Metric wZ
namespace PoincareMT.aY.dO.afx
local notation "P2" => (ℝ × ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Rect" => rectangle (4 * (8 : ℝ)) 1
local notation "Square" => _root_.dO.aeD 8 0
theorem kiV :
    ∃ (j : Circle ≃ₜ Q2) (H : source ≃ₜ Ann),
      fF
        (fun s : ℝ ↦ (j ((32 * s : ℝ) : Circle) : V2)) (Icc 0 1) ∧
      H.f8 ∧ H.symm.f8 ∧
      (∀ b z, H ⟨(endpoint b, j z),
        sphere_subset_closedBall (aOb b), (j z).property⟩ =
          ab3 b z) ∧
      ∀ b z, (H.symm (ab3 b z) : V1 × V2) = (endpoint b, (j z : V2)) := by
  classical
  obtain ⟨j, f, hf, hj, bJ1⟩ := mLd
  let φ : P2 → V1 × V2 := fun p ↦ ((fun _ ↦ p.2), f (aRz 8 (p.1, 0)))
  have iSy (s : ℝ) (hs : s ∈ Icc 0 (4 * (8 : ℝ))) (u : ℝ) :
      φ (s, u) = ((fun _ ↦ u), (j (s : Circle) : V2)) := by
    refine Prod.ext rfl ?_
    exact ((congrArg f (bBr (L := 8) (t := 0)
      (by norm_num) (by norm_num) hs)).symm).trans (hj _).symm
  have z8 := cpr
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKs, mTq⟩ := z8
  let project : P2 →ᴬ[ℝ] P2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
      (ContinuousAffineMap.const ℝ P2 0)
  have aAt : fF project Rect :=
    ⟨K, hK, hKs, K.wY project⟩
  have aa97 : fF (aRz 8 ∘ project) Rect :=
    (show fF (aRz 8) Rect from ⟨K, hK, hKs, mTq⟩).comp
      aAt (fun p hp ↦ ⟨hp.1, by norm_num [project]⟩)
  have hmap : MapsTo (aRz 8 ∘ project) Rect Square := by
    intro p hp
    change aRz 8 (p.1, 0) ∈ Square
    rw [← bBr (L := 8) (t := 0) (by norm_num) (by norm_num) hp.1]
    apply (_root_.dO.a0d 8 0 _).mpr
    rw [bpu (by norm_num) (by norm_num)]
  let first : P2 →ᴬ[ℝ] V1 :=
    (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.snd ℝ ℝ ℝ)).toContinuousAffineMap
  have fO : fF first Rect :=
    ⟨K, hK, hKs, K.wY first⟩
  have hφ : fF φ Rect := fO.prod_mk (hf.comp aa97 hmap)
  have abD : ∀ x ∈ Rect, ∀ y ∈ Rect, φ x = φ y ↔ x.2 = y.2 ∧
      (x.1 : Circle) = (y.1 : Circle) := by
    intro x hx y hy
    rw [iSy x.1 hx.1 x.2, iSy y.1 hy.1 y.2]
    constructor
    · intro h
      exact ⟨congrArg (fun p : V1 × V2 ↦ p.1 0) h,
        j.injective (Subtype.ext (congrArg Prod.snd h))⟩
    · rintro ⟨hu, hs⟩
      rw [hu, hs]
  have himage : φ '' Rect = source := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [iSy p.1 hp.1 p.2]
      refine ⟨?_, (j (p.1 : Circle)).property⟩
      rw [mem_closedBall, dist_zero_right, pi_norm_const, Real.norm_eq_abs]
      exact abs_le.mpr hp.2
    · intro hy
      let z := j.symm ⟨y.2, hy.2⟩
      let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
      let s : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
      have hs : s ∈ Icc 0 (4 * (8 : ℝ)) :=
        ⟨(AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.1,
          by simpa only [zero_add] using
            (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.2.le⟩
      have hsz : (s : Circle) = z := AddCircle.coe_equivIco
      have hu : y.1 0 ∈ Icc (-1 : ℝ) 1 :=
        abs_le.mp ((norm_le_pi_norm y.1 0).trans (mem_closedBall_zero_iff.mp hy.1))
      refine ⟨(s, y.1 0), ⟨hs, hu⟩, ?_⟩
      rw [iSy s hs, hsz]
      apply Prod.ext
      · funext k
        exact congrArg y.1 (Subsingleton.elim 0 k)
      · exact congrArg Subtype.val (j.apply_symm_apply ⟨y.2, hy.2⟩)
  obtain ⟨c, hc, _, dYD, _⟩ :=
    _root_.dO.df9
      (L := 8) (d := 1) (by norm_num) (by norm_num) φ hφ abD
  let G := c.trans (Homeomorph.setCongr himage)
  have anu : G.f8 := hc.setCongr rfl himage
  have hG (b : Bool) (z : Circle) :
      (G (ab3 b z) : V1 × V2) = (endpoint b, (j z : V2)) := by
    let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
    let s : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
    have hs : s ∈ Icc 0 (4 * (8 : ℝ)) :=
      ⟨(AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.1,
        by simpa only [zero_add] using
          (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property.2.le⟩
    have hsz : (s : Circle) = z := AddCircle.coe_equivIco
    have hv := dYD s hs ⟨if b then 1 else -1, by cases b <;> norm_num⟩
    rw [iSy s hs, hsz] at hv
    exact hv
  refine ⟨j, G.symm, bJ1, anu.symm, anu, ?_, hG⟩
  intro b z
  apply G.injective
  rw [G.apply_symm_apply]
  exact Subtype.ext (hG b z).symm
end PoincareMT.aY.dO.afx
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem qVA
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {a b d q : Set E} (ha : c8 P2 a b)
    (hd : c8 P2 d q) (had : a ⊆ d \ q) :
    ∃ H : Ann ≃ₜ (d \ (a \ b) : Set E), H.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (H z : E) ∈ q) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (H z : E) ∈ b) := by
  obtain ⟨hqd, C, hC, hcv, hne, e, he, heb⟩ := hd
  have bjN := he
  obtain ⟨f, hf, hef⟩ := bjN
  obtain ⟨g, hg, heg⟩ := he.symm
  have hgf : LeftInvOn g f d := by
    intro x hx
    rw [← hef ⟨x, hx⟩, ← heg, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← heg ⟨y, hy⟩, ← hef, e.apply_symm_apply]
  have hfC : f '' d = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property,
        (hef (e.symm ⟨y, hy⟩)).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  have hgD : g '' C = d := by
    rw [← hfC, image_image]
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      change g (f x) ∈ d
      rwa [hgf hx]
    · intro x hx
      exact ⟨_, hx, hgf hx⟩
  have hgC (y : P2) (hy : y ∈ C) : g y ∈ d := hgD.subset (mem_image_of_mem g hy)
  have bb2 (B : Set E) (hBd : B ⊆ d) (y : P2) (hy : y ∈ C) :
      g y ∈ B ↔ y ∈ f '' B := by
    constructor
    · intro hB
      exact ⟨g y, hB, hfg hy⟩
    · rintro ⟨x, hx, hxy⟩
      rw [← hxy, hgf (hBd hx)]
      exact hx
  have hfq : f '' q = frontier C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hqd hx⟩]
      exact (heb ⟨x, hqd hx⟩).mp hx
    · intro hy
      have hyC := hC.isClosed.frontier_subset hy
      refine ⟨g y, ?_, hfg hyC⟩
      apply (heb ⟨g y, hgC y hyC⟩).mpr
      rwa [hef, hfg hyC]
  have hfa := ha.aqT hf (had.trans sdiff_subset) hgf.injOn
  have lU : f '' a ⊆ interior C := by
    rintro y ⟨x, hx, rfl⟩
    have hxC : f x ∈ C := hfC.subset (mem_image_of_mem f (had hx).1)
    by_contra hnot
    have hfr : f x ∈ frontier C := ⟨subset_closure hxC, hnot⟩
    exact (had hx).2 ((heb ⟨x, (had hx).1⟩).mpr (by rwa [hef]))
  have lic : c8 P2 C (frontier C) := by
    obtain ⟨J, hJ, hJC, _⟩ := hg
    exact dtb hC hcv hne J hJ hJC
  have hfa' : c8 P2 (f '' a) (frontier (f '' a)) := by
    rw [hfa.aGR rfl]
    exact hfa
  obtain ⟨A, hA, o9, hinner⟩ := dYu hfa' lic lU
    (by norm_num : (0 : ℝ) < 1) (by norm_num : 2 * (1 : ℝ) < 8)
  obtain ⟨p, hp, hpA⟩ := hA
  have hpC (z : Ann) : p z ∈ C := (hpA z).symm ▸ (A z).property.1
  have abep : p '' Ann = C \ interior (f '' a) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hpA ⟨z, hz⟩]
      exact (A ⟨z, hz⟩).property
    · intro hy
      refine ⟨A.symm ⟨y, hy⟩, (A.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hpA, A.apply_symm_apply]
  have wL : g '' (C \ interior (f '' a)) = d \ (a \ b) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hgC y hy.1, ?_⟩
      intro hx
      apply hy.2
      rw [hfa.aYn rfl]
      exact ⟨(bb2 a (had.trans sdiff_subset) y hy.1).mp hx.1,
        fun hyb ↦ hx.2 ((bb2 b (ha.1.trans (had.trans sdiff_subset)) y hy.1).mpr hyb)⟩
    · intro hx
      have hyC : f x ∈ C := hfC.subset (mem_image_of_mem f hx.1)
      refine ⟨f x, ⟨hyC, ?_⟩, hgf hx.1⟩
      intro hy
      rw [hfa.aYn rfl] at hy
      apply hx.2
      have hxA := (bb2 a (had.trans sdiff_subset) (f x) hyC).mpr hy.1
      rw [hgf hx.1] at hxA
      refine ⟨hxA, ?_⟩
      exact fun hxb ↦ hy.2 (mem_image_of_mem f hxb)
  have hcomp : fF (g ∘ p) Ann :=
    hg.comp hp (fun z hz ↦ hpC ⟨z, hz⟩)
  have hinj : InjOn (g ∘ p) Ann := by
    intro x hx y hy hxy
    have bHP := hfg.injOn (hpC ⟨x, hx⟩) (hpC ⟨y, hy⟩) hxy
    have heq : A ⟨x, hx⟩ = A ⟨y, hy⟩ :=
      Subtype.ext ((hpA ⟨x, hx⟩).trans (bHP.trans (hpA ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (A.injective heq)
  obtain ⟨B, hB, a2K⟩ := hcomp.akI hinj
  have o7 : (g ∘ p) '' Ann = d \ (a \ b) :=
    (image_image g p Ann).symm.trans ((congrArg (fun X ↦ g '' X) abep).trans wL)
  let H := B.trans (Homeomorph.setCongr o7)
  refine ⟨H, hB.setCongr rfl o7, ?_, ?_⟩
  · intro z
    change depth 8 (z : P2) = -1 ↔ (B z : E) ∈ q
    rw [a2K, Function.comp_apply, bb2 q hqd _ (hpC z), hfq, ← hpA]
    exact o9 z
  · intro z
    change depth 8 (z : P2) = 1 ↔ (B z : E) ∈ b
    rw [a2K, Function.comp_apply, bb2 b (ha.1.trans (had.trans sdiff_subset)) _ (hpC z),
      ← hfa.aGR rfl, ← hpA]
    exact hinner z
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open Classical in
structure asJ
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] (f : E → X) (S : Set E) where
  graph : SimplicialComplex ℝ E
  ae4 : graph.space ≃ₜ graph.space
  finite : graph.faces.Finite
  space : graph.space = aac f S
  dI9 : ae4.f8
  abdn : ae4.symm.f8
  involutive : Function.Involutive ae4
  free : ∀ x : graph.space, (ae4 x : E) ≠ x
  value : ∀ x : graph.space, f (ae4 x) = f x
  unique : ∀ (x : graph.space) (y : E), y ∈ S → (x : E) ≠ y →
    f x = f y → y = (ae4 x : E)
  abdo : ∀ a ∈ graph.faces, a.card ≤ 2
  degree : ∀ v : graph.vertices, (graph.lJ.pZ.neighborSet v).ncard = 2
  n : graph.lJ.pZ.ConnectedComponent → ℕ
  polygon : ∀ A, Polygon E (n A + 3)
  mate : Equiv.Perm graph.lJ.pZ.ConnectedComponent
  dsM : Finite graph.lJ.pZ.ConnectedComponent
  model : ∀ A, Function.Injective (polygon A) ∧ (polygon A).vH ∧
    (polygon A).boundary ℝ = A.toSimpleGraph.akK (fun v ↦ (v.val : E))
  cover : graph.space = ⋃ A, (polygon A).boundary ℝ
  disjoint : Pairwise (fun A B ↦ Disjoint ((polygon A).boundary ℝ) ((polygon B).boundary ℝ))
  topology : ∀ A, IsCompact ((polygon A).boundary ℝ) ∧
    IsConnected ((polygon A).boundary ℝ) ∧
    IsClopen ((Subtype.val : graph.space → E) ⁻¹' (polygon A).boundary ℝ)
  eDs : Function.Involutive mate
  bU3 : ∀ A (x : graph.space), (x : E) ∈ (polygon A).boundary ℝ ↔
    (ae4 x : E) ∈ (polygon (mate A)).boundary ℝ
  gU1 : ∀ A, f '' (polygon (mate A)).boundary ℝ = f '' (polygon A).boundary ℝ
  abdp : ∀ A B, A ≠ B → mate A ≠ B →
    Disjoint (f '' (polygon A).boundary ℝ) (f '' (polygon B).boundary ℝ)
theorem e2T
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qf X (Fin 3 → ℝ)} {f : E → X} {R : Set X}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) (hR : MapsTo f K.space R)
    (hclosed : IsClosed (aac f K.space))
    (hinterior : MapsTo f (aac f K.space) (interior R))
    (mD : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      Nonempty (arZ e f K.space R x y))
    (hunique : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
      x ≠ y → x ≠ z → f x = f y → f x = f z → y = z) :
    Nonempty (asJ f K.space) := by
  obtain ⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hcard, hdegree,
    n, P, mate, hfin, oq, hcover, hdis, htop, hm2, hmem, himage, gTr⟩ :=
    abdq he K hK hf hR hclosed hinterior mD hunique
  exact ⟨⟨G, ae4, hG, hGs, hp, bO3, hp2, hfree, hvalue, avi, hcard, hdegree,
    n, P, mate, hfin, oq, hcover, hdis, htop, hm2, hmem, himage, gTr⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem dX3 {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P) {L d : ℝ}
    (fq : ∀ p ∈ P.boundary ℝ, -d < depth L p ∧ depth L p < d) :
    c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      closure P.inside ⊆ interior (aeD L (-d)) ∧
      (aeD L d ⊆ P.inside ∨
        closure P.inside ⊆ {p : P2 | -d < depth L p ∧ depth L p < d}) := by
  have hcv : Convex ℝ (aeD L (-d)) := (convex_Icc _ _).prod (convex_Icc _ _)
  have o9 : closure P.inside ⊆ interior (aeD L (-d)) :=
    P.c4B hP hi hcv.interior (by
      rintro p ⟨i, rfl⟩
      exact (bgn L (-d) _).mpr
        (fq _ (P.aWK i)).1)
  refine ⟨P.aK1 hP hi, o9, ?_⟩
  have hinner : Convex ℝ (aeD L d) := (convex_Icc _ _).prod (convex_Icc _ _)
  have kH : aeD L d ⊆ P.inside ∨ aeD L d ⊆ P.outside := by
    apply hinner.isPreconnected.subset_or_subset
      (P.aP6 hP hi) (P.c4H hP hi) P.bjK
    rw [← P.cwy]
    intro p hp hpb
    exact (not_lt_of_ge ((a0d L d p).mp hp)) (fq p hpb).2
  rcases kH with hin | hout
  · exact Or.inl hin
  · refine Or.inr fun p hp ↦ ⟨(bgn L (-d) p).mp (o9 hp), ?_⟩
    apply lt_of_not_ge
    intro hge
    have ho := hout ((a0d L d p).mpr hge)
    rw [P.dgE hP hi] at hp
    exact hp ho
theorem qSP {m n : ℕ}
    (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.vH) (hiP : Function.Injective P)
    (hQ : Q.vH) (hiQ : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) {L d : ℝ}
    (oT : 2 * d < L) (b5o : aeD L d ⊆ P.inside)
    (cVt : aeD L d ⊆ Q.inside) :
    closure P.inside ⊆ Q.inside ∨ closure Q.inside ⊆ P.inside := by
  rcases P.mTM Q hP hiP hQ hiQ hdis with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have hpoint : (d, d) ∈ aeD L d := by
      change (d ≤ d ∧ d ≤ L - d) ∧ (d ≤ d ∧ d ≤ L - d)
      constructor <;> exact ⟨le_rfl, by linarith⟩
    exact (Set.disjoint_left.mp h (subset_closure (b5o hpoint))
      (subset_closure (cVt hpoint))).elim
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
open PoincareMT.aY.dO.aef
namespace dO
theorem q6C
    {F X ι : Type*} [Qc F] [Qd ℝ F]
    [FiniteDimensional ℝ F] [Qb X] [T2Space X]
    (e : ι → Qf X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hτ : e5 e τ (aSs L d))
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))) :
    ∃ g : (ℝ × ℝ) → X,
      e5 e g (m9 L d) ∧
      Topology.IsEmbedding (fun p : m9 L d ↦ g p) ∧
      g '' m9 L d ⊆ τ '' aSs L d ∧
      (∀ s ∈ Icc 0 (4 * L),
        g (aen L (by linarith) ((s : AddCircle (4 * L)), -d)) =
          (if s ≤ 2 * L then τ ((-d, -d), s) else τ ((-d, d), s - 2 * L)) ∧
        g (aen L (by linarith) ((s : AddCircle (4 * L)), d)) =
          (if s ≤ 2 * L then τ ((d, d), s) else τ ((d, -d), s - 2 * L))) ∧
      m9 L d ∩ g ⁻¹' (τ '' mXv L d) =
        frontier (m9 L d) := by
  have hL : 0 < L := by linarith
  obtain ⟨a, E, g, _, bDG, abw, _, _, _, _, ax9, d3r, cW⟩ :=
    abiH e lV hd oT hb hbd τ hτ abD
  obtain ⟨c, hc, _, abiI, dYD⟩ := abiJ hd oT
  obtain ⟨q, hq, abR⟩ := hc
  have aMB : MapsTo q (m9 L d) (m9 L d) := by
    intro x hx
    rw [← abR ⟨x, hx⟩]
    exact (c ⟨x, hx⟩).property
  have bg8 : q '' m9 L d = m9 L d := by
    apply Subset.antisymm aMB.image_subset
    intro x hx
    refine ⟨c.symm ⟨x, hx⟩, (c.symm ⟨x, hx⟩).property, ?_⟩
    rw [← abR, c.apply_symm_apply]
  have kiQ {x : ℝ × ℝ} (hx : x ∈ m9 L d) :
      depth L (q x) = depth L x := by
    rw [← abR ⟨x, hx⟩]
    exact abiI ⟨x, hx⟩
  obtain ⟨K, hK, hKs⟩ := c4T hd oT
  have hPL : e5 e (g ∘ q) (m9 L d) := by
    rw [← hKs]
    exact abw.afH K hK (hKs.symm ▸ hq) (hKs.symm ▸ aMB)
  have hemb : Topology.IsEmbedding (fun p : m9 L d ↦ g (q p)) := by
    have heq : (fun p : m9 L d ↦ g (q p)) =
        (fun p : m9 L d ↦ g p) ∘ c := by
      funext p
      rw [Function.comp_apply, abR]
    rw [heq]
    exact bDG.comp c.isEmbedding
  have j6 : τ ((-d, d), 2 * L) = τ ((-d, -d), 0) := by
    apply (abD _ (by constructor <;> dsimp [aSs] <;> constructor <;>
      first | constructor <;> linarith | linarith)
      _ (by constructor <;> dsimp [aSs] <;> constructor <;>
      first | constructor <;> linarith | linarith)).mpr
    exact Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
  have abH := abh1 hd oT τ g j6
    (fun s hs ↦ (d3r s hs).1)
  have kkv (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      q (aen L hL ((s : AddCircle (4 * L)), u)) =
        aen L hL (((s + (L - (L / d) * u) : ℝ) : AddCircle (4 * L)), u) := by
    rw [← abR ⟨_, ax1 hd oT _ u⟩]
    exact dYD s hs u
  refine ⟨g ∘ q, hPL, hemb, ?_, ?_, ?_⟩
  · rw [image_comp, bg8]
    exact ax9
  · intro s hs
    constructor
    · change g (q _) = _
      rw [kkv s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩]
      simpa only [mul_neg, div_mul_cancel₀ _ hd.ne', sub_neg_eq_add,
        ← two_mul] using abH s hs
    · change g (q _) = _
      rw [kkv s hs ⟨d, ⟨by linarith, le_rfl⟩⟩]
      simpa only [div_mul_cancel₀ _ hd.ne', sub_self, add_zero] using (d3r s hs).2
  · ext x
    constructor
    · rintro ⟨hx, byb⟩
      have ag8 : q x ∈ frontier (m9 L d) :=
        cW.subset ⟨aMB hx, byb⟩
      apply (dhg hd (by linarith) hx).mpr
      rw [← kiQ hx]
      exact (dhg hd (by linarith) (aMB hx)).mp ag8
    · intro ag8
      have hx : x ∈ m9 L d :=
        (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
          |>.frontier_subset ag8
      refine ⟨hx, cW.symm.subset ?_ |>.2⟩
      apply (dhg hd (by linarith) (aMB hx)).mpr
      rw [kiQ hx]
      exact (dhg hd (by linarith) hx).mp ag8
end dO
end
section
open Set Geometry wZ
namespace dO
local notation "P2" => (ℝ × ℝ)
private theorem q9d
    {T : Set P2} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    {m n : ℕ} (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (c : m9 L d ≃ₜ T) (hc : c.f8)
    (hinner : ∀ p : m9 L d, (c p : P2) ∈ P.boundary ℝ ↔ depth L p = d)
    (o9 : ∀ p : m9 L d, (c p : P2) ∈ Q.boundary ℝ ↔ depth L p = -d)
    (hQT : Q.boundary ℝ ⊆ T)
    (hcap : closure P.inside ∩ T = P.boundary ℝ) :
    closure P.inside ⊆ Q.inside ∧ T = closure Q.inside \ P.inside := by
  obtain ⟨hcover, ajN, lW⟩ := kcn (L := L) hd
  have hball : c8 P2 (aeD L d ∪ m9 L d)
      (frontier (aeD L (-d))) :=
    hcover.symm ▸ brN (by linarith : 2 * -d < L)
  obtain ⟨f, hf, hcf⟩ := hc
  have hmem (p : m9 L d) :
      (p : P2) ∈ frontier (aeD L d) ↔ (c p : P2) ∈ P.boundary ℝ :=
    (bey L d p).trans (hinner p).symm
  have himage : f '' frontier (aeD L (-d)) = Q.boundary ℝ := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [← hcf ⟨p, lW hp⟩]
      exact (o9 ⟨p, lW hp⟩).mpr
        ((bey L (-d) p).mp hp)
    · intro hy
      let p := c.symm ⟨y, hQT hy⟩
      have hcp : (c p : P2) = y := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨p, ?_, (hcf p).symm.trans hcp⟩
      exact (bey L (-d) p).mpr
        ((o9 p).mp (hcp.symm ▸ hy))
  exact q9b hball
    (brN (by linarith : 2 * d < L)) ajN lW
    P Q hP amM hQ aOO hdis c ⟨f, hf, hcf⟩ hmem hcap hcf himage
theorem qOw
    {T : Set P2} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (c : m9 L d ≃ₜ T) (hc : c.f8) :
    ∃ (m n : ℕ) (P : Polygon P2 (m + 3)) (I : Polygon P2 (n + 3)) (reverse : Bool),
      P.vH ∧ Function.Injective P ∧
      I.vH ∧ Function.Injective I ∧
      closure I.inside ⊆ P.inside ∧ T = closure P.inside \ I.inside ∧
      (∀ p : m9 L d, (c p : P2) ∈ P.boundary ℝ ↔
        depth L p = if reverse then d else -d) ∧
      (∀ p : m9 L d, (c p : P2) ∈ I.boundary ℝ ↔
        depth L p = if reverse then -d else d) ∧
      ∃ e : m9 L d ≃ₜ ↥(closure P.inside \ I.inside),
        e.f8 ∧ e.symm.f8 ∧ ∀ p, (e p : P2) = c p := by
  obtain ⟨m, P, hP, amM, hPT, hinner⟩ :=
    q8T hd oT (Or.inr rfl) c hc
  obtain ⟨n, Q, hQ, aOO, hQT, o9⟩ :=
    q8T hd oT (Or.inl rfl) c hc
  have hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ) := by
    apply Set.disjoint_left.mpr
    intro x hxP hxQ
    let p := c.symm ⟨x, hPT hxP⟩
    have hcp : (c p : P2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have hi := (hinner p).mp (hcp.symm ▸ hxP)
    have ho := (o9 p).mp (hcp.symm ▸ hxQ)
    linarith
  have hcap := abiP P Q hP amM hQ aOO hPT hQT hdis
    (q9e hd oT true c hc hinner)
    (q9e hd oT false c hc o9)
  have aeF {U : Set P2} (heq : T = U) :
      ∃ e : m9 L d ≃ₜ U,
        e.f8 ∧ e.symm.f8 ∧ ∀ p, (e p : P2) = c p := by
    let e := c.trans (Homeomorph.setCongr heq)
    have he : e.f8 := by
      obtain ⟨f, hf, hcf⟩ := hc
      exact ⟨f, hf, hcf⟩
    exact ⟨e, he, he.symm, fun _ => rfl⟩
  rcases hcap with hcap | hcap
  · obtain ⟨ake, wD⟩ := q9d hd oT
      P Q hP amM hQ aOO hdis c hc hinner o9 hQT hcap
    exact ⟨n, m, Q, P, false, hQ, aOO, hP, amM, ake, wD,
      o9, hinner, aeF wD⟩
  · obtain ⟨r, hr, eDF, _⟩ := gUj hd oT
    let c' := r.trans c
    have hi (p : m9 L d) : (c' p : P2) ∈ Q.boundary ℝ ↔ depth L p = d := by
      change (c (r p) : P2) ∈ Q.boundary ℝ ↔ _
      rw [o9, eDF]
      exact neg_inj
    have ho (p : m9 L d) : (c' p : P2) ∈ P.boundary ℝ ↔ depth L p = -d := by
      change (c (r p) : P2) ∈ P.boundary ℝ ↔ _
      rw [hinner, eDF]
      exact neg_eq_iff_eq_neg
    obtain ⟨ake, wD⟩ := q9d hd oT
      Q P hQ aOO hP amM hdis.symm c' (hr.trans hc) hi ho hPT hcap
    exact ⟨m, n, P, Q, true, hP, amM, hQ, aOO, ake, wD,
      hinner, o9, aeF wD⟩
theorem abiQ
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (a : E ≃L[ℝ] P2) {T : Set E} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (c : m9 L d ≃ₜ T) (hc : c.f8) :
    ∃ (m n : ℕ) (P : Polygon E (m + 3)) (I : Polygon E (n + 3)) (reverse : Bool),
      P.vH ∧ Function.Injective P ∧
      I.vH ∧ Function.Injective I ∧
      closure I.inside ⊆ P.inside ∧ T = closure P.inside \ I.inside ∧
      (∀ p : m9 L d, (c p : E) ∈ P.boundary ℝ ↔
        depth L p = if reverse then d else -d) ∧
      (∀ p : m9 L d, (c p : E) ∈ I.boundary ℝ ↔
        depth L p = if reverse then -d else d) ∧
      ∃ e : m9 L d ≃ₜ ↥(closure P.inside \ I.inside),
        e.f8 ∧ e.symm.f8 ∧ ∀ p, (e p : E) = c p := by
  obtain ⟨f, hf, hcf⟩ := hc
  have hfi : InjOn f (m9 L d) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((hcf ⟨x, hx⟩).trans (hxy.trans (hcf ⟨y, hy⟩).symm))))
  have hfc : f '' m9 L d = T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hcf ⟨x, hx⟩]
      exact (c ⟨x, hx⟩).property
    · intro hy
      refine ⟨c.symm ⟨y, hy⟩, (c.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hcf, c.apply_symm_apply]
  have hg : fF (a ∘ f) (m9 L d) :=
    hf.postcomp a.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨b, hb, hbf⟩ := hg.akI (fun x hx y hy heq =>
    hfi hx hy (a.injective heq))
  have him : (a ∘ f) '' m9 L d = a '' T := by rw [image_comp, hfc]
  let b' := b.trans (Homeomorph.setCongr him)
  have hb' : b'.f8 := by
    obtain ⟨g, hg, hbg⟩ := hb
    exact ⟨g, hg, hbg⟩
  have hbc (p : m9 L d) : (b' p : P2) = a (c p) :=
    (hbf p).trans (congrArg a (hcf p).symm)
  obtain ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, ake, wD, hout, hin, _⟩ :=
    qOw hd oT b' hb'
  let P' := P.aUZ a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  let I' := I.aUZ a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.cLE hP hPi
    a.symm.toLinearEquiv.toAffineEquiv.toAffineMap a.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ => a.apply_symm_apply _)
  have hi := I.cLE hI hIi
    a.symm.toLinearEquiv.toAffineEquiv.toAffineMap a.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ => a.apply_symm_apply _)
  have c1b : closure P'.inside = a.symm '' closure P.inside := P.c5E a.symm
  have hIcl : closure I'.inside = a.symm '' closure I.inside := I.c5E a.symm
  have b5o : P'.inside = a.symm '' P.inside := P.dZp a.symm
  have hIin : I'.inside = a.symm '' I.inside := I.dZp a.symm
  have hn : closure I'.inside ⊆ P'.inside := by
    rw [hIcl, b5o]
    exact image_mono ake
  have hreg : T = closure P'.inside \ I'.inside := by
    rw [c1b, hIin, ← image_sdiff a.symm.injective, ← wD]
    simp only [image_image, a.symm_apply_apply, image_id']
  have hPb (x : E) : x ∈ P'.boundary ℝ ↔ a x ∈ P.boundary ℝ := by
    rw [Polygon.bYD]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change a (a.symm y) ∈ P.boundary ℝ
      simpa only [a.apply_symm_apply] using hy
    · intro hx
      exact ⟨a x, hx, a.symm_apply_apply x⟩
  have hIb (x : E) : x ∈ I'.boundary ℝ ↔ a x ∈ I.boundary ℝ := by
    rw [Polygon.bYD]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change a (a.symm y) ∈ I.boundary ℝ
      simpa only [a.apply_symm_apply] using hy
    · intro hx
      exact ⟨a x, hx, a.symm_apply_apply x⟩
  refine ⟨m, n, P', I', reverse, hp.2.1, hp.1, hi.2.1, hi.1, hn, hreg, ?_, ?_, ?_⟩
  · intro p
    rw [hPb, ← hbc]
    exact hout p
  · intro p
    rw [hIb, ← hbc]
    exact hin p
  · let e := c.trans (Homeomorph.setCongr hreg)
    have he : e.f8 := ⟨f, hf, hcf⟩
    exact ⟨e, he, he.symm, fun _ => rfl⟩
end dO
end
section
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem q56
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {C : Set X}
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (v : E) (hvK : v ∈ K.vertices) (hvC : (g v : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (aom : ∀ i : Fin 2, B (g v) i.castSucc = 0) :
    let V := K.m6 {v}
    let Z := {z | z ∈ V.space ∧ B (g z) 0 = 0 ∧ B (g z) 1 = 0}
    let bZ := Z ∩ (V.link v).space
    c8 ℝ Z bZ ∧
      ∀ (i : Fin 2) (b : Bool),
        let F := {z | z ∈ V.space ∧ B (g z) i.castSucc = 0 ∧
          if b then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := F ∩ (V.link v).space
        c8 P2 F (Z ∪ O) ∧ c8 ℝ O bZ := by
  classical
  let V := K.m6 {v}
  let Z := {z | z ∈ V.space ∧ B (g z) 0 = 0 ∧ B (g z) 1 = 0}
  let bZ := Z ∩ (V.link v).space
  let f : E → V3 := fun z => B (g z) - B (g v)
  obtain ⟨C0, L, theta, hC, hcv, hC0, _, hrep, lX, _, ace, hmarks⟩ :=
    mUO K H g hg v hvK hvC B hsource n8
  have hc (z : E) (i : Fin 2) : f z i.castSucc = B (g z) i.castSucc := by
    simp only [f, Pi.sub_apply, aom i, sub_zero]
  have hc0 (z : E) : f z 0 = B (g z) 0 := hc z 0
  have hc1 (z : E) : f z 1 = B (g z) 1 := hc z 1
  have mJ := abjk V.space (V.link v).space f
    C0 hC hcv hC0 L hrep theta lX ace hmarks
  have hZ : c8 ℝ Z bZ := by
    convert mJ using 1
    · ext z
      simp only [Z, mem_ofPred_eq, hc0, hc1]
    · ext z
      simp only [bZ, Z, mem_ofPred_eq, mem_inter_iff, hc0, hc1]
      tauto
  refine ⟨hZ, ?_⟩
  intro i b
  let F := {z | z ∈ V.space ∧ B (g z) i.castSucc = 0 ∧
    if b then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let O := F ∩ (V.link v).space
  have adH := abjy V.space (V.link v).space f
    C0 hC hcv hC0 L hrep theta lX ace hmarks i.castSucc ![true, false] ![b, true]
  have eKm : c8 P2 F
      {z | z ∈ F ∧ (z ∈ (V.link v).space ∨ B (g z) i.rev.castSucc = 0)} := by
    convert adH using 1
    · ext z
      fin_cases i <;>
        simp [F, gau, Fin.forall_fin_two, hc0, hc1]
    · ext z
      fin_cases i <;>
        simp [F, gau, Fin.forall_fin_two, Fin.exists_fin_two, hc0, hc1,
          and_assoc]
  have hZF : Z ⊆ F := by
    rintro z ⟨hz, hz0, hz1⟩
    fin_cases i <;> cases b <;> simp [F, hz, hz0, hz1]
  have lW : {z | z ∈ F ∧ (z ∈ (V.link v).space ∨ B (g z) i.rev.castSucc = 0)} =
      Z ∪ O := by
    ext z
    constructor
    · rintro ⟨hz, hl | ho⟩
      · exact Or.inr ⟨hz, hl⟩
      · apply Or.inl
        fin_cases i
        · exact ⟨hz.1, hz.2.1, ho⟩
        · exact ⟨hz.1, ho, hz.2.1⟩
    · rintro (hz | hz)
      · refine ⟨hZF hz, Or.inr ?_⟩
        fin_cases i
        · exact hz.2.2
        · exact hz.2.1
      · exact ⟨hz.1, Or.inl hz.2⟩
  have hF : c8 P2 F (Z ∪ O) := lW ▸ eKm
  have hZO : Z ∩ O = bZ := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hZF h.1, h.2⟩⟩
  obtain ⟨x, y, hxy, d30⟩ := hZ.brT
  obtain ⟨O', hO', oL, hinter⟩ := hF.bG2
    (d30 ▸ hZ) subset_union_left hxy
  have bnl : O' = O := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzZ : z ∈ Z
      · exact (hZO.symm.subset (d30.symm.subset (hinter.subset ⟨hzZ, hz⟩))).2
      · exact (oL.subset (Or.inr hz)).resolve_left hzZ
    · intro z hz
      by_cases hzZ : z ∈ Z
      · exact hO'.1 (d30.subset (hZO.subset ⟨hzZ, hz⟩))
      · exact (oL.symm.subset (Or.inr hz)).resolve_left hzZ
  exact ⟨hF, by simpa only [bnl, ← d30] using hO'⟩
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "A2" => m9 8 1
variable {E F : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qc F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
def bNA {A : Set E} (a : A2 ≃ₜ A) (u : ℝ) : Set E :=
  (fun p : A2 ↦ (a p : E)) '' {p | depth 8 (p : P2) = u}
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem dYX {A : Set E} (a : A2 ≃ₜ A) (u : ℝ) :
    bNA a u ⊆ A := by
  rintro z ⟨p, _, rfl⟩
  exact (a p).property
omit [Qd ℝ E] [FiniteDimensional ℝ E] in
theorem fvm {A : Set E} (a : A2 ≃ₜ A) (u : ℝ) (p : A2) :
    (a p : E) ∈ bNA a u ↔ depth 8 (p : P2) = u := by
  constructor
  · rintro ⟨q, hq, heq⟩
    exact a.injective (Subtype.ext heq) ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩
theorem q3c {L : SimplicialComplex ℝ E} {R A : Set F}
    (HB : L.space ≃ₜ frontier R) (hHB : HB.f8)
    (a : A2 ≃ₜ A) (ha : a.f8) (hA : A ⊆ frontier R) :
    ∃ (S : Set E) (b : A2 ≃ₜ S), S ⊆ L.space ∧ b.f8 ∧
      ∀ p : A2, (b p : E) = HB.symm ⟨a p, hA (a p).property⟩ := by
  obtain ⟨g, hg, hgv⟩ := hHB.symm
  obtain ⟨f, hf, hfv⟩ := ha
  have aEP : MapsTo f A2 (frontier R) := by
    intro p hp
    rw [← hfv ⟨p, hp⟩]
    exact hA (a ⟨p, hp⟩).property
  have hk := hg.comp hf aEP
  have hgi : InjOn g (frontier R) := by
    intro x hx y hy heq
    have hh : HB.symm ⟨x, hx⟩ = HB.symm ⟨y, hy⟩ :=
      Subtype.ext ((hgv ⟨x, hx⟩).trans (heq.trans (hgv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (HB.symm.injective hh)
  have hfi : InjOn f A2 := by
    intro x hx y hy heq
    have hh : a ⟨x, hx⟩ = a ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (heq.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (a.injective hh)
  obtain ⟨b, hb, atC⟩ := hk.akI (hgi.comp hfi aEP)
  have hval (p : A2) : (b p : E) = HB.symm ⟨a p, hA (a p).property⟩ := by
    rw [atC]
    change g (f p) = _
    rw [← hfv p]
    exact (hgv ⟨a p, hA (a p).property⟩).symm
  refine ⟨_, b, ?_, hb, hval⟩
  intro z hz
  obtain ⟨p, hp⟩ := b.surjective ⟨z, hz⟩
  have heq : (b p : E) = z := congrArg Subtype.val hp
  rw [← heq, hval]
  exact (HB.symm ⟨a p, hA (a p).property⟩).property
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aa8m
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (J : Set E) (m : E) (a : Bool → E)
    (hne : ∀ b, m ≠ a b)
    (hball : ∀ b, c8 ℝ (segment ℝ m (a b)) {m, a b})
    (hunion : segment ℝ m (a false) ∪ segment ℝ m (a true) = J)
    (hinter : segment ℝ m (a false) ∩ segment ℝ m (a true) = {m}) :
    ∃ (G : alP 0 ≃ₜ J)
      (r : ∀ b, afy 0 b ≃ₜ segment ℝ m (a b)),
      G.f8 ∧ (∀ b, (r b).f8) ∧
      (∀ b (x : afy 0 b),
        (G ⟨x, by cases b; exact Or.inl x.property; exact Or.inr x.property⟩ : E) = r b x) ∧
      (∀ b (x : alP 0),
        (x : P2) ∈ afy 0 b ↔ (G x : E) ∈ segment ℝ m (a b)) ∧
      (∀ b (x : afy 0 b), (r b x : E) = m ↔ (x : P2) = (0, 0)) ∧
      (∀ b (x : afy 0 b),
        (r b x : E) = a b ↔ (x : P2) = aoj 0 b) ∧
      (G ⟨(0, 0), Or.inl (left_mem_segment ℝ _ _)⟩ : E) = m := by
  classical
  choose r hr hrm hra using fun b =>
    (fvo 0 b).e0f
      (hball b) (dY1 0 b).symm (hne b)
  have hsrc := q3A 0 false
  have adq (x : afy 0 false) :
      (x : P2) ∈ afy 0 true ↔ (r false x : E) ∈ segment ℝ m (a true) := by
    have hx : (x : P2) ∈ afy 0 true ↔ (x : P2) = (0, 0) := by
      constructor
      · intro h
        exact hsrc.subset ⟨x.property, h⟩
      · intro h
        rw [h]
        exact left_mem_segment ℝ _ _
    have hy : (r false x : E) ∈ segment ℝ m (a true) ↔ (r false x : E) = m := by
      constructor
      · exact fun h => hinter.subset ⟨(r false x).property, h⟩
      · intro h
        rw [h]
        exact left_mem_segment ℝ _ _
    rw [hx, hy, hrm]
  have hagree (x : P2) (hx : x ∈ afy 0 false)
      (hy : x ∈ afy 0 true) : (r false ⟨x, hx⟩ : E) = r true ⟨x, hy⟩ := by
    have hzero : x = (0, 0) := hsrc.subset ⟨hx, hy⟩
    exact ((hrm false ⟨x, hx⟩).mpr hzero).trans ((hrm true ⟨x, hy⟩).mpr hzero).symm
  obtain ⟨H, hH, hHf, hHt⟩ := Homeomorph.a8h
    (r false) (r true) (hr false) (hr true) adq hagree
  let G : alP 0 ≃ₜ J := H.trans (Homeomorph.setCongr hunion)
  have hG : G.f8 := by
    obtain ⟨g, hg, hval⟩ := hH
    exact ⟨g, hg, hval⟩
  have aas (b : Bool) (x : afy 0 b) :
      (G ⟨x, by cases b; exact Or.inl x.property; exact Or.inr x.property⟩ : E) = r b x := by
    cases b
    · exact hHf x
    · exact hHt x
  have hmem (b : Bool) (x : alP 0) :
      (x : P2) ∈ afy 0 b ↔ (G x : E) ∈ segment ℝ m (a b) := by
    have hs (y : P2) (hy : y ∈ afy 0 b) : y ∈ alP 0 := by
      cases b
      · exact Or.inl hy
      · exact Or.inr hy
    have ht (y : E) (hy : y ∈ segment ℝ m (a b)) : y ∈ J := by
      rw [← hunion]
      cases b
      · exact Or.inl hy
      · exact Or.inr hy
    exact G.aH0 (r b) hs ht (fun y => Subtype.ext (aas b y)) x
  exact ⟨G, r, hG, hr, aas, hmem, hrm, hra,
    (aas false ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((hrm false ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
theorem aa36
    {EA EM EC F X ι : Type*}
    [Qc EA] [Qd ℝ EA] [FiniteDimensional ℝ EA]
    [Qc EM] [Qd ℝ EM] [FiniteDimensional ℝ EM]
    [Qc EC] [Qd ℝ EC] [FiniteDimensional ℝ EC]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    [Qb X] (e : ι → Qf X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {SA QA WA : Set EA} {SM QM LM RM : Set EM} {SC QC WC : Set EC}
    {aA bA : EA} {aL bL aR bR : EM} {aC bC : EC}
    (hSA : c8 P2 SA QA) (hSM : c8 P2 SM QM)
    (hSC : c8 P2 SC QC)
    (hWA : c8 ℝ WA {aA, bA})
    (hLM : c8 ℝ LM {aL, bL})
    (hRM : c8 ℝ RM {aR, bR})
    (hWC : c8 ℝ WC {aC, bC})
    (cVV : WA ⊆ QA) (fu1 : LM ⊆ QM) (dt8 : RM ⊆ QM) (dIQ : WC ⊆ QC)
    (hdisj : Disjoint LM RM) (c5f : aA ≠ bA) (c2i : aL ≠ bL) (bnf : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pL : I01 ≃ₜ LM) (pR : I01 ≃ₜ RM) (pC : I01 ≃ₜ WC)
    (hpA : pA.f8) (hpL : pL.f8)
    (hpR : pR.f8) (hpC : pC.f8)
    (cpD : (pA i0 : EA) = aA) (cMn : (pA i1 : EA) = bA)
    (dIR : (pL i0 : EM) = aL) (dIS : (pL i1 : EM) = bL)
    (ehz : (pR i0 : EM) = aR) (ehA : (pR i1 : EM) = bR)
    (dIT : (pC i0 : EC) = aC) (czo : (pC i1 : EC) = bC)
    {fA : EA → X} {fM : EM → X} {fC : EC → X} {τ : C3 → X}
    (hfA : e5 e fA SA) (hfM : e5 e fM SM)
    (hfC : e5 e fC SC) (hτ : e5 e τ iG)
    (hA : ∀ t : I01, fA (pA t) = τ (((-1, 1), (t : ℝ)) : C3))
    (hL : ∀ t : I01, fM (pL t) = τ (((-1, -1), (t : ℝ)) : C3))
    (hR : ∀ t : I01, fM (pR t) = τ (((1, -1), (t : ℝ)) : C3))
    (hC : ∀ t : I01, fC (pC t) = τ (((1, 1), (t : ℝ)) : C3))
    (Z : Set X) (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA)
    (hQM : QM = ((SM ∩ fM ⁻¹' Z) ∪ RM) ∪ LM)
    (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (eCT : WA ∩ fA ⁻¹' Z = {aA, bA})
    (fu2 : LM ∩ fM ⁻¹' Z = {aL, bL})
    (fu3 : RM ∩ fM ⁻¹' Z = {aR, bR})
    (eCU : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (d0 : b7V Z τ (1 / 4) 0)
      (d1 : b7V Z τ (1 / 4) 1)
      (J K : Set EM) (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC)) (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
      (a : Path d0.a d1.a) (c : Path d1.c d0.c)
      (gU gV : V2 → X) (RU RV : Path d0.c d0.c),
      Nonempty (dgZ SA SC source
        (fun t ↦ pA t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ strip (1 / 4) true) fC gU) ∧
      Nonempty (c5c SA SM SC source
        (fun t ↦ pA t) (fun t ↦ pL t) (fun t ↦ pR t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ alternate (1 / 4) false) fM (τ ∘ alternate (1 / 4) true) fC gV) ∧
      qA.f8 ∧ qC.f8 ∧ qD.f8 ∧ qB.f8 ∧
      (qA i0 : EA) = aA ∧ (qA i1 : EA) = bA ∧
      (qC i0 : EC) = aC ∧ (qC i1 : EC) = bC ∧
      (qD i0 : EM) = aL ∧ (qB i1 : EM) = bL ∧
      Disjoint J K ∧ J ∪ K = SM ∩ fM ⁻¹' Z ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      e5 e gU D ∧ e5 e gV D ∧
      gU '' D = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      gV '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, gU x ∈ Z ↔ x ∈ Q) ∧ (∀ x ∈ D, gV x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (RU t : X) = gU (acZ t)) ∧
      (∀ t : I01, (RV t : X) = gV (acZ t)) ∧
      RU.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c) ∧
      ((∃ (d : Path d0.l d0.r) (β : Path d1.r d1.l),
        (qD i1 : EM) = aR ∧ (qB i0 : EM) = bR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        RV.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
          d1.L.symm).trans β.symm).trans d1.R).trans c)) ∨
      (∃ (d : Path d0.l d1.r) (β : Path d0.r d1.l),
        (qD i1 : EM) = bR ∧ (qB i0 : EM) = aR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        RV.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a.symm).trans
          d0.L.symm).trans d).trans d1.R).trans c))) := by
  obtain ⟨d0, d1, J, K, qA, qC, qD, qB, a, c, gV, RV, khS,
      hqA, hqC, hqD, hqB, c5g, c5h, dg1, cQk, dg2, dg3,
      hJK, aa37, axv, azf, hgV, mQO, gTV, hRV, hcases⟩ :=
    aa38
      e lV hSA hSM hSC hWA hLM hRM hWC
      cVV fu1 dt8 dIQ hdisj c5f c2i bnf pA pL pR pC hpA hpL hpR hpC
      cpD cMn dIR dIS ehz ehA dIT czo hfA hfM hfC hτ hA hL hR hC
      Z hτZ hQA hQM hQC eCT fu2 fu3 eCU
  obtain ⟨u0, u1, qAU, qCU, aU, cU, gU, RU, khT,
      _, _, aa4b, aa4c, aa4d, aa4e, aa4f, aa4g,
      hgU, mQP, fCY, hRU, mQQ⟩ :=
    aa4h e lV hSA hSC hWA hWC
      cVV dIQ c5f bnf pA pC hpA hpC cpD cMn dIT czo
      hfA hfC hτ hA hC Z hτZ hQA hQC eCT eCU
  have hu0 : u0 = d0 := u0.eq d0
  have hu1 : u1 = d1 := u1.eq d1
  subst u0 u1
  have ha : aU.Homotopic a := e2t
    qAU qA aa4b aa4c c5g c5h fA (hfA.continuousOn.mono inter_subset_left)
    (fun _ hx ↦ hx.2) aU a aa4f axv
  have hc : cU.Homotopic c := by
    have h := e2t
      qCU qC aa4d aa4e dg1 cQk fC (hfC.continuousOn.mono inter_subset_left)
      (fun _ hx ↦ hx.2) cU.symm c.symm aa4g azf
    simpa only [Path.symm_symm] using h.symm₂
  have hhom := (((Path.Homotopic.refl d0.U.symm).hcomp ha).hcomp
    (Path.Homotopic.refl d1.U)).hcomp hc
  exact ⟨d0, d1, J, K, qA, qC, qD, qB, a, c, gU, gV, RU, RV, khT, khS,
    hqA, hqC, hqD, hqB, c5g, c5h, dg1, cQk, dg2, dg3,
    hJK, aa37, axv, azf, hgU, hgV, mQP, mQO, fCY, gTV,
    hRU, hRV, mQQ.trans hhom, hcases⟩
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [Qc U] [Qd ℝ U]
  [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G]
  [Qr G] [Qb M]
  {e : ι → Qf M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.aa3v (st : Stage e S f r C)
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
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qf st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [Qb Y]
      [T2Space Y] [Qq Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    (c : A.lJ.pZ.ConnectedComponent)
    {n : ℕ} (P : Polygon G (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P)
    (hPA : P.boundary ℝ ⊆ (A.abX c).space) :
    ∃ b d : Set G, c8 (ℝ × ℝ) b (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) d (P.boundary ℝ) ∧
      b ∪ d = (A.abX c).space ∧ b ∩ d = P.boundary ℝ := by
  classical
  have fq (x : G) (hx : x ∈ K.space) :
      (g x : st.Carrier) ∈ frontier N ↔ x ∈ A.space := by
    rw [hAs]
    exact PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨x, hx⟩
  obtain ⟨hpure, _, _⟩ := PoincareMT.aY.dtL
    K A hK hAK hN.frontier_subset J g hg fq ac6
  obtain ⟨L, hL⟩ := st.aa3y hN hDN hNR hu hfu a H ha
    K hK A hAK kL J F g hJF hg hAs ac6 yP c
  exact (A.abX c).aa3z
    (A.ehs c hpure) L hL P hP hinj hPA
end Geometry.aaU
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem ablM
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (dZz : (g p : X) ∈ frontier R) :
    let V := K.m6 {(p : E)}
    let D := (M reg).m6 {(p : E)}
    let Lp := (V.link p).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let rad := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0) (a : Fin 2 → Bool → E),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.f8 ∧ theta.symm.f8 ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g p)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g p)) j)) ∧
      c8 ℝ Z bZ ∧
      (∀ (i : Fin 2) (sign : Bool),
        let F := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
          if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := {z | z ∈ F ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
        c8 P2 F (Z ∪ O) ∧ c8 ℝ O bZ) ∧
      (∀ (i : Fin 2) (sign : Bool),
        a i sign ≠ (p : E) ∧ c8 ℝ (rad i sign) {(p : E), a i sign} ∧
        rad i sign ∩ Lp = {a i sign} ∧
        B (g (a i sign)) i.castSucc = 0 ∧
        if sign then 0 < B (g (a i sign)) i.rev.castSucc
          else B (g (a i sign)) i.rev.castSucc < 0) ∧
      (∀ i, rad i false ∩ rad i true = {(p : E)}) ∧
      (∀ (eps delta : Bool), rad 0 eps ∩ rad 1 delta = {(p : E)}) ∧
      (∀ signs : Fin 2 → Bool,
        let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
        let O := foot signs ∩ Lp
        c8 P2 (foot signs) (O ∪ U) ∧
        c8 ℝ U {a 0 (signs 1), a 1 (signs 0)} ∧
        c8 ℝ O {a 0 (signs 1), a 1 (signs 0)} ∧
        U ∩ O = {a 0 (signs 1), a 1 (signs 0)} ∧
        ∀ i, foot signs ∩ (M (sheet i)).space = rad i (signs i.rev)) ∧
      (⋃ signs : Fin 2 → Bool, foot signs) = V.space ∩ (M fr).space ∧
      ∃ G : oN ≃ₜ ↥(V.space ∩ (M fr).space), G.f8 ∧
        ∃ (quarter : ∀ eps delta : Bool, ahI eps delta ≃ₜ foot ![eps, delta])
          (radius : ∀ i sign, afy i sign ≃ₜ rad i sign),
          (∀ eps delta, (quarter eps delta).f8) ∧
          (∀ i sign, (radius i sign).f8) ∧
          (∀ eps delta (x : ahI eps delta),
            (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
              quarter eps delta x) ∧
          (∀ i sign (x : afy i sign),
            (G ⟨x, axu i sign x.property⟩ : E) = radius i sign x) ∧
          (∀ eps delta (x : oN),
            (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ foot ![eps, delta]) ∧
          (∀ i sign (x : oN),
            (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign) ∧
          (∀ i sign (x : afy i sign),
            (radius i sign x : E) = (p : E) ↔ (x : P2) = (0, 0)) ∧
          (∀ i sign (x : afy i sign),
            (radius i sign x : E) = a i sign ↔ (x : P2) = aoj i sign) ∧
          ∀ eps delta (x : ahI eps delta),
            (x : P2) ∈ bU5 eps delta ↔
              (quarter eps delta x : E) ∈ foot ![eps, delta] ∩ Lp := by
  classical
  let V := K.m6 {(p : E)}
  let Lp := (V.link p).space
  let rad := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
  let Q := fun eps delta : Bool => foot ![eps, delta]
  obtain ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, hrad, atY, mD, bnG, hcover⟩ :=
    abm4 hAC hAR S K H g hg abw M hMK reg fr arc
      sheet hreg hfr afn aer p B hsource n8 mJ blK wD dZz
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have aJo : (p : E) ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(p : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hvt⟩ := K.bHa hpK hv
    exact hsource ((K.jZ p).convexHull_subset_space ht (hvt hzv))
  obtain ⟨kF, cW⟩ := wD.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource aJo)) dZz)
  have cD6 (i : Fin 2) {z : E} (hzV : z ∈ V.space) (e3y : z ∈ (M fr).space) :
      z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0 := by
    have hz2 := (cW (g z) (hVB hzV)).mp ((hfr z (hVK hzV)).mp e3y)
    have hzR : (g z : X) ∈ R := (kF (g z) (hVB hzV)).mpr (by rw [hz2])
    rw [aer i z (hVK hzV), blK i (g z) (hVB hzV)]
    exact and_iff_right hzR
  have c3d (eps delta : Bool) (z : E) : z ∈ Q eps delta ↔
      z ∈ V.space ∧ z ∈ (M fr).space ∧
      (if eps then 0 ≤ B (g z) 0 else B (g z) 0 ≤ 0) ∧
      (if delta then 0 ≤ B (g z) 1 else B (g z) 1 ≤ 0) := by
    constructor
    · intro hz
      exact ⟨hz.1, hz.2.1, hz.2.2 0, hz.2.2 1⟩
    · rintro ⟨hzV, hzF, h0, h1⟩
      refine ⟨hzV, hzF, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have gaR (eps delta : Bool) : Q eps delta ∩ (M (sheet 0)).space = rad 0 delta :=
    (bnG ![eps, delta]).2.2.2.2 0
  have gaS (eps delta : Bool) : Q eps delta ∩ (M (sheet 1)).space = rad 1 eps :=
    (bnG ![eps, delta]).2.2.2.2 1
  have mZf (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hz => ((gaR eps delta).superset hz).1
  have rb5 (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hz => ((gaS eps delta).superset hz).1
  have hpQ (eps delta : Bool) : (p : E) ∈ Q eps delta :=
    mZf eps delta ((hrad 0 delta).2.1.1 (by simp))
  have hzero (sign : Bool) (x : ℝ)
      (h : if sign then 0 ≤ x else x ≤ 0)
      (hn : if !sign then 0 ≤ x else x ≤ 0) : x = 0 := by
    cases sign <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hn <;>
      exact le_antisymm (by assumption) (by assumption)
  have aDG (eps delta : Bool) :
      Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
      Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
      Q eps delta ∩ Q (!eps) (!delta) = {(p : E)} := by
    refine ⟨?_, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, hz'⟩
        apply (gaS eps delta).subset
        refine ⟨hz, (cD6 1 hz.1 hz.2.1).mpr ?_⟩
        exact hzero delta _ ((c3d eps delta z).mp hz).2.2.2
          ((c3d eps (!delta) z).mp hz').2.2.2
      · intro hz
        exact ⟨rb5 eps delta hz, rb5 eps (!delta) hz⟩
    · ext z
      constructor
      · rintro ⟨hz, hz'⟩
        apply (gaR eps delta).subset
        refine ⟨hz, (cD6 0 hz.1 hz.2.1).mpr ?_⟩
        exact hzero eps _ ((c3d eps delta z).mp hz).2.2.1
          ((c3d (!eps) delta z).mp hz').2.2.1
      · intro hz
        exact ⟨mZf eps delta hz, mZf (!eps) delta hz⟩
    · ext z
      constructor
      · rintro ⟨hz, hz'⟩
        have h0 := hzero eps _ ((c3d eps delta z).mp hz).2.2.1
          ((c3d (!eps) (!delta) z).mp hz').2.2.1
        have h1 := hzero delta _ ((c3d eps delta z).mp hz).2.2.2
          ((c3d (!eps) (!delta) z).mp hz').2.2.2
        exact (mD delta eps).subset
          ⟨(gaR eps delta).subset ⟨hz, (cD6 0 hz.1 hz.2.1).mpr h0⟩,
            (gaS eps delta).subset ⟨hz, (cD6 1 hz.1 hz.2.1).mpr h1⟩⟩
      · rintro rfl
        exact ⟨hpQ eps delta, hpQ (!eps) (!delta)⟩
  have fLU : (⋃ eps, ⋃ delta, Q eps delta) = V.space ∩ (M fr).space := by
    ext z
    constructor
    · intro hz
      obtain ⟨eps, delta, hz⟩ := mem_iUnion.mp hz |>.imp fun _ h => mem_iUnion.mp h
      exact hcover.subset (mem_iUnion.mpr ⟨![eps, delta], hz⟩)
    · intro hz
      obtain ⟨signs, hs⟩ := mem_iUnion.mp (hcover.superset hz)
      refine mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, ?_⟩⟩
      have he : ![signs 0, signs 1] = signs := by ext i; fin_cases i <;> rfl
      simpa only [Q, he] using hs
  have eh1 := abl4 (p : E) a rad Q Lp
    (V.space ∩ (M fr).space) (fun i sign => (hrad i sign).2.1)
    (fun i sign => (hrad i sign).1)
    (fun eps delta => ⟨(bnG ![eps, delta]).1, (bnG ![eps, delta]).2.2.1,
      (bnG ![eps, delta]).2.2.2.1, mD delta eps⟩) aDG fLU
  exact ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, hrad, atY, mD, bnG, hcover, eh1⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
def aCH (keep sign : Bool) : Bool := if keep then sign else !sign
@[simp] theorem gVL (keep sign : Bool) :
    aCH keep (aCH keep sign) = sign := by
  cases keep <;> cases sign <;> rfl
noncomputable def bcX (eta : Fin 2 → Bool) : P2 ≃L[ℝ] P2 :=
  ((LinearEquiv.smulOfNeZero ℝ ℝ (if eta 0 then 1 else -1)
      (by split <;> norm_num)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (if eta 1 then 1 else -1)
      (by split <;> norm_num))).toContinuousLinearEquiv
theorem egb (eta : Fin 2 → Bool) (x : P2) :
    bcX eta x =
      ((if eta 0 then 1 else -1) * x.1, (if eta 1 then 1 else -1) * x.2) := rfl
@[simp] theorem e0i (eta : Fin 2 → Bool) :
    bcX eta (0, 0) = (0, 0) := by
  simp [egb]
@[simp] theorem mYM (eta : Fin 2 → Bool) (i : Fin 2)
    (sign : Bool) :
    bcX eta (aoj i sign) =
      aoj i (aCH (eta i.rev) sign) := by
  fin_cases i <;> cases h0 : eta 0 <;> cases h1 : eta 1 <;> cases sign <;>
    norm_num [egb, aoj, aCH,
      Fin.rev, Fin.last, h0, h1]
theorem abne (eta : Fin 2 → Bool) (x : P2) :
    bcX eta (bcX eta x) = x := by
  cases h0 : eta 0 <;> cases h1 : eta 1 <;>
    simp [egb, h0, h1]
theorem abng (eta : Fin 2 → Bool) (i : Fin 2) (sign : Bool) :
    bcX eta '' afy i sign =
      afy i (aCH (eta i.rev) sign) := by
  have h := image_segment ℝ ((bcX eta).toLinearMap.toAffineMap) (0, 0)
    (aoj i sign)
  change bcX eta '' segment ℝ (0, 0) (aoj i sign) =
    segment ℝ (bcX eta (0, 0))
      (bcX eta (aoj i sign)) at h
  simpa only [afy, e0i, mYM] using h
theorem abnh (eta : Fin 2 → Bool) (eps delta : Bool) :
    bcX eta '' ahI eps delta =
      ahI (aCH (eta 0) eps) (aCH (eta 1) delta) := by
  rw [ahI, show (bcX eta : P2 → P2) =
    (bcX eta).toLinearMap from rfl,
    LinearMap.image_convexHull, ← range_comp]
  unfold ahI
  congr 1
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_def, mYM, Fin.rev, Fin.last]
theorem mYu (eta : Fin 2 → Bool) (eps delta : Bool) (x : P2) :
    bcX eta x ∈
      ahI (aCH (eta 0) eps) (aCH (eta 1) delta) ↔
        x ∈ ahI eps delta := by
  rw [← abnh]
  exact (bcX eta).injective.mem_set_image
theorem mYR (eta : Fin 2 → Bool) (i : Fin 2)
    (sign : Bool) (x : P2) :
    bcX eta x ∈ afy i (aCH (eta i.rev) sign) ↔
      x ∈ afy i sign := by
  rw [← abng]
  exact (bcX eta).injective.mem_set_image
theorem abni (eta : Fin 2 → Bool) (x : P2) :
    x ∈ oN ↔ bcX eta x ∈ oN := by
  have hf (x : P2) (hx : x ∈ oN) :
      bcX eta x ∈ oN := by
    obtain ⟨eps, delta, hx⟩ := by simpa only [oN, mem_iUnion] using hx
    exact mem_iUnion.mpr ⟨aCH (eta 0) eps, mem_iUnion.mpr
      ⟨aCH (eta 1) delta, (mYu eta eps delta x).mpr hx⟩⟩
  exact ⟨hf x, fun hx => by simpa only [abne] using hf _ hx⟩
noncomputable def azU (eta : Fin 2 → Bool) :
    oN ≃ₜ oN :=
  (bcX eta).toHomeomorph.subtype (abni eta)
theorem mX4
    {E : Type*} [Qc E] [Qd ℝ E]
    {s : Set E} {G : oN ≃ₜ s} (hG : G.f8) (eta : Fin 2 → Bool) :
    (azU eta).f8 := by
  obtain ⟨f, ⟨K, hK, oD, _⟩, _⟩ := hG
  exact ⟨bcX eta, ⟨K, hK, oD,
    K.wY (bcX eta).toContinuousLinearMap.toContinuousAffineMap⟩,
      fun _ => rfl⟩
theorem kkW
    {E : Type*} [Qc E] [Qd ℝ E]
    {s : Set E} {G : oN ≃ₜ s} (hG : G.f8) (eta : Fin 2 → Bool) :
    ((azU eta).trans G).f8 :=
  (mX4 hG eta).trans hG
theorem rbg
    {E : Type*} [Qb E] {s : Set E}
    (G : oN ≃ₜ s) (Q : Bool → Bool → Set E)
    (hQ : ∀ eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ Q eps delta)
    (eta : Fin 2 → Bool) (eps delta : Bool) (x : oN) :
    (x : P2) ∈ ahI eps delta ↔
      ((azU eta).trans G x : E) ∈
        Q (aCH (eta 0) eps) (aCH (eta 1) delta) :=
  (mYu eta eps delta x).symm.trans
    (hQ _ _ (azU eta x))
theorem abnj
    {E : Type*} [Qb E] {s : Set E}
    (G : oN ≃ₜ s) (rad : Fin 2 → Bool → Set E)
    (e20 : ∀ i sign (x : oN),
      (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign)
    (eta : Fin 2 → Bool) (i : Fin 2) (sign : Bool) (x : oN) :
    (x : P2) ∈ afy i sign ↔
      ((azU eta).trans G x : E) ∈
        rad i (aCH (eta i.rev) sign) :=
  (mYR eta i sign x).symm.trans
    (e20 _ _ (azU eta x))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem iTg
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {s Q : Set E} (G : oN ≃ₜ s) (hG : G.f8)
    (eps delta : Bool) (hQ : Q ⊆ s)
    (hmem : ∀ x : oN,
      (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ Q) :
    ∃ e : ahI eps delta ≃ₜ Q, e.f8 ∧
      ∀ x, (e x : E) =
        G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ := by
  have hsrc : ahI eps delta ⊆ oN :=
    fun _ hx => mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩
  let e := G.aqz hsrc hQ hmem
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    bgr eps delta
  exact ⟨e, hG.aqz hsrc hQ hmem K hK hKs, fun _ => rfl⟩
noncomputable def mYO (eps delta : Bool) (t : ℝ) :
    ↥(ahI eps delta ×ˢ {t}) ≃ₜ ahI eps delta :=
  (Homeomorph.Set.prod _ _).trans (Homeomorph.prodUnique _ _)
theorem rbb (eps delta : Bool) (t : ℝ) :
    (mYO eps delta t).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (bgr eps delta).prod_singleton t
  exact ⟨Prod.fst, ⟨K, hK, hKs,
    K.wY (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap⟩,
      fun _ => rfl⟩
theorem ablT
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) (α β : ℝ) {F0 F1 Z : Set E}
    (f0 : ↥(afy 0 delta ×ˢ Icc α β) ≃ₜ F0)
    (f1 : ↥(afy 1 eps ×ˢ Icc α β) ≃ₜ F1)
    (hf0 : f0.f8) (hf1 : f1.f8)
    (hinter : F0 ∩ F1 = Z) (z : Icc α β → E)
    (mJ : ∀ x : ↥(afy 0 delta ×ˢ Icc α β),
      (x : P2 × ℝ).1 = (0, 0) ↔ (f0 x : E) ∈ Z)
    (hz0 : ∀ t : Icc α β,
      (f0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t)
    (hz1 : ∀ t : Icc α β,
      (f1 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t) :
    ∃ f : ↥(bQ9 eps delta ×ˢ Icc α β) ≃ₜ ↥(F0 ∪ F1),
      f.f8 ∧
      (∀ x : ↥(afy 0 delta ×ˢ Icc α β),
        (f ⟨x, Or.inl x.property.1, x.property.2⟩ : E) = f0 x) ∧
      ∀ x : ↥(afy 1 eps ×ˢ Icc α β),
        (f ⟨x, Or.inr x.property.1, x.property.2⟩ : E) = f1 x := by
  have adq (x : ↥(afy 0 delta ×ˢ Icc α β)) :
      (x : P2 × ℝ) ∈ afy 1 eps ×ˢ Icc α β ↔ (f0 x : E) ∈ F1 := by
    have hs : (x : P2 × ℝ).1 ∈ afy 1 eps ↔
        (x : P2 × ℝ).1 = (0, 0) := by
      rw [← mem_singleton_iff, ← gVF eps delta]
      simp only [mem_inter_iff, x.property.1, true_and]
    have ht : (f0 x : E) ∈ F1 ↔ (f0 x : E) ∈ Z := by
      rw [← hinter]
      simp only [mem_inter_iff, (f0 x).property, true_and]
    simpa only [mem_prod, x.property.2, and_true] using hs.trans ((mJ x).trans ht.symm)
  have hagree (x : P2 × ℝ) (hx0 : x ∈ afy 0 delta ×ˢ Icc α β)
      (hx1 : x ∈ afy 1 eps ×ˢ Icc α β) :
      (f0 ⟨x, hx0⟩ : E) = f1 ⟨x, hx1⟩ := by
    have hx : x.1 = (0, 0) :=
      (gVF eps delta).subset ⟨hx0.1, hx1.1⟩
    have heq : x = ((0, 0), x.2) := Prod.ext hx rfl
    have he0 : (⟨x, hx0⟩ : ↥(afy 0 delta ×ˢ Icc α β)) =
        ⟨((0, 0), x.2), left_mem_segment ℝ _ _, hx0.2⟩ := Subtype.ext heq
    have he1 : (⟨x, hx1⟩ : ↥(afy 1 eps ×ˢ Icc α β)) =
        ⟨((0, 0), x.2), left_mem_segment ℝ _ _, hx0.2⟩ := Subtype.ext heq
    rw [he0, he1]
    exact (hz0 ⟨x.2, hx0.2⟩).trans (hz1 ⟨x.2, hx0.2⟩).symm
  obtain ⟨f, hf, aYq, aWN⟩ :=
    Homeomorph.a8h f0 f1 hf0 hf1 adq hagree
  have hsource : (afy 0 delta ×ˢ Icc α β) ∪
      (afy 1 eps ×ˢ Icc α β) = bQ9 eps delta ×ˢ Icc α β := by
    ext x
    simp only [bQ9, mem_union, mem_prod]
    tauto
  let f' := (Homeomorph.setCongr hsource.symm).trans f
  exact ⟨f', hf.setCongr hsource rfl, aYq, aWN⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem abnU
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin 2) (sign : Bool) (α β : ℝ) (hαβ : α < β)
    {F Axis Outer : Set E} (D : Bool → Set E) (A C : Bool → E)
    (hF : c8 (ℝ × ℝ) F (Axis ∪ Outer))
    (aIK : c8 ℝ Axis {A false, A true})
    (hOuter : c8 ℝ Outer {A false, A true})
    (aDG : Axis ∩ Outer = {A false, A true})
    (hD : ∀ j, c8 ℝ (D j) {A j, C j})
    (hDO : ∀ j, D j ⊆ Outer)
    (hA : A false ≠ A true) (hAC : ∀ j, A j ≠ C j)
    (bc2 : Disjoint (D false) (D true))
    (z : Icc α β ≃ₜ Axis) (hz : z.f8)
    (abnV : ({(z ⟨α, le_rfl, hαβ.le⟩ : E), (z ⟨β, hαβ.le, le_rfl⟩ : E)} : Set E) =
      {A false, A true})
    (e : ∀ j, afy i sign ≃ₜ D j)
    (he : ∀ j, (e j).f8)
    (hea : ∀ j, (e j ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = A j)
    (hec : ∀ j, (e j ⟨aoj i sign, right_mem_segment ℝ _ _⟩ : E) = C j) :
    ∃ (a06 : Bool) (H : ↥(afy i sign ×ˢ Icc α β) ≃ₜ F),
      let index := fun j : Bool => if a06 then !j else j
      H.f8 ∧
      (∀ j, (z ⟨if j then β else α, by cases j <;> simp [hαβ.le]⟩ : E) = A (index j)) ∧
      (∀ t : Icc α β,
        (H ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t) ∧
      (∀ j (x : afy i sign),
        (H ⟨(x, if j then β else α), x.property,
          by cases j <;> simp [hαβ.le]⟩ : E) = e (index j) x) ∧
      (∀ x : ↥(afy i sign ×ˢ Icc α β),
        (x : (ℝ × ℝ) × ℝ) ∈ cpF α β ↔ (H x : E) ∈ Axis) ∧
      (∀ x : ↥(afy i sign ×ˢ Icc α β),
        (x : (ℝ × ℝ) × ℝ) ∈ dJe i sign α β ↔ (H x : E) ∈ Outer) ∧
      ∀ j (x : ↥(afy i sign ×ˢ Icc α β)),
        (x : (ℝ × ℝ) × ℝ) ∈ afy i sign ×ˢ {if j then β else α} ↔
          (H x : E) ∈ D (index j) := by
  rcases pair_eq_pair_iff.mp abnV with e3B | e3B
  · obtain ⟨H, hH, gaL, gaM, cV8, dJd, f9p⟩ :=
      iSl i sign α β hαβ D A C hF aIK hOuter aDG
        hD hDO hA hAC bc2 z hz e3B.1 e3B.2 e he hea hec
    refine ⟨false, H, hH, ?_, gaL, gaM, cV8, dJd, f9p⟩
    intro j
    cases j
    · exact e3B.1
    · exact e3B.2
  · have abnW : c8 ℝ Axis {A true, A false} := by
      simpa only [pair_comm] using aIK
    have abnX : c8 ℝ Outer {A true, A false} := by
      simpa only [pair_comm] using hOuter
    have iVx : Axis ∩ Outer = {A true, A false} := by
      simpa only [pair_comm] using aDG
    obtain ⟨H, hH, gaL, gaM, cV8, dJd, f9p⟩ :=
      iSl i sign α β hαβ (fun j => D (!j))
        (fun j => A (!j)) (fun j => C (!j)) hF abnW abnX iVx
        (fun j => hD (!j)) (fun j => hDO (!j)) hA.symm (fun j => hAC (!j)) bc2.symm
        z hz e3B.1 e3B.2 (fun j => e (!j)) (fun j => he (!j))
        (fun j => hea (!j)) (fun j => hec (!j))
    refine ⟨true, H, hH, ?_, gaL, gaM, cV8, dJd, f9p⟩
    intro j
    cases j
    · exact e3B.1
    · exact e3B.2
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aa9x (s0 s1 : Bool) (t : ℝ) (s : unitInterval) :
    aBL s0 s1 ((-1 + 2 * (s : ℝ), 1 - 2 * (s : ℝ)), t) =
      ((bYX s0 s, bYX s0 s), t) ∧
    aBL s0 s1 ((1 - 2 * (s : ℝ), 1 - 2 * (s : ℝ)), t) =
      ((bYX s1 s, -bYX s1 s), t) := by
  cases s0 <;> cases s1 <;> constructor <;>
    ext <;> simp [aBL, bYX, adl] <;> ring
theorem aa9y
    {E X : Type*} [Qb E]
    (f : E → X) (c0 c1 : P2 → E) (τ : C3 → X)
    (hc0 : ContinuousOn c0 source) (hc1 : ContinuousOn c1 source)
    (h0 : ∀ p ∈ source, f (c0 p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c1 p) = τ ((p.2, -p.2), p.1))
    (s0 s1 : Bool) (t s : unitInterval) :
    f (bU4 c0 hc0 t s0 s) =
      (τ ∘ aBL s0 s1) ((-1 + 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ)) ∧
    f (bU4 c1 hc1 t s1 s) =
      (τ ∘ aBL s0 s1) ((1 - 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ)) := by
  obtain ⟨hAR, hCL⟩ := aa9x s0 s1 (t : ℝ) s
  dsimp only [Function.comp_apply]
  rw [hAR, hCL, q4c, q4c]
  exact ⟨h0 _ ⟨t.property, fvt s0 s⟩,
    h1 _ ⟨t.property, fvt s1 s⟩⟩
theorem q31
    {E X : Type*} [Qb E] [Qb X] {wS : Set X}
    (f : E → X) (c0 c1 : P2 → E) (τ : C3 → X)
    (hc0 : ContinuousOn c0 source) (hc1 : ContinuousOn c1 source)
    (h0 : ∀ p ∈ source, f (c0 p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c1 p) = τ ((p.2, -p.2), p.1))
    (s0 s1 : Bool) {b : ℝ} (t : unitInterval)
    (d : b7V wS (τ ∘ aBL s0 s1) b t)
    (D : fvr d) (s : unitInterval) :
    (D.AR s : X) = f (bU4 c0 hc0 t s0 s) ∧
      (D.CL s : X) = f (bU4 c1 hc1 t s1 s) := by
  obtain ⟨hAR, hCL⟩ := aa9y f c0 c1 τ hc0 hc1 h0 h1 s0 s1 t s
  exact ⟨(D.q4k s).trans hAR.symm, (D.q4l s).trans hCL.symm⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
theorem aa84
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {S Q : Set E} (hS : c8 P2 S Q) (c : Bool → P2 → E)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {wS : Set X} (f : E → X) (hf : ContinuousOn f S) (aZ8 : MapsTo f Q wS)
    (τ : C3 → X) (hτ : ContinuousOn τ iG)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    (egn : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (e0N : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    {b : ℝ} (hb : b < 1) :
    ∃ (A M C L R : Set E) (s0 s1 : Bool) (u v : E),
      let τ' := τ ∘ aBL s0 s1
      let a0 := c false (0, adl (!s0))
      let a1 := c false (1, adl (!s0))
      let mS5 := c false (0, adl s0)
      let mS6 := c false (1, adl s0)
      let q36 := c true (0, adl s1)
      let q37 := c true (1, adl s1)
      let c0 := c true (0, adl (!s1))
      let c1 := c true (1, adl (!s1))
      let WA := c false '' arm (adl (!s0))
      let WL := c false '' arm (adl s0)
      let WR := c true '' arm (adl s1)
      let WC := c true '' arm (adl (!s1))
      ∃ (pA : cV2 wS f (A ∩ Q) a0 a1)
        (pC : cV2 wS f (C ∩ Q) c1 c0)
        (pL : cV2 wS f L mS5 u)
        (pR : cV2 wS f R v mS6)
        (E0 : b7V wS τ' b 0)
        (E1 : b7V wS τ' b 1),
        c8 P2 A ((A ∩ Q) ∪ WA) ∧
        c8 P2 M (((M ∩ Q) ∪ WL) ∪ WR) ∧
        c8 P2 C ((C ∩ Q) ∪ WC) ∧
        Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
        ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
        (c false '' source) ∩ A = WA ∧ (c false '' source) ∩ M = WL ∧
        (c true '' source) ∩ M = WR ∧ (c true '' source) ∩ C = WC ∧
        Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
        c8 ℝ (A ∩ Q) {a0, a1} ∧
        c8 ℝ (C ∩ Q) {c0, c1} ∧ u ≠ v ∧
        c8 ℝ L {mS5, u} ∧ c8 ℝ R {v, mS6} ∧
        Disjoint L R ∧ L ∪ R = M ∩ Q ∧
        L ∩ WL = {mS5} ∧ R ∩ WL = {mS6} ∧ L ∩ WR = {u} ∧ R ∩ WR = {v} ∧
        (((u = q36 ∧ v = q37) ∧
          ∃ (a : Path E0.a E1.a) (β : Path E1.r E1.l)
            (γ : Path E1.c E0.c) (d : Path E0.l E0.r),
            (∀ t : I01, (a t : X) = f (pA.chart t)) ∧
            (∀ t : I01, (β t : X) = f (pR.chart (unitInterval.symm t))) ∧
            (∀ t : I01, (γ t : X) = f (pC.chart t)) ∧
            (∀ t : I01, (d t : X) = f (pL.chart (unitInterval.symm t))) ∧
            ∀ (base : wS) (p : Path base E0.z) (q : Path base E1.z),
              let iSr := awt (p.trans E0.ra) (q.trans E1.ra) a
              let mS7 := awt (q.trans E1.rr) (q.trans E1.rl) β
              let iSs := awt (q.trans E1.rc) (p.trans E0.rc) γ
              let mS8 := awt (p.trans E0.rl) (p.trans E0.rr) d
              awt (p.trans E0.ra) (p.trans E0.ra)
                  (((a.trans E1.U).trans γ).trans E0.U.symm) = iSr * iSs ∧
                awt (p.trans E0.ra) (p.trans E0.ra)
                  (((((((a.trans E1.L.symm).trans β.symm).trans E1.R).trans γ).trans
                    E0.R.symm).trans d.symm).trans E0.L) =
                    iSr * mS7⁻¹ * iSs * mS8⁻¹) ∨
         ((u = q37 ∧ v = q36) ∧
          ∃ (a : Path E1.a E0.a) (β : Path E0.r E1.l)
            (γ : Path E1.c E0.c) (d : Path E0.l E1.r),
            (∀ t : I01, (a t : X) = f (pA.chart (unitInterval.symm t))) ∧
            (∀ t : I01, (β t : X) = f (pL.chart t)) ∧
            (∀ t : I01, (γ t : X) = f (pC.chart t)) ∧
            (∀ t : I01, (d t : X) = f (pR.chart t)) ∧
            ∀ (base : wS) (p : Path base E0.z) (q : Path base E1.z),
              let iSr := awt (q.trans E1.ra) (p.trans E0.ra) a
              let mS7 := awt (p.trans E0.rr) (q.trans E1.rl) β
              let iSs := awt (q.trans E1.rc) (p.trans E0.rc) γ
              let mS8 := awt (p.trans E0.rl) (q.trans E1.rr) d
              awt (q.trans E1.ra) (q.trans E1.ra)
                  (((a.trans E0.U).trans γ.symm).trans E1.U.symm) = iSr * iSs⁻¹ ∧
                awt (q.trans E1.ra) (q.trans E1.ra)
                  (((((((a.trans E0.L.symm).trans d).trans E1.R).trans γ).trans
                    E0.R.symm).trans β).trans E1.L) = iSr * mS8 * iSs * mS7)) := by
  obtain ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, hpair, huv, hL, hR, hLR, dYW, hLW, hRW, hLZ, hRZ⟩ :=
    aa89 hS c apZ hci hcS hcQ hdisj f hf aZ8
  let τ' := τ ∘ aBL s0 s1
  have hτ' : ContinuousOn τ' iG := hτ.comp
    (aBL s0 s1).continuous.continuousOn
    (fun z hz ↦ (brR s0 s1 z).mpr hz)
  have kiR (z : C3) (hz : z ∈ iG) (ht : z.2 = 0 ∨ z.2 = 1) : τ' z ∈ wS := by
    apply bQ4 _ ((brR s0 s1 z).mpr hz)
    simpa only [eCg] using ht
  obtain ⟨E0, E1, aa9a, aa9b⟩ :=
    aa9c τ' hτ' kiR hb
  have aCa (t : I01) := iRH f (c false) (c true)
    τ egn e0N s0 s1 t
  have q38 : pA.initial = E0.a := Subtype.ext
    (pA.gUy.trans ((aCa 0).1.trans E0.fvb.symm))
  have q39 : pA.terminal = E1.a := Subtype.ext
    (pA.gUz.trans ((aCa 1).1.trans E1.fvb.symm))
  have hCc1 : pC.initial = E1.c := Subtype.ext
    (pC.gUy.trans ((aCa 1).2.2.2.trans E1.fvc.symm))
  have hCc0 : pC.terminal = E0.c := Subtype.ext
    (pC.gUz.trans ((aCa 0).2.2.2.trans E0.fvc.symm))
  have q4a : pL.initial = E0.r := Subtype.ext
    (pL.gUy.trans ((aCa 0).2.2.1.trans E0.gUd.symm))
  have q4b : pR.terminal = E1.r := Subtype.ext
    (pR.gUz.trans ((aCa 1).2.2.1.trans E1.gUd.symm))
  let γ : Path E1.c E0.c := pC.path.cast hCc1.symm hCc0.symm
  refine ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR, E0, E1,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, huv, hL, hR, hLR, dYW, hLW, hRW, hLZ, hRZ, ?_⟩
  rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hLl0 : pL.terminal = E0.l := Subtype.ext
      (pL.gUz.trans ((congrArg f hu).trans
        ((aCa 0).2.1.trans E0.fvd.symm)))
    have hRl1 : pR.initial = E1.l := Subtype.ext
      (pR.gUy.trans ((congrArg f hv).trans
        ((aCa 1).2.1.trans E1.fvd.symm)))
    let a : Path E0.a E1.a := pA.path.cast q38.symm q39.symm
    let β : Path E1.r E1.l := pR.path.symm.cast q4b.symm hRl1.symm
    let d : Path E0.l E0.r := pL.path.symm.cast hLl0.symm q4a.symm
    refine Or.inl ⟨⟨hu, hv⟩, a, β, γ, d, pA.e2F,
      (fun t ↦ pR.e2F (unitInterval.symm t)), pC.e2F,
      (fun t ↦ pL.e2F (unitInterval.symm t)), ?_⟩
    intro base p q
    exact aa9a base p q a β γ d
  · have hLl1 : pL.terminal = E1.l := Subtype.ext
      (pL.gUz.trans ((congrArg f hu).trans
        ((aCa 1).2.1.trans E1.fvd.symm)))
    have hRl0 : pR.initial = E0.l := Subtype.ext
      (pR.gUy.trans ((congrArg f hv).trans
        ((aCa 0).2.1.trans E0.fvd.symm)))
    let a : Path E1.a E0.a := pA.path.symm.cast q39.symm q38.symm
    let β : Path E0.r E1.l := pL.path.cast q4a.symm hLl1.symm
    let d : Path E0.l E1.r := pR.path.cast hRl0.symm q4b.symm
    refine Or.inr ⟨⟨hu, hv⟩, a, β, γ, d,
      (fun t ↦ pA.e2F (unitInterval.symm t)), pL.e2F, pC.e2F, pR.e2F, ?_⟩
    intro base p q
    exact aa9b base p q a β γ d
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem q32
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] {S Q A M C : Set E} (hS : c8 P2 S Q)
    (c : Bool → P2 → E) (hc : ∀ i, ContinuousOn (c i) source)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hAM : Disjoint A M) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S)
    (s0 s1 : Bool)
    (h0A : (c false '' source) ∩ A = c false '' arm (adl (!s0)))
    (hA1 : Disjoint A (c true '' source))
    (hAI : c8 ℝ (A ∩ Q)
      {c false (0, adl (!s0)), c false (1, adl (!s0))})
    (hab : c false (0, adl (!s0)) ≠ c false (1, adl (!s0)))
    (pA : I01 ≃ₜ (A ∩ Q : Set E)) (hpA : pA.f8)
    (cpD : (pA (0 : unitInterval) : E) = c false (0, adl (!s0)))
    (cMn : (pA (1 : unitInterval) : E) = c false (1, adl (!s0)))
    (s t : unitInterval) (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (L : Path (c false (0, adl s0)) (c true (s, adl s1)))
    (K : Path (c true (s, adl (!s1))) (c true (t, adl (!s1))))
    (N : Path (c true (t, adl s1)) (c false (1, adl s0)))
    (hL : ∀ r, L r ∈ M ∩ Q) (hK : ∀ r, K r ∈ C ∩ Q) (hN : ∀ r, N r ∈ M ∩ Q)
    {Z : Set X} (f : E → X) (hf : ContinuousOn f Q) (hfZ : MapsTo f Q Z)
    {x y : Z} (a : Path x y) (ha : ∀ r : I01, (a r : X) = f (pA r)) :
    let P := ((((((bU4 (c false) (hc false) 0 s0).trans L).trans
      (bU4 (c true) (hc true) s s1).symm).trans K).trans
      (bU4 (c true) (hc true) t s1)).trans N).trans
      (bU4 (c false) (hc false) 1 s0).symm
    ∃ (H : Q2 ≃ₜ Q) (R : Path x x) (B : Path x y), H.f8 ∧
      (H ajf : E) = c false (0, adl (!s0)) ∧
      (∀ r : I01, (B r : X) = f (P r)) ∧
      (∀ r : I01, (R r : X) = f (H (acZ r))) ∧
      R.Homotopic (a.trans B.symm) := by
  let V := ((M ∩ Q) ∪ (C ∩ Q)) ∪ ((c false '' cMo) ∪ (c true '' cMo))
  have acH : adl (!s0) ∈ Icc (-1 : ℝ) 1 := by
    cases s0 <;> norm_num [adl]
  obtain ⟨hV, hUV, hi⟩ := aa9w hS c hcQ hAM hAC
    hcover (adl (!s0)) acH h0A hA1 hAI hab
  have hVQ : V ⊆ Q := subset_union_right.trans hUV.subset
  let P := ((((((bU4 (c false) (hc false) 0 s0).trans L).trans
    (bU4 (c true) (hc true) s s1).symm).trans K).trans
    (bU4 (c true) (hc true) t s1)).trans N).trans
    (bU4 (c false) (hc false) 1 s0).symm
  have adx {a b d : E} (p : Path a b) (q : Path b d)
      (hp : ∀ r, p r ∈ V) (hq : ∀ r, q r ∈ V) : ∀ r, p.trans q r ∈ V := by
    intro r
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  have ehQ (v : unitInterval) (hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1)
      (r : unitInterval) : bU4 (c false) (hc false) v s0 r ∈ V :=
    Or.inr (Or.inl (q4e (c false) (hc false) v s0 hv r))
  have ehR (v : unitInterval) (hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1)
      (r : unitInterval) : bU4 (c true) (hc true) v s1 r ∈ V :=
    Or.inr (Or.inr (q4e (c true) (hc true) v s1 hv r))
  have hPV : ∀ r, P r ∈ V :=
    adx _ _ (adx _ _ (adx _ _ (adx _ _ (adx _ _ (adx _ _
      (ehQ 0 (by simp)) (fun r ↦ Or.inl (Or.inl (hL r))))
      (fun r ↦ ehR s hs (unitInterval.symm r))) (fun r ↦ Or.inl (Or.inr (hK r))))
      (ehR t ht)) (fun r ↦ Or.inl (Or.inl (hN r))))
      (fun r ↦ ehQ 1 (by simp) (unitInterval.symm r))
  have hx : (x : X) = f (c false (0, adl (!s0))) := by
    simpa only [Path.source, cpD] using ha 0
  have hy : (y : X) = f (c false (1, adl (!s0))) := by
    simpa only [Path.target, cMn] using ha 1
  let B : Path x y :=
    { toFun r := ⟨f (P r), hfZ (hVQ (hPV r))⟩
      continuous_toFun := (hf.comp_continuous P.continuous
        (fun r ↦ hVQ (hPV r))).subtype_mk _
      source' := Subtype.ext ((congrArg f P.source).trans hx.symm)
      target' := Subtype.ext ((congrArg f P.target).trans hy.symm) }
  obtain ⟨H, R, hH, hbase, hR, hhom⟩ := q4j
    hab hi hUV hV pA hpA cpD cMn f hf hfZ P hPV a B ha (fun _ ↦ rfl)
  exact ⟨H, R, B, hH, hbase, fun _ ↦ rfl, hR, hhom⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem iV0 {X Y : Type*}
    [Qb X] [Qb Y]
    (e d : Qf X Y) (heq : EqOn e d (e.source ∩ d.source)) :
    ∃ f : X → Y, IsLocalHomeomorphOn f (e.source ∪ d.source) ∧
      EqOn f e e.source ∧ EqOn f d d.source := by
  classical
  let f : X → Y := fun x => if x ∈ e.source then e x else d x
  have hfe : EqOn f e e.source := fun x hx => by simp only [f, if_pos hx]
  have hfd : EqOn f d d.source := by
    intro x hx
    by_cases hxe : x ∈ e.source
    · simpa only [f, if_pos hxe] using heq ⟨hxe, hx⟩
    · simp only [f, if_neg hxe]
  refine ⟨f, ?_, hfe, hfd⟩
  apply IsLocalHomeomorphOn.mk
  intro x hx
  rcases hx with hx | hx
  · exact ⟨e, hx, hfe⟩
  · exact ⟨d, hx, hfd⟩
end OpenPartialHomeomorph
namespace wZ
def cdn (L d : ℝ) : Set (AddCircle (4 * L) × AddCircle (4 * L)) :=
  let arc := ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d
  (univ ×ˢ arc) ∪ (arc ×ˢ univ)
theorem abOq {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) (lP : 6 * d ≤ L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ f : (AddCircle (4 * L) × AddCircle (4 * L)) → ℝ × ℝ,
      IsLocalHomeomorphOn f (cdn L d) ∧
      (∀ s ∈ Ioo (-d) d, ∀ t ∈ Ioo (-d) d,
        f ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) = (s, t)) ∧
      ∀ a b : ℝ,
        let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
          (AddCircle.openPartialHomeomorphCoe (4 * L) b)
        k7 (f ∘ Q) (Q.source ∩ Q ⁻¹' cdn L d) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨H, V, hHS, hVS, hagree, bk8, _, hPL⟩ :=
    ac4y hL hd oT lP
  obtain ⟨f, hf, hfH, hfV⟩ := H.iV0 V hagree
  have hU : H.source ∪ V.source = cdn L d := by
    rw [hHS, hVS]
    rfl
  refine ⟨f, hU ▸ hf, ?_, ?_⟩
  · intro s hs t ht
    have hx : ((s : AddCircle (4 * L)), (t : AddCircle (4 * L))) ∈ H.source := by
      rw [hHS]
      exact ⟨mem_univ _, ⟨t, ht, rfl⟩⟩
    exact (hfH hx).trans (bk8 s hs t ht)
  · intro a b
    let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
      (AddCircle.openPartialHomeomorphCoe (4 * L) b)
    let U := Q.source ∩ Q ⁻¹' cdn L d
    have hUopen : IsOpen U :=
      Q.continuousOn_toFun.isOpen_inter_preimage Q.open_source
        (hU ▸ H.open_source.union V.open_source)
    have hHQ := (aTW (ℝ × ℝ) (Q.trans H)).mp (hPL a b).1 |>.1
    have hVQ := (aTW (ℝ × ℝ) (Q.trans V)).mp (hPL a b).2 |>.1
    apply k7.locality
    intro x hx
    have kH : Q x ∈ H.source ∪ V.source := by
      rw [hU]
      exact hx.2
    rcases kH with kH | kH
    · refine ⟨(Q.trans H).source, ⟨hx.1, kH⟩, ?_⟩
      apply (hHQ.mono (hUopen.inter (Q.trans H).open_source) inter_subset_right).congr
      intro y hy
      exact (hfH hy.2.2).symm
    · refine ⟨(Q.trans V).source, ⟨hx.1, kH⟩, ?_⟩
      apply (hVQ.mono (hUopen.inter (Q.trans V).open_source) inter_subset_right).congr
      intro y hy
      exact (hfV hy.2.2).symm
end wZ
end
section
open Set
namespace Geometry
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.rIi
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    (hqP : q ∈ P.boundary ℝ) {d s₀ s₁ U : Set E}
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
      ∃ H : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) ∧
        fF (H : E → E) (s ∪ d) ∧
        c8 (ℝ × ℝ) (H '' d) (H '' P.boundary ℝ) ∧
        (∀ x ∈ M.residual, H x = x) ∧
        (∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x) ∧
        (∀ x, x ∉ U → H x = x) ∧
        (∀ x, δ ≤ |A x| → H x = x) ∧
        (∀ x, β ≤ A x → H x = x) ∧
        (∀ x, A x ≤ A (H x)) ∧
        ((H '' (s ∪ d)) ∩ {x | A x = 0} =
          (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q})) ∧
        Nonempty (aml (H '' (s ∪ d)) A q β) ∧
        Nonempty (aml (H '' (s ∪ d)) (-A) q γ) ∧
        ((∀ x ∈ S, A x ∈ Ioo (-γ) β → A x ≠ 0 →
            x ∈ closure (S ∩ {y | A y < A x}) ∧
              x ∈ closure (S ∩ {y | A x < A y})) →
          ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
        ∀ c : ℝ, c ≠ 0 →
          ∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
              ((H '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8 ∧
            ∀ x : ((M.residual ∩ s) ∩ {x | A x = c} : Set E),
              ∃ y : (s ∩ {x | A x = c} : Set E), (y : E) = x ∧ (F y : E) = x := by
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, kH, bt7,
      H, ahv, hPL, hball, coT, hneg, eYo, acOw, tW,
      aD3, hzero, cmf, ni3, ao2⟩ :=
    M.acOx P hPe hPi hqP hd hs₀ hs₁
      hunion hinter aiW hcap N hN adi hdN hU hdU hδ
  have abH := bby.acJE P hPe hPi hqP hd hs hs'
    hss bnH aiW hcap N hN adi hdN kH H aD3 hneg hzero
  have ajv (hsource : ∀ x ∈ S, A x ∈ Ioo (-γ) β → A x ≠ 0 →
      x ∈ closure (S ∩ {y | A y < A x}) ∧ x ∈ closure (S ∩ {y | A x < A y})) :
      ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 →
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
          x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
    intro x hx hxA amE
    rcases lt_or_gt_of_ne amE with hxneg | hxpos
    · obtain ⟨y, hy, hyx⟩ := hx
      have hyA : A y < 0 := (aD3 y).trans_lt (by simpa only [hyx] using hxneg)
      have hys : y ∈ s := by
        rcases hy with hys | hyd
        · exact hys
        · exact (hyA.ne (aiW hyd)).elim
      have hxy : x = y := hyx.symm.trans (hneg y ⟨Or.inl hys, hyA⟩)
      have hxs : x ∈ s := hxy.symm ▸ hys
      obtain ⟨hlo, hhi⟩ := hsource x (hss.subset (Or.inl hxs)) hxA amE
      exact H.rIz A
        A.continuous_of_finiteDimensional hs'.isCompact.isClosed hss
        (bnH.subset.trans (hd.1.trans aiW))
        (fun y hy hyA => hneg y ⟨Or.inl hy, hyA⟩) hxs hxneg hlo hhi
    · exact ni3 (fun y hy hyA => hsource y hy
        ⟨(neg_lt_zero.mpr bby.anr).trans hyA.1, hyA.2⟩ hyA.1.ne')
        x hx ⟨hxpos, hxA.2⟩
  exact ⟨s, s', ae0, hs, hs', hss, bnH, kH, bt7,
    H, ahv, hPL, hball, coT, hneg, eYo, acOw, tW,
    aD3, hzero, cmf, abH, ajv, ao2⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acLD
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    (l7 : ∀ c ∈ Ioo (0 : ℝ) β,
      asa (S ∩ {x | A x = c}))
    (eEj : ∀ c ∈ Ioo (0 : ℝ) γ,
      asa (S ∩ {x | (-A) x = c}))
    (hsource : ∀ x ∈ S, A x ∈ Ioo (-γ) β → A x ≠ 0 →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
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
      ∃ H G : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) ∧
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (G : E → E) L.space) ∧
        fF (H : E → E) (s ∪ d) ∧
        fF (G : E → E) (s' ∪ d) ∧
        c8 (ℝ × ℝ) (H '' d) (H '' P.boundary ℝ) ∧
        c8 (ℝ × ℝ) (G '' d) (G '' P.boundary ℝ) ∧
        (∀ x ∈ M.residual, H x = x) ∧ (∀ x ∈ bby.residual, G x = x) ∧
        (∀ x, x ∉ U → H x = x ∧ G x = x) ∧
        (∀ x, δ ≤ |A x| → H x = x ∧ G x = x) ∧
        (∀ x ∈ s, A x < 0 → H x = x) ∧
        (∀ x ∈ s', 0 < A x → G x = x) ∧
        (∀ x, A x ≤ A (H x) ∧ A (G x) ≤ A x) ∧
        ((H '' (s ∪ d)) ∩ {x | A x = 0} = (((s ∪ d) ∩ {x | A x = 0}) \ d)) ∧
        ((G '' (s' ∪ d)) ∩ {x | A x = 0} = (((s' ∪ d) ∩ {x | A x = 0}) \ d)) ∧
        (q ∈ s →
          Nonempty (aml (H '' (s ∪ d)) A q β) ∧
          Nonempty (aml (H '' (s ∪ d)) (-A) q γ)) ∧
        (q ∈ s' →
          Nonempty (aml (G '' (s' ∪ d)) A q β) ∧
          Nonempty (aml (G '' (s' ∪ d)) (-A) q γ)) ∧
        (∃ t : ℝ, t ∈ Ioo 0 β ∧ ∃ p : E, p ∈ d \ P.boundary ℝ ∧
          (H '' d) ∩ {x | A x = t * (2 / 3)} = {H p} ∧
          (∀ c : ℝ, c < t * (2 / 3) ∨ t < c → (H '' d) ∩ {x | A x = c} = ∅) ∧
          (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
            c8 (ℝ × ℝ) ((H '' d) ∩ {x | A x ≤ t * a})
              ((H '' d) ∩ {x | A x = t * a})) ∧
          (∀ c ∈ Ioo (0 : ℝ) t, c ≠ t * (2 / 3) →
            asa ((H '' (s ∪ d)) ∩ {x | A x = c})) ∧
          ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 → x ≠ H p →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
        (∃ u : ℝ, u ∈ Ioo 0 γ ∧ ∃ p : E, p ∈ d \ P.boundary ℝ ∧
          (G '' d) ∩ {x | (-A) x = u * (2 / 3)} = {G p} ∧
          (∀ c : ℝ, c < u * (2 / 3) ∨ u < c → (G '' d) ∩ {x | (-A) x = c} = ∅) ∧
          (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
            c8 (ℝ × ℝ) ((G '' d) ∩ {x | (-A) x ≤ u * a})
              ((G '' d) ∩ {x | (-A) x = u * a})) ∧
          (∀ c ∈ Ioo (0 : ℝ) u, c ≠ u * (2 / 3) →
            asa ((G '' (s' ∪ d)) ∩ {x | (-A) x = c})) ∧
          ∀ x ∈ G '' (s' ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 → x ≠ G p →
            x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A x < A y})) ∧
        ∀ c : ℝ, c ≠ 0 →
          (aP9 ((H '' (s ∪ d)) ∩ {x | A x = c}) 0 ∧
            aP9 ((G '' (s' ∪ d)) ∩ {x | A x = c}) 0) ∨
          ((∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
            ((H '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8) ∧
           (∃ F : (s' ∩ {x | A x = c} : Set E) ≃ₜ
            ((G '' (s' ∪ d)) ∩ {x | A x = c} : Set E), F.f8)) := by
  have g0a : ∀ x ∈ S, (-A) x ∈ Ioo (-β) γ → (-A) x ≠ 0 →
      x ∈ closure (S ∩ {y | (-A) y < (-A) x}) ∧
        x ∈ closure (S ∩ {y | (-A) x < (-A) y}) := by
    intro x hx hxA amE
    have ekq : A x ∈ Ioo (-γ) β := by
      change -β < -A x ∧ -A x < γ at hxA
      constructor <;> linarith [hxA.1, hxA.2]
    have e5P : A x ≠ 0 := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_ne_zero] using amE
    obtain ⟨hlo, hhi⟩ := hsource x hx ekq e5P
    exact ⟨by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hhi,
      by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hlo⟩
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, _, bt7,
      t, ht, p, hp, H, cWL, eCs, ge4, ge5, rHg, _, fpe, njz,
      kum, a6S, g0b, acLE, njA, acLF,
      acLG, kaa, _, i30, _⟩ :=
    M.rGm bby l7
      (fun x hx hxA => hsource x hx
        ⟨(neg_lt_zero.mpr bby.anr).trans hxA.1, hxA.2⟩ hxA.1.ne')
      P hPe hPi hqP hd hs₀ hs₁ hunion hinter aiW hcap N hN adi hdN hU hdU hδ
  have njB : aml S (-(-A)) q β := by simpa only [neg_neg] using M
  have kun : d ⊆ {x | (-A) x = 0} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using aiW
  have ekl : S ∩ {x | (-A) x = 0} = P.boundary ℝ ∪ N.space := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using adi
  obtain ⟨r, _, i31, _, _, _, _, cQQ, _,
      u, hu, p', hp', G, cWM, ge6, ge7, ge8, fwU, _, c3T, njC,
      kuo, cCB, g0c, acLH, njD, acLI,
      acLJ, rHh, _, ge9, _⟩ :=
    bby.rGm njB eEj
      (fun x hx hxA => g0a x hx
        ⟨(neg_lt_zero.mpr M.anr).trans hxA.1, hxA.2⟩ hxA.1.ne')
      P hPe hPi hqP hd hs₀ hs₁ hunion hinter kun hcap
      N hN ekl hdN hU hdU hδ
  have ipf : d ∩ closure ((r ∪ d) ∩ {x | 0 < A x}) ⊆ {q} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_zero] using cQQ
  have hsr : s ≠ r := by
    intro heq
    obtain ⟨ec⟩ := P.blL hPe hPi
    obtain ⟨x, hxb, hxq⟩ :=
      (dZ1 (P.boundary ℝ) ec q).nonempty
    have an3 := bt7 ⟨hxb, hxq⟩
    rw [heq] at an3
    exact hxq (ipf ⟨hd.1 hxb, an3⟩)
  have mVH : r = s' := by
    rcases ae0 with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
    · rcases i31 with ⟨hr, _⟩ | ⟨hr, _⟩
      · exact (hsr (hs.trans hr.symm)).elim
      · exact hr.trans hs'.symm
    · rcases i31 with ⟨hr, _⟩ | ⟨hr, _⟩
      · exact hr.trans hs'.symm
      · exact (hsr (hs.trans hr.symm)).elim
  subst r
  have j8 : s ∩ s' ⊆ {x | A x = 0} :=
    bnH.subset.trans (hd.1.trans aiW)
  have ekr := H.rHi
    (F := {H p}) A A.continuous_of_finiteDimensional hs'.isCompact.isClosed
    hss j8 aiW kum (fun x hx hxA => rHg x ⟨Or.inl hx, hxA⟩)
    hsource i30
  have acLK : s' ∩ s ⊆ {x | (-A) x = 0} := by
    rw [inter_comm]
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using j8
  have acLL := G.rHi
    (F := {G p'}) (-A) (-A).continuous_of_finiteDimensional hs.isCompact.isClosed
    ((union_comm s' s).trans hss) acLK kun kuo
    (fun x hx hxA => fwU x ⟨Or.inl hx, hxA⟩) g0a ge9
  have eks : ∀ x ∈ G '' (s' ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 → x ≠ G p' →
      x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A x < A y}) := by
    intro x hx hxA amE aF3
    have ekq : (-A) x ∈ Ioo (-β) γ := by
      change -β < -A x ∧ -A x < γ
      constructor <;> linarith [hxA.1, hxA.2]
    have e5P : (-A) x ≠ 0 := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_ne_zero] using amE
    obtain ⟨hlo, hhi⟩ := acLL x hx ekq e5P aF3
    exact ⟨by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hhi,
      by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hlo⟩
  have oW (c : ℝ) : {x : E | (-A) x = -c} = {x | A x = c} := by
    ext x
    change (-A x = -c) ↔ A x = c
    exact neg_inj
  have acLM (c : ℝ) (hc : 0 < c ∨ c ≤ -u) :
      ∃ F : (s' ∩ {x | A x = c} : Set E) ≃ₜ
        ((G '' (s' ∪ d)) ∩ {x | A x = c} : Set E), F.f8 := by
    have l1c : -c < 0 ∨ u ≤ -c := by
      rcases hc with hc | hc
      · exact Or.inl (neg_lt_zero.mpr hc)
      · exact Or.inr (by linarith)
    obtain ⟨F, hF⟩ := acLJ (-c) l1c
    have hsource := congrArg (s' ∩ ·) (oW c)
    have htarget := congrArg ((G '' (s' ∪ d)) ∩ ·) (oW c)
    exact ⟨(Homeomorph.setCongr hsource.symm).trans (F.trans (Homeomorph.setCongr htarget)),
      hF.setCongr hsource htarget⟩
  refine ⟨s, s', ae0, hs, hs', hss, bnH, H, G,
    cWL, cWM, eCs, ge6, ge4, ge7, ge5, ge8,
    (fun x hx => ⟨fpe x hx, c3T x hx⟩), ?_,
    (fun x hx hxA => rHg x ⟨Or.inl hx, hxA⟩),
    (fun x hx hxA => fwU x ⟨Or.inl hx, by
      change -A x < 0
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_zero] using hxA⟩),
    ?_, a6S, ?_, g0b, ?_,
    ⟨t, ht, p, hp, acLE, njA, acLF, fun c hc => (kaa c hc).2, ekr⟩,
    ⟨u, hu, p', hp', acLH, njD, acLI, fun c hc => (rHh c hc).2, eks⟩,
    ?_⟩
  · intro x hx
    exact ⟨njz x hx, njC x
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, abs_neg] using hx)⟩
  · intro x
    exact ⟨kum x, by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using kuo x⟩
  · simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using cCB
  · intro iNT
    have h := g0c iNT
    exact ⟨by simpa only [neg_neg] using h.2, h.1⟩
  · apply acLN A.continuous_of_finiteDimensional
      hs.isCompact.isClosed hs'.isCompact.isClosed hss j8
      (fun c hc => l7 c ⟨hc.1, hc.2.trans ht.2⟩) (t := t) (u := u)
    · intro c hc
      have hreg := eEj (-c)
        ⟨neg_pos.mpr hc.2, by linarith [hc.1, hu.2]⟩
      simpa only [oW c] using hreg
    · exact fun c hc => (kaa c hc).1
    · intro c hc
      have nW := (rHh (-c)
        ⟨neg_pos.mpr hc.2, by linarith [hc.1]⟩).1
      simpa only [oW c] using nW
    · exact acLG
    · exact acLM
end Geometry
end
section
open Set Geometry wZ
namespace kt4
noncomputable def acIR : ((ℝ × Circle) × Circle) ≃ₜ ((Circle × ℝ) × Circle) where
  toFun z := ((z.1.2, z.1.1 / 64), z.2)
  invFun z := ((64 * z.1.2, z.1.1), z.2)
  left_inv z := Prod.ext (Prod.ext (by dsimp; ring) rfl) rfl
  right_inv z := Prod.ext (Prod.ext rfl (by dsimp; ring)) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def acIS : ((ℝ × ℝ) × Circle) ≃ₜ ((Circle × ℝ) × ℝ) where
  toFun z := ((z.2, z.1.2 / 64), z.1.1)
  invFun z := ((z.2, 64 * z.1.2), z.1.1)
  left_inv z := Prod.ext (Prod.ext rfl (by dsimp; ring)) rfl
  right_inv z := Prod.ext (Prod.ext rfl (by dsimp; ring)) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def acIT : ((ℝ × ℝ) × ℝ) ≃ₜ ayp.Ambient where
  toFun z := ((4096 * z.1.2, z.2), z.1.1)
  invFun z := ((z.2, z.1.1 / 4096), z.1.2)
  left_inv z := Prod.ext (Prod.ext rfl (by dsimp; ring)) rfl
  right_inv z := Prod.ext (Prod.ext (by dsimp; ring) rfl) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem jjC :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    ∃ H : OpenPartialHomeomorph ((ℝ × Circle) × Circle) ayp.Ambient,
      H.source = {z | |z.1.1| < 32} ∧
      (H : ((ℝ × Circle) × Circle) → ayp.Ambient) = map ∧
      (∀ r s t : ℝ, |r| ≤ 1 / 4 → |s| ≤ 1 / 4 → |t| ≤ 1 / 4 →
        H ((r, (s : Circle)), (t : Circle)) = ((r, s), t)) ∧
      ∀ a b : ℝ,
        let T := ((OpenPartialHomeomorph.refl ℝ).prod
          (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) a)).prod
            (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) b)
        k7 (H ∘ T) (T.source ∩ T ⁻¹' H.source) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨e, heS, heval⟩ := rFS
    (L := (16 : ℝ)) (d := 1) (by norm_num) (by norm_num) (by norm_num)
  let F := acIR.toOpenPartialHomeomorph.trans
    ((e.prod (OpenPartialHomeomorph.refl Circle)).trans
      (acIS.toOpenPartialHomeomorph.trans
        ((e.prod (OpenPartialHomeomorph.refl ℝ)).trans
          acIT.toOpenPartialHomeomorph)))
  let U : Set ((ℝ × Circle) × Circle) := {z | |z.1.1| < 32}
  have hU : IsOpen U := by apply isOpen_lt <;> fun_prop
  have hUS : U ⊆ F.source := by
    intro z hz
    have fO : (z.1.2, z.1.1 / 64) ∈ e.source := by
      rw [heS]
      exact ⟨mem_univ _, niS hz⟩
    have kJ : (z.2, (e (z.1.2, z.1.1 / 64)).2 / 64) ∈ e.source := by
      rw [heS, heval]
      exact ⟨mem_univ _, rFT hz z.1.2⟩
    exact ⟨mem_univ _, ⟨fO, mem_univ _⟩,
      mem_univ _, ⟨kJ, mem_univ _⟩, mem_univ _⟩
  have aos (z : (ℝ × Circle) × Circle) : F z = map z := by
    change ((4096 * (e (z.2, (e (z.1.2, z.1.1 / 64)).2 / 64)).2,
      (e (z.1.2, z.1.1 / 64)).1), (e (z.2, (e (z.1.2, z.1.1 / 64)).2 / 64)).1) = _
    rw [heval]
    rfl
  let H := F.restrOpen U hU
  have hHS : H.source = U := by
    change F.source ∩ U = U
    exact inter_eq_right.mpr hUS
  have anh : (H : ((ℝ × Circle) × Circle) → ayp.Ambient) = map := funext aos
  refine ⟨H, hHS, anh, ?_, ?_⟩
  · intro r s t hr hs ht
    rw [anh]
    exact acIU hr hs ht
  · intro a b
    let T := ((OpenPartialHomeomorph.refl ℝ).prod
      (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) a)).prod
        (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) b)
    have hdom : IsOpen (T.source ∩ T ⁻¹' H.source) :=
      T.continuousOn_toFun.isOpen_inter_preimage T.open_source H.open_source
    have hsub : T.source ∩ T ⁻¹' H.source ⊆ {x : ayp.Ambient | |x.1.1| < 32} := by
      intro x hx
      have h : T x ∈ U := hHS ▸ hx.2
      exact h
    apply (acIV.mono hdom hsub).congr
    intro x _
    rw [Function.comp_apply, anh]
    rfl
end kt4
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
open Poincare.Topology
universe u
namespace PoincareMT.aY.a3x
variable {X : Type u} [Qb X]
abbrev homology (Y : Type u) [Qb Y] (n : ℕ) : ModuleCat.{u} (ZMod 2) :=
  (chains Y).homology n
abbrev a9A {Y Z : Type u} [Qb Y] [Qb Z]
    (f : C(Y, Z)) (n : ℕ) := homologyMap (f6N f) n
def homologyIso (Y : Type u) [Qb Y] (n : ℕ) :
    homology Y n ≅ (c4I.obj (zY Y)).homology n :=
  (homologyFunctor _ _ n).mapIso (gRT Y)
@[reassoc]
theorem afye {Y Z : Type u} [Qb Y] [Qb Z]
    (f : C(Y, Z)) (n : ℕ) :
    a9A f n ≫ (homologyIso Z n).hom =
      (homologyIso Y n).hom ≫
        homologyMap (c4I.map (aju.map (TopCat.ofHom f))) n := by
  change homologyMap _ n ≫ homologyMap _ n = homologyMap _ n ≫ homologyMap _ n
  rw [← homologyMap_comp, ← homologyMap_comp, aazA]
@[reassoc]
theorem kdR {Y Z : Type u} [Qb Y] [Qb Z]
    (f : C(Y, Z)) (n : ℕ) :
    homologyMap (c4I.map (aju.map (TopCat.ofHom f))) n ≫
      (homologyIso Z n).inv = (homologyIso Y n).inv ≫ a9A f n := by
  apply (cancel_epi (homologyIso Y n).hom).mp
  simp only [Iso.hom_inv_id_assoc, ← afye_assoc, Iso.hom_inv_id,
    Category.comp_id]
def difference (A B : Set X) (n : ℕ) :
    homology ↥(A ∩ B) n ⟶ homology A n ⊞ homology B n :=
  biprod.lift
    (a9A ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩ n)
    (-a9A ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩ n)
def sum (A B : Set X) (n : ℕ) :
    homology A n ⊞ homology B n ⟶ homology X n :=
  biprod.desc
    (a9A ⟨Subtype.val, continuous_subtype_val⟩ n)
    (a9A ⟨Subtype.val, continuous_subtype_val⟩ n)
def gRU (A B : Set X) (n : ℕ) :
    (c4I.obj (zY A ⊞ zY B)).homology n ≅
      homology A n ⊞ homology B n where
  hom := biprod.lift
    (homologyMap (c4I.map biprod.fst) n ≫ (homologyIso A n).inv)
    (homologyMap (c4I.map biprod.snd) n ≫ (homologyIso B n).inv)
  inv := biprod.desc
    ((homologyIso A n).hom ≫ homologyMap (c4I.map biprod.inl) n)
    ((homologyIso B n).hom ≫ homologyMap (c4I.map biprod.inr) n)
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← homologyMap_add, ← Functor.map_add, biprod.total,
      CategoryTheory.Functor.map_id, homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, ← homologyMap_comp_assoc, ← Functor.map_comp]
def qQK (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (fto A B).X₃.homology n ≅ homology X n := by
  let := aazB A B hA hB hcover
  exact asIso (homologyMap (c4I.map
    (a8l (aPl A B))) n) ≪≫
      (homologyIso X n).symm
@[reassoc]
theorem qQL (A B : Set X) (n : ℕ) :
    homologyMap (fto A B).f n ≫ (gRU A B n).hom =
      (homologyIso ↥(A ∩ B) n).inv ≫ difference A B n := by
  apply biprod.hom_ext
  · simpa [gRU, difference, fto, dgs,
      bjL, Category.assoc, ← homologyMap_comp_assoc,
      ← Functor.map_comp, aCF, cEg] using
      kdR
        (⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩ : C(↥(A ∩ B), A)) n
  · simpa [gRU, difference, fto, dgs,
      bjL, Category.assoc, ← homologyMap_comp_assoc,
      ← Functor.map_comp, homologyMap_neg, aCF, cEg] using
      congrArg Neg.neg (kdR
        (⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩ : C(↥(A ∩ B), B)) n)
@[reassoc]
theorem qQM (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (gRU A B n).hom ≫ sum A B n =
      homologyMap (fto A B).g n ≫
        (qQK A B hA hB hcover n).hom := by
  change _ = homologyMap (c4I.map (bwN A B)) n ≫
    homologyMap (c4I.map (a8l (aPl A B))) n ≫
      (homologyIso X n).inv
  rw [← homologyMap_comp_assoc, ← Functor.map_comp, egw]
  simp only [gRU, sum, biprod.lift_desc, Category.assoc]
  rw [← kdR, ← kdR]
  rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    ← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← homologyMap_add, ← Functor.map_add]
  congr 2
  congr 1
  apply biprod.hom_ext' <;> simp <;> rfl
theorem mHR (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : ℕ) : difference A B n ≫ sum A B n = 0 := by
  apply (cancel_epi (homologyIso ↥(A ∩ B) n).inv).mp
  rw [← Category.assoc, ← qQL, Category.assoc,
    qQM A B hA hB hcover, ← Category.assoc, ← homologyMap_comp,
    (fto A B).zero, homologyMap_zero, zero_comp, comp_zero]
theorem aazC (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (ShortComplex.mk _ _ (mHR A B hA hB hcover n)).Exact := by
  let S := fto A B
  let e := ShortComplex.isoMk
    (homologyIso ↥(A ∩ B) n).symm (gRU A B n)
    (qQK A B hA hB hcover n)
    (S₁ := ShortComplex.mk (homologyMap S.f n) (homologyMap S.g n)
      (by rw [← homologyMap_comp, S.zero, homologyMap_zero]))
    (S₂ := ShortComplex.mk _ _ (mHR A B hA hB hcover n))
    (qQL A B n).symm (qQM A B hA hB hcover n)
  exact ShortComplex.exact_of_iso e ((aazD A B).homology_exact₂ n)
theorem aazE (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ)
    (hzero : IsZero (homology ↥(A ∩ B) 1)) :
    Function.Injective (sum A B 1) := by
  let S := ShortComplex.mk _ _ (mHR A B hA hB hcover 1)
  have hmono : Mono S.g := (S.exact_iff_mono (hzero.eq_of_src S.f 0)).mp
    (aazC A B hA hB hcover 1)
  exact (ModuleCat.mono_iff_injective S.g).mp hmono
end PoincareMT.aY.a3x
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem iPs
    {ι : Type*} [Fintype ι] (hdim : Fintype.card ι = 2) :
    Nonempty (sphere (0 : ι → ℝ) 1 ≃ₜ Circle) := by
  classical
  let tau : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hdim
  let E : (ι → ℝ) ≃ᵢ (Fin 2 → ℝ) := IsometryEquiv.piCongrLeft' tau
  have hnorm (x : ι → ℝ) : ‖E x‖ = ‖x‖ := by
    simpa only [show E 0 = 0 from rfl, dist_zero_right] using E.isometry.dist_eq x 0
  let e : sphere (0 : ι → ℝ) 1 ≃ₜ sphere (0 : Fin 2 → ℝ) 1 :=
    E.toHomeomorph.subtype (fun x => by
      change x ∈ sphere 0 1 ↔ E x ∈ sphere 0 1
      simp only [mem_sphere_zero_iff_norm, hnorm])
  obtain ⟨j,_,_,_,_⟩ := dO.mLd
  exact ⟨(e.trans j.symm).trans (AddCircle.homeomorphCircle (by norm_num))⟩
theorem aaNu
    {ι κ E : Type*} [Fintype ι] [Fintype κ] [Unique κ]
    [Qb E] [T2Space E] {T : Set E}
    (hdim : Fintype.card ι = 2)
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ T) :
    ∃ (S : Bool → Set E) (_H : ∀ b, S b ≃ₜ Circle),
      (∀ b, S b = range (fun x : sphere (0 : ι → ℝ) 1 =>
        (P ⟨((x : ι → ℝ),fun _ => if b then (3 / 2 : ℝ) else -(3 / 2 : ℝ)),
          x.property, by
            rw [mem_closedBall_zero_iff,pi_norm_const,Real.norm_eq_abs]
            cases b <;> norm_num⟩ : E))) ∧
      Pairwise (fun b c => Disjoint (S b) (S c)) ∧
      (⋃ b, S b) = (Subtype.val : T → E) ''
        (P '' {x | (x : (ι → ℝ) × (κ → ℝ)).2 ∈ sphere (0 : κ → ℝ) (3 / 2)}) := by
  classical
  let endpoint (b : Bool) : κ → ℝ := fun _ => if b then 3 / 2 else -(3 / 2 : ℝ)
  have j6 (b : Bool) : endpoint b ∈ sphere (0 : κ → ℝ) (3 / 2) := by
    rw [mem_sphere_zero_iff_norm,pi_norm_const,Real.norm_eq_abs]
    cases b <;> norm_num
  let f (b : Bool) (x : sphere (0 : ι → ℝ) 1) : E :=
    P ⟨((x : ι → ℝ),endpoint b),x.property,sphere_subset_closedBall (j6 b)⟩
  have hf (b : Bool) : Qn (f b) := by
    exact continuous_subtype_val.comp (P.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have hfi (b : Bool) : Function.Injective (f b) := by
    intro x y h
    have hxy := congrArg Subtype.val (P.injective (Subtype.ext h))
    exact Subtype.ext (congrArg Prod.fst hxy)
  obtain ⟨g⟩ := iPs hdim
  let e (b : Bool) : sphere (0 : ι → ℝ) 1 ≃ₜ range (f b) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (f b) (hfi b))
      ((hf b).subtype_mk _)
  refine ⟨fun b => range (f b),fun b => (e b).symm.trans g,fun _ => rfl,?_,?_⟩
  · intro b c hbc
    apply disjoint_left.mpr
    rintro y ⟨x,hx⟩ ⟨z,hz⟩
    have heq := congrArg (fun t => t.val.2 default)
      (P.injective (Subtype.ext (hx.trans hz.symm)))
    cases b <;> cases c <;> norm_num [endpoint] at *
  · ext y
    constructor
    · intro hy
      obtain ⟨b,hb⟩ := mem_iUnion.mp hy
      obtain ⟨x,rfl⟩ := hb
      exact ⟨_,⟨⟨((x : ι → ℝ),endpoint b),x.property,sphere_subset_closedBall (j6 b)⟩,
        j6 b,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      have hconst : x.val.2 = fun _ => x.val.2 default := by
        funext k
        exact congrArg x.val.2 (Subsingleton.elim k default)
      have habs : |x.val.2 default| = (3 / 2 : ℝ) := by
        have hh := mem_sphere_zero_iff_norm.mp hx
        rw [hconst,pi_norm_const,Real.norm_eq_abs] at hh
        exact hh
      have he : ∃ b, x.val.2 = endpoint b := by
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp habs with h | h
        · exact ⟨true,hconst.trans (by simp [endpoint,h])⟩
        · exact ⟨false,hconst.trans (by simp [endpoint,h])⟩
      obtain ⟨b,hb⟩ := he
      apply mem_iUnion.mpr
      refine ⟨b,⟨⟨x.val.1,x.property.1⟩,?_⟩⟩
      apply congrArg (fun z => (P z : E))
      exact Subtype.ext (Prod.ext rfl hb.symm)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaB0
    {X ι : Type*} [Qb X]
    {e : ι → Qf X V3} {S F : Set X}
    (Q₀ Q : Qf X V3)
    (hQ₀ : ∀ i, (e i).symm.trans Q₀ ∈ jz V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    {y : X} (caS : ∃ i, y ∈ (e i).source)
    (hyQ₀ : y ∈ Q₀.source) (hyQ : y ∈ Q.source)
    (B : Qf V3 C3) (hyB : Q₀ y ∈ B.source)
    (hB0 : B (Q₀ y) = 0)
    (hB : k7 B B.source)
    (hBi : k7 B.symm B.target)
    (hBS : ∀ x ∈ B.source, Q₀.symm x ∈ S ↔ (B x).2 = 0)
    (hBF : ∀ x ∈ B.source, Q₀.symm x ∈ F ↔ (B x).1.1 = 0)
    {O : Set V3} (hO : IsOpen O) (hyO : Q y ∈ O) :
    ∃ C : Qf V3 C3,
      Q y ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧ C (Q y) = 0 ∧
      k7 C C.source ∧ k7 C.symm C.target ∧
      (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
      ∀ x ∈ C.source, Q.symm x ∈ F ↔ (C x).1.1 = 0 := by
  obtain ⟨i,hyi⟩ := caS
  let T := ((e i).symm.trans Q).symm.trans ((e i).symm.trans Q₀)
  have hT : T ∈ jz V3 :=
    (jz V3).trans ((jz V3).symm (hQ i)) (hQ₀ i)
  have hyT : Q y ∈ T.source := by
    change (Q y ∈ Q.target ∧ Q.symm (Q y) ∈ (e i).source) ∧
      (e i (Q.symm (Q y)) ∈ (e i).target ∧ (e i).symm (e i (Q.symm (Q y))) ∈ Q₀.source)
    simpa only [Q.left_inv hyQ,(e i).left_inv hyi] using
      And.intro (And.intro (Q.map_source hyQ) hyi) (And.intro ((e i).map_source hyi) hyQ₀)
  have bmv (x : V3) (hx : x ∈ T.source) : T x = Q₀ (Q.symm x) := by
    change Q₀ ((e i).symm (e i (Q.symm x))) = Q₀ (Q.symm x)
    rw [(e i).left_inv hx.1.2]
  have wL (x : V3) (hx : x ∈ T.source) : Q.symm x ∈ Q₀.source := by
    have hh := hx.2.2
    change (e i).symm (e i (Q.symm x)) ∈ Q₀.source at hh
    rwa [(e i).left_inv hx.1.2] at hh
  have hTy : T (Q y) = Q₀ y := by rw [bmv _ hyT,Q.left_inv hyQ]
  let D := T.trans B
  have hD : k7 D D.source := hB.comp hT.1
  have hDi : k7 D.symm D.target := hT.2.comp hBi
  let C := D.restrOpen O hO
  have hC : k7 C C.source := hD.mono C.open_source inter_subset_left
  have hCi : k7 C.symm C.target := hDi.mono C.open_target inter_subset_left
  have hyC : Q y ∈ C.source := ⟨⟨hyT,by change T (Q y) ∈ B.source; rwa [hTy]⟩,hyO⟩
  refine ⟨C,hyC,(fun x hx => ⟨hx.2,hx.1.1.1.1⟩),?_,hC,hCi,?_,?_⟩
  · change B (T (Q y)) = 0
    rwa [hTy]
  · intro x hx
    have hh := hBS (T x) hx.1.2
    rw [bmv x hx.1.1,Q₀.left_inv (wL x hx.1.1)] at hh
    change Q.symm x ∈ S ↔ (B (T x)).2 = 0
    rw [bmv x hx.1.1]
    exact hh
  · intro x hx
    have hh := hBF (T x) hx.1.2
    rw [bmv x hx.1.1,Q₀.left_inv (wL x hx.1.1)] at hh
    change Q.symm x ∈ F ↔ (B (T x)).1.1 = 0
    rw [bmv x hx.1.1]
    exact hh
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [Qr E] {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : cwo K L}
local notation "I" => Icc (0 : ℝ) 1
structure ege (P : cLH T) where
  chart : ∀ p : L.vertices,
    ((L.m6 {(p : E)}).space ×ˢ I : Set (E × ℝ)) ≃ₜ
      (K.m6 {(p : E)}).space
  afd : ∀ p, (chart p).f8
  central : ∀ (p : L.vertices) (x : E) (hx : x ∈ (L.m6 {(p : E)}).space),
    (chart p ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x
  boundary : ∀ (p : L.vertices)
    (x : ((L.m6 {(p : E)}).space ×ˢ I : Set (E × ℝ))),
    (chart p x : E) ∈ L.space ↔ (x : E × ℝ).2 = 0
  dYB : ∀ (p : L.vertices) (s : Finset E), s ∈ L.faces → s.card = 2 →
    ∀ hps : (p : E) ∈ s,
    ∀ (x : E × ℝ) (hx : x ∈ (L.m6 s).space ×ˢ I),
      (chart p ⟨x, ⟨zV (L.a04
        (Finset.singleton_subset_iff.mpr hps)) hx.1, hx.2⟩⟩ : E) = P.map s x
theorem cLH.mEE [FiniteDimensional ℝ E]
    (P : cLH T) (hLK : L ≤ K)
    (aIs : ∀ u ∈ L.faces, u.card ≤ 3)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    (hB : ∀ p : L.vertices, Nonempty (cD2 K L p)) :
    Nonempty (ege P) := by
  classical
  have hex (p : L.vertices) := P.aaXd hLK aIs kL
    p.property (Classical.choice (hB p))
  choose H hH agO fq aas using hex
  exact ⟨⟨H, hH, agO, fq, aas⟩⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry wZ
namespace PoincareMT.aY
theorem qVm {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) : IsPreconnected (m9 L d) := by
  have himage : aRz L '' rectangle (4 * L) d = m9 L d := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      have ht : 4 * |q.2| < L := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) (by norm_num)) oT
      apply arO.mpr
      rw [←bBr (by linarith) ht hq.1,bpu (by linarith) ht]
      exact hq.2
    · intro hp
      obtain ⟨s,hs,hsp⟩ := a4R hd oT ⟨p,hp⟩
      have hu := arO.mp hp
      refine ⟨(s,depth L p),⟨hs,hu⟩,?_⟩
      rw [←bBr (by linarith)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by norm_num)) oT) hs]
      exact hsp.symm
  rw [←himage]
  exact ((convex_Icc _ _).prod (convex_Icc _ _)).isPreconnected.image _
    (cpr hd oT).continuousOn
end PoincareMT.aY
end
