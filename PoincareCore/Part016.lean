/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Order.Fin.Finset
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import PoincareCore.Part007
import PoincareCore.Part009
import PoincareCore.Part006
import PoincareCore.Part001
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => AffineIndependent
local notation:max "Qc" => Continuous
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => ContDiffAt
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => MetricSpace
local notation:max "Qj" => IsCompact
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => ContDiff
local notation:max "Qm" => IsPathConnected
local notation:max "Qn" => AddCircle
local notation:max "Qo" => InnerProductSpace
local notation:max "Qp" => HasStrictFDerivAt
local notation:max "Qq" => IsContinuousRiemannianBundle
local notation:max "Qr" => LipschitzWith
local notation:max "Qs" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev S1 := sphere (0 : Qa Real (Fin 2)) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private def zHJ (a b : Real) (hb : b ≠ 0) :
    Diffeomorph 𝓘(Real, Real) 𝓘(Real, Real) Real Real ∞ where
  toFun t := a + b * t
  invFun t := (t - a) / b
  left_inv t := by field_simp; ring
  right_inv t := by field_simp; ring
  contMDiff_toFun := (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).div_const b).contMDiff
theorem iIA
    (T : Qf (S1 × Real) S2)
    (hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source)
    (hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target)
    {ε : Real} (hsource : T.source = univ ×ˢ Ioo (-ε) ε)
    (a b : Real) (hb : b ≠ 0) {r : Real} (_hr : 0 < r)
    (hbound : |a| + |b| * r < ε) :
    ∃ F : Qf (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (-r) r ∧
      ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
      ∀ q t, F (q, t) = T (q, a + b * t) := by
  let TT : PartialDiffeomorph Iprod (𝓡 2) (S1 × Real) S2 ∞ :=
    { T with contMDiffOn_toFun := hT, contMDiffOn_invFun := hTi }
  let Q := (Diffeomorph.refl (𝓡 1) S1 (n := ∞)).prodCongr (zHJ a b hb)
  let P := Q.toPartialDiffeomorph.trans TT
  let W : Set (S1 × Real) := univ ×ˢ Ioo (-r) r
  have hW : IsOpen W := isOpen_univ.prod isOpen_Ioo
  have hWP : W ⊆ P.source := by
    intro z hz
    change z ∈ univ ∧ Q z ∈ T.source
    refine ⟨mem_univ _, ?_⟩
    rw [hsource]
    change z.1 ∈ univ ∧ a + b * z.2 ∈ Ioo (-ε) ε
    refine ⟨mem_univ _, abs_lt.mp ?_⟩
    calc
      |a + b * z.2| ≤ |a| + |b * z.2| := abs_add_le _ _
      _ = |a| + |b| * |z.2| := by rw [abs_mul]
      _ ≤ |a| + |b| * r := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (abs_lt.mpr hz.2).le (abs_nonneg _))
      _ < ε := hbound
  let F := P.toOpenPartialHomeomorph.restr W
  have hFs : F.source = W := by
    rw [show F.source = (P.toOpenPartialHomeomorph.restr W).source from rfl,
      OpenPartialHomeomorph.restr_source' _ W hW]
    exact inter_eq_right.mpr hWP
  have hFP : F.source ⊆ P.source := hFs ▸ hWP
  have hFt : F.target ⊆ P.target := by
    intro y hy
    exact F.right_inv hy ▸ P.map_source (hFP (F.map_target hy))
  exact ⟨F, hFs, P.contMDiffOn.mono hFP, P.symm.contMDiffOn.mono hFt, fun _ _ => rfl⟩
end Poincare.Manifold.kG
end
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace Poincare.Topology.czc
variable (M : Type u) [Qe M]
  [ChartedSpace (Qa ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
noncomputable def coy
    (i j : atlas (Qa ℝ (Fin 3)) M) (x : M) : ℝ :=
  ((tangentBundleCore (𝓡 3) M).coordChange i j x).det
theorem qAO (i : atlas (Qa ℝ (Fin 3)) M)
    (x : M) (hx : x ∈ (tangentBundleCore (𝓡 3) M).baseSet i) :
    coy M i i x = 1 := by
  have hid : ((tangentBundleCore (𝓡 3) M).coordChange i i x).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact (tangentBundleCore (𝓡 3) M).coordChange_self i x hx v
  change LinearMap.det ((tangentBundleCore (𝓡 3) M).coordChange i i x).toLinearMap = 1
  rw [hid, LinearMap.det_id]
theorem qAP (i j k : atlas (Qa ℝ (Fin 3)) M)
    (x : M) (hx : x ∈ (tangentBundleCore (𝓡 3) M).baseSet i ∩
      (tangentBundleCore (𝓡 3) M).baseSet j ∩
      (tangentBundleCore (𝓡 3) M).baseSet k) :
    coy M i k x = coy M j k x * coy M i j x := by
  dsimp only [coy]
  rw [← (tangentBundleCore (𝓡 3) M).coordChange_linear_comp i j k x hx]
  exact LinearMap.det_comp _ _
theorem iJH (i j : atlas (Qa ℝ (Fin 3)) M)
    (x : M) (hx : x ∈ (tangentBundleCore (𝓡 3) M).baseSet i ∩
      (tangentBundleCore (𝓡 3) M).baseSet j) :
    coy M i j x ≠ 0 := by
  have yQ := qAP M i j i x ⟨hx, hx.1⟩
  rw [qAO M i x hx.1] at yQ
  intro hzero
  rw [hzero, mul_zero] at yQ
  exact one_ne_zero yQ
noncomputable def core : FiberBundleCore (atlas (Qa ℝ (Fin 3)) M) M Bool := by
  classical
  let Z := tangentBundleCore (𝓡 3) M
  have hsign (i j) : ContinuousOn (fun x => decide (coy M i j x < 0))
      (Z.baseSet i ∩ Z.baseSet j) := by
    have hd : Qc (fun x : ↑(Z.baseSet i ∩ Z.baseSet j) =>
        coy M i j x) :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (Z.continuousOn_coordChange i j)).domRestrict
    rw [continuousOn_iff_continuous_domRestrict]
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rcases lt_or_gt_of_ne (iJH M i j x x.2) with hneg | hpos
    · filter_upwards [Filter.Tendsto.eventually_lt_const hneg hd.continuousAt] with y hy
      simp [Set.domRestrict, hneg, hy]
    · filter_upwards [Filter.Tendsto.eventually_const_lt hpos hd.continuousAt] with y hy
      simp [Set.domRestrict, not_lt_of_gt hpos, not_lt_of_gt hy]
  have hmul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      decide (a * b < 0) = (decide (a < 0) ^^ decide (b < 0)) := by
    rcases lt_or_gt_of_ne ha with ha | ha <;>
      rcases lt_or_gt_of_ne hb with hb | hb
    · simp [ha, hb, not_lt_of_gt (mul_pos_of_neg_of_neg ha hb)]
    · simp [ha, not_lt_of_gt hb, mul_neg_of_neg_of_pos ha hb]
    · simp [not_lt_of_gt ha, hb, mul_neg_of_pos_of_neg ha hb]
    · simp [not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt (mul_pos ha hb)]
  exact {
    baseSet := Z.baseSet
    isOpen_baseSet := Z.isOpen_baseSet
    indexAt := Z.indexAt
    mem_baseSet_at := Z.mem_baseSet_at
    coordChange := fun i j x b => b ^^ decide (coy M i j x < 0)
    coordChange_self := by
      intro i x hx b
      simp [qAO M i x hx, not_lt_of_gt (zero_lt_one : (0 : ℝ) < 1)]
    continuousOn_coordChange := by
      intro i j
      have hd : ContinuousOn (fun p : M × Bool => decide (coy M i j p.1 < 0))
          ((Z.baseSet i ∩ Z.baseSet j) ×ˢ univ) :=
        (hsign i j).comp continuous_fst.continuousOn (fun _ hp => hp.1)
      exact (show Continuous (fun p : Bool × Bool => p.1 ^^ p.2) from
        continuous_of_discreteTopology).comp_continuousOn
          (continuous_snd.continuousOn.prodMk hd)
    coordChange_comp := by
      intro i j k x hx b
      rw [qAP M i j k x hx,
        hmul _ _ (iJH M j k x ⟨hx.1.2, hx.2⟩)
          (iJH M i j x hx.1),
        Bool.xor_assoc, Bool.xor_comm (decide (coy M j k x < 0))]
  }
theorem zYl (i : atlas (Qa ℝ (Fin 3)) M)
    (x : M) (hx : x ∈ i.1.source) :
    coy M ((core M).indexAt x) i x =
      (mfderiv (𝓡 3) (𝓡 3) i.1 x).det := by
  unfold coy
  congr 1
  rw [MDifferentiableAt.mfderiv (mdifferentiableAt_atlas (I := 𝓡 3) i.2 hx)]
  rfl
abbrev TotalSpace := (core M).TotalSpace
abbrev proj : TotalSpace M → M := fun p => p.proj
theorem isCoveringMap : IsCoveringMap (proj M) := FiberBundle.isCoveringMap
theorem proj_surjective : Function.Surjective (proj M) := fun x => ⟨⟨x, false⟩, rfl⟩
theorem isQuotientMap : IsQuotientMap (proj M) :=
  (isCoveringMap M).isQuotientMap (proj_surjective M)
theorem zYm
    (i : atlas (Qa ℝ (Fin 3)) M) {K : Set M}
    (hK : Qj K) (hKi : K ⊆ (core M).baseSet i) :
    Qj (proj M ⁻¹' K) := by
  let e := ((core M).localTriv i).toOpenPartialHomeomorph
  have hsub : K ×ˢ (univ : Set Bool) ⊆ e.target := fun _ hp => ⟨hKi hp.1, trivial⟩
  have heq : proj M ⁻¹' K = e.symm '' (K ×ˢ (univ : Set Bool)) := by
    ext p
    constructor
    · intro hp
      refine ⟨e p, ⟨hp, trivial⟩, e.left_inv (hKi hp)⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
  rw [heq]
  exact (hK.prod isCompact_univ).image_of_continuousOn (e.symm.continuousOn.mono hsub)
theorem compactSpace [CompactSpace M] : CompactSpace (TotalSpace M) := by
  classical
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) M
  have hK (x : M) : ∃ K : Set M, Qj K ∧ x ∈ interior K ∧
      K ⊆ (core M).baseSet ((core M).indexAt x) :=
    exists_compact_subset ((core M).isOpen_baseSet _) ((core M).mem_baseSet_at x)
  choose K hcompact hmem hsub using hK
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  have heq : (⋃ x ∈ s, proj M ⁻¹' K x) = (univ : Set (TotalSpace M)) := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hs (mem_univ (proj M p)))
    exact mem_iUnion₂.mpr ⟨x, hx, show proj M p ∈ K x from interior_subset hpx⟩
  constructor
  rw [← heq]
  exact s.isCompact_biUnion fun x _ =>
    zYm M ((core M).indexAt x) (hcompact x) (hsub x)
theorem zYn
    (s : C(M, TotalSpace M)) (hs : ∀ x, proj M (s x) = x) :
    Nonempty (PoincareMT.eKF M) := by
  classical
  let D := core M
  let Z := tangentBundleCore (𝓡 3) M
  let signs : ∀ i, Z.baseSet i → Bool := fun i x => (D.localTriv i (s x)).2
  refine ⟨{
    frK := signs
    mxt := ?_
    mxu := ?_
  }⟩
  · intro i
    apply (IsLocallyConstant.iff_continuous _).2
    exact continuous_snd.comp ((D.localTriv i).continuousOn.comp_continuous
      (s.continuous.comp continuous_subtype_val) (by
        intro x
        change proj M (s (x : M)) ∈ Z.baseSet i
        rw [hs]
        exact x.2))
  · intro i j x hi hj
    have hi' : (s x).proj ∈ D.baseSet i := by
      change proj M (s x) ∈ Z.baseSet i
      rwa [hs]
    have hj' : (s x).proj ∈ D.baseSet j := by
      change proj M (s x) ∈ Z.baseSet j
      rwa [hs]
    have aae := D.coordChange_comp (D.indexAt (s x).proj) i j
      (s x).proj ⟨⟨D.mem_baseSet_at _, hi'⟩, hj'⟩ (s x).2
    change ((D.localTriv i (s x)).2 ^^
      decide (coy M i j (proj M (s x)) < 0)) =
        (D.localTriv j (s x)).2 at aae
    rw [hs] at aae
    have mo :
        0 < (if signs i ⟨x, hi⟩ = signs j ⟨x, hj⟩ then (1 : ℝ) else -1) *
          coy M i j x := by
      change 0 < (if (D.localTriv i (s x)).2 =
        (D.localTriv j (s x)).2 then (1 : ℝ) else -1) * coy M i j x
      rcases lt_or_gt_of_ne (iJH M i j x ⟨hi, hj⟩) with hneg | hpos
      · simp only [hneg, decide_true] at aae
        have hne : (D.localTriv i (s x)).2 ≠ (D.localTriv j (s x)).2 := by
          intro heq
          rw [← heq] at aae
          cases (D.localTriv i (s x)).2 <;> simp at aae
        simpa only [if_neg hne, neg_one_mul] using neg_pos.mpr hneg
      · have heq : (D.localTriv i (s x)).2 = (D.localTriv j (s x)).2 := by
          simpa [not_lt_of_gt hpos] using aae
        simpa only [if_pos heq, one_mul] using hpos
    simp only [coy, tangentBundleCore_coordChange, mfderiv_eq_fderiv, mfld_simps,
      fderivWithin_univ, ContinuousLinearMap.det, Function.comp_def] at mo ⊢
    convert! mo
def flip (p : TotalSpace M) : TotalSpace M := ⟨p.proj, !p.2⟩
@[simp] theorem zYo (p : TotalSpace M) : proj M (flip M p) = proj M p := rfl
@[simp] theorem flip_flip (p : TotalSpace M) : flip M (flip M p) = p := by
  rcases p with ⟨x, b⟩
  cases b <;> rfl
theorem tt8 (p : TotalSpace M) : flip M p ≠ p := by
  intro h
  have h' : Bool.not p.2 = p.2 := congrArg (fun q : TotalSpace M => q.2) h
  have hn (b : Bool) : Bool.not b ≠ b := by cases b <;> decide
  exact hn p.2 h'
@[simp] theorem zYp (i : atlas (EuclideanSpace ℝ (Fin 3)) M)
    (p : TotalSpace M) :
    ((core M).localTriv i (flip M p)).2 = !((core M).localTriv i p).2 := by
  classical
  change ((!p.2) ^^ decide (coy M ((core M).indexAt p.proj) i p.proj < 0)) =
    !(p.2 ^^ decide (coy M ((core M).indexAt p.proj) i p.proj < 0))
  cases p.2 <;>
    cases decide (coy M ((core M).indexAt p.proj) i p.proj < 0) <;> rfl
theorem gO8 : Qc (flip M) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply (FiberBundle.continuousAt_totalSpace Bool (flip M)).2
  refine ⟨(core M).continuous_proj.continuousAt, ?_⟩
  change ContinuousAt (fun q => ((core M).localTriv ((core M).indexAt p.proj)
    (flip M q)).2) p
  simp only [zYp]
  exact (show Continuous (fun b : Bool => !b) from continuous_of_discreteTopology).continuousAt.comp
    (continuous_snd.continuousAt.comp
      (((core M).localTrivAt p.proj).continuousAt (by
        change p.proj ∈ (core M).baseSet ((core M).indexAt p.proj)
        exact (core M).mem_baseSet_at p.proj)))
noncomputable def zYq : TotalSpace M ≃ₜ TotalSpace M where
  toFun := flip M
  invFun := flip M
  left_inv := flip_flip M
  right_inv := flip_flip M
  continuous_toFun := gO8 M
  continuous_invFun := gO8 M
private theorem mxv {Y : Type*} [Qe Y]
    (f : TotalSpace M → Y) (hf : Qc f)
    (aCw : ∀ p, f (flip M p) = f p) :
    Qc (fun x => f (⟨x, false⟩ : TotalSpace M)) := by
  apply (isQuotientMap M).continuous_iff.mpr
  have heq : (fun x => f (⟨x, false⟩ : TotalSpace M)) ∘ proj M = f := by
    funext p
    rcases p with ⟨x, b⟩
    cases b
    · rfl
    · exact (aCw ⟨x, false⟩).symm
  rwa [heq]
theorem zYr
    (f : TotalSpace M → Bool) (hf : Qc f)
    (aCw : ∀ p, f (flip M p) ≠ f p) :
    Nonempty (PoincareMT.eKF M) := by
  classical
  let select : TotalSpace M → TotalSpace M := fun p => if f p then flip M p else p
  have hc : IsClopen {p : TotalSpace M | f p = true} :=
    (isClopen_discrete {true}).preimage hf
  have hcont : Qc select := by
    apply Continuous.if _ (gO8 M) continuous_id
    intro p hp
    simp [hc.frontier_eq] at hp
  have hinv (p : TotalSpace M) : select (flip M p) = select p := by
    have hp := aCw p
    cases h0 : f p <;> cases h1 : f (flip M p) <;>
      simp_all [select]
  let s : C(M, TotalSpace M) :=
    ⟨fun x => select (⟨x, false⟩ : TotalSpace M),
      mxv M select hcont hinv⟩
  apply zYn M s
  intro x
  change proj M (select ⟨x, false⟩) = x
  dsimp [select]
  split <;> rfl
theorem tt2 [ConnectedSpace M]
    (hno : ¬ Nonempty (PoincareMT.eKF M)) :
    ConnectedSpace (TotalSpace M) := by
  classical
  have hpre : PreconnectedSpace (TotalSpace M) := by
    apply preconnectedSpace_of_forall_constant
    intro f hf p q
    let parity : TotalSpace M → Bool := fun r => f r ^^ f (flip M r)
    have gO9 : Qc parity :=
      (show Continuous (fun b : Bool × Bool => b.1 ^^ b.2) from
        continuous_of_discreteTopology).comp (hf.prodMk (hf.comp (gO8 M)))
    have hinv (r : TotalSpace M) : parity (flip M r) = parity r := by
      simp only [parity, flip_flip, Bool.xor_comm]
    let g : M → Bool := fun x => parity (⟨x, false⟩ : TotalSpace M)
    have hg : Qc g := mxv M parity gO9 hinv
    have hg_eq (r : TotalSpace M) : g (proj M r) = parity r := by
      rcases r with ⟨x, b⟩
      cases b
      · rfl
      · exact (hinv ⟨x, false⟩).symm
    have hconstant (r : TotalSpace M) : parity r = parity p := by
      rw [← hg_eq r, ← hg_eq p]
      exact ((IsLocallyConstant.iff_continuous _).mpr hg).apply_eq_of_preconnectedSpace _ _
    cases hp : parity p
    · have aap (r : TotalSpace M) : f (flip M r) = f r := by
        have hr : (f r ^^ f (flip M r)) = false := (hconstant r).trans hp
        cases h0 : f r <;> cases h1 : f (flip M r) <;> simp_all
      have hbase : Qc (fun x => f (⟨x, false⟩ : TotalSpace M)) :=
        mxv M f hf aap
      have hdesc (r : TotalSpace M) : f (⟨proj M r, false⟩ : TotalSpace M) = f r := by
        rcases r with ⟨x, b⟩
        cases b
        · rfl
        · exact (aap ⟨x, false⟩).symm
      rw [← hdesc p, ← hdesc q]
      exact ((IsLocallyConstant.iff_continuous _).mpr hbase).apply_eq_of_preconnectedSpace _ _
    · exfalso
      apply hno (zYr M f hf _)
      intro r heq
      have hr : (f r ^^ f (flip M r)) = true := (hconstant r).trans hp
      rw [heq, Bool.xor_self] at hr
      contradiction
  let := hpre
  exact ⟨⟨⟨Classical.choice (inferInstance : Nonempty M), false⟩⟩⟩
end Poincare.Topology.czc
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace Poincare.Topology
theorem lCt
    {M : Type u} [Qe M]
    [ChartedSpace (Qa ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace M] :
    Nonempty (PoincareMT.eKF M) := by
  classical
  let Z := tangentBundleCore (𝓡 3) M
  let det := fun (i j : atlas (Qa ℝ (Fin 3)) M) (x : M) =>
    (Z.coordChange i j x).det
  have hself (i) (x : M) (hx : x ∈ Z.baseSet i) : det i i x = 1 := by
    have hid : (Z.coordChange i i x).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact Z.coordChange_self i x hx v
    change LinearMap.det (Z.coordChange i i x).toLinearMap = 1
    rw [hid, LinearMap.det_id]
  have hcomp (i j k) (x : M)
      (hx : x ∈ Z.baseSet i ∩ Z.baseSet j ∩ Z.baseSet k) :
      det i k x = det j k x * det i j x := by
    dsimp only [det]
    rw [← Z.coordChange_linear_comp i j k x hx]
    exact LinearMap.det_comp _ _
  have hnonzero (i j) (x : M) (hx : x ∈ Z.baseSet i ∩ Z.baseSet j) :
      det i j x ≠ 0 := by
    have yQ := hcomp i j i x ⟨hx, hx.1⟩
    rw [hself i x hx.1] at yQ
    intro hzero
    rw [hzero, mul_zero] at yQ
    exact one_ne_zero yQ
  have hsign (i j) : ContinuousOn (fun x => decide (det i j x < 0))
      (Z.baseSet i ∩ Z.baseSet j) := by
    have hd : Qc (fun x : ↑(Z.baseSet i ∩ Z.baseSet j) => det i j x) :=
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (Z.continuousOn_coordChange i j)).domRestrict
    rw [continuousOn_iff_continuous_domRestrict]
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    rcases lt_or_gt_of_ne (hnonzero i j x x.2) with hneg | hpos
    · filter_upwards [Filter.Tendsto.eventually_lt_const hneg hd.continuousAt] with y hy
      simp [Set.domRestrict, hneg, hy]
    · filter_upwards [Filter.Tendsto.eventually_const_lt hpos hd.continuousAt] with y hy
      simp [Set.domRestrict, not_lt_of_gt hpos, not_lt_of_gt hy]
  have hmul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      decide (a * b < 0) = (decide (a < 0) ^^ decide (b < 0)) := by
    rcases lt_or_gt_of_ne ha with ha | ha <;>
      rcases lt_or_gt_of_ne hb with hb | hb
    · simp [ha, hb, not_lt_of_gt (mul_pos_of_neg_of_neg ha hb)]
    · simp [ha, not_lt_of_gt hb, mul_neg_of_neg_of_pos ha hb]
    · simp [not_lt_of_gt ha, hb, mul_neg_of_pos_of_neg ha hb]
    · simp [not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt (mul_pos ha hb)]
  let D : FiberBundleCore (atlas (Qa ℝ (Fin 3)) M) M Bool := {
    baseSet := Z.baseSet
    isOpen_baseSet := Z.isOpen_baseSet
    indexAt := Z.indexAt
    mem_baseSet_at := Z.mem_baseSet_at
    coordChange := fun i j x b => b ^^ decide (det i j x < 0)
    coordChange_self := by
      intro i x hx b
      simp [hself i x hx, not_lt_of_gt (zero_lt_one : (0 : ℝ) < 1)]
    continuousOn_coordChange := by
      intro i j
      have hd : ContinuousOn (fun p : M × Bool => decide (det i j p.1 < 0))
          ((Z.baseSet i ∩ Z.baseSet j) ×ˢ univ) :=
        (hsign i j).comp continuous_fst.continuousOn (fun _ hp => hp.1)
      exact (show Continuous (fun p : Bool × Bool => p.1 ^^ p.2) from
        continuous_of_discreteTopology).comp_continuousOn
          (continuous_snd.continuousOn.prodMk hd)
    coordChange_comp := by
      intro i j k x hx b
      rw [hcomp i j k x hx,
        hmul _ _ (hnonzero j k x ⟨hx.1.2, hx.2⟩) (hnonzero i j x hx.1),
        Bool.xor_assoc, Bool.xor_comm (decide (det j k x < 0))]
  }
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  have hcover : IsCoveringMap D.proj := FiberBundle.isCoveringMap
  let x0 : M := Classical.choice ((simply_connected_iff_unique_homotopic M).mp
    inferInstance).1
  obtain ⟨bwC, adi, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id M) x0 (⟨x0, false⟩ : D.TotalSpace) rfl
  have r8 (x : M) : (bwC x).proj = x := congrFun adi.2 x
  let signs : ∀ i, Z.baseSet i → Bool :=
    fun i x => (D.localTriv i (bwC x)).2
  refine ⟨{
    frK := signs
    mxt := ?_
    mxu := ?_
  }⟩
  · intro i
    apply (IsLocallyConstant.iff_continuous _).2
    exact continuous_snd.comp ((D.localTriv i).continuousOn.comp_continuous
      (bwC.continuous.comp continuous_subtype_val) (by
        intro x
        change (bwC (x : M)).proj ∈ Z.baseSet i
        rw [r8]
        exact x.2))
  · intro i j x hi hj
    have hi' : (bwC x).proj ∈ D.baseSet i := by
      change (bwC x).proj ∈ Z.baseSet i
      rwa [r8]
    have hj' : (bwC x).proj ∈ D.baseSet j := by
      change (bwC x).proj ∈ Z.baseSet j
      rwa [r8]
    have aae := D.coordChange_comp (D.indexAt (bwC x).proj) i j
      (bwC x).proj ⟨⟨D.mem_baseSet_at _, hi'⟩, hj'⟩ (bwC x).2
    change ((D.localTriv i (bwC x)).2 ^^
      decide (det i j (bwC x).proj < 0)) =
        (D.localTriv j (bwC x)).2 at aae
    rw [r8] at aae
    have mo :
        0 < (if signs i ⟨x, hi⟩ = signs j ⟨x, hj⟩ then (1 : ℝ) else -1) *
          det i j x := by
      change 0 < (if (D.localTriv i (bwC x)).2 =
        (D.localTriv j (bwC x)).2 then (1 : ℝ) else -1) * det i j x
      rcases lt_or_gt_of_ne (hnonzero i j x ⟨hi, hj⟩) with hneg | hpos
      · simp only [hneg, decide_true] at aae
        have hne : (D.localTriv i (bwC x)).2 ≠
            (D.localTriv j (bwC x)).2 := by
          intro heq
          rw [← heq] at aae
          cases (D.localTriv i (bwC x)).2 <;> simp at aae
        simpa only [if_neg hne, neg_one_mul] using neg_pos.mpr hneg
      · have heq : (D.localTriv i (bwC x)).2 =
            (D.localTriv j (bwC x)).2 := by
          simpa [not_lt_of_gt hpos] using aae
        simpa only [if_pos heq, one_mul] using hpos
    simp only [det, Z, tangentBundleCore_coordChange, mfderiv_eq_fderiv, mfld_simps,
      fderivWithin_univ, ContinuousLinearMap.det, Function.comp_def] at mo ⊢
    convert! mo
end Poincare.Topology
end
section
open scoped BigOperators
namespace Poincare.Topology
variable {N : Nat}
noncomputable def b2R (N : Nat) : Real := 1 / (16 * (N + 1 : Real))
set_option maxHeartbeats 4000000 in
theorem zYL (h : Real) (hh : 0 < h)
    (w : (Fin N → Int) → Qa Real (Fin N))
    (hw : ∀ z, dist (w z) (by7 h z) ≤ b2R N * h) :
    ∃ H : Qa Real (Fin N) ≃ₜ Qa Real (Fin N),
      (∀ z, H (by7 h z) = w z) ∧
      (∀ x, dist (H x) x ≤ b2R N * h) ∧
      Qr (1 / 4 : NNReal) (fun x => H x - x) ∧
      (∀ z pi, ∃ A : Qa Real (Fin N) →ᵃ[Real]
          Qa Real (Fin N),
        ∀ x ∈ convexHull Real (bhV (N := N) h z pi :
          Set (Qa Real (Fin N))), H x = A x) := by
  classical
  let E := Qa Real (Fin N)
  let Q := (Fin N → Int) × Equiv.Perm (Fin N)
  let C (q : Q) := convexHull Real (bhV h q.1 q.2 : Set E)
  have hratio : 0 < b2R N := by
    unfold b2R
    positivity
  have hinj : Function.Injective (by7 (N := N) h) := by
    intro a b hab
    funext i
    have hi := congrArg (fun x : E => x i) hab
    change h * (a i : Real) = h * (b i : Real) at hi
    exact_mod_cast mul_left_cancel₀ hh.ne' hi
  have hc0 (z : Fin N → Int) (pi : Equiv.Perm (Fin N)) :
      bgf h z pi 0 = by7 h z := by
    apply congrArg (by7 h)
    funext i
    simp
  have hsne (q : Q) : (bhV h q.1 q.2).Nonempty :=
    ⟨bgf h q.1 q.2 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hlocal (q : Q) : ∃ A : E →ᵃ[Real] E,
      (∀ k : Fin (N + 1), A (bgf h q.1 q.2 k) =
        w (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0) -
          bgf h q.1 q.2 k) ∧ Qr (1 / 4 : NNReal) A := by
    let c := bgf h q.1 q.2
    let d (k : Fin (N + 1)) :=
      w (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0) - c k
    let b (i : Fin N) : E →ᵃ[Real] Real :=
      (EuclideanSpace.projₗ (q.2 i)).toAffineMap -
        AffineMap.const Real E (h * (q.1 (q.2 i) : Real))
    let L (k : Fin (N + 1)) : E →ᵃ[Real] Real :=
      (if hk : 0 < k.val then b ⟨k.val - 1, by omega⟩ else AffineMap.const Real E h) -
        (if hk : k.val < N then b ⟨k.val, hk⟩ else 0)
    have atC (i : Fin N) (j : Fin (N + 1)) :
        b i (c j) = if i.val < j.val then h else 0 := by
      change h * ((q.1 (q.2 i) + if (q.2.symm (q.2 i)).val < j.val then 1 else 0 : Int) : Real) -
        h * (q.1 (q.2 i) : Real) = _
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> push_cast <;> ring
    have hcoeff (k j : Fin (N + 1)) :
        (if 0 < k.val then (if k.val - 1 < j.val then h else 0) else h) -
          (if k.val < N then (if k.val < j.val then h else 0) else 0) =
            if k = j then h else 0 := by
      by_cases hkj : k = j
      · subst j
        by_cases hk : 0 < k.val
        · have hp : k.val - 1 < k.val := by omega
          simp only [if_pos hk, if_pos hp, lt_self_iff_false, if_false,
            ite_self, if_true, sub_zero]
        · simp only [if_neg hk, lt_self_iff_false, if_false, ite_self, if_true, sub_zero]
      · have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
        split_ifs <;> (try simp_all only [sub_zero, sub_self]) <;> omega
    have hL (k j : Fin (N + 1)) : L k (c j) = if k = j then h else 0 := by
      by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
      · simpa only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          atC, Fin.val_mk, if_pos hp, if_pos hn] using hcoeff k j
      · simpa only [L, dif_pos hp, dif_neg hn, sub_zero, atC, Fin.val_mk,
          if_pos hp, if_neg hn] using hcoeff k j
      · simpa only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          AffineMap.const_apply, atC, Fin.val_mk, if_neg hp, if_pos hn] using hcoeff k j
      · simpa only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply,
          if_neg hp, if_neg hn] using hcoeff k j
    have hLd (k : Fin (N + 1)) (x y : E) : |L k x - L k y| ≤ 2 * dist x y := by
      have hb (i : Fin N) : |b i x - b i y| ≤ dist x y := by
        change |(x (q.2 i) - h * (q.1 (q.2 i) : Real)) -
          (y (q.2 i) - h * (q.1 (q.2 i) : Real))| ≤ dist x y
        simpa only [sub_sub_sub_cancel_right, Real.dist_eq] using PiLp.dist_apply_le x y (q.2 i)
      by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
      · simp only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply]
        rw [show (b ⟨k.val - 1, _⟩ x - b ⟨k.val, _⟩ x) -
            (b ⟨k.val - 1, _⟩ y - b ⟨k.val, _⟩ y) =
            (b ⟨k.val - 1, _⟩ x - b ⟨k.val - 1, _⟩ y) -
              (b ⟨k.val, _⟩ x - b ⟨k.val, _⟩ y) by ring]
        exact (abs_sub _ _).trans (by linarith [hb ⟨k.val - 1, by omega⟩, hb ⟨k.val, hn⟩])
      · simp only [L, dif_pos hp, dif_neg hn, sub_zero]
        exact (hb ⟨k.val - 1, by omega⟩).trans (by linarith [dist_nonneg (x := x) (y := y)])
      · simp only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          AffineMap.const_apply]
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (hb ⟨k.val, hn⟩).trans (by linarith [dist_nonneg (x := x) (y := y)])
      · simp only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply, sub_self, abs_zero]
        positivity
    let A : E →ᵃ[Real] E :=
      { toFun := fun x => h⁻¹ • ∑ k, L k x • d k
        linear := h⁻¹ • ∑ k, (L k).linear.smulRight (d k)
        map_vadd' := by
          intro x v
          change h⁻¹ • (∑ k, L k (v +ᵥ x) • d k) =
            (h⁻¹ • ∑ k, (L k).linear.smulRight (d k)) v +ᵥ
              h⁻¹ • ∑ k, L k x • d k
          simp_rw [AffineMap.map_vadd]
          simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.sum_apply,
            LinearMap.smulRight_apply, add_smul, Finset.sum_add_distrib, smul_add] }
    refine ⟨A, ?_, ?_⟩
    · intro j
      change h⁻¹ • (∑ k, L k (c j) • d k) = d j
      simp only [hL, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change ‖h⁻¹ • (∑ k, L k x • d k) - h⁻¹ • (∑ k, L k y • d k)‖ ≤
        (1 / 4 : Real) * dist x y
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← sub_smul]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
      have hd (k : Fin (N + 1)) : ‖d k‖ ≤ b2R N * h := by
        change ‖w (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0) -
          by7 h (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0)‖ ≤ _
        simpa only [dist_eq_norm] using
          hw (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0)
      calc
        h⁻¹ * ‖∑ k, (L k x - L k y) • d k‖ ≤
            h⁻¹ * ∑ k, |L k x - L k y| * ‖d k‖ := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
          simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ
            (fun k => (L k x - L k y) • d k)
        _ ≤ h⁻¹ * ∑ _k : Fin (N + 1), (2 * dist x y) * (b2R N * h) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
          exact Finset.sum_le_sum fun k _ =>
            mul_le_mul (hLd k x y) (hd k) (norm_nonneg _) (by positivity)
        _ = (1 / 8 : Real) * dist x y := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          unfold b2R
          field_simp [hh.ne', show (N : Real) + 1 ≠ 0 by positivity]
          ring
        _ ≤ (1 / 4 : Real) * dist x y := by linarith [dist_nonneg (x := x) (y := y)]
  let A (q : Q) := (hlocal q).choose
  have hAv (q : Q) (k : Fin (N + 1)) := (hlocal q).choose_spec.1 k
  have hAl (q : Q) : Qr (1 / 4 : NNReal) (A q) := (hlocal q).choose_spec.2
  have hpoint (q : Q) (a : Fin N → Int)
      (ha : by7 h a ∈ bhV h q.1 q.2) :
      A q (by7 h a) = w a - by7 h a := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ha
    have he : (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0) = a := hinj hk
    simpa only [he, hk] using hAv q k
  have cQ (q : Q) (x : E) (hx : x ∈ C q) : ‖A q x‖ ≤ b2R N * h := by
    have hx' : A q x ∈ Metric.closedBall (0 : E) (b2R N * h) := by
      apply convexHull_min (t := (A q) ⁻¹' Metric.closedBall (0 : E) (b2R N
        * h)) ?_
        (Convex.affine_preimage (A q) (convex_closedBall _ _)) hx
      intro v hv
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      change dist (A q (bgf h q.1 q.2 k)) 0 ≤ _
      rw [dist_zero_right, hAv]
      change ‖w (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0) -
        by7 h (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0)‖ ≤ _
      simpa only [dist_eq_norm] using
        hw (fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx'
  have hcover (x : E) : ∃ q : Q, x ∈ C q := by
    obtain ⟨B, hB⟩ := exists_nat_gt (‖x‖ / h)
    have hp : 0 < B := by
      exact_mod_cast lt_of_le_of_lt (div_nonneg (norm_nonneg x) hh.le) hB
    have hb : ‖x‖ < (B : Real) * h := (div_lt_iff₀ hh).mp hB
    obtain ⟨K, hK, _, oD⟩ := gPk (N := N) h hh B hp
    have hx : x ∈ K.space := by
      rw [oD]
      intro i
      have hi : |x i| ≤ ‖x‖ := by
        simpa only [Real.dist_eq, WithLp.ofLp_zero, Pi.zero_apply, sub_zero,
          dist_zero_right, Real.norm_eq_abs] using PiLp.dist_apply_le x 0 i
      constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    rw [hK] at hs
    obtain ⟨_, z, pi, _, hsub⟩ := hs
    exact ⟨⟨z, pi⟩, convexHull_mono hsub hxs⟩
  have hagree (q r : Q) (x : E) (hx : x ∈ C q) (hy : x ∈ C r) : A q x = A r x := by
    let B := (∑ i : Fin N, ((q.1 i).natAbs + (r.1 i).natAbs)) + 1
    have hbound (i : Fin N) :
        -(B : Int) ≤ q.1 i ∧ q.1 i < B ∧ -(B : Int) ≤ r.1 i ∧ r.1 i < B := by
      have hi : (q.1 i).natAbs + (r.1 i).natAbs < B :=
        Nat.lt_succ_of_le (Finset.single_le_sum
          (fun j _ => Nat.zero_le ((q.1 j).natAbs + (r.1 j).natAbs)) (Finset.mem_univ i))
      have hq : |q.1 i| < (B : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (q.1 i).natAbs < B by omega)
      have hr : |r.1 i| < (B : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (show (r.1 i).natAbs < B by omega)
      exact ⟨(abs_lt.mp hq).1.le, (abs_lt.mp hq).2, (abs_lt.mp hr).1.le, (abs_lt.mp hr).2⟩
    obtain ⟨K, hK, _, _⟩ := gPk (N := N) h hh B (Nat.succ_pos _)
    have hq : bhV h q.1 q.2 ∈ K.faces := by
      rw [hK]
      exact ⟨hsne q, q.1, q.2, fun i => ⟨(hbound i).1, (hbound i).2.1⟩, Finset.Subset.refl _⟩
    have hr : bhV h r.1 r.2 ∈ K.faces := by
      rw [hK]
      exact ⟨hsne r, r.1, r.2, fun i => (hbound i).2.2, Finset.Subset.refl _⟩
    have hxy : x ∈ convexHull Real ((bhV h q.1 q.2 : Set E) ∩
        (bhV h r.1 r.2 : Set E)) := by
      rw [← K.convexHull_inter_convexHull hq hr]
      exact ⟨hx, hy⟩
    refine affineSpan_induction ((convexHull_subset_affineSpan _) hxy) ?_ ?_
    · intro v hv
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv.1
      let a : Fin N → Int := fun i => q.1 i + if (q.2.symm i).val < k.val then 1 else 0
      have hpa : by7 h a = v := hk
      rw [← hpa, hpoint q a (hpa.symm ▸ hv.1), hpoint r a (hpa.symm ▸ hv.2)]
    · intro a v y z hv hy hz
      simp only [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub, hv, hy, hz]
  let u (x : E) := A (hcover x).choose x
  have hueq (q : Q) (x : E) (hx : x ∈ C q) : u x = A q x :=
    hagree (hcover x).choose q x (hcover x).choose_spec hx
  have z0H (x : E) : ‖u x‖ ≤ b2R N * h :=
    cQ _ x (hcover x).choose_spec
  have z0I (a : Fin N → Int) : u (by7 h a) = w a - by7 h a := by
    let q : Q := ⟨a, Equiv.refl _⟩
    have hv : by7 h a ∈ bhV h q.1 q.2 := by
      rw [← hc0 a q.2]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    rw [hueq q _ (subset_convexHull Real _ hv), hpoint q a hv]
  have hul : Qr (1 / 4 : NNReal) u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let g := AffineMap.lineMap (k := Real) x y
    have hg : Qc g := (_root_.lipschitzWith_lineMap x y).continuous
    let J (q : Q) : Set Real := Set.Icc 0 1 ∩ g ⁻¹' C q
    have gPl (q : Q) : Qj (J q) :=
      isCompact_Icc.inter_right
        (((bhV h q.1 q.2).finite_toSet.isClosed_convexHull Real).preimage hg)
    have z0J (q : Q) : Convex Real (J q) :=
      (convex_Icc 0 1).inter (Convex.affine_preimage g (convex_convexHull Real _))
    let S := {q : Q | (J q).Nonempty}
    have hS : S.Finite := by
      apply (j8S h hh x (dist x y)).subset
      rintro q ⟨t, ht, hqt⟩
      refine ⟨g t, hqt, ?_⟩
      apply segment_subset_closedBall_left x y
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    let lo (q : Q) := sInf (J q)
    let hi (q : Q) := sSup (J q)
    have hlo (q : Q) (hq : q ∈ S) : lo q ∈ J q := (gPl q).sInf_mem hq
    have hhi (q : Q) (hq : q ∈ S) : hi q ∈ J q := (gPl q).sSup_mem hq
    have aAb (q : Q) (hq : q ∈ S) {t : Real} (ht : lo q ≤ t ∧ t ≤ hi q) : t ∈ J q := by
      apply (z0J q).ordConnected.out (hlo q hq) (hhi q hq)
      exact ht
    let T : Finset Real := {0, 1} ∪ hS.toFinset.biUnion (fun q => {lo q, hi q})
    have hT0 : (0 : Real) ∈ T := by simp [T]
    have hT1 : (1 : Real) ∈ T := by simp [T]
    have rP (q : Q) (hq : q ∈ S) : lo q ∈ T ∧ hi q ∈ T := by
      constructor <;> apply Finset.mem_union_right _ <;>
        apply Finset.mem_biUnion.mpr <;> exact ⟨q, hS.mem_toFinset.mpr hq, by simp⟩
    have hT (t : Real) (ht : t ∈ T) : t ∈ Set.Icc (0 : Real) 1 := by
      rcases Finset.mem_union.mp ht with ht | ht
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> constructor <;> norm_num
      · obtain ⟨q, hq, ht⟩ := Finset.mem_biUnion.mp ht
        have hq' := hS.mem_toFinset.mp hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (hlo q hq').1
        · exact (hhi q hq').1
    have hstep (a b : Real) (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
        (hempty : ∀ c ∈ T, ¬(a < c ∧ c < b)) :
        dist (u (g a)) (u (g b)) ≤ (1 / 4 : Real) * (b - a) * dist x y := by
      let t := (a + b) / 2
      have ht : t ∈ Set.Icc (0 : Real) 1 := by
        constructor <;> dsimp [t] <;> linarith [(hT a ha).1, (hT b hb).2]
      obtain ⟨q, hqt⟩ := hcover (g t)
      have hq : q ∈ S := ⟨t, ht, hqt⟩
      have hlo' : lo q ≤ t := csInf_le (gPl q).bddBelow ⟨ht, hqt⟩
      have bZX : t ≤ hi q := le_csSup (gPl q).bddAbove ⟨ht, hqt⟩
      have hla : lo q ≤ a := by
        by_contra hn
        apply hempty (lo q) (rP q hq).1
        exact ⟨lt_of_not_ge hn, by dsimp [t] at hlo'; linarith⟩
      have hbh : b ≤ hi q := by
        by_contra hn
        apply hempty (hi q) (rP q hq).2
        exact ⟨by dsimp [t] at bZX; linarith, lt_of_not_ge hn⟩
      have hqa := (aAb q hq ⟨hla, hab.le.trans hbh⟩).2
      have hqb := (aAb q hq ⟨hla.trans hab.le, hbh⟩).2
      rw [hueq q _ hqa, hueq q _ hqb]
      have hd := (hAl q).dist_le_mul (g a) (g b)
      rw [_root_.dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab.le)] at hd
      norm_num at hd ⊢
      nlinarith
    have hchain : ∀ m : Nat, ∀ a b : Real, a ∈ T → b ∈ T → a ≤ b →
        (T.filter (fun t => a < t ∧ t < b)).card = m →
        dist (u (g a)) (u (g b)) ≤ (1 / 4 : Real) * (b - a) * dist x y := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro a b ha hb hab hm
        rcases eq_or_lt_of_le hab with rfl | hab
        · rw [dist_self, sub_self, mul_zero, zero_mul]
        by_cases he : (T.filter (fun t => a < t ∧ t < b)).Nonempty
        · obtain ⟨c, hc⟩ := he
          have hcT := (Finset.mem_filter.mp hc).1
          have hac := (Finset.mem_filter.mp hc).2.1
          have hcb := (Finset.mem_filter.mp hc).2.2
          have hl : (T.filter (fun t => a < t ∧ t < c)).card < m := by
            rw [← hm]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro t ht
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
                (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2.trans hcb⟩
            · intro heq
              have hmem := heq.symm ▸ hc
              exact (lt_irrefl c) (Finset.mem_filter.mp hmem).2.2
          have hr : (T.filter (fun t => c < t ∧ t < b)).card < m := by
            rw [← hm]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro t ht
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
                hac.trans (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2⟩
            · intro heq
              have hmem := heq.symm ▸ hc
              exact (lt_irrefl c) (Finset.mem_filter.mp hmem).2.1
          have hl' := ih _ hl a c ha hcT hac.le rfl
          have hr' := ih _ hr c b hcT hb hcb.le rfl
          have hd := dist_triangle (u (g a)) (u (g c)) (u (g b))
          nlinarith
        · apply hstep a b ha hb hab
          intro c hc hmid
          exact he ⟨c, Finset.mem_filter.mpr ⟨hc, hmid⟩⟩
    have ht := hchain _ 0 1 hT0 hT1 zero_le_one rfl
    simpa only [g, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      sub_zero, mul_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using ht
  let F (x : E) := x + u x
  have hanti : AntilipschitzWith (4 / 3 : NNReal) F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have hu := hul.dist_le_mul x y
    have he : x - y = (F x - F y) - (u x - u y) := by dsimp [F]; abel
    have hd := norm_sub_le (F x - F y) (u x - u y)
    rw [← he] at hd
    simp only [← dist_eq_norm] at hd
    norm_num at hu ⊢
    linarith
  have ate (y : E) : ContractingWith (1 / 4 : NNReal) (fun x => y - u x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    simpa only [dist_sub_left] using hul.dist_le_mul x z
  let G (y : E) := ContractingWith.fixedPoint (fun x => y - u x) (ate y)
  have hFG (y : E) : F (G y) = y := by
    have he := (ate y).fixedPoint_isFixedPt
    change y - u (G y) = G y at he
    exact (sub_eq_iff_eq_add.mp he).symm
  have hGF (x : E) : G (F x) = x := hanti.injective (hFG (F x))
  let H : E ≃ₜ E :=
    { toEquiv := ⟨F, G, hGF, hFG⟩
      continuous_toFun := continuous_id.add hul.continuous
      continuous_invFun := (hanti.to_rightInverse hFG).continuous }
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro a
    change by7 h a + u (by7 h a) = w a
    rw [z0I, add_sub_cancel]
  · intro x
    change dist (x + u x) x ≤ _
    simpa only [dist_eq_norm, add_sub_cancel_left] using z0H x
  · change Qr (1 / 4 : NNReal) (fun x : E => x + u x - x)
    simpa only [add_sub_cancel_left] using hul
  · intro z pi
    refine ⟨AffineMap.id Real E + A ⟨z, pi⟩, ?_⟩
    intro x hx
    change x + u x = x + A ⟨z, pi⟩ x
    rw [hueq ⟨z, pi⟩ x hx]
set_option maxHeartbeats 4000000 in
theorem zYM (h : Real) (hh : 0 < h)
    (B : Nat) (hB : 0 < B)
    (H : Qa Real (Fin N) ≃ₜ Qa Real (Fin N))
    (hH : Qr (1 / 4 : NNReal) (fun x => H x - x))
    (aWW : ∀ z pi, ∃ A : Qa Real (Fin N) →ᵃ[Real]
        Qa Real (Fin N),
      ∀ x ∈ convexHull Real (bhV (N := N) h z pi :
        Set (Qa Real (Fin N))), H x = A x) :
    ∃ K : Geometry.SimplicialComplex Real (Qa Real (Fin N)),
      K.faces = {s | ∃ t ∈ dsz h B, s = t.image H} ∧
      Set.Finite K.faces ∧
      K.space = H '' {x | ∀ i : Fin N,
        -(B : Real) * h ≤ x i ∧ x i ≤ (B : Real) * h} ∧
      (∀ s ∈ K.faces, s.card ≤ N + 1 ∧
        Metric.diam (convexHull Real (s : Set (Qa Real (Fin N)))) ≤
          2 * (N + 1 : Real) * h ∧
        (2 ≤ s.card → ∀ v ∈ s,
          h / 4 ≤ Metric.infDist v
            (affineSpan Real ((s.erase v : Finset (Qa Real (Fin N))) :
              Set (Qa Real (Fin N))) : Set (Qa Real (Fin N))))) ∧
      (∀ v ∈ K.vertices,
        Set.ncard {s | s ∈ K.faces ∧ v ∈ s} ≤ dHg N) := by
  classical
  let E := Qa Real (Fin N)
  have ahv : Qr (5 / 4 : NNReal) H := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := hH.dist_le_mul x y
    have he : H x - H y = (x - y) + ((H x - x) - (H y - y)) := by abel
    have hn := norm_add_le (x - y) ((H x - x) - (H y - y))
    rw [← he] at hn
    simp only [← dist_eq_norm] at hn
    change dist (H x - x) (H y - y) ≤ (1 / 4 : Real) * dist x y at hd
    change dist (H x) (H y) ≤ (5 / 4 : Real) * dist x y
    linarith
  have aj7 (z : Fin N → Int) (pi : Equiv.Perm (Fin N)) (A : E →ᵃ[Real] E)
      (hA : ∀ x ∈ convexHull Real (bhV h z pi : Set E), H x = A x) :
      ∀ v : E, ‖A.linear v - v‖ ≤ (1 / 4 : Real) * ‖v‖ := by
    let c := bgf h z pi
    let b (i : Fin N) : E →ᵃ[Real] Real :=
      (EuclideanSpace.projₗ (pi i)).toAffineMap - AffineMap.const Real E (h * (z (pi i) : Real))
    let L (k : Fin (N + 1)) : E →ᵃ[Real] Real :=
      (if hk : 0 < k.val then b ⟨k.val - 1, by omega⟩ else AffineMap.const Real E h) -
        (if hk : k.val < N then b ⟨k.val, hk⟩ else 0)
    have atC (i : Fin N) (j : Fin (N + 1)) : b i (c j) = if i.val < j.val then h else 0 := by
      change h * ((z (pi i) + if (pi.symm (pi i)).val < j.val then 1 else 0 : Int) : Real) -
        h * (z (pi i) : Real) = _
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> push_cast <;> ring
    have hcoeff (k j : Fin (N + 1)) :
        (if 0 < k.val then (if k.val - 1 < j.val then h else 0) else h) -
          (if k.val < N then (if k.val < j.val then h else 0) else 0) =
            if k = j then h else 0 := by
      by_cases hkj : k = j
      · subst j
        by_cases hk : 0 < k.val
        · have hp : k.val - 1 < k.val := by omega
          simp only [if_pos hk, if_pos hp, lt_self_iff_false, if_false,
            ite_self, if_true, sub_zero]
        · simp only [if_neg hk, lt_self_iff_false, if_false, ite_self, if_true, sub_zero]
      · have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
        split_ifs <;> (try simp_all only [sub_zero, sub_self]) <;> omega
    have hL (k j : Fin (N + 1)) : L k (c j) = if k = j then h else 0 := by
      by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
      · simpa only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          atC, Fin.val_mk, if_pos hp, if_pos hn] using hcoeff k j
      · simpa only [L, dif_pos hp, dif_neg hn, sub_zero, atC, Fin.val_mk,
          if_pos hp, if_neg hn] using hcoeff k j
      · simpa only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          AffineMap.const_apply, atC, Fin.val_mk, if_neg hp, if_pos hn] using hcoeff k j
      · simpa only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply,
          if_neg hp, if_neg hn] using hcoeff k j
    have hLd (k : Fin (N + 1)) (x y : E) : |L k x - L k y| ≤ 2 * dist x y := by
      have hb (i : Fin N) : |b i x - b i y| ≤ dist x y := by
        change |(x (pi i) - h * (z (pi i) : Real)) - (y (pi i) - h * (z (pi i) : Real))| ≤ _
        simpa only [sub_sub_sub_cancel_right, Real.dist_eq] using PiLp.dist_apply_le x y (pi i)
      by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
      · simp only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply]
        rw [show (b ⟨k.val - 1, _⟩ x - b ⟨k.val, _⟩ x) -
            (b ⟨k.val - 1, _⟩ y - b ⟨k.val, _⟩ y) =
            (b ⟨k.val - 1, _⟩ x - b ⟨k.val - 1, _⟩ y) -
              (b ⟨k.val, _⟩ x - b ⟨k.val, _⟩ y) by ring]
        exact (abs_sub _ _).trans (by linarith [hb ⟨k.val - 1, by omega⟩, hb ⟨k.val, hn⟩])
      · simp only [L, dif_pos hp, dif_neg hn, sub_zero]
        exact (hb ⟨k.val - 1, by omega⟩).trans (by linarith [dist_nonneg (x := x) (y := y)])
      · simp only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
        AffineMap.const_apply]
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (hb ⟨k.val, hn⟩).trans (by linarith [dist_nonneg (x := x) (y := y)])
      · simp only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply, sub_self, abs_zero]
        positivity
    have bH9 (m : Nat) (a : Fin (m + 1) → Real) :
        (∑ k : Fin m, (a k.castSucc - a k.succ)) = a 0 - a (Fin.last m) := by
      rw [Finset.sum_sub_distrib]
      have h1 := Fin.sum_univ_succ a
      have h2 := Fin.sum_univ_castSucc a
      linarith
    have htail (m : Nat) (a : Fin (m + 1) → Real) (j : Fin m) :
        (∑ k : Fin m, if j < k then a k.castSucc - a k.succ else 0) =
          a j.succ - a (Fin.last m) := by
      let a' (k : Fin (m + 1)) := if k.val ≤ j.val then a j.succ else a k
      have he (k : Fin m) : a' k.castSucc - a' k.succ =
          if j < k then a k.castSucc - a k.succ else 0 := by
        dsimp only [a']
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hkj : k < j
        · have hle : k.val ≤ j.val := (show k.val < j.val from hkj).le
          have hle' : k.val + 1 ≤ j.val := by change k.val < j.val at hkj; omega
          simp only [if_pos hle, if_pos hle', if_neg (not_lt_of_ge hkj.le), sub_self]
        · by_cases heq : k = j
          · subst k
            simp
          · have hlt : j < k := lt_of_le_of_ne (le_of_not_gt hkj) (Ne.symm heq)
            have hn : ¬k.val ≤ j.val := not_le_of_gt hlt
            have hn' : ¬k.val + 1 ≤ j.val := by change j.val < k.val at hlt; omega
            simp only [if_neg hn, if_neg hn', if_pos hlt]
      have hg := bH9 m a'
      simp only [he] at hg
      simpa [a', show ¬m ≤ j.val by omega] using hg
    let a (x : E) (k : Fin (N + 2)) : Real :=
      if hk : k.val = 0 then h else
        if hk' : k.val ≤ N then b ⟨k.val - 1, by omega⟩ x else 0
    have ha0 (x : E) : a x 0 = h := by simp [a]
    have haN (x : E) : a x (Fin.last (N + 1)) = 0 := by simp [a]
    have hLa (x : E) (k : Fin (N + 1)) : L k x = a x k.castSucc - a x k.succ := by
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0
        subst k
        by_cases hn : 0 < N <;> simp [L, a, hn, Nat.succ_le_iff]
      · have hp : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hkN : k.val ≤ N := by omega
        have hks : k.val + 1 ≠ 0 := by omega
        by_cases hn : k.val < N
        · have hsn : k.val + 1 ≤ N := by omega
          simp only [L, a, Fin.val_castSucc, Fin.val_succ, dif_pos hp, dif_pos hn,
            dif_neg hk0, dif_pos hkN, dif_neg hks, dif_pos hsn, Nat.add_sub_cancel,
            AffineMap.coe_sub, Pi.sub_apply]
        · have hsn : ¬k.val + 1 ≤ N := by omega
          simp only [L, a, Fin.val_castSucc, Fin.val_succ, dif_pos hp, dif_neg hn,
            dif_neg hk0, dif_pos hkN, dif_neg hks, dif_neg hsn, Nat.add_sub_cancel, sub_zero]
    have hLs (x : E) : ∑ k, L k x = h := by
      simp_rw [hLa]
      simpa only [ha0, haN, sub_zero] using bH9 (N + 1) (a x)
    have hLt (x : E) (i : Fin N) :
        (∑ k : Fin (N + 1), if (pi.symm i).val < k.val then L k x else 0) =
          x i - h * (z i : Real) := by
      simp_rw [hLa]
      have ht := htail (N + 1) (a x) (pi.symm i).castSucc
      have r8 (j : Fin N) : (EuclideanSpace.projₗ j) x = x j := rfl
      simpa [a, b, r8, Fin.lt_def,
        show (pi.symm i).val + 1 ≠ 0 by omega,
        show (pi.symm i).val + 1 ≤ N by omega] using ht
    have hLx (x : E) : ∑ k, L k x • c k = h • x := by
      ext i
      change (EuclideanSpace.projₗ i) (∑ k, L k x • c k) = h * x i
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      calc
        ∑ k, L k x * c k i = ∑ k,
            (h * (z i : Real) * L k x + h * (if (pi.symm i).val < k.val then L k x else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          change L k x * (h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real)) = _
          split_ifs <;> push_cast <;> ring
        _ = h * x i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hLs, hLt]
          ring
    have hmem (x : E) (hx : ∀ k, 0 ≤ L k x) :
        x ∈ convexHull Real (bhV h z pi : Set E) := by
      apply mem_convexHull_of_exists_fintype (fun k => h⁻¹ * L k x) c
      · intro k
        exact mul_nonneg (inv_nonneg.mpr hh.le) (hx k)
      · rw [← Finset.mul_sum, hLs, inv_mul_cancel₀ hh.ne']
      · intro k
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
      · simp_rw [mul_smul]
        rw [← Finset.smul_sum, hLx, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    let p := Finset.univ.affineCombination Real c (fun _ => 1 / (N + 1 : Real))
    have al5 : ∑ _k : Fin (N + 1), (1 / (N + 1 : Real)) = 1 := by
      simp [show (N : Real) + 1 ≠ 0 by positivity]
    have hLp (k : Fin (N + 1)) : L k p = h / (N + 1 : Real) := by
      rw [show p = Finset.univ.affineCombination Real c (fun _ => 1 / (N + 1 : Real)) from rfl,
        Finset.univ.map_affineCombination c _ al5 (L k),
        Finset.affineCombination_eq_linear_combination _ _ _ al5]
      simp [Function.comp_apply, hL, smul_eq_mul, mul_ite]
      ring
    have hp : p ∈ convexHull Real (bhV h z pi : Set E) :=
      hmem p (fun k => by rw [hLp]; positivity)
    let r : Real := h / (4 * (N + 1 : Real))
    have hr : 0 < r := by dsimp [r]; positivity
    have hrid : 4 * r = h / (N + 1 : Real) := by dsimp [r]; field_simp
    intro v
    let e : Real := r / (‖v‖ + 1)
    have he : 0 < e := div_pos hr (by positivity)
    have her : e * (‖v‖ + 1) = r := div_mul_cancel₀ r (by positivity)
    have hd : dist (p + e • v) p < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos he]
      nlinarith
    have hp' : p + e • v ∈ convexHull Real (bhV h z pi : Set E) := by
      apply hmem
      intro k
      have hk := hLd k (p + e • v) p
      rw [hLp] at hk
      have hl := (abs_le.mp hk).1
      nlinarith
    have ha : A (p + e • v) = e • A.linear v + A p := by
      simpa only [vadd_eq_add, map_smul, add_comm] using A.map_vadd p (e • v)
    have hv := hH.dist_le_mul (p + e • v) p
    rw [hA _ hp', hA _ hp, dist_eq_norm] at hv
    have heq : (A (p + e • v) - (p + e • v)) - (A p - p) =
        e • (A.linear v - v) := by rw [ha, smul_sub]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos he] at hv
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos he] at hv
    norm_num at hv
    nlinarith
  have z4 (s : Finset E) (hs : s ∈ dsz h B) :
      ∃ A : E →ᵃ[Real] E, Function.Injective A ∧
        (∀ x ∈ convexHull Real (s : Set E), H x = A x) ∧
        ∀ x y : E, (3 / 4 : Real) * dist x y ≤ dist (A x) (A y) := by
    obtain ⟨_, z, pi, _, hsub⟩ := hs
    obtain ⟨A, hA⟩ := aWW z pi
    have hd (x y : E) : (3 / 4 : Real) * dist x y ≤ dist (A x) (A y) := by
      have hl := aj7 z pi A hA (x - y)
      have hn := norm_sub_le (A.linear (x - y)) (A.linear (x - y) - (x - y))
      rw [sub_sub_cancel] at hn
      have he : A.linear (x - y) = A x - A y := A.linearMap_vsub x y
      have hnorm : (3 / 4 : Real) * ‖x - y‖ ≤ ‖A.linear (x - y)‖ := by linarith
      simpa only [he, dist_eq_norm] using hnorm
    refine ⟨A, ?_, fun x hx => hA x (convexHull_mono hsub hx), hd⟩
    intro x y hxy
    have hxy' := hd x y
    rw [hxy, dist_self] at hxy'
    exact dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := y)])
  have aJQ (s : Finset E) (hs : s ∈ dsz h B) :
      convexHull Real (s.image H : Set E) = H '' convexHull Real (s : Set E) := by
    obtain ⟨A, _, hA, _⟩ := z4 s hs
    have he : A '' (s : Set E) = H '' (s : Set E) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hA x (subset_convexHull Real _ hx)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hA x (subset_convexHull Real _ hx)).symm⟩
    have he' : A '' convexHull Real (s : Set E) = H '' convexHull Real (s : Set E) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hA x hx⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hA x hx).symm⟩
    rw [Finset.coe_image, ← he, ← A.image_convexHull, he']
  obtain ⟨K0, q7, hfinite, oD⟩ := gPk (N := N) h hh B hB
  have hdown (s t : Finset E) (hs : s ∈ dsz h B) (hts : t ⊆ s)
      (ht : t.Nonempty) : t ∈ dsz h B := by
    rw [← q7] at hs ⊢
    exact K0.down_closed hs hts ht
  let K : Geometry.SimplicialComplex Real E :=
    { faces := {s | ∃ t ∈ dsz h B, s = t.image H}
      isRelLowerSet_faces := by
        rintro s ⟨t, ht, rfl⟩
        refine ⟨ht.1.image H, ?_⟩
        intro v hvt hv
        let u := v.image H.symm
        have hut : u ⊆ t := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hvt hy)
          simpa only [← hzy, H.symm_apply_apply] using hz
        refine ⟨u, hdown t u ht hut (hv.image H.symm), ?_⟩
        simp [u, Finset.image_image, Function.comp_def]
      indep := by
        rintro s ⟨t, ht, rfl⟩
        obtain ⟨A, hAi, hA, _⟩ := z4 t ht
        obtain ⟨htn, z, pi, _, hsub⟩ := ht
        have hi := (f4i h hh z pi t htn hsub).1
        apply (hi.map' A hAi).range.mono
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨⟨v, hv⟩, (hA v (subset_convexHull Real _ hv)).symm⟩
      inter_subset_convexHull := by
        rintro s t ⟨s0, hs, rfl⟩ ⟨t0, ht, rfl⟩ x ⟨hx, hy⟩
        rw [aJQ s0 hs] at hx
        rw [aJQ t0 ht] at hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, he⟩ := hy
        have hba : b = a := H.injective he
        subst b
        have hi : a ∈ convexHull Real (s0 ∩ t0 : Set E) := by
          apply K0.inter_subset_convexHull (q7.symm ▸ hs) (q7.symm ▸ ht)
          exact ⟨ha, hb⟩
        have hne : (s0 ∩ t0).Nonempty := by
          obtain ⟨b, hb⟩ := convexHull_nonempty_iff.mp ⟨a, hi⟩
          exact ⟨b, Finset.mem_inter.mpr hb⟩
        have hst := hdown s0 (s0 ∩ t0) hs Finset.inter_subset_left hne
        have heq : (s0.image H : Set E) ∩ (t0.image H : Set E) =
            ((s0 ∩ t0).image H : Set E) := by
          ext y
          constructor
          · rintro ⟨hy, hy'⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hy'
            have hwv : w = v := H.injective he
            exact Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hv, hwv ▸ hw⟩, rfl⟩
          · intro hy
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
            exact ⟨Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).1, rfl⟩,
              Finset.mem_image.mpr ⟨v, (Finset.mem_inter.mp hv).2, rfl⟩⟩
        rw [heq, aJQ _ hst]
        exact ⟨a, by simpa only [Finset.coe_inter] using hi, rfl⟩ }
  refine ⟨K, rfl, ?_, ?_, ?_, ?_⟩
  · apply (hfinite.image (fun t : Finset E => t.image H)).subset
    rintro s ⟨t, ht, rfl⟩
    exact ⟨t, q7.symm ▸ ht, rfl⟩
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, ⟨t, ht, rfl⟩, hx⟩
      rw [aJQ t ht] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨a, ?_, rfl⟩
      rw [← oD]
      exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, q7.symm ▸ ht, ha⟩
    · rintro ⟨a, ha, rfl⟩
      rw [← oD] at ha
      obtain ⟨t, ht, hat⟩ := Geometry.SimplicialComplex.mem_space_iff.mp ha
      have ht' : t ∈ dsz h B := q7 ▸ ht
      refine ⟨t.image H, ⟨t, ht', rfl⟩, ?_⟩
      rw [aJQ t ht']
      exact ⟨a, hat, rfl⟩
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨htn, z, pi, hz, hsub⟩ := ht
    have ht' : t ∈ dsz h B := ⟨htn, z, pi, hz, hsub⟩
    have hg := f4i h hh z pi t htn hsub
    have hcard : (t.image H).card = t.card := Finset.card_image_of_injective _ H.injective
    refine ⟨by rw [hcard]; exact hg.2.1, ?_, ?_⟩
    · rw [aJQ t ht']
      have hd := ahv.diam_image_le (convexHull Real (t : Set E))
        (t.finite_toSet.isCompact_convexHull Real).isBounded
      change Metric.diam (H '' convexHull Real (t : Set E)) ≤
        (5 / 4 : Real) * Metric.diam (convexHull Real (t : Set E)) at hd
      have hn : 0 ≤ (N + 1 : Real) * h := by positivity
      linarith [hg.2.2.1]
    · intro htwo v hv
      obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨A, _, hA, hAd⟩ := z4 t ht'
      have iJS : 2 ≤ t.card := by rwa [hcard] at htwo
      have halt := hg.2.2.2 iJS v0 hv0
      have hne : (t.erase v0).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv0]
        omega
      have he : H '' (t.erase v0 : Set E) = A '' (t.erase v0 : Set E) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, (hA x (subset_convexHull Real _ (Finset.mem_erase.mp hx).2)).symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, hx, hA x (subset_convexHull Real _ (Finset.mem_erase.mp hx).2)⟩
      have hspan : (affineSpan Real (((t.image H).erase (H v0) : Finset E) : Set E) : Set E) =
          A '' (affineSpan Real (t.erase v0 : Set E) : Set E) := by
        rw [← Finset.image_erase H.injective, Finset.coe_image, he,
          ← AffineSubspace.map_span, AffineSubspace.coe_map]
      obtain ⟨w0, hw0⟩ := hne
      have efu : w0 ∈ affineSpan Real (t.erase v0 : Set E) := subset_affineSpan Real _ hw0
      rw [hspan]
      apply (Metric.le_infDist (x := H v0) (r := h / 4)
        (s := A '' (affineSpan Real (t.erase v0 : Set E) : Set E))
        ⟨A w0, ⟨w0, efu, rfl⟩⟩).2
      rintro y ⟨x, hx, rfl⟩
      rw [hA v0 (subset_convexHull Real _ hv0)]
      have hd := hAd v0 x
      have hi := Metric.infDist_le_dist_of_mem (x := v0) hx
      nlinarith
  · intro v _
    let S := {s : Finset E | s.Nonempty ∧ H.symm v ∈ s ∧
      ∃ z pi, s ⊆ bhV h z pi}
    have hs := mxw h hh (H.symm v)
    have hsub : {s : Finset E | s ∈ K.faces ∧ v ∈ s} ⊆ (fun t : Finset E => t.image H) '' S := by
      rintro s ⟨⟨t, ht, rfl⟩, hv⟩
      obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp hv
      refine ⟨t, ?_, rfl⟩
      refine ⟨ht.1, ?_, ?_⟩
      · simpa only [← hav, H.symm_apply_apply] using ha
      · obtain ⟨_, z, pi, _, hsub⟩ := ht
        exact ⟨z, pi, hsub⟩
    exact (Set.ncard_le_ncard hsub (hs.1.image _)).trans ((Set.ncard_image_le hs.1).trans hs.2)
end Poincare.Topology
end
section
open Set Metric
open scoped BigOperators InnerProductSpace
universe u v
namespace Poincare.Topology
theorem z0M
    {E : Type u} [Qd E] [Qo Real E]
    [FiniteDimensional Real E]
    (s : Finset E) (hs : s.Nonempty) (q : E)
    (hq : q ∉ convexHull Real (s : Set E)) :
    ∃ t : Finset E, t ⊆ s ∧ t.Nonempty ∧ t.card ≤ Module.finrank Real E ∧
      ∃ y ∈ convexHull Real (t : Set E),
        ∀ z ∈ convexHull Real (s : Set E), ⟪q - y, z - y⟫_Real ≤ 0 := by
  classical
  let C := convexHull Real (s : Set E)
  have hC : Qj C := s.finite_toSet.isCompact_convexHull Real
  have aYC : C.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, subset_convexHull Real _ hx⟩
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    aYC hC.isComplete (convex_convexHull Real _) q
  have hn : q - y ≠ 0 := by
    intro h
    exact hq ((sub_eq_zero.mp h).symm ▸ hy)
  have r8 : ∀ z ∈ C, ⟪q - y, z - y⟫_Real ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull Real _) hy).mp hmin
  obtain ⟨I, hI, z, w, hz, hind, ar3, bDH, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let := hI
  let l : E →ₗ[Real] Real := (innerSL Real (q - y)).toLinearMap
  have efs : l ≠ 0 := by
    intro h
    have h' := LinearMap.congr_fun h (q - y)
    change ⟪q - y, q - y⟫_Real = 0 at h'
    rw [real_inner_self_eq_norm_sq] at h'
    exact (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)) h'
  have apz (i : I) : l (z i) ≤ l y := by
    have h := r8 (z i) (subset_convexHull Real _ (hz (mem_range_self i)))
    rw [inner_sub_right] at h
    exact sub_nonpos.mp h
  have aqO : ∑ i, w i * l (z i) = l y := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l hwz
  have cGi : ∑ i, w i * (l y - l (z i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, aqO, bDH,
      one_mul, sub_self]
  have oW (i : I) : l (z i) = l y := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
        mul_nonneg (ar3 j).le (sub_nonneg.mpr (apz j)))).mp cGi i
        (Finset.mem_univ i)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ar3 i).ne')).symm
  have hspan : vectorSpan Real (Set.range z) ≤ LinearMap.ker l := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩
    change l (z i - z j) = 0
    rw [map_sub, oW, oW, sub_self]
  have hcard : Fintype.card I ≤ Module.finrank Real E := by
    have hc := hind.card_le_finrank_succ
    have hm := Submodule.finrank_mono hspan
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero efs
    omega
  let t : Finset E := Finset.univ.image z
  have hts : t ⊆ s := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hz (mem_range_self i)
  have hyt : y ∈ convexHull Real (t : Set E) :=
    mem_convexHull_of_exists_fintype w z (fun i => (ar3 i).le) bDH
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hwz
  have htne : t.Nonempty := by
    by_contra h
    have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [ht, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hyt
  refine ⟨t, hts, htne, ?_, y, hyt, r8⟩
  calc
    t.card ≤ Fintype.card I := Finset.card_image_le
    _ ≤ Module.finrank Real E := hcard
theorem z0N
    {E : Type u} [Qd E] [Qo Real E]
    [FiniteDimensional Real E]
    (s : Finset E) (a : Real) (ha : 0 < a)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real E →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖x‖)
    (hzero : (0 : E) ∈ convexHull Real (s : Set E)) :
    closedBall (0 : E) a ⊆ convexHull Real (s : Set E) := by
  classical
  have hs : s.Nonempty := by
    by_contra h
    have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hs, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hzero
  have hball : ball (0 : E) a ⊆ convexHull Real (s : Set E) := by
    intro q hq
    by_contra bDc
    obtain ⟨t, hts, _, htcard, y, hyt, r8⟩ :=
      z0M s hs q bDc
    have hinner : ‖y‖ ^ 2 ≤ ⟪q, y⟫_Real := by
      have h := r8 0 hzero
      simp only [zero_sub, inner_neg_right, inner_sub_left,
        real_inner_self_eq_norm_sq] at h
      linarith
    have hnorm : ‖y‖ ≤ ‖q‖ := by
      by_cases hy0 : ‖y‖ = 0
      · rw [hy0]
        exact norm_nonneg q
      · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
        have h := hinner.trans (real_inner_le_norm q y)
        exact (mul_le_mul_iff_left₀ hypos).mp (by simpa only [pow_two, mul_comm] using h)
    exact (not_lt_of_ge (o8 t hts htcard y hyt))
      (hnorm.trans_lt (mem_ball_zero_iff.mp hq))
  have hclosed := s.finite_toSet.isCompact_convexHull Real |>.isClosed
  rw [← closure_ball (0 : E) ha.ne']
  exact closure_minimal hball hclosed
theorem mxH
    {E : Type u} [AddCommGroup E] [Module Real E]
    {F : Type v} [Qd F] [Qo Real F]
    [FiniteDimensional Real F]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real) (ha : 0 < a)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (hzero : ∃ x ∈ convexHull Real (s : Set E), A x = 0) :
    closedBall (0 : F) a ⊆ A '' convexHull Real (s : Set E) := by
  classical
  rw [A.image_convexHull, ← Finset.coe_image]
  apply z0N (s.image A) a ha
  · intro t hts htcard y hyt
    have hpre (q : t) : ∃ p ∈ s, A p = (q : F) :=
      Finset.mem_image.mp (hts q.property)
    choose p hps hpA using hpre
    let r : Finset E := Finset.univ.image p
    have hrs : r ⊆ s := by
      intro z hz
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
      exact hps q
    have cv7 : r.card ≤ Module.finrank Real F := by
      calc
        r.card ≤ Fintype.card t := Finset.card_image_le
        _ = t.card := Fintype.card_coe _
        _ ≤ Module.finrank Real F := htcard
    have f4m : A '' (r : Set E) = (t : Set F) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hw
        rw [hpA q]
        exact q.property
      · intro hz
        exact ⟨p ⟨z, hz⟩, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩,
          hpA ⟨z, hz⟩⟩
    have caD : y ∈ A '' convexHull Real (r : Set E) := by
      rw [A.image_convexHull, f4m]
      exact hyt
    obtain ⟨z, hz, hzy⟩ := caD
    rw [← hzy]
    exact o8 r hrs cv7 z hz
  · rw [Finset.coe_image, ← A.image_convexHull]
    exact hzero
end Poincare.Topology
end
section
open Set
universe u v
namespace Poincare.Topology
theorem zZu
    {E : Type u} [AddCommGroup E] [Module Real E]
    {F : Type v} [Qd F] [Qh Real F]
    [FiniteDimensional Real F]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real) (ha : 0 < a)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (hzero : ∃ x ∈ convexHull Real (s : Set E), A x = 0) :
    Submodule.map A.linear (vectorSpan Real (s : Set E)) = ⊤ := by
  classical
  rw [A.map_vectorSpan]
  by_contra kZ
  have hdim := Submodule.finrank_lt kZ
  have hz : (0 : F) ∈ convexHull Real (A '' (s : Set E)) := by
    rw [← A.image_convexHull]
    exact hzero
  rw [convexHull_eq_union] at hz
  simp only [mem_iUnion, exists_prop] at hz
  obtain ⟨t, ht, hind, aBR⟩ := hz
  have hspan : vectorSpan Real (t : Set F) ≤ vectorSpan Real (A '' (s : Set E)) :=
    vectorSpan_mono Real ht
  have htcard : t.card ≤ Module.finrank Real F := by
    have hc : t.card ≤ Module.finrank Real (vectorSpan Real (t : Set F)) + 1 := by
      have hrange : Set.range (Subtype.val : t → F) = (t : Set F) := by
        ext q
        simp
      have h := hind.card_le_finrank_succ
      rw [hrange] at h
      simpa only [Fintype.card_coe] using h
    have hm := Submodule.finrank_mono hspan
    omega
  have hpre (q : t) : ∃ p ∈ s, A p = (q : F) := ht q.property
  choose p hps hpA using hpre
  let r : Finset E := Finset.univ.image p
  have hrs : r ⊆ s := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
    exact hps q
  have cv7 : r.card ≤ Module.finrank Real F := by
    calc
      r.card ≤ Fintype.card t := Finset.card_image_le
      _ = t.card := Fintype.card_coe _
      _ ≤ Module.finrank Real F := htcard
  have f4m : A '' (r : Set E) = (t : Set F) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hw
      rw [hpA q]
      exact q.property
    · intro hz
      exact ⟨p ⟨z, hz⟩, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩,
        hpA ⟨z, hz⟩⟩
  have bIw : (0 : F) ∈ A '' convexHull Real (r : Set E) := by
    rw [A.image_convexHull, f4m]
    exact aBR
  obtain ⟨z, hz, hz0⟩ := bIw
  have h := o8 r hrs cv7 z hz
  rw [hz0, norm_zero] at h
  exact (not_le_of_gt ha) h
theorem zZv
    {E : Type u} [Qd E] [Qh Real E]
    [FiniteDimensional Real E]
    {F : Type v} [Qd F] [Qh Real F]
    [FiniteDimensional Real F]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real) (ha : 0 < a)
    (hcard : s.card = Module.finrank Real F + 1)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (hzero : ∃ x ∈ convexHull Real (s : Set E), A x = 0) :
    ∃ B : F ≃L[Real] (vectorSpan Real (s : Set E)),
      (∀ z : F, A.linear (B z) = z) ∧
      (∀ v : vectorSpan Real (s : Set E), B (A.linear v) = v) := by
  classical
  let V := vectorSpan Real (s : Set E)
  let L : V →ₗ[Real] F := A.linear.domRestrict V
  have hmap := zZu A s a ha o8 hzero
  have hsurj : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    simpa only [L, LinearMap.range_domRestrict] using hmap
  have hbound : Module.finrank Real V ≤ Module.finrank Real F := by
    change Module.finrank Real (vectorSpan Real (s : Set E)) ≤ Module.finrank Real F
    have h := finrank_vectorSpan_image_finset_le Real (fun x : E => x) s hcard
    rw [Finset.image_id'] at h
    exact h
  have hdim : Module.finrank Real V = Module.finrank Real F :=
    Nat.le_antisymm hbound (LinearMap.finrank_le_finrank_of_surjective hsurj)
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  let e : V ≃L[Real] F := (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨e.symm, fun z => e.apply_symm_apply z, fun v => e.symm_apply_apply v⟩
end Poincare.Topology
end
section
noncomputable section
open Set Metric
open scoped BigOperators
universe u
namespace Poincare.Topology
def dsB
    {E : Type u} [Qd E] [Qh Real E]
    (S : Set E) (t : Finset E) : E := by
  classical
  exact if h : ∃ x ∈ convexHull Real (t : Set E), x ∈ S then h.choose else 0
theorem j8V
    {E : Type u} [Qd E] [Qh Real E]
    (S : Set E) (t : Finset E) (ht : ∃ x ∈ convexHull Real (t : Set E), x ∈ S) :
    dsB S t ∈ convexHull Real (t : Set E) ∧ dsB S t ∈ S := by
  rw [dsB, dif_pos ht]
  exact ht.choose_spec
def dHh
    {E : Type u} [Qd E] [Qh Real E]
    (S : Set E) (k : Nat) (s : Finset E) : Finset (Finset E) := by
  classical
  exact s.powerset.filter (fun t =>
    t.card = k ∧ ∃ x ∈ convexHull Real (t : Set E), x ∈ S)
theorem efq
    {E : Type u} [Qd E] [Qh Real E]
    (S : Set E) (k : Nat) (s t : Finset E) :
    t ∈ dHh S k s ↔
      t ⊆ s ∧ t.card = k ∧ ∃ x ∈ convexHull Real (t : Set E), x ∈ S := by
  simp only [dHh, Finset.mem_filter, Finset.mem_powerset]
def ccI
    {E : Type u} [Qd E] [Qh Real E]
    (S : Set E) (k : Nat) (s : Finset E) : E :=
  (dHh S k s).centerMass (fun _ => (1 : Real)) (dsB S)
theorem qAV
    {E : Type u} [Qd E] [Qh Real E]
    (S : Set E) (k : Nat) (hk : 2 ≤ k) (s : Finset E) (hs : s.Nonempty)
    (a D : Real) (ha : 0 < a) (hD : 0 < D)
    (hdiam : diam (convexHull Real (s : Set E)) ≤ D)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card < k →
      ∀ y ∈ convexHull Real (t : Set E), a ≤ infDist y S)
    (hinc : ∀ v ∈ s, ∃ t : Finset E, t ⊆ s ∧ v ∈ t ∧ t.card = k ∧
      ∃ x ∈ convexHull Real (t : Set E), x ∈ S) :
    ∃ w : E → Real, (∀ v ∈ s, 0 ≤ w v) ∧ (∑ v ∈ s, w v) = 1 ∧
      (∑ v ∈ s, w v • v) = ccI S k s ∧
      ∀ v ∈ s, a / (D * (2 : Real) ^ s.card) ≤ w v := by
  classical
  let F := dHh S k s
  have hmem (t : F) := (efq S k s t).mp t.property
  have hFne : F.Nonempty := by
    obtain ⟨v, hv⟩ := hs
    obtain ⟨t, hts, hvt, htc, nZ⟩ := hinc v hv
    exact ⟨t, (efq S k s t).mpr ⟨hts, htc, nZ⟩⟩
  have hcard : (0 : Real) < F.card := by exact_mod_cast hFne.card_pos
  have zZE : (F.card : Real) ≤ (2 : Real) ^ s.card := by
    have h := Finset.card_le_card (Finset.filter_subset
      (fun t : Finset E => t.card = k ∧ ∃ x ∈ convexHull Real (t : Set E), x ∈ S) s.powerset)
    rw [Finset.card_powerset] at h
    exact_mod_cast h
  have aae (t : F) : ∃ w : E → Real, (∀ v ∈ t.val, 0 ≤ w v) ∧
      (∑ v ∈ t.val, w v) = 1 ∧ (∑ v ∈ t.val, w v • v) = dsB S t.val ∧
      ∀ v ∈ t.val, a / D ≤ w v := by
    obtain ⟨hpoint, zZF⟩ := j8V S t (hmem t).2.2
    apply zZt t.val (by
      rw [(hmem t).2.1]
      exact hk) S _ hpoint zZF a D hD
    · exact (diam_mono (convexHull_mono (hmem t).1)
        (s.finite_toSet.isCompact_convexHull Real).isBounded).trans hdiam
    · intro v hv y hy
      apply o8 (t.val.erase v) ((Finset.erase_subset _ _).trans (hmem t).1) _ y hy
      have h := Finset.card_erase_add_one hv
      have htcard := (hmem t).2.1
      omega
  choose w0 hw0 cZD fX9 aYE using aae
  let w1 (t : F) (v : E) : Real := if v ∈ t.val then w0 t v else 0
  have hnonneg (t : F) (v : E) : 0 ≤ w1 t v := by
    dsimp [w1]
    split_ifs with hv
    · exact hw0 t v hv
    · exact le_rfl
  have zZG (t : F) : ∑ v ∈ s, w1 t v = 1 := by
    calc
      ∑ v ∈ s, w1 t v = ∑ v ∈ t.val, w1 t v :=
        (Finset.sum_subset (hmem t).1 (fun v _ hv => by simp [w1, hv])).symm
      _ = ∑ v ∈ t.val, w0 t v :=
        Finset.sum_congr rfl (fun v hv => if_pos hv)
      _ = 1 := cZD t
  have zZH (t : F) : ∑ v ∈ s, w1 t v • v = dsB S t.val := by
    calc
      ∑ v ∈ s, w1 t v • v = ∑ v ∈ t.val, w1 t v • v :=
        (Finset.sum_subset (hmem t).1 (fun v _ hv => by simp [w1, hv])).symm
      _ = ∑ v ∈ t.val, w0 t v • v :=
        Finset.sum_congr rfl (fun v hv => by rw [show w1 t v = w0 t v from if_pos hv])
      _ = dsB S t.val := fX9 t
  let w (v : E) : Real := (F.card : Real)⁻¹ * ∑ t : F, w1 t v
  have hw (v : E) : 0 ≤ w v :=
    mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg (fun t _ => hnonneg t v))
  have bDH : ∑ v ∈ s, w v = 1 := by
    change (∑ v ∈ s, (F.card : Real)⁻¹ * ∑ t : F, w1 t v) = 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [zZG, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_coe]
    exact inv_mul_cancel₀ hcard.ne'
  have eIq : ∑ v ∈ s, w v • v = ccI S k s := by
    change (∑ v ∈ s, ((F.card : Real)⁻¹ * ∑ t : F, w1 t v) • v) = _
    simp only [mul_smul, Finset.sum_smul]
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp only [zZH]
    change (F.card : Real)⁻¹ • ∑ t : F, dsB S t.val =
      F.centerMass (fun _ => (1 : Real)) (dsB S)
    rw [Finset.centerMass]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul]
    rw [Finset.sum_coe_sort]
  refine ⟨w, fun v _ => hw v, bDH, eIq, ?_⟩
  intro v hv
  obtain ⟨t, hts, hvt, htc, nZ⟩ := hinc v hv
  have htF : t ∈ F := (efq S k s t).mpr ⟨hts, htc, nZ⟩
  let t0 : F := ⟨t, htF⟩
  have zZI : a / D ≤ ∑ r : F, w1 r v := by
    have ht0 : a / D ≤ w1 t0 v := by
      change a / D ≤ if v ∈ t then w0 t0 v else 0
      rw [if_pos hvt]
      exact aYE t0 v hvt
    exact ht0.trans (Finset.single_le_sum (fun r _ => hnonneg r v) (Finset.mem_univ t0))
  calc
    a / (D * (2 : Real) ^ s.card) ≤ a / (D * F.card) :=
      div_le_div_of_nonneg_left ha.le (mul_pos hD hcard)
        (mul_le_mul_of_nonneg_left zZE hD.le)
    _ = (F.card : Real)⁻¹ * (a / D) := by ring
    _ ≤ (F.card : Real)⁻¹ * ∑ t : F, w1 t v :=
      mul_le_mul_of_nonneg_left zZI (inv_nonneg.mpr hcard.le)
    _ = w v := rfl
end Poincare.Topology
end
end
section
open scoped NNReal ContDiff Topology
namespace Poincare.Topology
set_option maxHeartbeats 400000 in
theorem zYY {N : Nat}
    (F : Qa Real (Fin 3) → Qa Real (Fin N))
    (s : Set (Qa Real (Fin 3))) (hs : IsOpen s)
    (hF : Qk Real ∞ F s)
    (c : Qa Real (Fin 3)) (hc : c ∈ s)
    (hi : Function.Injective (fderiv Real F c))
    (epsilon : NNReal) (hepsilon : 0 < epsilon) :
    ∃ R rho : Real, 0 < R ∧ 0 < rho ∧ Metric.ball c (4 * R) ⊆ s ∧
      ∀ p ∈ Metric.ball c R,
        ∃ g : Qf (fderiv Real F p).range
            (Qa Real (Fin 3)),
          g.source = Metric.ball 0 (2 * rho) ∧
          g 0 = p ∧
          g.target ⊆ Metric.ball c (4 * R) ∧
          (∀ v ∈ g.source,
            (fderiv Real F p).range.orthogonalProjectionOnto (F (g v) - F p) = v) ∧
          LipschitzOnWith epsilon
            (fun v : (fderiv Real F p).range =>
              F (g v) - F p - (v : Qa Real (Fin N))) g.source ∧
          (∀ q ∈ Metric.ball c R, dist (F q) (F p) < rho → q ∈ g.target) := by
  classical
  let L0 := fderiv Real F c
  let E0 : Qa Real (Fin 3) ≃L[Real] L0.range :=
    (LinearEquiv.ofInjective L0.toLinearMap hi).toContinuousLinearEquiv
  let B := ‖(E0.symm : L0.range →L[Real] Qa Real (Fin 3))‖
  let m : Real := (B + 1)⁻¹
  have hB : 0 ≤ B :=
    norm_nonneg (E0.symm : L0.range →L[Real] EuclideanSpace Real (Fin 3))
  have hB1 : 0 < B + 1 := by linarith only [hB]
  have hm : 0 < m := inv_pos.mpr hB1
  have hL0 (v : Qa Real (Fin 3)) : m * ‖v‖ ≤ ‖L0 v‖ := by
    have h := (E0.symm : L0.range →L[Real] Qa Real (Fin 3)).le_opNorm (E0 v)
    have hv : ‖v‖ ≤ B * ‖L0 v‖ := by
      have he : ‖E0 v‖ = ‖L0 v‖ := rfl
      simpa only [ContinuousLinearEquiv.coe_coe, E0.symm_apply_apply, he] using h
    calc
      m * ‖v‖ = ‖v‖ / (B + 1) := by dsimp [m]; ring
      _ ≤ ‖L0 v‖ := (div_le_iff₀ hB1).mpr (by nlinarith only [hv, norm_nonneg (L0 v)])
  have oQ : 0 < (epsilon : Real) := hepsilon
  have hmin : 0 < min (m / 8) ((epsilon : Real) * m / 8) :=
    lt_min (by positivity) (by positivity)
  let a : NNReal := ⟨min (m / 8) ((epsilon : Real) * m / 8), hmin.le⟩
  have ha : 0 < a := hmin
  have ham : (a : Real) ≤ m / 8 := min_le_left _ _
  have hae : (a : Real) ≤ (epsilon : Real) * m / 8 := min_le_right _ _
  have hac : 0 < (a : Real) := ha
  have hFc := hF.contDiffAt (hs.mem_nhds hc)
  obtain ⟨U, hU, akM⟩ :=
    (hFc.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
      (c := a / 2) (Or.inr (by positivity))
  have hDc : ContinuousAt (fun p => ‖fderiv Real F p - L0‖) c :=
    ((hFc.continuousAt_fderiv (by simp)).sub continuousAt_const).norm
  have hD : {p | ‖fderiv Real F p - L0‖ < (a : Real) / 2} ∈ 𝓝 c :=
    hDc (gt_mem_nhds (by simpa only [L0, sub_self, norm_zero] using half_pos hac))
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hU (hs.mem_nhds hc)) hD)
  let R : Real := r / 4
  let rho : Real := m * R / 16
  have hR : 0 < R := by dsimp [R]; positivity
  have jD : 0 < rho := by dsimp [rho]; positivity
  have hball : Metric.ball c (4 * R) ⊆
      (U ∩ s) ∩ {p | ‖fderiv Real F p - L0‖ < (a : Real) / 2} := by
    have aCV : 4 * R = r := by dsimp [R]; ring
    rw [aCV]
    exact aQe
  have cQ : Metric.ball c R ⊆ Metric.ball c (4 * R) :=
    Metric.ball_subset_ball (by linarith only [hR])
  refine ⟨R, rho, hR, jD, fun z hz => (hball hz).1.2, ?_⟩
  intro p hp
  let Lp := fderiv Real F p
  have hdiff : ‖Lp - L0‖ ≤ (a : Real) / 2 := (hball (cQ hp)).2.le
  have jG (v : Qa Real (Fin 3)) : (m / 2) * ‖v‖ ≤ ‖Lp v‖ := by
    have awd : ‖(Lp - L0) v‖ ≤ ((a : Real) / 2) * ‖v‖ :=
      ((Lp - L0).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg v))
    have hsum : ‖L0 v‖ ≤ ‖Lp v‖ + ‖(Lp - L0) v‖ := by
      calc
        ‖L0 v‖ = ‖Lp v - (Lp - L0) v‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    have hsm : ((a : Real) / 2) * ‖v‖ ≤ (m / 2) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [ham, hm]) (norm_nonneg v)
    nlinarith only [hL0 v, awd, hsum, hsm]
  have hinj : Function.Injective Lp := by
    intro v w hvw
    have h := jG (v - w)
    have hz : Lp (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    rw [hz, norm_zero] at h
    have heq : ‖v - w‖ = 0 := by nlinarith only [h, hm, norm_nonneg (v - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp heq)
  obtain ⟨E, aZA⟩ : ∃ E : Qa Real (Fin 3) ≃L[Real] Lp.range,
      ∀ v, (E v : Qa Real (Fin N)) = Lp v :=
    ⟨(LinearEquiv.ofInjective Lp.toLinearMap hinj).toContinuousLinearEquiv, fun _ => rfl⟩
  have hE (v : Lp.range) : Lp (E.symm v) = (v : Qa Real (Fin N)) := by
    rw [← aZA, E.apply_symm_apply]
  have zZS : ‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖ ≤ 2 / m := by
    apply (E.symm : Lp.range →L[Real] Qa Real (Fin 3)).opNorm_le_bound
      (by positivity)
    intro v
    have h := jG (E.symm v)
    rw [hE] at h
    change (m / 2) * ‖E.symm v‖ ≤ ‖v‖ at h
    calc
      ‖E.symm v‖ ≤ ‖v‖ / (m / 2) :=
        (le_div_iff₀ (half_pos hm)).mpr (by rw [mul_comm]; exact h)
      _ = (2 / m) * ‖v‖ := by ring
  have fjU : m / 2 ≤ ‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ E.norm_symm_pos).mpr
    calc
      (m / 2) * ‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖ ≤
          (m / 2) * (2 / m) := mul_le_mul_of_nonneg_left zZS (by positivity)
      _ = 1 := by field_simp [ne_of_gt hm]
  have haE : a < ‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖₊⁻¹ := by
    change (a : Real) < ((‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖₊⁻¹ :
      NNReal) : Real)
    rw [NNReal.coe_inv, coe_nnnorm]
    linarith only [ham, hm, fjU]
  let b : NNReal := ‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖₊⁻¹ - a
  have atC : (b : Real) =
      ‖(E.symm : Lp.range →L[Real] Qa Real (Fin 3))‖⁻¹ - (a : Real) := by
    simp only [b, NNReal.coe_sub haE.le, NNReal.coe_inv, coe_nnnorm]
  have hb : m / 4 ≤ (b : Real) := by rw [atC]; linarith only [ham, fjU, hm]
  have hbpos : 0 < (b : Real) := by linarith only [hb, hm]
  have hlip : a * b⁻¹ ≤ epsilon := by
    change ((a * b⁻¹ : NNReal) : Real) ≤ (epsilon : Real)
    rw [NNReal.coe_mul, NNReal.coe_inv, ← div_eq_mul_inv]
    apply (div_le_iff₀ hbpos).mpr
    have h := mul_le_mul_of_nonneg_left hb oQ.le
    nlinarith only [hae, h, mul_pos oQ hm]
  have qBd : 2 * rho ≤ (b : Real) * R := by
    have h := mul_le_mul_of_nonneg_right hb hR.le
    dsimp [rho]
    nlinarith only [h, mul_pos hm hR]
  have iJ : Metric.ball p (2 * R) ⊆ Metric.ball c (4 * R) := by
    intro q hq
    have hp' := Metric.mem_ball.mp hp
    have hq' := Metric.mem_ball.mp hq
    exact lt_of_le_of_lt (dist_triangle q p c) (by linarith only [hp', hq', hR])
  have hap : ApproximatesLinearOn F
      (Lp.range.subtypeL.comp (E : Qa Real (Fin 3) →L[Real] Lp.range))
      (Metric.ball p (2 * R)) a := by
    have hlin : Lp.range.subtypeL.comp
        (E : Qa Real (Fin 3) →L[Real] Lp.range) = Lp := by
      apply ContinuousLinearMap.ext
      exact aZA
    rw [hlin]
    intro x hx y hy
    have hu := akM x (hball (iJ hx)).1.1 y (hball (iJ hy)).1.1
    have zL : ‖(Lp - L0) (x - y)‖ ≤ ((a : Real) / 2) * ‖x - y‖ :=
      ((Lp - L0).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
    change ‖F x - F y - Lp (x - y)‖ ≤ (a : Real) * ‖x - y‖
    calc
      ‖F x - F y - Lp (x - y)‖ =
          ‖(F x - F y - L0 (x - y)) - (Lp - L0) (x - y)‖ := by
        congr 1
        simp only [sub_apply]
        abel
      _ ≤ ‖F x - F y - L0 (x - y)‖ + ‖(Lp - L0) (x - y)‖ := norm_sub_le _ _
      _ ≤ (a : Real) * ‖x - y‖ := by
        simp only [NNReal.coe_div, NNReal.coe_ofNat] at hu
        linarith only [hu, zL]
  obtain ⟨g0, eAQ, aLD, zZT, bQy, ccH, bSN⟩ :=
    zZN Lp.range F E p R hR a haE hap
  change g0.source = Metric.ball 0 ((b : Real) * R) at eAQ
  let V : Set Lp.range := Metric.ball 0 (2 * rho)
  have hV : V ⊆ g0.source := by
    rw [eAQ]
    exact Metric.ball_subset_ball qBd
  let g : Qf Lp.range (Qa Real (Fin 3)) :=
    g0.restrOpen V Metric.isOpen_ball
  have zZU : g.source = V := by
    change g0.source ∩ V = V
    exact Set.inter_eq_right.mpr hV
  refine ⟨g, zZU, aLD, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact iJ (zZT hq.1)
  · intro v hv
    exact bQy v hv.1
  · have hsub : g.source ⊆ g0.source := fun _ hv => hv.1
    exact (ccH.mono hsub).weaken hlip
  · intro q hq hdist
    have hqp : q ∈ Metric.ball p (2 * R) := by
      have hp' : dist c p < R := by simpa only [dist_comm] using Metric.mem_ball.mp hp
      have hq' := Metric.mem_ball.mp hq
      exact lt_of_le_of_lt (dist_triangle q c p) (by linarith only [hp', hq'])
    have hnorm : ‖Lp.range.orthogonalProjectionOnto (F q - F p)‖ < rho :=
      (Lp.range.norm_orthogonalProjectionOnto_apply_le _).trans_lt
        (by simpa only [dist_eq_norm] using hdist)
    have hq0 : q ∈ g0.target := bSN q hqp (by linarith only [hnorm, jD, qBd])
    have r8 := bQy (g0.symm q) (g0.map_target hq0)
    rw [g0.right_inv hq0] at r8
    change q ∈ g0.target ∧ g0.symm q ∈ V
    refine ⟨hq0, ?_⟩
    change dist (g0.symm q) 0 < 2 * rho
    rw [dist_zero_right, ← r8]
    linarith only [hnorm, jD]
end Poincare.Topology
end
section
noncomputable section
open Set
namespace Homeomorph.Vertical
def dvS (r t : ℝ) : ℝ := max 0 (r - |t|)
theorem adw3 (r : ℝ) : Qc (dvS r) := by
  unfold dvS
  fun_prop
theorem adw4 {r t : ℝ} (h : r ≤ |t|) : dvS r t = 0 := by
  exact max_eq_left (sub_nonpos.mpr h)
theorem adw5 (r : ℝ) : Qr 1 (dvS r) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  calc
    |dvS r a - dvS r b| ≤ max |(0 : ℝ) - 0| |(r - |a|) - (r - |b|)| :=
      abs_max_sub_max_le_max _ _ _ _
    _ = |(|a| - |b|)| := by simp [abs_sub_comm, sub_sub_sub_cancel_left]
    _ ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
def move (r h t : ℝ) : ℝ := t + h / r * dvS r t
theorem kqq {X : Type*} [Qe X]
    {r : ℝ} {h t : X → ℝ} (hh : Qc h) (ht : Qc t) :
    Qc (fun x => move r (h x) (t x)) := by
  exact ht.add ((hh.div_const r).mul ((adw3 r).comp ht))
theorem i7H {r h t : ℝ} (ht : r ≤ |t|) : move r h t = t := by
  simp [move, adw4 ht]
@[simp] theorem etT {r : ℝ} (hr : 0 < r) (h : ℝ) : move r h 0 = h := by
  simp [move, dvS, max_eq_right hr.le, ne_of_gt hr]
theorem fhP {r h : ℝ} (hr : 0 < r) (hh : |h| < r) :
    StrictMono (move r h) := by
  intro a b hab
  have hc : |h / r| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact hh
  have hd : |dvS r b - dvS r a| ≤ b - a := by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]
      using (adw5 r).dist_le_mul b a
  have hmul : |h / r * (dvS r b - dvS r a)| < b - a := by
    rw [abs_mul]
    calc
      |h / r| * |dvS r b - dvS r a| ≤ |h / r| * (b - a) :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ < 1 * (b - a) := mul_lt_mul_of_pos_right hc (sub_pos.mpr hab)
      _ = b - a := one_mul _
  have := (abs_lt.mp hmul).1
  dsimp [move]
  nlinarith
theorem lsg {r h : ℝ} : Function.Surjective (move r h) := by
  intro y
  let a := min (-|r|) y
  let b := max |r| y
  have ha : r ≤ |a| := by
    have ha' : a ≤ -|r| := min_le_left _ _
    have := neg_le_abs a
    have := le_abs_self r
    linarith
  have hb : r ≤ |b| := (le_abs_self r).trans ((le_max_left _ _).trans (le_abs_self b))
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hy : y ∈ Icc (move r h a) (move r h b) := by
    rw [i7H ha, i7H hb]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab
    (kqq continuous_const continuous_id).continuousOn hy
  exact ⟨t, ht⟩
variable {X : Type*} [Qe X]
def c1i (r : ℝ) (h : X → ℝ) (z : X × ℝ) : X × ℝ :=
  (z.1, move r (h z.1) z.2)
theorem jEb {r : ℝ} {h : X → ℝ} (hh : Qc h) :
    Qc (c1i r h) :=
  continuous_fst.prodMk (kqq (hh.comp continuous_fst) continuous_snd)
omit [Qe X] in
theorem adw6 {r : ℝ} {h : X → ℝ} (hr : 0 < r)
    (hh : ∀ x, |h x| < r) : Function.Bijective (c1i r h) := by
  constructor
  · rintro ⟨x, t⟩ ⟨y, s⟩ heq
    have hxy : x = y := congrArg Prod.fst heq
    subst y
    have hts := (fhP hr (hh x)).injective (congrArg Prod.snd heq)
    exact Prod.ext rfl hts
  · rintro ⟨x, t⟩
    obtain ⟨s, hs⟩ := lsg (r := r) (h := h x) t
    exact ⟨(x, s), Prod.ext rfl hs⟩
omit [Qe X] in
theorem rOP {r : ℝ} {h : X → ℝ} {z : X × ℝ}
    (hz : r ≤ |z.2|) : c1i r h z = z :=
  Prod.ext rfl (i7H hz)
def ntM [CompactSpace X] [T2Space X] {r : ℝ}
    (hr : 0 < r) (h : X → ℝ) (hh : Qc h) (hbound : ∀ x, |h x| < r) :
    (X × ℝ) ≃ₜ (X × ℝ) :=
  (Equiv.ofBijective (c1i r h) (adw6 hr hbound)).toHomeomorphOfContinuousClosed
    (jEb hh)
    ((jEb hh).adwZ
      (isCompact_univ.prod (isCompact_Icc (a := -r) (b := r))) (by
        intro z hz
        apply rOP
        have hz' : z.2 ∉ Icc (-r) r := fun ht => hz ⟨mem_univ _, ht⟩
        exact le_of_not_gt (fun ht => hz' ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.le⟩)))
@[simp] theorem afDv [CompactSpace X] [T2Space X] {r : ℝ}
    (hr : 0 < r) (h : X → ℝ) (hh : Qc h) (hbound : ∀ x, |h x| < r)
    (z : X × ℝ) : ntM hr h hh hbound z = c1i r h z := rfl
@[simp] theorem afDw [CompactSpace X] [T2Space X] {r : ℝ}
    (hr : 0 < r) (h : X → ℝ) (hh : Qc h) (hbound : ∀ x, |h x| < r)
    (x : X) : ntM hr h hh hbound (x, 0) = (x, h x) := by
  simp [c1i, etT hr]
theorem gzj {r R h t : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hh : |h| < r) : move r h t ∈ Ioo (-R) R ↔ t ∈ Ioo (-R) R := by
  have hm := fhP hr hh
  have hp : move r h R = R := i7H (hrR.trans (le_abs_self R))
  have hn : move r h (-R) = -R := i7H (by simpa using hrR.trans (le_abs_self R))
  have hleft : move r h (-R) < move r h t ↔ -R < t := hm.lt_iff_lt
  have hright : move r h t < move r h R ↔ t < R := hm.lt_iff_lt
  simpa only [hn, hp, mem_Ioo] using and_congr hleft hright
def rOM [CompactSpace X] [T2Space X] {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (h : X → ℝ) (hh : Qc h)
    (hbound : ∀ x, |h x| < r) :
    (univ ×ˢ Ioo (-R) R : Set (X × ℝ)) ≃ₜ (univ ×ˢ Ioo (-R) R : Set (X × ℝ)) :=
  (ntM hr h hh hbound).subtype (fun z =>
    and_congr Iff.rfl (gzj hr hrR (hbound z.1)).symm)
@[simp] theorem afDx [CompactSpace X] [T2Space X] {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (h : X → ℝ) (hh : Qc h)
    (hbound : ∀ x, |h x| < r) (z : (univ ×ˢ Ioo (-R) R : Set (X × ℝ))) :
    (rOM hr hrR h hh hbound z : X × ℝ) = c1i r h z := rfl
end Homeomorph.Vertical
end
end
section
open Set Metric
open scoped Topology ContinuousMap unitInterval
universe u
namespace Poincare.Topology
noncomputable section
variable {E : Type u} [Qd E]
theorem r03 (c : E) (r : Real) (hr : 0 ≤ r) :
    (closedBall c r)ᶜ ⊆ ({c}ᶜ : Set E) := by
  apply Set.compl_subset_compl.mpr
  exact singleton_subset_iff.mpr (mem_closedBall_self hr)
def r04 (c : E) (r : Real) (hr : 0 ≤ r) :
    C(((closedBall c r)ᶜ : Set E), ({c}ᶜ : Set E)) :=
  ⟨fun x => ⟨x.val, r03 c r hr x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
variable [Qh Real E]
def r05 (c : E) (r : Real) (hr : 0 ≤ r) :
    ((closedBall c r)ᶜ : Set E) ≃ₕ ({c}ᶜ : Set E) := by
  let P : Set E := {c}ᶜ
  let O : Set E := (closedBall c r)ᶜ
  let R : Real := r + 1
  have hR : r < R := by dsimp [R]; linarith
  have aja : 0 < R := hr.trans_lt hR
  have hn (x : P) : ‖x.val - c‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr x.property)
  let v : C(P, E) :=
    ⟨fun x => ‖x.val - c‖⁻¹ • (x.val - c),
      (((continuous_subtype_val.sub continuous_const).norm.inv₀ hn).smul
        (continuous_subtype_val.sub continuous_const))⟩
  have hv (x : P) : ‖v x‖ = 1 := by
    change ‖‖x.val - c‖⁻¹ • (x.val - c)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hn x)]
  have adHn (x : P) : ‖x.val - c‖ • v x = x.val - c := by
    change ‖x.val - c‖ • (‖x.val - c‖⁻¹ • (x.val - c)) = x.val - c
    rw [smul_smul, mul_inv_cancel₀ (hn x), one_smul]
  have hj (x : P) : c + R • v x ∈ O := by
    change ¬dist (c + R • v x) c ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg aja.le, hv, mul_one]
    exact not_le_of_gt hR
  let j : C(P, O) :=
    ⟨fun x => ⟨c + R • v x, hj x⟩,
      (continuous_const.add (continuous_const.smul v.continuous)).subtype_mk hj⟩
  let i : C(O, P) := r04 c r hr
  let radius (z : unitInterval × P) : Real :=
    AffineMap.lineMap R ‖z.2.val - c‖ (z.1 : Real)
  have hrad : Qc radius := by
    dsimp [radius]
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  have gDO (z : unitInterval × P) : 0 < radius z :=
    (convex_Ioi (0 : Real)).lineMap_mem aja
      (norm_pos_iff.mpr (sub_ne_zero.mpr z.2.property)) z.1.property
  let K : C(unitInterval × P, E) :=
    ⟨fun z => c + radius z • v z.2,
      continuous_const.add (hrad.smul (v.continuous.comp continuous_snd))⟩
  have fX3 (z : unitInterval × P) : ‖K z - c‖ = radius z := by
    change ‖c + radius z • v z.2 - c‖ = radius z
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (gDO z).le,
      hv, mul_one]
  have feZ (z : unitInterval × P) : K z ∈ P := by
    intro h
    have he : K z = c := h
    have hnorm := fX3 z
    rw [he, sub_self, norm_zero] at hnorm
    exact (ne_of_gt (gDO z)) hnorm.symm
  have dCg (t : unitInterval) (x : O) : K (t, i x) ∈ O := by
    have hx : r < ‖(i x).val - c‖ := by
      change r < ‖x.val - c‖
      have hx' : ¬dist x.val c ≤ r := x.property
      simpa only [not_le, dist_eq_norm] using hx'
    have aao : r < radius (t, i x) :=
      (convex_Ioi r).lineMap_mem hR hx t.property
    change ¬dist (K (t, i x)) c ≤ r
    rw [dist_eq_norm, fX3]
    exact not_le_of_gt aao
  have hK0 (x : P) : K (0, x) = (j x).val := by
    change c + AffineMap.lineMap R ‖x.val - c‖ 0 • v x = c + R • v x
    rw [AffineMap.lineMap_apply_zero]
  have hK1 (x : P) : K (1, x) = x.val := by
    change c + AffineMap.lineMap R ‖x.val - c‖ 1 • v x = x.val
    rw [AffineMap.lineMap_apply_one, adHn]
    abel
  let HO : (j.comp i).Homotopy (ContinuousMap.id O) :=
    { toFun := fun z => ⟨K (z.1, i z.2), dCg z.1 z.2⟩
      continuous_toFun :=
        (K.continuous.comp (continuous_fst.prodMk
          (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left x := Subtype.ext (hK0 (i x))
      map_one_left x := Subtype.ext (hK1 (i x)) }
  let HP : (i.comp j).Homotopy (ContinuousMap.id P) :=
    { toFun := fun z => ⟨K z, feZ z⟩
      continuous_toFun := K.continuous.subtype_mk feZ
      map_zero_left x := Subtype.ext (hK0 x)
      map_one_left x := Subtype.ext (hK1 x) }
  exact ⟨i, j, ⟨HO⟩, ⟨HP⟩⟩
def nwy (c : E) :
    ({c}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) := by
  have hf (x : ({c}ᶜ : Set E)) : x.val - c ∈ ({0}ᶜ : Set E) :=
    sub_ne_zero.mpr x.property
  have hg (x : ({0}ᶜ : Set E)) : c + x.val ∈ ({c}ᶜ : Set E) := by
    intro h
    have he : c + x.val = c := h
    exact x.property (add_left_cancel (he.trans (add_zero c).symm))
  exact {
    toFun := fun x => ⟨x.val - c, hf x⟩
    invFun := fun x => ⟨c + x.val, hg x⟩
    left_inv := fun x => Subtype.ext (by dsimp; abel)
    right_inv := fun x => Subtype.ext (by dsimp; abel)
    continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk hf
    continuous_invFun := (continuous_const.add continuous_subtype_val).subtype_mk hg }
def adHo (c : E) (r : Real) (hr : 0 ≤ r) :
    ((closedBall c r)ᶜ : Set E) ≃ₕ sphere (0 : E) 1 :=
  (r05 c r hr).trans
    ((nwy c).toHomotopyEquiv.trans
      (e6K E))
end
end Poincare.Topology
end
section
open Set Metric
namespace Poincare
theorem adHD
    {X : Type*} [Qi X] {f : X → ℝ} {x : X} {T c t : ℝ}
    (hcompact : Qj (closedBall x T)) (hT : 0 < T) (hc : 0 ≤ c)
    (hf : Qc f) (hstart : f x ≤ t) (htarget : t ≤ f x + c * T)
    (aLC : ∀ y ∈ ball x T, f y < t → ∀ s : ℝ, 0 < s →
      ∃ z, dist y z < s ∧ c * dist y z < f z - f y) :
    ∃ q, f q = t ∧ dist x q ≤ T := by
  let K := closedBall x T ∩ f ⁻¹' Iic t
  have hx : x ∈ K := ⟨mem_closedBall_self hT.le, hstart⟩
  have hK : Qj K := hcompact.inter_right (isClosed_Iic.preimage hf)
  have nwz : ContinuousOn (fun y => f y - c * dist x y) K :=
    (hf.sub (continuous_const.mul (continuous_const.dist continuous_id))).continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ nwz
  have hqle : dist x q ≤ T := by
    simpa only [mem_closedBall, dist_comm] using hq.1
  refine ⟨q, ?_, hqle⟩
  apply le_antisymm hq.2
  by_contra! hqt
  have hvalue : f x - c * dist x x ≤ f q - c * dist x q := hmax hx
  simp only [dist_self, mul_zero, sub_zero] at hvalue
  have b8V : dist x q < T := by
    by_contra hnot
    have heq : dist x q = T := le_antisymm hqle (le_of_not_gt hnot)
    rw [heq] at hvalue
    linarith only [hvalue, htarget, hqt]
  obtain ⟨ε, hε, b4e⟩ := Metric.isOpen_iff.mp
    (isOpen_Iio.preimage hf) q hqt
  obtain ⟨z, hqz, nwA⟩ := aLC q
    (by simpa only [mem_ball, dist_comm] using b8V) hqt
    (min (T - dist x q) ε) (lt_min (sub_pos.mpr b8V) hε)
  have fw4 : f z < t := b4e (by
    rw [mem_ball, dist_comm]
    exact hqz.trans_le (min_le_right _ _))
  have aYy : z ∈ closedBall x T := by
    rw [mem_closedBall, dist_comm]
    have cQ := hqz.trans_le (min_le_left _ _)
    linarith [dist_triangle x q z]
  have nwB : f z - c * dist x z ≤ f q - c * dist x q := hmax ⟨aYy, fw4.le⟩
  have htri : dist x z - dist x q ≤ dist q z := by
    linarith only [dist_triangle x q z]
  have hmul := mul_le_mul_of_nonneg_left htri hc
  nlinarith only [nwB, hmul, nwA]
theorem sWQ
    {X : Type*} [Qi X] [ProperSpace X] {f : X → ℝ} {x : X} {c t : ℝ}
    (hc : 0 < c) (hf : Qc f) (ht : f x < t)
    (aLC : ∀ y ∈ ball x ((t - f x) / c), f y < t → ∀ s : ℝ, 0 < s →
      ∃ z, dist y z < s ∧ c * dist y z < f z - f y) :
    (f ⁻¹' {t}).Nonempty ∧ infDist x (f ⁻¹' {t}) ≤ (t - f x) / c := by
  obtain ⟨q, hq, hdist⟩ := adHD
    (isCompact_closedBall x ((t - f x) / c)) (div_pos (sub_pos.mpr ht) hc)
    hc.le hf ht.le (by field_simp; linarith) aLC
  have hqmem : q ∈ f ⁻¹' {t} := hq
  exact ⟨⟨q, hqmem⟩, (infDist_le_dist_of_mem hqmem).trans hdist⟩
end Poincare
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace Poincare.b9C
variable {M : Type*} [Qi M]
theorem oHk
    {z y : M} {K : Set M} (hK : Qj K)
    {σ : ℕ → ℝ → M} {C : ℝ≥0}
    (hlip : ∀ n, LipschitzOnWith C (σ n) (Icc 0 1))
    (hstart : ∀ n, σ n 0 = z) (ax8 : ∀ n, σ n 1 = y)
    (abP : ∀ n, MapsTo (σ n) (Icc 0 1) K) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → M), StrictMono φ ∧
      TendstoUniformlyOn (fun n => σ (φ n)) γ atTop (Icc 0 1) ∧
      LipschitzOnWith C γ (Icc 0 1) ∧
      γ 0 = z ∧ γ 1 = y ∧ MapsTo γ (Icc 0 1) K := by
  let J := Icc (0 : ℝ) 1
  let F : ℕ → J →ᵇ M := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => σ n t, (hlip n).to_restrict.continuous⟩
  have bVS : Equicontinuous (fun n t => F n t) :=
    (LipschitzWith.uniformEquicontinuous (fun n t => F n t) C
      (fun n => (hlip n).to_restrict)).equicontinuous
  have fEd : Equicontinuous ((↑) : range F → J → M) := by
    have heq : (fun f : range F => (fun t => F f.2.choose t)) =
        ((↑) : range F → J → M) := by
      funext f t
      exact congrArg (fun u : J →ᵇ M => u t) f.2.choose_spec
    rw [← heq]
    exact bVS.comp (fun f : range F => f.2.choose)
  have hcompact : Qj (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (range F)
      (by rintro f t ⟨n, rfl⟩; exact abP n t.2) fEd
  obtain ⟨f, _, φ, hφ, hF⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  let γ : ℝ → M := fun t => if ht : t ∈ J then f ⟨t, ht⟩ else z
  have hγ : ∀ t (ht : t ∈ J), γ t = f ⟨t, ht⟩ := fun t ht => dif_pos ht
  have hconv : TendstoUniformlyOn (fun n => σ (φ n)) γ atTop J := by
    have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hF
    rw [Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformly_iff] at h
    intro ε hε
    filter_upwards [h ε hε] with n hn t ht
    rw [hγ t ht]
    have heval : (F (φ n)) ⟨t, ht⟩ = σ (φ n) t := by
      change σ (φ n) (↑(⟨t, ht⟩ : J)) = σ (φ n) t
      rfl
    simpa [heval] using hn ⟨t, ht⟩
  have hclosed : IsClosed K := hK.isClosed
  have fL8 : MapsTo γ J K := by
    intro t ht
    apply hclosed.mem_of_tendsto (hconv.tendsto_at ht)
    exact Eventually.of_forall (fun n => abP (φ n) ht)
  have cAg : γ 0 = z := by
    apply (isClosed_singleton : IsClosed ({z} : Set M)).mem_of_tendsto
      (hconv.tendsto_at (show (0 : ℝ) ∈ J by norm_num [J]))
    exact Eventually.of_forall (fun n => by simp [hstart (φ n)])
  have adHx : γ 1 = y := by
    apply (isClosed_singleton : IsClosed ({y} : Set M)).mem_of_tendsto
      (hconv.tendsto_at (show (1 : ℝ) ∈ J by norm_num [J]))
    exact Eventually.of_forall (fun n => by simp [ax8 (φ n)])
  refine ⟨φ, γ, hφ, hconv, ?_, cAg, adHx, fL8⟩
  intro s hs t ht
  exact le_of_tendsto
    ((hconv.tendsto_at hs).edist (hconv.tendsto_at ht))
    (Eventually.of_forall fun n => hlip (φ n) hs ht)
end Poincare.b9C
end
end
section
set_option autoImplicit true
open Set Filter Topology
namespace Poincare.GromovHausdorff
structure hN4 {X : Type*} [Qi X]
    (x : X) (δ R : ℝ) (n : ℕ) where
  center : Fin n → X
  aCc : ∀ i, center i ∈ Metric.ball x R
  ball_subset : ∀ i, Metric.ball (center i) δ ⊆ Metric.ball x R
  pairwise_disjoint :
    Pairwise (fun i j => Disjoint (Metric.ball (center i) δ)
      (Metric.ball (center j) δ))
theorem hN4.tzo {X : Type*} [Qi X]
    {x : X} {δ R : ℝ} {n : ℕ} (w : hN4 x δ R n)
    (hδ : 0 < δ) :
    ∀ ⦃i j : Fin n⦄, i ≠ j → δ ≤ dist (w.center i) (w.center j) := by
  intro i j hij
  by_contra hnot
  have hlt : dist (w.center i) (w.center j) < δ := lt_of_not_ge hnot
  have hi : w.center j ∈ Metric.ball (w.center i) δ := by
    rw [Metric.mem_ball]
    simpa [dist_comm] using hlt
  have hj : w.center j ∈ Metric.ball (w.center j) δ :=
    Metric.mem_ball_self hδ
  exact (Set.disjoint_left.mp (w.pairwise_disjoint hij)) hi hj
def r1g {X : Type*} [Qi X]
    (x : X) {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (c : Fin n → X)
    (hc : ∀ i, dist (c i) x + δ ≤ R)
    (hsep : ∀ ⦃i j : Fin n⦄, i ≠ j → 2 * δ ≤ dist (c i) (c j)) :
    hN4 x δ R n := by
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (hc i)
  · intro i z hz
    rw [Metric.mem_ball] at hz ⊢
    calc
      dist z x ≤ dist z (c i) + dist (c i) x := dist_triangle _ _ _
      _ < δ + dist (c i) x := add_lt_add_left hz _
      _ = dist (c i) x + δ := by ring
      _ ≤ R := hc i
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hi : dist (c i) z < δ := by
      simpa [dist_comm] using Metric.mem_ball.mp hzi
    have hj : dist z (c j) < δ := Metric.mem_ball.mp hzj
    have hlt : dist (c i) (c j) < 2 * δ := by
      calc
        dist (c i) (c j) ≤ dist (c i) z + dist z (c j) := dist_triangle _ _ _
        _ < δ + δ := add_lt_add hi hj
        _ = 2 * δ := by ring
    exact (not_lt_of_ge (hsep hij)) hlt
def b0p {X : Type*} [Qi X]
    (x : X) (δ R : ℝ) : Set ℕ :=
  {n | Nonempty (hN4 x δ R n)}
theorem r1h {X : Type*} [Qi X]
    (x : X) {δ R : ℝ} {N : ℕ} (hδ : 0 < δ)
    (hN : ∀ n, n ∈ b0p x δ R → n ≤ N)
    {S : Set X} (hS : S ⊆ Metric.ball x (R - δ))
    (hsep : ∀ ⦃u v : X⦄, u ∈ S → v ∈ S → u ≠ v →
      2 * δ ≤ dist u v) :
    S.Finite := by
  by_contra hfin
  have adHU : S.Infinite := hfin
  obtain ⟨C, hCS, emO, adHV⟩ := adHU.exists_subset_ncard_eq (N + 1)
  have adHW : C.ncard ∈ b0p x δ R := by
    let T : Finset X := emO.toFinset
    have ghu : (↑T : Set X) = C := emO.coe_toFinset
    have hrad : ∀ u : X, u ∈ (↑T : Set X) →
        dist u x + δ ≤ R := by
      intro u hu
      have huC : u ∈ C := ghu ▸ hu
      have huS : u ∈ S := hCS huC
      have hub := hS huS
      rw [Metric.mem_ball] at hub
      linarith
    let c : Fin T.card → X := fun i => ((Finset.equivFin T).symm i : X)
    have hc : ∀ i, dist (c i) x + δ ≤ R := by
      intro i
      apply hrad (c i)
      exact ((Finset.equivFin T).symm i).property
    have hsep' : ∀ ⦃i j : Fin T.card⦄, i ≠ j →
        2 * δ ≤ dist (c i) (c j) := by
      intro i j hij
      have hne : c i ≠ c j := by
        intro heq
        apply hij
        apply (Finset.equivFin T).symm.injective
        apply Subtype.ext
        exact heq
      apply hsep
      · exact hCS (ghu ▸ ((Finset.equivFin T).symm i).property)
      · exact hCS (ghu ▸ ((Finset.equivFin T).symm j).property)
      · exact hne
    have hw : T.card ∈ b0p x δ R := by
      exact ⟨r1g x hδ c hc hsep'⟩
    simpa [T, Set.ncard_eq_toFinset_card C emO] using hw
  have hle : C.ncard ≤ N := hN _ adHW
  rw [adHV] at hle
  exact (Nat.not_succ_le_self N) hle
theorem r1i
    {X : Type*} [Qi X]
    (x : X) {δ R : ℝ} {N : ℕ} (hδ : 0 < δ)
    (hN : ∀ n, n ∈ b0p x δ R → n ≤ N)
    {S : Set X} (hS : S ⊆ Metric.ball x (R - δ))
    (hsep : ∀ ⦃u v : X⦄, u ∈ S → v ∈ S → u ≠ v →
      2 * δ ≤ dist u v)
    (hSfin : S.Finite) :
    S.ncard ≤ N := by
  let T : Finset X := hSfin.toFinset
  have ghu : (↑T : Set X) = S := hSfin.coe_toFinset
  let c : Fin T.card → X := fun i => ((Finset.equivFin T).symm i : X)
  have hc : ∀ i, dist (c i) x + δ ≤ R := by
    intro i
    have hi : c i ∈ S := by
      rw [← ghu]
      exact ((Finset.equivFin T).symm i).property
    have hi' := hS hi
    rw [Metric.mem_ball] at hi'
    exact le_of_lt (by linarith)
  have hsep' : ∀ ⦃i j : Fin T.card⦄, i ≠ j →
      2 * δ ≤ dist (c i) (c j) := by
    intro i j hij
    have hi : c i ∈ S := by
      rw [← ghu]
      exact ((Finset.equivFin T).symm i).property
    have hj : c j ∈ S := by
      rw [← ghu]
      exact ((Finset.equivFin T).symm j).property
    have hne : c i ≠ c j := by
      intro heq
      apply hij
      apply (Finset.equivFin T).symm.injective
      apply Subtype.ext
      exact heq
    exact hsep hi hj hne
  have hw : T.card ∈ b0p x δ R := by
    exact ⟨r1g x hδ c hc hsep'⟩
  have hle := hN T.card hw
  simpa [T, Set.ncard_eq_toFinset_card S hSfin] using hle
theorem adHX
    {X : Type*} [Qi X] (x : X) {R η : ℝ} {N : ℕ}
    (hR : 0 < R) (hη : 0 < η)
    (hN : ∀ n, n ∈ b0p x (η / 2) (R + 1 + η / 2) →
      n ≤ N) :
    ∃ L : Set X, L.Finite ∧ L.ncard ≤ N ∧ ∀ y ∈ Metric.ball x R,
      ∃ z ∈ L, dist y z < η := by
  let B : Set X := Metric.ball x (R + 1)
  let xb : B := ⟨x, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨L₀, hx₀, a5N, fZP⟩ :=
    r1b η hη xb
  let S : Set X := (fun z : B => (z : X)) '' L₀
  have hS : S ⊆ Metric.ball x ((R + 1 + η / 2) - η / 2) := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hzB : (z : X) ∈ Metric.ball x (R + 1) := z.property
    rw [Metric.mem_ball] at hzB ⊢
    linarith
  have hsep : ∀ ⦃u v : X⦄, u ∈ S → v ∈ S → u ≠ v →
      2 * (η / 2) ≤ dist u v := by
    intro u v hu hv huv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := by
      intro hab
      apply huv
      exact congrArg (fun z : B => (z : X)) hab
    have h := fZP ha hb hab
    rw [Subtype.dist_eq] at h
    simpa [two_mul] using h
  have hSfin : S.Finite :=
    r1h x (δ := η / 2)
      (R := R + 1 + η / 2) (by linarith) hN hS hsep
  have nwG := r1i x
    (δ := η / 2) (R := R + 1 + η / 2) (by linarith) hN hS hsep hSfin
  refine ⟨S, hSfin, nwG, ?_⟩
  intro y hy
  have hyB : y ∈ Metric.ball x (R + 1) := by
    rw [Metric.mem_ball] at hy ⊢
    linarith
  obtain ⟨z, hz, hdist⟩ := a5N ⟨y, hyB⟩
  refine ⟨(z : X), ⟨z, hz, rfl⟩, ?_⟩
  rw [Subtype.dist_eq] at hdist
  exact hdist
theorem adHY
    {X : Type*} [Qi X] (x : X) {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    (azd : ∀ (δ R : ℝ), 0 < δ → ∃ N : ℕ,
      ∀ n, n ∈ b0p x δ R → n ≤ N) :
    ∃ L : Set X, L.Finite ∧ ∀ y ∈ Metric.ball x R,
      ∃ z ∈ L, dist y z < η := by
  obtain ⟨N, hN⟩ := azd (η / 2) (R + 1 + η / 2) (by linarith)
  obtain ⟨L, eDt, _, b7P⟩ :=
    adHX
      x hR hη hN
  exact ⟨L, eDt, b7P⟩
theorem adHT
    {X : Type*} [Qi X] (x : X) {R η : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hη : 0 < η)
    (hN : ∀ n, n ∈ b0p x (η / 2) (R + 1 + η / 2) →
      n ≤ N) :
    ∃ L : Set (Metric.closedBall x R), L.Finite ∧ L.ncard ≤ N ∧
      (Set.univ : Set (Metric.closedBall x R)) ⊆
        ⋃ y ∈ L, Metric.ball y η := by
  let B : Set X := Metric.closedBall x R
  let xb : B := ⟨x, Metric.mem_closedBall_self hR⟩
  obtain ⟨L₀, hx₀, a5N, fZP⟩ :=
    r1b η hη xb
  let S : Set X := (fun z : B ↦ (z : X)) '' L₀
  have hS : S ⊆ Metric.ball x ((R + 1 + η / 2) - η / 2) := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [Metric.mem_ball]
    have hzmem : (z : X) ∈ Metric.closedBall x R := by
      simpa only [B] using z.property
    have hzB : dist (z : X) x ≤ R := Metric.mem_closedBall.mp hzmem
    linarith
  have hsep : ∀ (a b : X), a ∈ S → b ∈ S → a ≠ b →
      2 * (η / 2) ≤ dist a b := by
    intro a b ha hb hab
    rcases ha with ⟨a, ha, rfl⟩
    rcases hb with ⟨b, hb, rfl⟩
    have hab' : a ≠ b := by
      intro h
      apply hab
      exact congrArg (fun z : B ↦ (z : X)) h
    have h := fZP ha hb hab'
    rw [Subtype.dist_eq] at h
    simpa [two_mul] using h
  have hSfin : S.Finite :=
    r1h x (δ := η / 2)
      (R := R + 1 + η / 2) (by linarith) hN hS hsep
  have nwG := r1i x
    (δ := η / 2) (R := R + 1 + η / 2) (by linarith) hN hS hsep hSfin
  have eDt : L₀.Finite := by
    apply Set.Finite.of_finite_image (f := fun z : B ↦ (z : X))
    · exact hSfin
    · exact Set.injOn_of_injective Subtype.val_injective
  have nwF : L₀.ncard ≤ N := by
    rw [← Set.ncard_image_of_injective L₀ Subtype.val_injective]
    exact nwG
  refine ⟨L₀, eDt, nwF, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := a5N y
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hyz⟩
theorem adHQ
    {X : Type*} [Qi X] (x : X) {R : ℝ} (hR : 0 ≤ R)
    (azd : ∀ (δ R : ℝ), 0 < δ → ∃ N : ℕ,
      ∀ n, n ∈ b0p x δ R → n ≤ N) :
    TotallyBounded (Metric.closedBall x R) := by
  rw [Metric.totallyBounded_iff]
  intro η hη
  obtain ⟨L, eDt, hcover⟩ :=
    adHY x
      (R := R + 1) (η := η) (by linarith) hη azd
  refine ⟨L, eDt, ?_⟩
  intro y hy
  have eAy : y ∈ Metric.ball x (R + 1) := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)
  obtain ⟨z, hz, hdist⟩ := hcover y eAy
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hdist⟩
end Poincare.GromovHausdorff
end
section
set_option autoImplicit true
open Set Filter Topology
open scoped Topology
namespace Poincare.GromovHausdorff
universe u
structure aIy where
  carrier : Type u
  metric : Qi carrier
  base : carrier
  kzG : ∃ C : ℝ, ∀ p q : carrier,
    @dist carrier metric.toPseudoMetricSpace.toDist p q ≤ C
instance (X : aIy.{u}) : Qi X.carrier := X.metric
instance (X : aIy.{u}) : Nonempty X.carrier := ⟨X.base⟩
def aIy.toaxe
    (X : aIy.{u}) : axe.{u} :=
  { carrier := X.carrier
    metric := X.metric
    base := X.base }
structure bpS
    (X Y : aIy.{u}) where
  ambient : axe.{u}
  left : X.carrier → ambient.carrier
  right : Y.carrier → ambient.carrier
  bgE : Isometry left
  beU : Isometry right
  b4l : left X.base = ambient.base
  b4m : right Y.base = ambient.base
private def r1x
    (X : aIy.{u}) : Unit → X.carrier :=
  fun _ => X.base
private theorem r1y
    (X : aIy.{u}) :
    Isometry (r1x X) := by
  intro a b
  simp [r1x]
noncomputable def r1z
    (X Y : aIy.{u}) :
    bpS X Y := by
  let hX := r1y X
  let hY := r1y Y
  exact
    { ambient :=
        { carrier := Metric.GlueSpace hX hY
          metric := inferInstance
          base := Metric.toGlueL hX hY X.base }
      left := Metric.toGlueL hX hY
      right := Metric.toGlueR hX hY
      bgE := Metric.toGlueL_isometry hX hY
      beU := Metric.toGlueR_isometry hX hY
      b4l := rfl
      b4m := (congrFun (Metric.toGlue_commute hX hY) ()).symm }
noncomputable def bnZ
    {X Y : aIy.{u}}
    (R : bpS X Y) : ℝ :=
  @Metric.hausdorffDist R.ambient.carrier R.ambient.metric.toPseudoMetricSpace
    (Set.range R.left) (Set.range R.right)
theorem gkU
    {X Y : aIy.{u}}
    (R : bpS X Y) :
    0 ≤ bnZ R := by
  exact Metric.hausdorffDist_nonneg
def g2m
    (X Y : aIy.{u}) : Set ℝ :=
  Set.range (fun R : bpS X Y => bnZ R)
noncomputable def cOg
    (X Y : aIy.{u}) : ℝ :=
  sInf (g2m X Y)
theorem g2i
    (X Y : aIy.{u}) :
    0 ≤ cOg X Y := by
  apply Real.sInf_nonneg
  intro d hd
  rcases hd with ⟨R, rfl⟩
  exact gkU R
theorem adIV
    (X Y : aIy.{u}) :
    (g2m X Y).Nonempty :=
  ⟨bnZ (r1z X Y),
    r1z X Y, rfl⟩
theorem adIW
    (X Y : aIy.{u}) :
    BddBelow (g2m X Y) := by
  refine ⟨0, ?_⟩
  intro d hd
  rcases hd with ⟨R, rfl⟩
  exact gkU R
theorem nwD
    {X Y : aIy.{u}}
    (R : bpS X Y) :
    cOg X Y ≤ bnZ R := by
  unfold cOg g2m
  exact csInf_le (adIW X Y) ⟨R, rfl⟩
theorem gln
    (X Y : aIy.{u})
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ R : bpS X Y,
      bnZ R < cOg X Y + epsilon := by
  have hlt : sInf (g2m X Y) <
      sInf (g2m X Y) + epsilon :=
    lt_add_of_pos_right _ hepsilon
  obtain ⟨d, hd, hdlt⟩ :=
    exists_lt_of_csInf_lt (adIV X Y) hlt
  rcases hd with ⟨R, rfl⟩
  exact ⟨R, hdlt⟩
private theorem r1A
    (X : aIy.{u})
    {A : Type u} [Qi A] {f : X.carrier → A}
    (hf : Isometry f) :
    Bornology.IsBounded (Set.range f) := by
  rcases X.kzG with ⟨C, hC⟩
  refine Metric.isBounded_iff.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [hf.dist_eq]
  exact hC x y
theorem r1B
    {X Y : aIy.{u}}
    (R : bpS X Y) :
    @Metric.hausdorffEDist R.ambient.carrier
      R.ambient.metric.toPseudoEMetricSpace
      (Set.range R.left) (Set.range R.right) ≠ ⊤ := by
  apply Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
  · exact Set.range_nonempty _
  · exact Set.range_nonempty _
  · exact r1A X R.bgE
  · exact r1A Y R.beU
theorem ght
    {X Y : aIy.{u}}
    (R : bpS X Y) {epsilon : ℝ}
    (hε : bnZ R < epsilon) (x : X.carrier) :
    ∃ y : Y.carrier, dist (R.left x) (R.right y) < epsilon := by
  obtain ⟨y, hy, hdist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt
      (show R.left x ∈ Set.range R.left from ⟨x, rfl⟩)
      hε (r1B R)
  rcases hy with ⟨y, rfl⟩
  exact ⟨y, hdist⟩
theorem e87
    {X Y : aIy.{u}}
    (R : bpS X Y) {epsilon : ℝ}
    (hε : bnZ R < epsilon) (y : Y.carrier) :
    ∃ x : X.carrier, dist (R.left x) (R.right y) < epsilon := by
  obtain ⟨x, hx, hdist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt'
      (show R.right y ∈ Set.range R.right from ⟨y, rfl⟩)
      hε (r1B R)
  rcases hx with ⟨x, rfl⟩
  exact ⟨x, hdist⟩
theorem d2F
    {X Y : aIy.{u}}
    (R : bpS X Y) {epsilon : ℝ}
    (x : X.carrier) (y : Y.carrier)
    (hxy : dist (R.left x) (R.right y) < epsilon) :
    |dist X.base x - dist Y.base y| < epsilon := by
  have hleft : dist X.base x = dist R.ambient.base (R.left x) := by
    rw [← R.b4l, R.bgE.dist_eq]
  have hright : dist Y.base y = dist R.ambient.base (R.right y) := by
    rw [← R.b4m, R.beU.dist_eq]
  rw [hleft, hright]
  have hxy' : dist (R.right y) (R.left x) < epsilon := by
    simpa [dist_comm] using hxy
  have h₁ : dist R.ambient.base (R.left x) -
      dist R.ambient.base (R.right y) < epsilon := by
    have ht := dist_triangle R.ambient.base (R.right y) (R.left x)
    linarith
  have h₂ : -epsilon < dist R.ambient.base (R.left x) -
      dist R.ambient.base (R.right y) := by
    have ht := dist_triangle R.ambient.base (R.left x) (R.right y)
    linarith
  exact (abs_lt).2 ⟨h₂, h₁⟩
noncomputable def cdS.toaIy
    (X : cdS.{u}) :
    aIy.{u} := by
  letI : Qi X.carrier := X.metric
  letI : CompactSpace X.carrier := X.compact
  letI : Nonempty X.carrier := X.nonempty
  have hbounded : Bornology.IsBounded (Set.univ : Set X.carrier) :=
    isCompact_univ.isBounded
  let C := Classical.choose (Metric.isBounded_iff.mp hbounded)
  have hC := Classical.choose_spec (Metric.isBounded_iff.mp hbounded)
  exact
    { carrier := X.carrier
      metric := X.metric
      base := X.base
      kzG := ⟨C, fun p q => hC (mem_univ p) (mem_univ q)⟩ }
def i8y
    (X : ℕ → aIy.{u}) : Prop :=
  ∃ C : ℝ, ∀ k (p q : (X k).carrier), dist p q ≤ C
def cOf
    (X : ℕ → aIy.{u})
    (Y : aIy.{u}) : Prop :=
  i8y X ∧
    Tendsto (fun k => cOg (X k) Y) atTop (𝓝 0)
noncomputable def fCM
    (X : ℕ → aIy.{u})
    (Y : aIy.{u})
    (h : cOf X Y) :
    beS
      (fun k => (X k).toaxe)
      Y.toaxe := by
  let epsilon : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have dRN (k : ℕ) : 0 < epsilon k := by
    positivity
  let realization (k : ℕ) : bpS (X k) Y :=
    Classical.choose (gln (X k) Y (dRN k))
  have adIX (k : ℕ) :
      bnZ (realization k) <
        cOg (X k) Y + epsilon k :=
    Classical.choose_spec
      (gln (X k) Y (dRN k))
  exact
    { ambient := fun k =>
        { carrier := (realization k).ambient.carrier
          metric := (realization k).ambient.metric }
      left := fun k => (realization k).left
      right := fun k => (realization k).right
      bgE := fun k => (realization k).bgE
      beU := fun k => (realization k).beU
      dL5 := fun k => by
        change (realization k).left (X k).base = (realization k).right Y.base
        exact (realization k).b4l.trans (realization k).b4m.symm
      e6X := by
        apply squeeze_zero
        · intro k
          exact Metric.hausdorffDist_nonneg
        · intro k
          exact le_of_lt (adIX k)
        · simpa [epsilon] using
            h.2.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) }
theorem adId
    (X : ℕ → aIy.{u})
    (Y : aIy.{u})
    (hbounded : i8y X)
    (S : beS
      (fun k => (X k).toaxe)
      Y.toaxe) :
    cOf X Y := by
  refine ⟨hbounded, ?_⟩
  apply squeeze_zero
  · intro k
    exact g2i _ _
  · intro k
    let R : bpS (X k) Y :=
      { ambient :=
          { carrier := (S.ambient k).carrier
            metric := (S.ambient k).metric
            base := S.left k (X k).base }
        left := S.left k
        right := S.right k
        bgE := S.bgE k
        beU := S.beU k
        b4l := rfl
        b4m := (S.dL5 k).symm }
    exact nwD R
  · exact S.e6X
def beS.bj2
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (S : beS X Y)
    (p : ∀ k, (X k).carrier) (q : Y.carrier) : Prop :=
    Tendsto (fun k => dist (S.left k (p k)) (S.right k q)) atTop (𝓝 0)
theorem beS.e8G
    {X : ℕ → axe.{u}} {Y : axe.{u}}
    (S : beS X Y)
    (p : ∀ k, (X k).carrier) (q : Y.carrier)
    (h : S.bj2 p q) :
    Tendsto (fun k => dist ((X k).base) (p k)) atTop
      (𝓝 (dist Y.base q)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg)
  · intro k
    have hleft :
        dist ((X k).base) (p k) =
          dist (S.right k Y.base) (S.left k (p k)) := by
      calc
        dist ((X k).base) (p k) =
            dist (S.left k ((X k).base)) (S.left k (p k)) :=
          ((S.bgE k).dist_eq _ _).symm
        _ = dist (S.right k Y.base) (S.left k (p k)) := by
          rw [S.dL5 k]
    have hright :
        dist Y.base q = dist (S.right k Y.base) (S.right k q) := by
      exact ((S.beU k).dist_eq _ _).symm
    calc
      dist (dist ((X k).base) (p k)) (dist Y.base q) =
          dist (dist (S.right k Y.base) (S.left k (p k)))
            (dist (S.right k Y.base) (S.right k q)) := by
              rw [hleft, hright]
      _ ≤ dist (S.left k (p k)) (S.right k q) :=
        dist_dist_dist_le_right _ _ _
  · exact h
def asB (X : axe.{u}) (r : ℝ) (hr : 0 < r) :
    aIy.{u} :=
  { carrier := Metric.ball X.base r
    metric := inferInstance
    base := ⟨X.base, Metric.mem_ball_self hr⟩
    kzG := by
      refine ⟨2 * r, ?_⟩
      intro p q
      change dist p.1 q.1 ≤ 2 * r
      have hp := p.2
      have hq := q.2
      change dist p.1 X.base < r at hp
      change dist q.1 X.base < r at hq
      exact le_of_lt <| calc
        dist p.1 q.1 ≤ dist p.1 X.base + dist X.base q.1 := dist_triangle _ _ _
        _ < r + r := add_lt_add hp (by simpa [dist_comm] using hq)
        _ = 2 * r := by ring }
def aVe
    (X : ℕ → axe.{u})
    (Y : axe.{u}) : Prop :=
  ∀ r : ℝ, ∀ hr : 0 < r,
    ∃ δ : ℕ → ℝ,
      Tendsto δ atTop (𝓝 0) ∧
      ∃ hpos : ∀ k, 0 < r + δ k,
        cOf
          (fun k => asB (X k) (r + δ k) (hpos k))
          (asB Y r hr)
end Poincare.GromovHausdorff
end
section
open Set
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
theorem adEe
    {f : ℝ → Qa ℝ (Fin 2)}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hinj : InjOn f (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hsmooth : Qg ℝ ∞ f t) (l7 : deriv f t ≠ 0)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 (f t)) :
    ∃ W U V : Set (Qa ℝ (Fin 2)),
      IsOpen W ∧ f t ∈ W ∧ W ⊆ s ∧
      IsOpen U ∧ IsOpen V ∧ Qm U ∧ Qm V ∧
      Disjoint U V ∧ W \ (f '' Icc (0 : ℝ) 1) = U ∪ V ∧
      f t ∈ closure U ∩ closure V ∧
      ∀ q ∈ W, q ∈ f '' Icc (0 : ℝ) 1 → q ∈ closure U ∩ closure V := by
  obtain ⟨w, _, _, F, hsource, oA, _, _⟩ :=
    adEf hsmooth l7
  have mJ (u : ℝ) : F (u, 0) = f u := by simp [oA]
  let J := (fun u : ℝ => (u, (0 : ℝ))) ⁻¹' F.source ∩ Ioo (0 : ℝ) 1
  have cRD : IsOpen J :=
    (F.open_source.preimage (continuous_id.prodMk continuous_const)).inter isOpen_Ioo
  have htJ : t ∈ J := ⟨hsource, ht⟩
  let K := f '' (Icc (0 : ℝ) 1 \ J)
  have hKcompact : Qj K :=
    (isCompact_Icc.diff cRD).image_of_continuousOn (hf.mono sdiff_subset)
  have cdc : f t ∉ K := by
    rintro ⟨u, hu, heq⟩
    have hut : u = t := hinj hu.1 ⟨ht.1.le, ht.2.le⟩ heq
    exact hu.2 (hut ▸ htJ)
  have biR : (F.source ∩ F ⁻¹' (Kᶜ ∩ s)) ∩
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∈ 𝓝 (t, (0 : ℝ)) := by
    refine Filter.inter_mem (Filter.inter_mem (F.open_source.mem_nhds hsource) ?_) ?_
    · apply (F.continuousAt hsource).preimage_mem_nhds
      rw [mJ]
      exact Filter.inter_mem (hKcompact.isClosed.isOpen_compl.mem_nhds cdc) hs
    · exact (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp biR
  obtain ⟨a, b, hab, ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c, d, hcd, hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  let box := Ioo a b ×ˢ Ioo c d
  have agg (q : ℝ × ℝ) (hq : q ∈ box) := hAB ⟨ha hq.1, hc hq.2⟩
  have eFz : box ⊆ F.source := fun q hq => (agg q hq).1.1
  have adEg : F '' box ⊆ s := by
    rintro _ ⟨q, hq, rfl⟩
    exact (agg q hq).1.2.2
  have afn (q : ℝ × ℝ) (hq : q ∈ box) :
      F q ∈ f '' Icc (0 : ℝ) 1 ↔ q.2 = 0 := by
    constructor
    · rintro ⟨u, hu, heq⟩
      have huJ : u ∈ J := by
        by_contra h
        exact (agg q hq).1.2.1 ⟨u, ⟨hu, h⟩, heq⟩
      have hqu : q = (u, 0) :=
        F.injOn (eFz hq) huJ.1 (by rw [mJ]; exact heq.symm)
      exact congrArg Prod.snd hqu
    · intro hzero
      refine ⟨q.1, ⟨(agg q hq).2.1.1.le, (agg q hq).2.1.2.le⟩, ?_⟩
      simp [oA, hzero]
  let lower := Ioo a b ×ˢ Ioo c 0
  let upper := Ioo a b ×ˢ Ioo 0 d
  have jG : lower ⊆ box := by
    intro q hq
    exact ⟨hq.1, hq.2.1, lt_trans hq.2.2 hcd.2⟩
  have j4 : upper ⊆ box := by
    intro q hq
    exact ⟨hq.1, lt_trans hcd.1 hq.2.1, hq.2.2⟩
  have adEh : Qm lower :=
    ((convex_Ioo a b).prod (convex_Ioo c 0)).isPathConnected
      ⟨(t, c / 2), hab, by constructor <;> linarith [hcd.1]⟩
  have adEi : Qm upper :=
    ((convex_Ioo a b).prod (convex_Ioo 0 d)).isPathConnected
      ⟨(t, d / 2), hab, by constructor <;> linarith [hcd.2]⟩
  have hdisjoint : Disjoint (F '' lower) (F '' upper) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    have hpq := F.injOn (eFz (jG hp)) (eFz (j4 hq)) heq.symm
    have hsnd := congrArg Prod.snd hpq
    linarith [hp.2.2, hq.2.1]
  have asY : (F '' box) \ (f '' Icc (0 : ℝ) 1) =
      (F '' lower) ∪ (F '' upper) := by
    ext y
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
      have hne : q.2 ≠ 0 := (afn q hq).not.mp hnot
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inl ⟨q, ⟨hq.1, hq.2.1, hneg⟩, rfl⟩
      · exact Or.inr ⟨q, ⟨hq.1, hpos, hq.2.2⟩, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · refine ⟨⟨q, jG hq, rfl⟩, ?_⟩
        exact fun h => (ne_of_lt hq.2.2) ((afn q (jG hq)).mp h)
      · refine ⟨⟨q, j4 hq, rfl⟩, ?_⟩
        exact fun h => (ne_of_gt hq.2.1) ((afn q (j4 hq)).mp h)
  have fq (q : ℝ × ℝ) (hq : q ∈ box) (hzero : q.2 = 0) :
      F q ∈ closure (F '' lower) ∩ closure (F '' upper) := by
    have adEj : q ∈ closure lower := by
      rw [closure_prod_eq, closure_Ioo (lt_trans hab.1 hab.2).ne, closure_Ioo hcd.1.ne]
      refine ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
      rw [hzero]
      exact ⟨hcd.1.le, le_rfl⟩
    have adEk : q ∈ closure upper := by
      rw [closure_prod_eq, closure_Ioo (lt_trans hab.1 hab.2).ne, closure_Ioo hcd.2.ne]
      refine ⟨⟨hq.1.1.le, hq.1.2.le⟩, ?_⟩
      rw [hzero]
      exact ⟨le_rfl, hcd.2.le⟩
    exact ⟨(F.continuousAt (eFz hq)).continuousWithinAt.mem_closure_image
        adEj,
      (F.continuousAt (eFz hq)).continuousWithinAt.mem_closure_image
        adEk⟩
  refine ⟨F '' box, F '' lower, F '' upper,
    F.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) eFz,
    ⟨(t, 0), ⟨hab, hcd⟩, mJ t⟩, adEg,
    F.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (jG.trans eFz),
    F.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (j4.trans eFz),
    adEh.image' (F.continuousOn.mono (jG.trans eFz)),
    adEi.image' (F.continuousOn.mono (j4.trans eFz)),
    hdisjoint, asY, ?_, ?_⟩
  · simpa only [mJ] using fq (t, 0) ⟨hab, hcd⟩ rfl
  · rintro z ⟨q, hq, rfl⟩ hz
    exact fq q hq ((afn q hq).mp hz)
theorem adEl
    {f : ℝ → Qa ℝ (Fin 2)}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hinj : InjOn f (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hsmooth : Qg ℝ ∞ f t) (l7 : deriv f t ≠ 0)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 (f t)) :
    ∃ W U V : Set (Qa ℝ (Fin 2)),
      IsOpen W ∧ f t ∈ W ∧ W ⊆ s ∧
      IsOpen U ∧ IsOpen V ∧ Qm U ∧ Qm V ∧
      Disjoint U V ∧ W \ (f '' Icc (0 : ℝ) 1) = U ∪ V ∧
      f t ∈ closure U ∩ closure V := by
  obtain ⟨W, U, V, hW, htW, hWs, hU, hV, cqj, cql, hdisj, hcover, mbe, _⟩ :=
    adEe hf hinj ht hsmooth l7 hs
  exact ⟨W, U, V, hW, htW, hWs, hU, hV, cqj, cql, hdisj, hcover, mbe⟩
end Poincare.Topology.Plane.Curves
end
section
open Set
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
noncomputable def ajJ : Qa ℝ (Fin 2) ≃L[ℝ] Qa ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero))).trans
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
theorem uC1 (v : Qa ℝ (Fin 2)) :
    ajJ v = Complex.orthonormalBasisOneI.repr
      (Complex.I * Complex.orthonormalBasisOneI.repr.symm v) := rfl
theorem cZ9 (v : Qa ℝ (Fin 2)) :
    inner ℝ v (ajJ v) = 0 := by
  let E := Complex.orthonormalBasisOneI.repr
  change inner ℝ v (E (Complex.I * E.symm v)) = 0
  conv_lhs => lhs; rw [← E.apply_symm_apply v]
  rw [E.inner_map_map]
  exact real_inner_I_smul_self ℂ (E.symm v)
noncomputable def bkz (f : ℝ → Qa ℝ (Fin 2))
    (q : ℝ × ℝ) : Qa ℝ (Fin 2) :=
  f q.1 + q.2 • ajJ (deriv f q.1)
@[simp] theorem dQd (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bkz f (t, 0) = f t := by simp [bkz]
theorem rZX {f : ℝ → Qa ℝ (Fin 2)}
    (hf : Ql ℝ ∞ f) : Ql ℝ ∞ (bkz f) := by
  exact (hf.comp contDiff_fst).add
    (contDiff_snd.smul ((ajJ.contDiff.comp
      (contDiff_infty_iff_deriv.mp hf).2).comp contDiff_fst))
theorem gvi
    {f : ℝ → Qa ℝ (Fin 2)} (hf : Ql ℝ ∞ f)
    {t : ℝ} (l7 : deriv f t ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2),
      (∀ q : ℝ × ℝ, L q = q.1 • deriv f t + q.2 • ajJ (deriv f t)) ∧
      Qp (bkz f) (L : (ℝ × ℝ) →L[ℝ] Qa ℝ (Fin 2))
        (t, 0) := by
  let E := Complex.orthonormalBasisOneI.repr
  let z : ℂ := E.symm (deriv f t)
  have hz : z ≠ 0 := by
    intro h
    apply l7
    have := congrArg E h
    simpa [z] using this
  have bLH : E z = deriv f t := E.apply_symm_apply _
  let L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2) :=
    (Complex.equivRealProdCLM.symm.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 z hz))).trans E.toContinuousLinearEquiv
  have hL (q : ℝ × ℝ) :
      L q = q.1 • deriv f t + q.2 • ajJ (deriv f t) := by
    change E (z * Complex.equivRealProdCLM.symm q) = _
    have hmul : z * Complex.equivRealProdCLM.symm q =
        q.1 • z + q.2 • (Complex.I * z) := by
      rw [Complex.equivRealProdCLM_symm_apply]
      simp only [Complex.real_smul]
      ring
    rw [hmul, map_add, map_smul, map_smul, bLH]
    rfl
  let n : ℝ → Qa ℝ (Fin 2) := fun u => ajJ (deriv f u)
  have hn : Ql ℝ ∞ n := ajJ.contDiff.comp (contDiff_infty_iff_deriv.mp hf).2
  refine ⟨L, hL, ?_⟩
  convert! ((hf.hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp (t, 0)
    hasStrictFDerivAt_fst).add
    ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).smul
      ((hn.hasStrictFDerivAt (by simp)).comp (t, 0) hasStrictFDerivAt_fst)) using 1
  apply ContinuousLinearMap.ext
  intro q
  simpa [n] using hL q
theorem adEm
    {f : ℝ → Qa ℝ (Fin 2)} (hf : Ql ℝ ∞ f)
    {t : ℝ} (l7 : deriv f t ≠ 0) :
    ∃ F : Qf (ℝ × ℝ) (Qa ℝ (Fin 2)),
      (t, 0) ∈ F.source ∧ (∀ q, F q = bkz f q) ∧
      Qg ℝ ∞ F (t, 0) ∧ Qg ℝ ∞ F.symm (f t) := by
  obtain ⟨L, _, hd⟩ := gvi hf l7
  let F := hd.toOpenPartialHomeomorph (bkz f)
  have hp : (t, 0) ∈ F.source := hd.mem_toOpenPartialHomeomorph_source
  have hbase : F (t, 0) = f t := dQd f t
  have yQ : F.symm (f t) = (t, 0) := by
    rw [← hbase]
    exact F.left_inv hp
  have hcont : Qg ℝ ∞ F (t, 0) := (rZX hf).contDiffAt
  refine ⟨F, hp, fun _ => rfl, hcont, ?_⟩
  apply F.contDiffAt_symm (hbase ▸ F.map_source hp)
  · rw [yQ]
    exact hd.hasFDerivAt
  · rw [yQ]
    exact hcont
theorem oFD
    {f : ℝ → Qa ℝ (Fin 2)} (hf : Ql ℝ ∞ f)
    {a b : ℝ} (hinj : InjOn f (Icc a b))
    (l7 : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    ∃ ε > 0, ∃ F : Qf (ℝ × ℝ) (Qa ℝ (Fin 2)),
      F.source ∈ 𝓝ˢ (Icc a b ×ˢ ({0} : Set ℝ)) ∧
      Icc a b ×ˢ Ioo (-ε) ε ⊆ F.source ∧
      (∀ q, F q = bkz f q) ∧
      Qk ℝ ∞ F F.source ∧ Qk ℝ ∞ F.symm F.target ∧
      ∀ q ∈ F.source, ∃ L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2),
        Qp F (L : (ℝ × ℝ) →L[ℝ] Qa ℝ (Fin 2)) q := by
  have hG := rZX hf
  let R := (fderiv ℝ (bkz f)) ⁻¹'
    range (fun L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2) =>
      (L : (ℝ × ℝ) →L[ℝ] Qa ℝ (Fin 2)))
  have czw : IsOpen R :=
    ContinuousLinearEquiv.isOpen.preimage (hG.continuous_fderiv (by simp))
  have fm3 : Icc a b ×ˢ ({0} : Set ℝ) ⊆ R := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have hs0 : s = 0 := hs
    subst s
    obtain ⟨L, _, hd⟩ := gvi hf (l7 t ht)
    exact ⟨L, hd.hasFDerivAt.fderiv.symm⟩
  have mJ : InjOn (bkz f) (Icc a b ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨u, v⟩ ⟨hu, hv⟩ heq
    have hs0 : s = 0 := hs
    have hv0 : v = 0 := hv
    subst s
    subst v
    exact Prod.ext (hinj ht hu (by simpa only [dQd] using heq)) rfl
  have hloc : ∀ q ∈ Icc a b ×ˢ ({0} : Set ℝ),
      ∃ W ∈ 𝓝 q, InjOn (bkz f) W := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have hs0 : s = 0 := hs
    subst s
    obtain ⟨F, hp, hF, _, _⟩ := adEm hf (l7 t ht)
    refine ⟨F.source, F.open_source.mem_nhds hp, ?_⟩
    intro q hq z hz heq
    apply F.injOn hq hz
    simpa only [hF] using heq
  obtain ⟨V, hVopen, nr2, h6w⟩ := mJ.exists_isOpen_superset
    (isCompact_Icc.prod isCompact_singleton) (fun _ _ => hG.continuous.continuousAt) hloc
  let W := V ∩ R
  have amu : IsOpen W := hVopen.inter czw
  have df6 : Icc a b ×ˢ ({0} : Set ℝ) ⊆ W :=
    subset_inter nr2 fm3
  have nrH : InjOn (bkz f) W := h6w.mono inter_subset_left
  have hderiv (q : ℝ × ℝ) (hq : q ∈ W) :
      ∃ L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2),
        Qp (bkz f)
          (L : (ℝ × ℝ) →L[ℝ] Qa ℝ (Fin 2)) q := by
    obtain ⟨L, hL⟩ := hq.2
    refine ⟨L, ?_⟩
    convert! hG.hasStrictFDerivAt (x := q) (by simp) using 1
  have e6S : IsOpenMap (W.domRestrict (bkz f)) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro q
    obtain ⟨L, hd⟩ := hderiv q q.property
    change 𝓝 (bkz f q) ≤ Filter.map (bkz f ∘ Subtype.val) (𝓝 q)
    rw [← Filter.map_map, amu.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hd.map_nhds_eq_of_equiv]
  let F := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (nrH.toPartialEquiv (bkz f) W) hG.continuous.continuousOn e6S amu
  have hMw : W ∈ 𝓝ˢ (Icc a b ×ˢ ({0} : Set ℝ)) := amu.mem_nhdsSet.mpr df6
  have hprod := hMw
  rw [isCompact_Icc.nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at hprod
  obtain ⟨U, hU, T, hT, hUT⟩ := Filter.mem_prod_iff.mp hprod
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  have aa9 : Icc a b ×ˢ Ioo (-ε) ε ⊆ W := by
    apply (prod_mono (subset_of_mem_nhdsSet hU) ?_).trans hUT
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hεT
  refine ⟨ε, hε, F, hMw, aa9, fun _ => rfl, hG.contDiffOn, ?_, hderiv⟩
  intro y hy
  obtain ⟨L, hd⟩ := hderiv (F.symm y) (F.map_target hy)
  exact (F.contDiffAt_symm hy hd.hasFDerivAt hG.contDiffAt).contDiffWithinAt
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
variable {E : Type*} [Qd E] [Qh ℝ E]
private theorem rZY {K : Set (ℝ × ℝ)} (hK : Qj K)
    {W : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hW : IsOpen W)
    (mJ : ∀ q ∈ K, (q, (0 : ℝ × ℝ)) ∈ W) :
    ∃ δ > 0, ∀ q ∈ K, ∀ z w : ℝ, |z| < δ → |w| < δ → (q, (z, w)) ∈ W := by
  have hsub : K ×ˢ {(0 : ℝ × ℝ)} ⊆ W := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩
    have hv0 : v = 0 := hv
    subst v
    exact mJ q hq
  obtain ⟨U, V, _, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (h0V (mem_singleton (0 : ℝ × ℝ))))
  refine ⟨δ, hδ, fun q hq z w hz hw => hUV ⟨hKU hq, hball ?_⟩⟩
  simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    using And.intro hz hw
private theorem adEq
    {K : ℝ × ℝ → E} {p : E} (hK : DifferentiableAt ℝ K 0)
    (ℓ : E →L[ℝ] ℝ) :
    fderiv ℝ (fun q => ℓ (K q - p)) 0 (1, 0) = ℓ (fderiv ℝ K 0 (1, 0)) := by
  have hd := ℓ.hasFDerivAt.comp 0 (hK.hasFDerivAt.sub_const p)
  change fderiv ℝ (ℓ ∘ fun q => K q - p) 0 (1, 0) = _
  rw [hd.fderiv]
  rfl
theorem adEp
    (F G : Qf (ℝ × ℝ) E)
    (hF : Qk ℝ 1 F F.source) (hG : Qk ℝ 1 G G.source)
    (hFs : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ F.source)
    (hGs : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ G.source)
    (agh : F (1, 0) = G (0, 0))
    (hbase : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      F (t, 0) = G (s, 0) → t = 1 ∧ s = 0)
    (ℓ : E →L[ℝ] ℝ)
    (hFt : 0 < ℓ (fderiv ℝ F (1, 0) (1, 0)))
    (hGt : 0 < ℓ (fderiv ℝ G (0, 0) (1, 0)))
    (adEr : ∀ᶠ z in 𝓝 (0 : ℝ), ℓ (F (1, z) - F (1, 0)) = 0)
    (mks : ∀ᶠ z in 𝓝 (0 : ℝ), ℓ (G (0, z) - G (0, 0)) = 0) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (t, z) ∈ F.source ∧ (s, w) ∈ G.source ∧
          (F (t, z) = G (s, w) → t = 1 ∧ s = 0) := by
  have hF1 := hFs 1 (by simp)
  have hG0 := hGs 0 (by simp)
  have jmE : Qg ℝ 1 F (1, 0) :=
    (hF _ hF1).contDiffAt (F.open_source.mem_nhds hF1)
  have rZZ : Qg ℝ 1 G (0, 0) :=
    (hG _ hG0).contDiffAt (G.open_source.mem_nhds hG0)
  let R : ℝ × ℝ → ℝ × ℝ := fun q => (1 - q.1, q.2)
  let f : ℝ × ℝ → ℝ := fun q => -ℓ (F (R q) - F (1, 0))
  let g : ℝ × ℝ → ℝ := fun q => ℓ (G q - G (0, 0))
  have hR : Qg ℝ 1 R 0 :=
    (contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd
  have adEs : Qg ℝ 1 F (R 0) := by
    simpa only [R, Prod.fst_zero, Prod.snd_zero, sub_zero] using jmE
  have hf : Qg ℝ 1 f 0 :=
    (ℓ.contDiff.contDiffAt.comp 0 ((adEs.comp (f := R) 0 hR).sub contDiffAt_const)).neg
  have hg : Qg ℝ 1 g 0 := ℓ.contDiff.contDiffAt.comp 0
    (rZZ.sub contDiffAt_const)
  have mHm : HasDerivAt (fun r : ℝ => (1 - r, (0 : ℝ))) ((-1 : ℝ), (0 : ℝ)) 0 := by
    simpa only [zero_sub, Pi.sub_apply, id_eq] using
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hdF : HasFDerivAt F (fderiv ℝ F (1, 0)) (1 - (0 : ℝ), (0 : ℝ)) := by
    simpa only [sub_zero] using jmE.differentiableAt_one.hasFDerivAt
  have k9l := hdF.comp_hasDerivAt
    (f := fun r : ℝ => (1 - r, (0 : ℝ))) 0 mHm
  have hscalar := (ℓ.hasFDerivAt.comp_hasDerivAt 0 (k9l.sub_const (F (1, 0)))).neg
  have hfd : HasDerivAt (fun r : ℝ => f (r, 0)) (ℓ (fderiv ℝ F (1, 0) (1, 0))) 0 := by
    convert! hscalar using 1
    have he : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    rw [he, map_neg, map_neg, neg_neg]
  have abf : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hfp : HasDerivAt (fun r : ℝ => f (r, 0)) (fderiv ℝ f 0 (1, 0)) 0 :=
    hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => (r, (0 : ℝ))) 0 abf
  have hdf : 0 < fderiv ℝ f 0 (1, 0) := by
    rw [← hfd.unique hfp]
    exact hFt
  have hdg : 0 < fderiv ℝ g 0 (1, 0) := by
    rw [adEq rZZ.differentiableAt_one ℓ]
    exact hGt
  have hfzero : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → f q = 0 := by
    filter_upwards [continuousAt_snd.tendsto.eventually adEr] with q hq hq0
    simp only [f, R, hq0, sub_zero, hq, neg_zero]
  have aLD : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → g q = 0 := by
    filter_upwards [continuousAt_snd.tendsto.eventually mks] with q hq hq0
    simpa only [g, ← hq0, Prod.eta] using hq
  obtain ⟨α, hα, g17⟩ := Poincare.Analysis.jyd hf hdf hfzero
  obtain ⟨β, hβ, adEt⟩ := Poincare.Analysis.jyd hg hdg aLD
  let η := min α β / 2
  have hη : 0 < η := half_pos (lt_min hα hβ)
  have hηα : η < α := (half_lt_self (lt_min hα hβ)).trans_le (min_le_left _ _)
  have hηβ : η < β := (half_lt_self (lt_min hα hβ)).trans_le (min_le_right _ _)
  let D : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) (1 - η) ×ˢ Icc (0 : ℝ) 1) ∪ (Icc (0 : ℝ) 1 ×ˢ Icc η 1)
  have hD : Qj D := (isCompact_Icc.prod isCompact_Icc).union
    (isCompact_Icc.prod isCompact_Icc)
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | (q.1.1, q.2.1) ∈ F.source ∧ (q.1.2, q.2.2) ∈ G.source}
  have hU : IsOpen U :=
    (F.open_source.preimage (by fun_prop)).inter (G.open_source.preimage (by fun_prop))
  have hFc : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F (q.1.1, q.2.1)) U :=
    F.continuousOn.comp (by fun_prop) (fun _ hq => hq.1)
  have hGc : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => G (q.1.2, q.2.2)) U :=
    G.continuousOn.comp (by fun_prop) (fun _ hq => hq.2)
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    U ∩ (fun q => F (q.1.1, q.2.1) - G (q.1.2, q.2.2)) ⁻¹' ({0} : Set E)ᶜ
  have hW : IsOpen W := (hFc.sub hGc).isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have bJ2 : ∀ q ∈ D, (q, (0 : ℝ × ℝ)) ∈ W := by
    intro q hq
    have cEI : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 := by
      rcases hq with hq | hq
      · exact ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
      · exact ⟨hq.1, ⟨hη.le.trans hq.2.1, hq.2.2⟩⟩
    refine ⟨⟨hFs _ cEI.1, hGs _ cEI.2⟩, ?_⟩
    change F (q.1, 0) - G (q.2, 0) ≠ 0
    intro heq
    obtain ⟨ht, hs⟩ := hbase _ cEI.1 _ cEI.2 (sub_eq_zero.mp heq)
    rcases hq with hq | hq
    · linarith [hq.1.2]
    · linarith [hq.2.1]
  obtain ⟨δd, hδd, adEv⟩ := rZY hD hW bJ2
  obtain ⟨δs, hδs, hsource⟩ := rZY
    (isCompact_Icc.prod isCompact_Icc) hU (fun q hq => ⟨hFs _ hq.1, hGs _ hq.2⟩)
  let δ := min δs (min δd (min α β))
  have hδ : 0 < δ := lt_min hδs (lt_min hδd (lt_min hα hβ))
  have kzk : δ ≤ δs := min_le_left _ _
  have rZ0 : δ ≤ δd := (min_le_right _ _).trans (min_le_left _ _)
  have hδα : δ ≤ α := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδβ : δ ≤ β := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ, fun t ht s hs z w hz hw => ?_⟩
  have hsrc := hsource (t, s) ⟨ht, hs⟩ z w (hz.trans_le kzk) (hw.trans_le kzk)
  refine ⟨hsrc.1, hsrc.2, fun heq => ?_⟩
  by_cases acH : (t, s) ∈ D
  · have hne := (adEv (t, s) acH z w (hz.trans_le rZ0) (hw.trans_le rZ0)).2
    exact False.elim (hne (by simpa only [mem_singleton_iff, sub_eq_zero] using heq))
  have fWs : 1 - t < η := by
    by_contra hn
    apply acH
    exact Or.inl ⟨⟨ht.1, by linarith⟩, hs⟩
  have k2Q : s < η := by
    by_contra hn
    apply acH
    exact Or.inr ⟨ht, ⟨le_of_not_gt hn, hs.2⟩⟩
  have j04 := g17 (1 - t) z
    (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; exact fWs.trans hηα) (hz.trans_le hδα)
  have rZ1 := adEt s w (by rw [abs_of_nonneg hs.1]; exact k2Q.trans hηβ)
    (hw.trans_le hδβ)
  have afEg := j04.2.2.mpr (sub_nonneg.mpr ht.2)
  have gm8 := rZ1.2.2.mpr hs.1
  have hsum : f (1 - t, z) = -g (s, w) := by
    dsimp [f, g, R]
    rw [sub_sub_cancel, heq, agh]
  have fW6 : f (1 - t, z) = 0 := by linarith
  have adEw : g (s, w) = 0 := by linarith
  exact ⟨by linarith [j04.2.1.mp fW6], rZ1.2.1.mp adEw⟩
omit [Qd E] [Qh ℝ E] in
theorem jwU
    {F G : ℝ × ℝ → E} {A B : Set (ℝ × ℝ)} {S : Set E}
    (hsep : ∀ q ∈ A, ∀ r ∈ B, F q = G r → q.1 = 1 ∧ r.1 = 0)
    (esi : F '' (A ∩ {q | q.1 = 1}) = S)
    (eFm : G '' (B ∩ {q | q.1 = 0}) = S) : F '' A ∩ G '' B = S := by
  apply Subset.antisymm
  · rintro y ⟨⟨q, hq, hqy⟩, ⟨r, hr, hry⟩⟩
    have j6 := hsep q hq r hr (hqy.trans hry.symm)
    rw [← esi]
    exact ⟨q, ⟨hq, j6.1⟩, hqy⟩
  · intro y hy
    exact ⟨image_mono inter_subset_left (esi.symm ▸ hy),
      image_mono inter_subset_left (eFm.symm ▸ hy)⟩
end Poincare.Topology.Plane.Curves
end
section
open Set
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
def b4Z (A B lo : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let x := A q.2 + q.1 * (B q.2 - A q.2)
  (x, lo x + q.2)
noncomputable def nv2 (A B lo : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let z := q.2 - lo q.1
  ((q.1 - A z) / (B z - A z), z)
@[simp] theorem fGp (A B lo : ℝ → ℝ) (z : ℝ) :
    b4Z A B lo (0, z) = (A z, lo (A z) + z) := by
  simp [b4Z]
@[simp] theorem fbv (A B lo : ℝ → ℝ) (z : ℝ) :
    b4Z A B lo (1, z) = (B z, lo (B z) + z) := by
  simp [b4Z]
theorem i8k {A B lo : ℝ → ℝ} {a b : ℝ}
    (hA : A 0 = a) (hB : B 0 = b) (t : ℝ) :
    b4Z A B lo (t, 0) = (a + t * (b - a), lo (a + t * (b - a))) := by
  simp [b4Z, hA, hB]
noncomputable def dvY
    {A B lo : ℝ → ℝ} {Z X : Set ℝ}
    (hZ : IsOpen Z) (hA : Qk ℝ ∞ A Z) (hB : Qk ℝ ∞ B Z)
    (o8 : ∀ z ∈ Z, A z < B z) (hX : IsOpen X) (hlo : Qk ℝ ∞ lo X) :
    Qf (ℝ × ℝ) (ℝ × ℝ) :=
  let S := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  let G := dm8 hZ hA hB o8
  let L := dm8 hX hlo (hlo.add contDiffOn_const)
    (fun x _ => lt_add_one (lo x))
  ((S.trans G).trans S).trans L
section Coordinates
variable {A B lo : ℝ → ℝ} {Z X : Set ℝ}
  (hZ : IsOpen Z) (hA : Qk ℝ ∞ A Z) (hB : Qk ℝ ∞ B Z)
  (o8 : ∀ z ∈ Z, A z < B z) (hX : IsOpen X) (hlo : Qk ℝ ∞ lo X)
theorem rZ2 (q : ℝ × ℝ) :
    dvY hZ hA hB o8 hX hlo q = b4Z A B lo q := by
  change a5k lo (fun x => lo x + 1)
    ((a5k A B q.swap).swap) = _
  simp [a5k, b4Z]
theorem adEA (q : ℝ × ℝ) :
    (dvY hZ hA hB o8 hX hlo).symm q = nv2 A B lo q := by
  change (erY A B (erY lo (fun x => lo x + 1) q).swap).swap = _
  simp [erY, nv2]
theorem g18 :
    (dvY hZ hA hB o8 hX hlo).source =
      {q | q.2 ∈ Z ∧ A q.2 + q.1 * (B q.2 - A q.2) ∈ X} := by
  ext q
  simp [dvY, dm8, a5k]
theorem adEB :
    (dvY hZ hA hB o8 hX hlo).target =
      {q | q.1 ∈ X ∧ q.2 - lo q.1 ∈ Z} := by
  ext q
  simp [dvY, dm8]
  intro _
  change (q.2 - lo q.1) / (lo q.1 + 1 - lo q.1) ∈ Z ↔ q.2 - lo q.1 ∈ Z
  simp
theorem adEC :
    Qk ℝ ∞ (dvY hZ hA hB o8 hX hlo)
      (dvY hZ hA hB o8 hX hlo).source := by
  rw [show (dvY hZ hA hB o8 hX hlo : (ℝ × ℝ) → ℝ × ℝ) =
    b4Z A B lo from funext (rZ2 hZ hA hB o8 hX hlo),
    g18]
  have hAc : Qk ℝ ∞ (fun q : ℝ × ℝ => A q.2)
      {q | q.2 ∈ Z ∧ A q.2 + q.1 * (B q.2 - A q.2) ∈ X} :=
    hA.comp contDiffOn_snd (fun _ hq => hq.1)
  have hBc : Qk ℝ ∞ (fun q : ℝ × ℝ => B q.2)
      {q | q.2 ∈ Z ∧ A q.2 + q.1 * (B q.2 - A q.2) ∈ X} :=
    hB.comp contDiffOn_snd (fun _ hq => hq.1)
  have hx := hAc.add (contDiffOn_fst.mul (hBc.sub hAc))
  exact hx.prodMk ((hlo.comp hx (fun _ hq => hq.2)).add contDiffOn_snd)
theorem adED :
    Qk ℝ ∞ (dvY hZ hA hB o8 hX hlo).symm
      (dvY hZ hA hB o8 hX hlo).target := by
  rw [show ((dvY hZ hA hB o8 hX hlo).symm :
      (ℝ × ℝ) → ℝ × ℝ) = nv2 A B lo from
    funext (adEA hZ hA hB o8 hX hlo),
    adEB]
  have hz : Qk ℝ ∞ (fun q : ℝ × ℝ => q.2 - lo q.1)
      {q | q.1 ∈ X ∧ q.2 - lo q.1 ∈ Z} :=
    contDiffOn_snd.sub (hlo.comp contDiffOn_fst (fun _ hq => hq.1))
  have hAc := hA.comp hz (fun _ hq => hq.2)
  have hBc := hB.comp hz (fun _ hq => hq.2)
  exact ((contDiffOn_fst.sub hAc).div (hBc.sub hAc)
    (fun q hq => ne_of_gt (sub_pos.mpr (o8 _ hq.2)))).prodMk hz
end Coordinates
end Poincare.Topology.Plane.Curves
end
section
noncomputable section
open Set Function
open scoped ContDiff
namespace Poincare.Topology.Plane
private theorem adD0
    {L : ℝ → ℂ} (hL : Qc L) (a : ℝ)
    (hper : Function.Periodic L (2 * a))
    (hanti : ∀ s, Complex.exp (L (s + a)) = -Complex.exp (L s)) : False := by
  let D : ℝ → ℂ := fun s => L (s + a) - L s
  have hD : Continuous D := by fun_prop
  have hexp (s : ℝ) : Complex.exp (D s) = -1 := by
    simp [D, Complex.exp_sub, hanti s, Complex.exp_ne_zero]
  have hc : D a = D 0 := Complex.isCoveringMap_exp.const_of_comp hD
    (fun s t => Subtype.ext ((hexp s).trans (hexp t).symm)) a 0
  have hp : L (a + a) = L 0 := by simpa [two_mul] using hper 0
  have hz : D 0 = 0 := by
    dsimp only [D] at hc ⊢
    simp only [zero_add] at hc ⊢
    linear_combination (hp - hc) / 2
  have := hexp 0
  norm_num [hz] at this
theorem adD1
    {γ : ℝ → ℂ} (hγ : Ql ℝ ∞ γ) {P : ℝ} (hP : 0 < P)
    (hper : Function.Periodic γ P)
    (hsep : ∀ s u, 0 < u → u < P → γ (s + u) ≠ γ s)
    {L : ℝ → ℂ} (hL : Qc L) (rZR : Function.Periodic L P)
    (hderiv : ∀ s, Complex.exp (L s) = deriv γ s) : False := by
  let u : ℝ → ℝ := fun t => max 0 (min t (P / 2))
  have hu : Continuous u := by fun_prop
  have hu0 : u 0 = 0 := by simp [u]
  have eUz : u (P / 2) = P / 2 := by simp [u, (half_pos hP).le]
  have rZS (t : ℝ) : 0 ≤ u t ∧ u t ≤ P / 2 :=
    ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  let f : ℝ × ℝ → ℂ := fun z => dslope γ z.1 (z.1 + u z.2)
  have hf : Qc f := (Poincare.Analysis.kze hγ).continuous.comp
    (continuous_fst.prodMk (continuous_fst.add (hu.comp continuous_snd)))
  have hfzero (s : ℝ) : f (s, 0) = deriv γ s := by simp [f, hu0]
  have hfne (z : ℝ × ℝ) : f z ≠ 0 := by
    by_cases hz : u z.2 = 0
    · simp [f, hz, ← hderiv z.1]
    · have huz : 0 < u z.2 := lt_of_le_of_ne (rZS z.2).1 (Ne.symm hz)
      have hneq : γ (z.1 + u z.2) ≠ γ z.1 := hsep _ _ huz (by linarith [(rZS z.2).2])
      intro h
      have hd := sub_smul_dslope γ z.1 (z.1 + u z.2)
      change dslope γ z.1 (z.1 + u z.2) = 0 at h
      rw [h, smul_zero] at hd
      exact hneq (sub_eq_zero.mp hd.symm)
  have hfper (s t : ℝ) : f (s + P, t) = f (s, t) := by
    by_cases ht : u t = 0
    · simp only [f, ht, add_zero, dslope_same, ← hderiv, rZR s]
    · have hs : s + u t ≠ s := by simpa using ht
      have hsP : s + P + u t ≠ s + P := by simpa using ht
      simp only [f, dslope_of_ne γ hs, dslope_of_ne γ hsP, slope]
      rw [show s + P + u t = (s + u t) + P by ring, hper, hper]
      congr 1
      ring
  obtain ⟨G, ⟨hG0, hG⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨f, hf⟩ (a₀ := (0, 0)) (e₀ := L 0)
      (by simpa [hfzero] using hderiv 0) (by simpa using hfne)
  have hexp (s t : ℝ) : Complex.exp (G (s, t)) = f (s, t) := congrFun hG (s, t)
  have aoQ : ∀ s, G (s, 0) = L s := by
    have he := Complex.isCoveringMap_exp.eq_of_comp_eq
      (G.continuous.comp (continuous_id.prodMk continuous_const)) hL
      (funext fun s => Subtype.ext (by
        change Complex.exp (G (s, 0)) = Complex.exp (L s)
        rw [hexp, hfzero, hderiv])) 0 hG0
    exact congrFun he
  have mo3 : ∀ s t, G (s + P, t) = G (s, t) := by
    have he := Complex.isCoveringMap_exp.eq_of_comp_eq
      (G.continuous.comp ((continuous_fst.add (continuous_const (y := P))).prodMk continuous_snd))
      G.continuous
      (funext fun z => Subtype.ext (by
        change Complex.exp (G (z.1 + P, z.2)) = Complex.exp (G z)
        rw [hexp, hexp, hfper])) (0, 0)
      (by change G (0 + P, 0) = G (0, 0); rw [aoQ, aoQ, rZR])
    exact fun s t => congrFun he (s, t)
  apply adD0
    (L := fun s => G (s, P / 2))
    (G.continuous.comp (continuous_id.prodMk continuous_const)) (P / 2)
    (fun s => by convert mo3 s (P / 2) using 1; congr 2; ring)
  intro s
  rw [hexp, hexp]
  have kF : P / 2 ≠ 0 := ne_of_gt (half_pos hP)
  simp only [f, eUz,
    dslope_of_ne γ (by simpa using kF : s + P / 2 + P / 2 ≠ s + P / 2),
    dslope_of_ne γ (by simpa using kF : s + P / 2 ≠ s), slope]
  rw [show s + P / 2 + P / 2 = s + P by ring, hper]
  rw [show s + P - (s + P / 2) = P / 2 by ring,
    show s + P / 2 - s = P / 2 by ring]
  simp only [vsub_eq_sub]
  rw [← neg_sub (γ (s + P / 2)) (γ s), smul_neg]
end Poincare.Topology.Plane
end
end
section
open Set
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
theorem kzh
    {a b : Qa ℝ (Fin 2) →L[ℝ] ℝ}
    (ha : a ≠ 0) {v : Qa ℝ (Fin 2)}
    (hav : a v = 0) (hbv : b v ≠ 0) :
    ∃ L : Qa ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ),
      ∀ z, L z = (a z, b z) := by
  have hex : ∃ w, a w ≠ 0 := by
    by_contra! h
    exact ha (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  let A := a.prod b
  have hsurj : Function.Surjective A := by
    rintro ⟨x, y⟩
    refine ⟨(x / a w) • w + ((y - (x / a w) * b w) / b v) • v, ?_⟩
    apply Prod.ext
    · change a _ = x
      simp only [map_add, map_smul, smul_eq_mul, hav, mul_zero, add_zero]
      exact div_mul_cancel₀ x hw
    · change b _ = y
      simp only [map_add, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hbv]
      ring
  have hdim : Module.finrank ℝ (Qa ℝ (Fin 2)) =
      Module.finrank ℝ (ℝ × ℝ) := by simp [Module.finrank_prod]
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    fun _ => rfl⟩
theorem kzi
    {f g : Qa ℝ (Fin 2) → ℝ} {p v : Qa ℝ (Fin 2)}
    (hf : Qg ℝ ∞ f p) (hg : Qg ℝ ∞ g p)
    (hdf : fderiv ℝ f p ≠ 0)
    (hvf : fderiv ℝ f p v = 0) (hvg : fderiv ℝ g p v ≠ 0) :
    ∃ F : Qf (Qa ℝ (Fin 2)) (ℝ × ℝ),
      p ∈ F.source ∧ (∀ z, F z = (f z, g z)) ∧
      Qg ℝ ∞ F p ∧ Qg ℝ ∞ F.symm (f p, g p) := by
  obtain ⟨L, hL⟩ := kzh hdf hvf hvg
  let H : Qa ℝ (Fin 2) → ℝ × ℝ := fun z => (f z, g z)
  have hH : Qg ℝ ∞ H p := hf.prodMk hg
  have hdH : Qp H (L : Qa ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) p := by
    convert! (hf.hasStrictFDerivAt (by simp)).prodMk
      (hg.hasStrictFDerivAt (by simp)) using 1
    exact ContinuousLinearMap.ext hL
  let F := hdH.toOpenPartialHomeomorph H
  have hp : p ∈ F.source := hdH.mem_toOpenPartialHomeomorph_source
  have hFp : F p = (f p, g p) := rfl
  have hsymm : F.symm (f p, g p) = p := hFp ▸ F.left_inv hp
  refine ⟨F, hp, fun _ => rfl, hH, ?_⟩
  apply F.contDiffAt_symm (hFp ▸ F.map_source hp)
  · rw [hsymm]
    exact hdH.hasFDerivAt
  · rw [hsymm]
    exact hH
private theorem rZV
    (F : Qf (Qa ℝ (Fin 2)) (ℝ × ℝ))
    {p : Qa ℝ (Fin 2)} (hp : p ∈ F.source)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ a b c d : ℝ,
      (F p).1 ∈ Ioo a b ∧ (F p).2 ∈ Ioo c d ∧
      (Ioo a b ×ˢ Ioo c d) ⊆ F.target ∧
      F.symm '' (Ioo a b ×ˢ Ioo c d) ⊆ s := by
  have htarget := F.map_source hp
  have biR : F.target ∩ F.symm ⁻¹' s ∈ 𝓝 (F p) := by
    refine Filter.inter_mem (F.open_target.mem_nhds htarget) ?_
    apply (F.symm.continuousAt htarget).preimage_mem_nhds
    simpa only [F.left_inv hp] using hs
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp biR
  obtain ⟨a, b, hab, ha⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c, d, hcd, hc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  refine ⟨a, b, c, d, hab, hcd, ?_, ?_⟩
  · exact fun q hq => (hAB ⟨ha hq.1, hc hq.2⟩).1
  · rintro _ ⟨q, hq, rfl⟩
    exact (hAB ⟨ha hq.1, hc hq.2⟩).2
private def e6T (a x b : ℝ) (i : Bool) : Set ℝ :=
  if i then Ioo x b else Ioo a x
private theorem nvM {a x b : ℝ} (hx : x ∈ Ioo a b) (i : Bool) :
    e6T a x b i ⊆ Ioo a b := by
  cases i <;> simp only [e6T, Bool.false_eq_true, ↓reduceIte]
  · exact fun _ h => ⟨h.1, h.2.trans hx.2⟩
  · exact fun _ h => ⟨hx.1.trans h.1, h.2⟩
private theorem nvN (a x b : ℝ) (i : Bool) :
    IsOpen (e6T a x b i) := by
  cases i <;> exact isOpen_Ioo
private theorem nvO {a x b : ℝ} (hx : x ∈ Ioo a b) (i : Bool) :
    Qm (e6T a x b i) := by
  cases i
  · exact (convex_Ioo a x).isPathConnected (nonempty_Ioo.mpr hx.1)
  · exact (convex_Ioo x b).isPathConnected (nonempty_Ioo.mpr hx.2)
private theorem nvP {a x b y : ℝ} {i : Bool}
    (hy : y ∈ e6T a x b i) : y ≠ x := by
  cases i
  · exact ne_of_lt hy.2
  · exact ne_of_gt hy.1
private theorem nvQ {a x b y : ℝ} (hy : y ∈ Ioo a b) (hne : y ≠ x) :
    ∃ i : Bool, y ∈ e6T a x b i := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨false, hy.1, h⟩
  · exact ⟨true, h, hy.2⟩
theorem adD9
    {f g : Qa ℝ (Fin 2) → ℝ} {p v : Qa ℝ (Fin 2)}
    (hf : Qg ℝ ∞ f p) (hg : Qg ℝ ∞ g p)
    (hdf : fderiv ℝ f p ≠ 0)
    (hvf : fderiv ℝ f p v = 0) (hvg : fderiv ℝ g p v ≠ 0)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ (W : Set (Qa ℝ (Fin 2)))
      (U : Bool × Bool → Set (Qa ℝ (Fin 2))),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ Qm (U i)) ∧
      (⋃ i, U i) = W \ ({z | f z = f p} ∪ {z | g z = g p}) := by
  obtain ⟨F, hp, hF, _, _⟩ :=
    kzi hf hg hdf hvf hvg
  obtain ⟨a, b, c, d, hab, hcd, agg, dqL⟩ :=
    rZV F hp hs
  rw [hF] at hab hcd
  let box := Ioo a b ×ˢ Ioo c d
  let Q (i : Bool × Bool) :=
    e6T a (f p) b i.1 ×ˢ e6T c (g p) d i.2
  have hQ (i : Bool × Bool) : Q i ⊆ box :=
    prod_mono (nvM hab i.1) (nvM hcd i.2)
  have aM4 (q : ℝ × ℝ) (hq : q ∈ box) :
      f (F.symm q) = q.1 ∧ g (F.symm q) = q.2 := by
    have h := F.right_inv (agg hq)
    rw [hF] at h
    exact Prod.mk.inj h
  refine ⟨F.symm '' box, fun i => F.symm '' Q i,
    F.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) agg,
    ⟨F p, by simpa only [hF, box, mem_prod] using And.intro hab hcd, F.left_inv hp⟩,
    dqL, ?_, ?_⟩
  · intro i
    exact ⟨F.symm.isOpen_image_of_subset_source
      ((nvN a (f p) b i.1).prod (nvN c (g p) d i.2))
      ((hQ i).trans agg),
      ((nvO hab i.1).prod (nvO hcd i.2)).image'
        (F.symm.continuousOn.mono ((hQ i).trans agg))⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, q, hq, rfl⟩
      have hco := aM4 q (hQ i hq)
      refine ⟨⟨q, hQ i hq, rfl⟩, ?_⟩
      simp only [mem_union, mem_ofPred_eq, hco.1, hco.2, not_or]
      exact ⟨nvP hq.1, nvP hq.2⟩
    · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
      have hco := aM4 q hq
      simp only [mem_union, mem_ofPred_eq, hco.1, hco.2, not_or] at hnot
      obtain ⟨i, hi⟩ := nvQ hq.1 hnot.1
      obtain ⟨j, hj⟩ := nvQ hq.2 hnot.2
      exact mem_iUnion.mpr ⟨(i, j), q, ⟨hi, hj⟩, rfl⟩
theorem adEa
    {f g : Qa ℝ (Fin 2) → ℝ} {p v : Qa ℝ (Fin 2)}
    (hf : Qg ℝ ∞ f p) (hg : Qg ℝ ∞ g p)
    (hdf : fderiv ℝ f p ≠ 0)
    (hvf : fderiv ℝ f p v = 0) (hvg : fderiv ℝ g p v ≠ 0)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ W : Set (Qa ℝ (Fin 2)),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      Finite (ConnectedComponents
        (W \ ({z | f z = f p} ∪ {z | g z = g p}) : Set (Qa ℝ (Fin 2)))) := by
  obtain ⟨W, U, hopen, hp, hsub, hU, hcover⟩ :=
    adD9 hf hg hdf hvf hvg hs
  exact ⟨W, hopen, hp, hsub,
    Poincare.Topology.rZW U
      (fun i => (hU i).2.isConnected.isPreconnected) hcover⟩
theorem adEb
    {f : Qa ℝ (Fin 2) → ℝ} {p : Qa ℝ (Fin 2)}
    (hf : Qg ℝ ∞ f p) (hdf : fderiv ℝ f p ≠ 0) :
    ∃ F : Qf (Qa ℝ (Fin 2)) (ℝ × ℝ),
      p ∈ F.source ∧ (∀ z, (F z).1 = f z) ∧
      Qg ℝ ∞ F p ∧ Qg ℝ ∞ F.symm (F p) := by
  have hlin : (fderiv ℝ f p).toLinearMap ≠ 0 := by
    intro h
    apply hdf
    ext x
    exact congrArg (fun L : Qa ℝ (Fin 2) →ₗ[ℝ] ℝ => L x) h
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hlin
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (fderiv ℝ f p).toLinearMap) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim
    omega
  have : Nontrivial (LinearMap.ker (fderiv ℝ f p).toLinearMap) :=
    Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker (fderiv ℝ f p).toLinearMap)
  have aZy : (v : Qa ℝ (Fin 2)) ≠ 0 := fun h => hv (Subtype.ext h)
  let g : Qa ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (v : Qa ℝ (Fin 2))
  have hvg : fderiv ℝ g p v ≠ 0 := by
    rw [g.fderiv]
    exact inner_self_ne_zero.mpr aZy
  obtain ⟨F, hp, hF, hcont, hinv⟩ :=
    kzi hf g.contDiff.contDiffAt
      hdf v.property hvg
  refine ⟨F, hp, fun z => congrArg Prod.fst (hF z), hcont, ?_⟩
  simpa only [hF] using hinv
theorem adEc
    {f : Qa ℝ (Fin 2) → ℝ} {p : Qa ℝ (Fin 2)}
    (hf : Qg ℝ ∞ f p) (hdf : fderiv ℝ f p ≠ 0)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ (W : Set (Qa ℝ (Fin 2)))
      (U : Bool → Set (Qa ℝ (Fin 2))),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ Qm (U i)) ∧
      (⋃ i, U i) = W \ {z | f z = f p} := by
  obtain ⟨F, hp, hF, _, _⟩ := adEb hf hdf
  obtain ⟨a, b, c, d, hab, hcd, agg, dqL⟩ :=
    rZV F hp hs
  rw [hF] at hab
  let box := Ioo a b ×ˢ Ioo c d
  let Q (i : Bool) := e6T a (f p) b i ×ˢ Ioo c d
  have hQ (i : Bool) : Q i ⊆ box :=
    prod_mono (nvM hab i) (Subset.refl _)
  have apV (q : ℝ × ℝ) (hq : q ∈ box) : f (F.symm q) = q.1 := by
    rw [← hF, F.right_inv (agg hq)]
  refine ⟨F.symm '' box, fun i => F.symm '' Q i,
    F.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) agg,
    ⟨F p, ⟨by simpa only [hF] using hab, hcd⟩, F.left_inv hp⟩,
    dqL, ?_, ?_⟩
  · intro i
    exact ⟨F.symm.isOpen_image_of_subset_source
      ((nvN a (f p) b i).prod isOpen_Ioo) ((hQ i).trans agg),
      ((nvO hab i).prod
        ((convex_Ioo c d).isPathConnected ⟨(F p).2, hcd⟩)).image'
        (F.symm.continuousOn.mono ((hQ i).trans agg))⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, q, hq, rfl⟩
      refine ⟨⟨q, hQ i hq, rfl⟩, ?_⟩
      simpa only [mem_ofPred_eq, apV q (hQ i hq)] using nvP hq.1
    · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
      simp only [mem_ofPred_eq, apV q hq] at hnot
      obtain ⟨i, hi⟩ := nvQ hq.1 hnot
      exact mem_iUnion.mpr ⟨i, q, ⟨hi, hq.2⟩, rfl⟩
theorem adEd
    {f : Qa ℝ (Fin 2) → ℝ} {p : Qa ℝ (Fin 2)}
    (hf : Qg ℝ ∞ f p) (hdf : fderiv ℝ f p ≠ 0)
    {s : Set (Qa ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ W : Set (Qa ℝ (Fin 2)),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      Finite (ConnectedComponents
        (W \ {z | f z = f p} : Set (Qa ℝ (Fin 2)))) := by
  obtain ⟨W, U, hopen, hp, hsub, hU, hcover⟩ :=
    adEc hf hdf hs
  exact ⟨W, hopen, hp, hsub,
    Poincare.Topology.rZW U
      (fun i => (hU i).2.isConnected.isPreconnected) hcover⟩
end Poincare.Topology.Plane.Curves
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.Jordan.Brouwer
open Metric Set Function unitInterval _root_.Topology
open scoped RealInnerProductSpace
abbrev Plane := Qa ℝ (Fin 2)
theorem cover : IsCoveringMap ((↑) : ℝ → Qn (1 : ℝ)) :=
  AddCircle.isCoveringMap_coe 1
noncomputable def fz9 : C(I, Qn (1 : ℝ)) :=
  ⟨fun t => ((t : ℝ) : Qn (1 : ℝ)), cover.continuous.comp continuous_subtype_val⟩
noncomputable def rZz : C(I, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
@[simp] lemma adDh (t : I) : fz9 t = ((t : ℝ) : AddCircle (1 : ℝ)) := rfl
@[simp] lemma afEc (t : I) : rZz t = (t : ℝ) := rfl
theorem adDi :
    ¬ fz9.HomotopicRel (ContinuousMap.const I (0 : Qn (1 : ℝ))) {0, 1} := by
  intro h
  have h0 : fz9 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
  have h1 : (ContinuousMap.const I (0 : Qn (1 : ℝ))) 0 = ((0 : ℝ) : Qn (1 : ℝ)) := by
    simp
  have key := cover.liftPath_apply_one_eq_of_homotopicRel h (0 : ℝ) h0 h1
  have e1 : cover.liftPath fz9 (0 : ℝ) h0 = rZz := by
    refine ((cover.eq_liftPath_iff' h0).mpr ⟨?_, ?_⟩).symm
    · ext t; simp
    · simp
  have e2 : cover.liftPath (ContinuousMap.const I (0 : Qn (1 : ℝ))) (0 : ℝ) h1
      = ContinuousMap.const I (0 : ℝ) := cover.liftPath_const h1
  rw [e1, e2] at key
  simp at key
noncomputable def d1j : Qn (1 : ℝ) ≃ₜ sphere (0 : Plane) 1 :=
  (AddCircle.homeomorphCircle (one_ne_zero)).trans d6K.fz4
noncomputable def cNq : sphere (0 : Plane) 1 := d1j 0
noncomputable def diS : C(I, sphere (0 : Plane) 1) :=
  (⟨d1j, d1j.continuous⟩ : C(Qn (1 : ℝ), sphere (0 : Plane) 1)).comp fz9
@[simp] lemma afEd (t : I) : diS t = d1j (fz9 t) := rfl
lemma adDj : diS 0 = cNq := by simp [cNq]
theorem adDk :
    ¬ diS.HomotopicRel (ContinuousMap.const I cNq) {0, 1} := by
  intro h
  apply adDi
  have hh := h.comp_continuousMap
    (⟨d1j.symm, d1j.symm.continuous⟩ : C(sphere (0 : Plane) 1, Qn (1 : ℝ)))
  have e1 : (⟨d1j.symm, d1j.symm.continuous⟩ :
      C(sphere (0 : Plane) 1, Qn (1 : ℝ))).comp diS = fz9 := by
    ext t; simp [diS, d1j.symm_apply_apply]
  have e2 : (⟨d1j.symm, d1j.symm.continuous⟩ :
      C(sphere (0 : Plane) 1, Qn (1 : ℝ))).comp (ContinuousMap.const I cNq)
      = ContinuousMap.const I (0 : Qn (1 : ℝ)) := by
    ext t; simp [cNq, d1j.symm_apply_apply]
  rwa [e1, e2] at hh
lemma adDl : diS 1 = cNq := by
  have : fz9 1 = (0 : Qn (1 : ℝ)) := by
    simp only [adDh]
    have : ((1 : I) : ℝ) = (1 : ℝ) := rfl
    rw [this]; exact AddCircle.coe_period 1
  simp [cNq, this]
noncomputable def c6u (t s : I) : Plane :=
  (1 - (t : ℝ)) • (diS s : Plane) + (t : ℝ) • (cNq : Plane)
lemma adDm (t s : I) : c6u t s ∈ closedBall (0 : Plane) 1 := by
  have hv : (diS s : Plane) ∈ closedBall (0 : Plane) 1 :=
    sphere_subset_closedBall (diS s).2
  have hw : (cNq : Plane) ∈ closedBall (0 : Plane) 1 :=
    sphere_subset_closedBall cNq.2
  exact convex_closedBall 0 1 hv hw (by unit_interval) (by unit_interval) (by ring)
lemma adDn : Qc (fun p : I × I => c6u p.1 p.2) := by
  unfold c6u
  fun_prop
noncomputable def bUY : C(I × I, closedBall (0 : Plane) 1) :=
  ⟨fun p => ⟨c6u p.1 p.2, adDm p.1 p.2⟩,
    (adDn).subtype_mk _⟩
theorem adDo (ρ : C(closedBall (0 : Plane) 1, closedBall (0 : Plane) 1))
    (hrange : ∀ x, (ρ x : Plane) ∈ sphere (0 : Plane) 1)
    (hid : ∀ x : closedBall (0 : Plane) 1,
      (x : Plane) ∈ sphere (0 : Plane) 1 → (ρ x : Plane) = (x : Plane)) :
    False := by
  apply adDk
  set H : C(I × I, sphere (0 : Plane) 1) :=
    ⟨fun p => ⟨(ρ (bUY p) : Plane), hrange _⟩,
      (map_continuous ρ |>.comp (map_continuous bUY)).subtype_val.subtype_mk _⟩ with hH
  refine ⟨{
    toContinuousMap := H
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  ·
    intro s
    have hmem : (bUY (0, s) : Plane) ∈ sphere (0 : Plane) 1 := by
      show c6u 0 s ∈ _
      simp only [c6u, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact (diS s).2
    apply Subtype.ext
    show (ρ (bUY (0, s)) : Plane) = (diS s : Plane)
    rw [hid _ hmem]
    show (bUY (0, s) : Plane) = (diS s : Plane)
    show c6u 0 s = (diS s : Plane)
    simp [c6u]
  ·
    intro s
    have hmem : (bUY (1, s) : Plane) ∈ sphere (0 : Plane) 1 := by
      show c6u 1 s ∈ _
      simp only [c6u, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact cNq.2
    apply Subtype.ext
    show (ρ (bUY (1, s)) : Plane) = (cNq : Plane)
    rw [hid _ hmem]
    show (bUY (1, s) : Plane) = (cNq : Plane)
    show c6u 1 s = (cNq : Plane)
    simp [c6u]
  ·
    intro t s hs
    have hs' : (diS s : Plane) = (cNq : Plane) := by
      rcases hs with h | h
      · rw [show s = (0 : I) from h, adDj]
      · rw [show s = (1 : I) from h, adDl]
    have hmem : (bUY (t, s) : Plane) ∈ sphere (0 : Plane) 1 := by
      show c6u t s ∈ _
      simp only [c6u, hs', ← add_smul, sub_add_cancel, one_smul]
      exact cNq.2
    apply Subtype.ext
    show (ρ (bUY (t, s)) : Plane) = (diS s : Plane)
    rw [hid _ hmem, hs']
    show (bUY (t, s) : Plane) = (cNq : Plane)
    show c6u t s = (cNq : Plane)
    simp only [c6u, hs', ← add_smul, sub_add_cancel, one_smul]
section Disk
variable (f : C(closedBall (0 : Plane) 1, closedBall (0 : Plane) 1))
noncomputable def cqm (x : closedBall (0 : Plane) 1) : Plane := (x : Plane) - (f x : Plane)
noncomputable def cNr (x : closedBall (0 : Plane) 1) : ℝ := ⟪cqm f x, cqm f x⟫
noncomputable def diT (x : closedBall (0 : Plane) 1) : ℝ := ⟪(f x : Plane), cqm f x⟫
noncomputable def e6R (x : closedBall (0 : Plane) 1) : ℝ := ‖(f x : Plane)‖ ^ 2 - 1
noncomputable def discr (x : closedBall (0 : Plane) 1) : ℝ := (diT f x) ^ 2 - cNr f x * e6R f x
noncomputable def i8j (x : closedBall (0 : Plane) 1) : ℝ :=
  (- diT f x + Real.sqrt (discr f x)) / cNr f x
noncomputable def ek5 (x : closedBall (0 : Plane) 1) : Plane :=
  (f x : Plane) + i8j f x • cqm f x
variable (hf : ∀ x, (f x : Plane) ≠ (x : Plane))
include hf
lemma adDp (x) : cqm f x ≠ 0 := by
  simp only [cqm, sub_ne_zero]; exact fun h => hf x h.symm
lemma ky8 (x) : 0 < cNr f x := by
  rw [cNr, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (adDp f hf x)) 2
omit hf in
lemma adDq (x) : e6R f x ≤ 0 := by
  rw [e6R, sub_nonpos]
  have : ‖(f x : Plane)‖ ≤ 1 := by
    have := (f x).2; rw [mem_closedBall, dist_zero_right] at this; exact this
  nlinarith [norm_nonneg (f x : Plane)]
lemma adDr (x) : 0 ≤ discr f x := by
  have hA := (ky8 f hf x).le
  have hC := adDq f x
  have : 0 ≤ cNr f x * (- e6R f x) := mul_nonneg hA (by linarith)
  rw [discr]; nlinarith [sq_nonneg (diT f x)]
lemma rZA (x) : ‖ek5 f x‖ = 1 := by
  have hA := ky8 f hf x
  have hsq : (Real.sqrt (discr f x)) ^ 2 = discr f x :=
    Real.sq_sqrt (adDr f hf x)
  have dz0 : ‖ek5 f x‖ ^ 2 = 1 := by
    rw [ek5, norm_add_sq_real, norm_smul, real_inner_smul_right]
    have hAe : ⟪cqm f x, cqm f x⟫ = cNr f x := rfl
    have hBe : ⟪(f x : Plane), cqm f x⟫ = diT f x := rfl
    have hCe : ‖(f x : Plane)‖ ^ 2 = e6R f x + 1 := by rw [e6R]; ring
    rw [hBe, hCe]
    have hnd : ‖cqm f x‖ ^ 2 = cNr f x := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    rw [Real.norm_eq_abs, mul_pow, sq_abs, hnd]
    rw [i8j]
    field_simp
    rw [discr] at hsq ⊢
    nlinarith [hsq, hA]
  have := norm_nonneg (ek5 f x)
  nlinarith [dz0, this]
lemma adDs (x : closedBall (0 : Plane) 1)
    (hx : (x : Plane) ∈ sphere (0 : Plane) 1) :
    ek5 f x = (x : Plane) := by
  have hxn : ‖(x : Plane)‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hx
  have hA := ky8 f hf x
  have eA : cNr f x = ‖cqm f x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have eC : e6R f x = ‖(f x : Plane)‖ ^ 2 - 1 := rfl
  have hAdd : cqm f x + (f x : Plane) = (x : Plane) := by rw [cqm]; abel
  have hcomm : ⟪cqm f x, (f x : Plane)⟫ = diT f x := by rw [diT, real_inner_comm]
  have hexp : ‖(x : Plane)‖ ^ 2
      = ‖cqm f x‖ ^ 2 + 2 * ⟪cqm f x, (f x : Plane)⟫ + ‖(f x : Plane)‖ ^ 2 := by
    rw [← hAdd, norm_add_sq_real]
  rw [hxn, hcomm] at hexp
  have hkey : cNr f x + 2 * diT f x + e6R f x = 0 := by
    rw [eA, eC]; linear_combination -hexp
  have hApB : cNr f x + diT f x = ⟪(x : Plane), cqm f x⟫ := by
    rw [cNr, diT, ← inner_add_left, hAdd]
  have hxd : ⟪(x : Plane), cqm f x⟫ = 1 - ⟪(x : Plane), (f x : Plane)⟫ := by
    rw [cqm, inner_sub_right, real_inner_self_eq_norm_sq, hxn]; norm_num
  have hcs : ⟪(x : Plane), (f x : Plane)⟫ ≤ 1 := by
    have hfn : ‖(f x : Plane)‖ ≤ 1 := by
      have := (f x).2; rwa [mem_closedBall, dist_zero_right] at this
    calc ⟪(x : Plane), (f x : Plane)⟫ ≤ ‖(x : Plane)‖ * ‖(f x : Plane)‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [hxn]; exact mul_le_mul le_rfl hfn (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hAB : 0 ≤ cNr f x + diT f x := by rw [hApB, hxd]; linarith
  have hdisc : discr f x = (cNr f x + diT f x) ^ 2 := by
    rw [discr]; linear_combination (-cNr f x) * hkey
  have yT : Real.sqrt (discr f x) = cNr f x + diT f x := by
    rw [hdisc, Real.sqrt_sq hAB]
  have ht1 : i8j f x = 1 := by
    have hnum : -diT f x + (cNr f x + diT f x) = cNr f x := by ring
    rw [i8j, yT, hnum, div_self hA.ne']
  rw [ek5, ht1, one_smul, cqm]; abel
omit hf in
lemma ky9 : Qc fun x : closedBall (0 : Plane) 1 => (f x : Plane) :=
  continuous_subtype_val.comp (map_continuous f)
omit hf in
lemma kza : Qc (cqm f) :=
  continuous_subtype_val.sub (ky9 f)
omit hf in
lemma rZB : Qc (cNr f) :=
  (kza f).inner (kza f)
omit hf in
lemma rZC : Qc (diT f) :=
  (ky9 f).inner (kza f)
omit hf in
lemma adDu : Qc (e6R f) :=
  ((ky9 f).norm.pow 2).sub continuous_const
omit hf in
lemma adDv : Qc (discr f) :=
  ((rZC f).pow 2).sub ((rZB f).mul (adDu f))
lemma adDw : Qc (i8j f) :=
  Continuous.div (((rZC f).neg).add (adDv f).sqrt)
    (rZB f) (fun x => (ky8 f hf x).ne')
lemma adDx : Qc (ek5 f) :=
  (ky9 f).add ((adDw f hf).smul (kza f))
end Disk
theorem adDy (f : C(closedBall (0 : Plane) 1, closedBall (0 : Plane) 1)) :
    ∃ x, f x = x := by
  by_contra hcon
  push Not at hcon
  have hf : ∀ x, (f x : Plane) ≠ (x : Plane) := fun x h => hcon x (Subtype.ext h)
  have nut : ∀ x, ek5 f x ∈ closedBall (0 : Plane) 1 := fun x => by
    rw [mem_closedBall, dist_zero_right, rZA f hf x]
  refine adDo ⟨fun x => ⟨ek5 f x, nut x⟩, (adDx f hf).subtype_mk _⟩
    (fun x => ?_) (fun x hx => ?_)
  · show ek5 f x ∈ sphere (0 : Plane) 1
    rw [mem_sphere_zero_iff_norm]; exact rZA f hf x
  · show ek5 f x = (x : Plane)
    exact adDs f hf x hx
theorem adDz {X Y : Type*} [Qe X] [Qe Y]
    (φ : X ≃ₜ Y) (hY : ∀ g : C(Y, Y), ∃ y, g y = y) (f : C(X, X)) : ∃ x, f x = x := by
  obtain ⟨y, hy⟩ := hY ((⟨φ, φ.continuous⟩ : C(X, Y)).comp
      (f.comp (⟨φ.symm, φ.symm.continuous⟩ : C(Y, X))))
  refine ⟨φ.symm y, ?_⟩
  have hfy : φ (f (φ.symm y)) = y := hy
  calc f (φ.symm y) = φ.symm (φ (f (φ.symm y))) := (φ.symm_apply_apply _).symm
    _ = φ.symm y := by rw [hfy]
noncomputable def adDA (R : ℝ) (hR : 0 < R) :
    closedBall (0 : Plane) R ≃ₜ closedBall (0 : Plane) 1 where
  toFun x := ⟨R⁻¹ • (x : Plane), by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hx : ‖(x : Plane)‖ ≤ R := by have := x.2; rwa [mem_closedBall, dist_zero_right] at this
    rw [inv_mul_le_iff₀ hR]; simpa using hx⟩
  invFun y := ⟨R • (y : Plane), by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hy : ‖(y : Plane)‖ ≤ 1 := by have := y.2; rwa [mem_closedBall, dist_zero_right] at this
    nlinarith [norm_nonneg (y : Plane)]⟩
  left_inv x := by ext; simp [smul_smul, mul_inv_cancel₀ hR.ne']
  right_inv y := by ext; simp [smul_smul, inv_mul_cancel₀ hR.ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop
theorem adDB (R : ℝ) (hR : 0 < R)
    (f : C(closedBall (0 : Plane) R, closedBall (0 : Plane) R)) : ∃ x, f x = x :=
  adDz (adDA R hR) (fun g => adDy g) f
section Projection
variable {s : Set Plane} (hconv : Convex ℝ s) (hcomp : Qj s) (hne : s.Nonempty)
noncomputable def dK5 (u : Plane) : Plane :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose
lemma kzb (u : Plane) : dK5 hconv hcomp hne u ∈ s :=
  (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose_spec.1
lemma nvI (u : Plane) {w : Plane} (hw : w ∈ s) :
    ⟪u - dK5 hconv hcomp hne u, w - dK5 hconv hcomp hne u⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hconv (kzb hconv hcomp hne u)).mp
    (exists_norm_eq_iInf_of_complete_convex hne hcomp.isComplete hconv u).choose_spec.2 w hw
lemma adDC {u : Plane} (hu : u ∈ s) : dK5 hconv hcomp hne u = u := by
  have h := nvI hconv hcomp hne u hu
  rw [real_inner_self_eq_norm_sq] at h
  have hz : u - dK5 hconv hcomp hne u = 0 := by
    have hn := norm_nonneg (u - dK5 hconv hcomp hne u)
    have : ‖u - dK5 hconv hcomp hne u‖ = 0 := by nlinarith
    rwa [norm_eq_zero] at this
  rw [sub_eq_zero] at hz; exact hz.symm
lemma adDD (u₁ u₂ : Plane) :
    ‖dK5 hconv hcomp hne u₁ - dK5 hconv hcomp hne u₂‖ ≤ ‖u₁ - u₂‖ := by
  set v₁ := dK5 hconv hcomp hne u₁
  set v₂ := dK5 hconv hcomp hne u₂
  have hb1 : 0 ≤ ⟪u₁ - v₁, v₁ - v₂⟫ := by
    have h := nvI hconv hcomp hne u₁ (kzb hconv hcomp hne u₂)
    rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right] at h
    linarith
  have hb2 : ⟪u₂ - v₂, v₁ - v₂⟫ ≤ 0 :=
    nvI hconv hcomp hne u₂ (kzb hconv hcomp hne u₁)
  have decomp : ⟪u₁ - u₂, v₁ - v₂⟫
      = ⟪u₁ - v₁, v₁ - v₂⟫ - ⟪u₂ - v₂, v₁ - v₂⟫ + ⟪v₁ - v₂, v₁ - v₂⟫ := by
    have hsum : u₁ - u₂ = (u₁ - v₁ - (u₂ - v₂)) + (v₁ - v₂) := by abel
    rw [← inner_sub_left, ← inner_add_left, ← hsum]
  have key : ‖v₁ - v₂‖ ^ 2 ≤ ⟪u₁ - u₂, v₁ - v₂⟫ := by
    rw [decomp, ← real_inner_self_eq_norm_sq]; linarith
  have hcs : ⟪u₁ - u₂, v₁ - v₂⟫ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (v₁ - v₂)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖u₁ - u₂‖ * ‖v₁ - v₂‖ := by
      rw [← pow_two]; exact le_trans key hcs
    exact le_of_mul_le_mul_right hsq hpos
lemma adDE : Qc (dK5 hconv hcomp hne) :=
  (LipschitzWith.mk_one (fun u₁ u₂ => by
    rw [dist_eq_norm, dist_eq_norm]; exact adDD hconv hcomp hne u₁ u₂)).continuous
end Projection
theorem gOh : ∀ s : Set Plane, Convex ℝ s → Qj s → s.Nonempty →
    ∀ f : C(s, s), ∃ x, f x = x := by
  intro s hconv hcomp hne f
  obtain ⟨R, hR, hsub⟩ := hcomp.isBounded.subset_closedBall_lt 0 0
  let incl : C(s, closedBall (0 : Plane) R) :=
    ⟨fun y => ⟨(y : Plane), hsub y.2⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(closedBall (0 : Plane) R, s) :=
    ⟨fun x => ⟨dK5 hconv hcomp hne (x : Plane), kzb hconv hcomp hne (x : Plane)⟩,
      ((adDE hconv hcomp hne).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := adDB R hR (incl.comp (f.comp r))
  refine ⟨r x, ?_⟩
  apply Subtype.ext
  have hval : (f (r x) : Plane) = (x : Plane) := congrArg Subtype.val hx
  have hxs : (x : Plane) ∈ s := by rw [← hval]; exact (f (r x)).2
  have hrx : ((r x : s) : Plane) = (x : Plane) := adDC hconv hcomp hne hxs
  show (f (r x) : Plane) = ((r x : s) : Plane)
  rw [hval, hrx]
end Brouwer
end Jordan
end Plane
end Topology
end Poincare
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.anf
set_option backward.isDefEq.respectTransparency false
noncomputable def a9Z (p : Fin 3 → Plane) (hp : Qb ℝ p) :
    AffineBasis (Fin 3) ℝ Plane where
  toFun := p
  ind' := hp
  tot' := (hp.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by
    simp [Plane])
noncomputable def b4X (p q : Fin 3 → Plane)
    (hp : Qb ℝ p) (hq : Qb ℝ q) : Plane ≃ᵃ[ℝ] Plane :=
  let bp := a9Z p hp
  let bq := a9Z q hq
  AffineEquiv.ofLinearEquiv
    ((bp.basisOf 0).equiv (bq.basisOf 0) (Equiv.refl _)) (p 0) (q 0)
@[simp] theorem d4u (p q : Fin 3 → Plane)
    (hp : Qb ℝ p) (hq : Qb ℝ q) (i : Fin 3) :
    b4X p q hp hq (p i) = q i := by
  fin_cases i
  · simp [b4X]
  · change ((a9Z p hp).basisOf 0).equiv
        ((a9Z q hq).basisOf 0) (Equiv.refl _)
          (p 1 - p 0) + q 0 = q 1
    let j : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
    have nwi : p 1 - p 0 =
        (a9Z p hp).basisOf 0 j := by
      have h := (a9Z p hp).basisOf_apply 0 j
      change (a9Z p hp).basisOf 0 j = p 1 - p 0 at h
      exact h.symm
    have nwj : (a9Z q hq).basisOf 0 j =
        q 1 - q 0 := by
      have h := (a9Z q hq).basisOf_apply 0 j
      change (a9Z q hq).basisOf 0 j = q 1 - q 0 at h
      exact h
    have hequiv := ((a9Z p hp).basisOf 0).equiv_apply
      j ((a9Z q hq).basisOf 0) (Equiv.refl _)
    rw [nwi]
    rw [hequiv]
    simp only [Equiv.refl_apply]
    rw [nwj]
    abel
  · change ((a9Z p hp).basisOf 0).equiv
        ((a9Z q hq).basisOf 0) (Equiv.refl _)
          (p 2 - p 0) + q 0 = q 2
    let j : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
    have nwi : p 2 - p 0 =
        (a9Z p hp).basisOf 0 j := by
      have h := (a9Z p hp).basisOf_apply 0 j
      change (a9Z p hp).basisOf 0 j = p 2 - p 0 at h
      exact h.symm
    have nwj : (a9Z q hq).basisOf 0 j =
        q 2 - q 0 := by
      have h := (a9Z q hq).basisOf_apply 0 j
      change (a9Z q hq).basisOf 0 j = q 2 - q 0 at h
      exact h
    have hequiv := ((a9Z p hp).basisOf 0).equiv_apply
      j ((a9Z q hq).basisOf 0) (Equiv.refl _)
    rw [nwi]
    rw [hequiv]
    simp only [Equiv.refl_apply]
    rw [nwj]
    abel
theorem kRb (p q : Fin 3 → Plane)
    (hp : Qb ℝ p) (hq : Qb ℝ q) :
    b4X p q hp hq '' convexHull ℝ (Set.range p) =
      convexHull ℝ (Set.range q) := by
  change (b4X p q hp hq).toAffineMap '' convexHull ℝ (Set.range p) = _
  rw [(b4X p q hp hq).toAffineMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (d4u p q hp hq i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, d4u p q hp hq i⟩
theorem nwk (p q : Fin 3 → Plane)
    (hp : Qb ℝ p) (hq : Qb ℝ q)
    (i j : Fin 3) (c : ℝ) :
    b4X p q hp hq (AffineMap.lineMap (p i) (p j) c) =
      AffineMap.lineMap (q i) (q j) c := by
  let e := b4X p q hp hq
  have h := AffineMap.apply_lineMap e.toAffineMap (p i) (p j) c
  change e (AffineMap.lineMap (p i) (p j) c) =
    AffineMap.lineMap (e (p i)) (e (p j)) c at h
  rw [h, d4u, d4u]
theorem fF6 {p₀ p₁ p₂ : Plane}
    (hdet : (p₁ - p₀) 0 * (p₂ - p₀) 1 - (p₁ - p₀) 1 * (p₂ - p₀) 0 ≠ 0) :
    Qb ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert p₀ {p₁, p₂})).mp hcol
  obtain ⟨a, ha⟩ := hv p₁ (by simp)
  obtain ⟨b, hb⟩ := hv p₂ (by simp)
  have ha0 := congrArg (fun x : Plane => x 0) ha
  have ha1 := congrArg (fun x : Plane => x 1) ha
  have hb0 := congrArg (fun x : Plane => x 0) hb
  have hb1 := congrArg (fun x : Plane => x 1) hb
  apply hdet
  simp only [PiLp.sub_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    at ha0 ha1 hb0 hb1 ⊢
  rw [ha0, ha1, hb0, hb1]
  ring
theorem fbE (s : Finset Plane) (f : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    convexHull ℝ (s : Set Plane) ∩ {x | f x = 0} =
      convexHull ℝ ((s.filter fun x => f x = 0 : Finset Plane) : Set Plane) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨adFB, amE⟩
    obtain ⟨w, hw0, hw1, r0q⟩ := Finset.mem_convexHull.mp adFB
    have adFC : ∑ y ∈ s, w y * f y = 0 := by
      calc
        ∑ y ∈ s, w y * f y = s.affineCombination ℝ f w := by
          simpa only [smul_eq_mul] using
            (Finset.affineCombination_eq_linear_combination s f w hw1).symm
        _ = f (s.affineCombination ℝ id w) :=
          (s.map_affineCombination id w hw1 f).symm
        _ = f (s.centerMass w id) := by
          congr 1
          rw [Finset.affineCombination_eq_linear_combination s id w hw1,
            Finset.centerMass_eq_of_sum_1 s id hw1]
        _ = f x := by rw [r0q]
        _ = 0 := amE
    have h7i : ∀ y ∈ s, w y * f y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw0 y hy) (hf y hy)).mp adFC
    have ara : ∀ y ∈ s, f y ≠ 0 → w y = 0 := by
      intro y hy hfy
      exact (mul_eq_zero.mp (h7i y hy)).resolve_right hfy
    let z := s.filter fun y => f y = 0
    have gv8 : z ⊆ s := Finset.filter_subset _ _
    have r0r : ∑ y ∈ z, w y = 1 := by
      calc
        ∑ y ∈ z, w y = ∑ y ∈ s, w y := Finset.sum_subset gv8 fun y hy csQ =>
          ara y hy (by
            intro hfy
            apply csQ
            simp only [z, Finset.mem_filter, hy, hfy, and_self])
        _ = 1 := hw1
    apply Finset.mem_convexHull.mpr
    refine ⟨w, fun y hy => hw0 y (gv8 hy), r0r, ?_⟩
    have hcenter : z.centerMass w id = s.centerMass w id := by
      rw [Finset.centerMass_eq_of_sum_1 z id r0r,
        Finset.centerMass_eq_of_sum_1 s id hw1]
      exact Finset.sum_subset gv8 fun y hy csQ => by
        rw [ara y hy (by
          intro hfy
          apply csQ
          simp only [z, Finset.mem_filter, hy, hfy, and_self]), zero_smul]
    exact hcenter.trans r0q
  · apply convexHull_min
    · intro x hx
      have hx' := subset_convexHull ℝ (s : Set Plane)
        (show x ∈ s from (Finset.mem_filter.mp hx).1)
      exact ⟨hx', (Finset.mem_filter.mp hx).2⟩
    · exact (convex_convexHull ℝ (s : Set Plane)).inter
        ((convex_singleton (0 : ℝ)).affine_preimage f)
theorem fLW (s : Set Plane)
    (f : Plane →ᵃ[ℝ] ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    convexHull ℝ s ∩ {x | f x = 0} =
      convexHull ℝ (s ∩ {x | f x = 0}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨gYv, adFD⟩
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hwz⟩ :=
      (mem_convexHull_iff_exists_fintype.mp gYv)
    let t : Finset Plane := Finset.univ.image z
    have hxt : x ∈ convexHull ℝ (t : Set Plane) := by
      exact mem_convexHull_of_exists_fintype w z hw0 hw1
        (fun i => Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
        (by simp only [hwz])
    have mgy : ∀ y ∈ t, 0 ≤ f y := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact hf (z i) (hz i)
    have mF7 :
        x ∈ convexHull ℝ ((t.filter fun y => f y = 0 : Finset Plane) : Set Plane) := by
      rw [← fbE t f mgy]
      exact ⟨hxt, adFD⟩
    apply convexHull_mono ?_ mF7
    intro y hy
    have hyt := Finset.mem_filter.mp hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyt.1
    exact ⟨hz i, hyt.2⟩
  · apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull ℝ s hx.1, hx.2⟩
    · exact (convex_convexHull ℝ s).inter
        ((convex_singleton (0 : ℝ)).affine_preimage f)
theorem r0s (s t u : Finset Plane)
    (f : Plane →ᵃ[ℝ] ℝ) (hs : ∀ x ∈ s, 0 ≤ f x) (ht : ∀ x ∈ t, f x ≤ 0)
    (c2H : s.filter (fun x => f x = 0) = u)
    (aBR : t.filter (fun x => f x = 0) = u) :
    convexHull ℝ (s : Set Plane) ∩ convexHull ℝ (t : Set Plane) =
      convexHull ℝ (u : Set Plane) := by
  let g : Plane →ᵃ[ℝ] ℝ := -f
  have hg : ∀ x ∈ t, 0 ≤ g x := by
    intro x hx
    change 0 ≤ -f x
    linarith [ht x hx]
  have aLD : t.filter (fun x => g x = 0) = u := by
    rw [← aBR]
    apply Finset.filter_congr
    intro x hx
    simp [g]
  have fzf := fbE s f hs
  rw [c2H] at fzf
  have cPq := fbE t g hg
  rw [aLD] at cPq
  apply Set.Subset.antisymm
  · intro x hx
    have bz1 : 0 ≤ f x := by
      apply convexHull_min (fun y hy => hs y hy)
        ((convex_Ici (0 : ℝ)).affine_preimage f) hx.1
    have adFE : f x ≤ 0 := by
      apply convexHull_min (fun y hy => ht y hy)
        ((convex_Iic (0 : ℝ)).affine_preimage f) hx.2
    have amE : f x = 0 := le_antisymm adFE bz1
    rw [← fzf]
    exact ⟨hx.1, amE⟩
  · intro x hx
    have hxs : x ∈ convexHull ℝ (s : Set Plane) := by
      rw [← fzf] at hx
      exact hx.1
    have hxt : x ∈ convexHull ℝ (t : Set Plane) := by
      rw [← cPq] at hx
      exact hx.1
    exact ⟨hxs, hxt⟩
theorem fAc {V : Type*} [Qs V]
    (position : V → Plane) (_ : Function.Injective position) (s t : Finset V)
    (f : Plane →ᵃ[ℝ] ℝ) (hs : ∀ v ∈ s, 0 ≤ f (position v))
    (ht : ∀ v ∈ t, f (position v) ≤ 0)
    (c2H : ∀ v ∈ s, f (position v) = 0 ↔ v ∈ (s ∩ t))
    (aBR : ∀ v ∈ t, f (position v) = 0 ↔ v ∈ (s ∩ t)) :
    convexHull ℝ (position '' (s : Set V)) ∩ convexHull ℝ (position '' (t : Set V)) =
      convexHull ℝ (position '' ((s ∩ t : Finset V) : Set V)) := by
  classical
  have adFF : (s.image position).filter (fun x => f x = 0) =
      (s ∩ t).image position := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, aom⟩
      exact ⟨v, (c2H v hv).mp aom, rfl⟩
    · rintro ⟨v, dJn, rfl⟩
      exact ⟨⟨v, (Finset.mem_inter.mp dJn).1, rfl⟩,
        (c2H v (Finset.mem_inter.mp dJn).1).mpr dJn⟩
  have adFG : (t.image position).filter (fun x => f x = 0) =
      (s ∩ t).image position := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, aom⟩
      exact ⟨v, (aBR v hv).mp aom, rfl⟩
    · rintro ⟨v, dJn, rfl⟩
      exact ⟨⟨v, (Finset.mem_inter.mp dJn).2, rfl⟩,
        (aBR v (Finset.mem_inter.mp dJn).2).mpr dJn⟩
  simpa only [Finset.coe_image] using
    r0s (s.image position) (t.image position)
      ((s ∩ t).image position) f
      (by rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact hs v hv)
      (by rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx; exact ht v hv)
      adFF adFG
def aDL (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]
@[simp] theorem fAd (x y : ℝ) : aDL x y 0 = x := rfl
@[simp] theorem fAe (x y : ℝ) : aDL x y 1 = y := rfl
def a6d (a b : ℝ) : Fin 5 → Plane :=
  ![aDL 0 0, aDL 1 0, aDL 0 1, aDL a 0, aDL 0 b]
def ek7 : Finset (Finset (Fin 5)) :=
  {{0, 3, 4}, {1, 2, 3}, {2, 3, 4}}
theorem e6U {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : Function.Injective (a6d a b) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp [a6d] at hij
    have h0 := congrArg (fun x : Plane => x 0) hij
    have h1 := congrArg (fun x : Plane => x 1) hij
    simp only [fAd] at h0
    simp only [fAe] at h1
    linarith
theorem adFH {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) :
    Qb ℝ ![aDL 0 0, aDL a 0, aDL 0 b] := by
  apply fF6
  simp only [fAd, fAe, PiLp.sub_apply]
  nlinarith
noncomputable def ghl : Plane →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap
noncomputable def ghm : Plane →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap
@[simp] theorem afEA (p : Plane) : ghl p = p 0 := rfl
@[simp] theorem afEB (p : Plane) : ghm p = p 1 := rfl
noncomputable def nwl (a b : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  a⁻¹ • ghl + b⁻¹ • ghm - AffineMap.const ℝ Plane 1
noncomputable def i8r (a : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  ghl + a • ghm - AffineMap.const ℝ Plane a
noncomputable def nwm (a b : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  ghl + (a * (1 + b) / (2 * b)) • ghm - AffineMap.const ℝ Plane a
@[simp] theorem fAf (a b x y : ℝ) :
    nwl a b (aDL x y) = a⁻¹ * x + b⁻¹ * y - 1 := rfl
@[simp] theorem c6v (a x y : ℝ) :
    i8r a (aDL x y) = x + a * y - a := rfl
@[simp] theorem fAg (a b x y : ℝ) :
    nwm a b (aDL x y) =
      x + (a * (1 + b) / (2 * b)) * y - a := rfl
private theorem adFI {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) :
    Qb ℝ fun v : ({0, 3, 4} : Finset (Fin 5)) =>
      a6d a b v := by
  let e := (Fin.orderIsoTriple (0 : Fin 5) 3 4 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have heq : ((fun v : ({0, 3, 4} : Finset (Fin 5)) =>
      a6d a b v) ∘ e) =
      ![aDL 0 0, aDL a 0, aDL 0 b] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact adFH ha0 hb0
private theorem adFJ {a b : ℝ} (ha1 : a < 1) :
    Qb ℝ fun v : ({1, 2, 3} : Finset (Fin 5)) =>
      a6d a b v := by
  let e := (Fin.orderIsoTriple (1 : Fin 5) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : Qb ℝ ![aDL 1 0, aDL 0 1, aDL a 0] := by
    apply fF6
    simp only [fAd, fAe, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({1, 2, 3} : Finset (Fin 5)) =>
      a6d a b v) ∘ e) =
      ![aDL 1 0, aDL 0 1, aDL a 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
private theorem adFK {a b : ℝ} (ha0 : 0 < a)
    (hb1 : b < 1) :
    Qb ℝ fun v : ({2, 3, 4} : Finset (Fin 5)) =>
      a6d a b v := by
  let e := (Fin.orderIsoTriple (2 : Fin 5) 3 4 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : Qb ℝ ![aDL 0 1, aDL a 0, aDL 0 b] := by
    apply fF6
    simp only [fAd, fAe, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({2, 3, 4} : Finset (Fin 5)) =>
      a6d a b v) ∘ e) =
      ![aDL 0 1, aDL a 0, aDL 0 b] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
noncomputable def i8s (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) : vE where
  Vertex := Fin 5
  position := a6d a b
  be9 := e6U ha0 ha1 hb0 hb1
  triangles := ek7
  bkc := by
    intro t ht
    simp only [ek7, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  bRu := by
    intro t ht
    simp only [ek7, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact adFI ha0 hb0
    · exact adFJ ha1
    · exact adFK ha0 hb1
  b0j := by
    intro s hs t ht
    simp only [ek7, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
    · simp
    · apply fAc _
        (e6U ha0 ha1 hb0 hb1) _ _ (-nwm a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [a6d, Fin.isValue, Matrix.cons_val_zero, AffineMap.coe_neg,
            Pi.neg_apply, fAg, mul_zero, add_zero, zero_sub, neg_neg,
            Matrix.cons_val, sub_self, neg_zero, Std.le_refl, zero_add, neg_sub, sub_nonneg] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [a6d, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            fAg, mul_zero, add_zero, neg_sub, tsub_le_iff_right,
            zero_add, Matrix.cons_val, mul_one, sub_self, neg_zero, Std.le_refl] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
            Finset.mem_singleton, or_self, or_false, a6d, Matrix.cons_val_zero,
            AffineMap.coe_neg, Pi.neg_apply, fAg, mul_zero, add_zero,
            zero_sub, neg_neg, one_ne_zero, not_false_eq_true, Finset.inter_insert_of_notMem,
            or_true, Finset.inter_singleton_of_mem, iff_false, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val, sub_self, neg_zero, zero_add, neg_sub] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, zero_ne_one, Fin.reduceEq,
            Finset.mem_singleton, or_self, Fin.mk_one, or_false, a6d,
            Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            fAg, mul_zero, add_zero, neg_sub, one_ne_zero,
            not_false_eq_true, Finset.inter_insert_of_notMem, or_true,
            Finset.inter_singleton_of_mem, iff_false, Fin.reduceFinMk, Matrix.cons_val, mul_one,
            zero_add, sub_self, neg_zero] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
    · apply fAc _
        (e6U ha0 ha1 hb0 hb1) _ _ (-nwl a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, fAf, ha0.ne', hb0.ne']
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [a6d, Fin.isValue, Matrix.cons_val, AffineMap.coe_neg,
            Pi.neg_apply, fAf, mul_zero, mul_one, zero_add, neg_sub,
            tsub_le_iff_right, ne_eq, ha0.ne', not_false_eq_true, inv_mul_cancel₀, add_zero,
            sub_self, neg_zero, Std.le_refl, hb0.ne'];
          (try field_simp); nlinarith
      · intro x hx
        fin_cases x <;> simp [a6d, fAf,
          ha0.ne', hb0.ne'] at hx ⊢
      · intro x hx
        fin_cases x <;> simp [a6d, fAf,
          ha0.ne', hb0.ne'] at hx ⊢; field_simp; nlinarith
    · rw [Set.inter_comm]
      apply fAc _
        (e6U ha0 ha1 hb0 hb1) _ _ (-nwm a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [a6d, Fin.isValue, Matrix.cons_val_zero, AffineMap.coe_neg,
            Pi.neg_apply, fAg, mul_zero, add_zero, zero_sub, neg_neg,
            Matrix.cons_val, sub_self, neg_zero, Std.le_refl, zero_add, neg_sub, sub_nonneg] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp only [a6d, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            fAg, mul_zero, add_zero, neg_sub, tsub_le_iff_right,
            zero_add, Matrix.cons_val, mul_one, sub_self, neg_zero, Std.le_refl] <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, Fin.reduceEq,
            Finset.mem_singleton, or_self, or_false, a6d, Matrix.cons_val_zero,
            AffineMap.coe_neg, Pi.neg_apply, fAg, mul_zero, add_zero,
            zero_sub, neg_neg, one_ne_zero, not_false_eq_true, Finset.inter_insert_of_notMem,
            or_true, Finset.inter_singleton_of_mem, iff_false, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val, sub_self, neg_zero, zero_add, neg_sub] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
      · intro x hx
        fin_cases x <;>
          simp only [Fin.isValue, Fin.zero_eta, Finset.mem_insert, zero_ne_one, Fin.reduceEq,
            Finset.mem_singleton, or_self, Fin.mk_one, or_false, a6d,
            Matrix.cons_val_one, Matrix.cons_val_zero, AffineMap.coe_neg, Pi.neg_apply,
            fAg, mul_zero, add_zero, neg_sub, one_ne_zero,
            not_false_eq_true, Finset.inter_insert_of_notMem, or_true,
            Finset.inter_singleton_of_mem, iff_false, Fin.reduceFinMk, Matrix.cons_val, mul_one,
            zero_add, sub_self, neg_zero] at hx ⊢ <;>
          (try field_simp) <;> nlinarith
    · simp
    · apply fAc _
        (e6U ha0 ha1 hb0 hb1) _ _ (i8r a)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, c6v]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, c6v]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [a6d, c6v] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [a6d, c6v] at hx ⊢;
          nlinarith
    · rw [Set.inter_comm]
      apply fAc _
        (e6U ha0 ha1 hb0 hb1) _ _ (-nwl a b)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, fAf, ha0.ne', hb0.ne']
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, fAf, ha0.ne', hb0.ne'];
          field_simp; nlinarith
      · intro x hx
        fin_cases x <;> simp [a6d, fAf,
          ha0.ne', hb0.ne'] at hx ⊢
      · intro x hx
        fin_cases x <;> simp [a6d, fAf,
          ha0.ne', hb0.ne'] at hx ⊢; field_simp; nlinarith
    · rw [Set.inter_comm]
      apply fAc _
        (e6U ha0 ha1 hb0 hb1) _ _ (i8r a)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, c6v]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [a6d, c6v]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [a6d, c6v] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [a6d, c6v] at hx ⊢;
          nlinarith
    · simp
theorem g2g (p : Fin 3 → Plane) (x : Plane)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : w 0 + w 1 + w 2 = 1)
    (hx : w 0 • p 0 + w 1 • p 1 + w 2 • p 2 = x) :
    x ∈ convexHull ℝ (Set.range p) := by
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun i _ => hw i, ?_, ?_⟩
  · simpa [Fin.sum_univ_succ, add_assoc] using hsum
  · rw [Finset.affineCombination_eq_linear_combination]
    · simpa [Fin.sum_univ_succ, add_assoc] using hx
    · simpa [Fin.sum_univ_succ, add_assoc] using hsum
theorem ghn (x : Plane) :
    x ∈ convexHull ℝ (Set.range ![aDL 0 0, aDL 1 0, aDL 0 1]) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage ghl) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp
    · apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage ghm) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp
    · let f : Plane →ᵃ[ℝ] ℝ := ghl + ghm
      apply convexHull_min _ ((convex_Iic (1 : ℝ)).affine_preimage f) hx
      rintro p ⟨i, rfl⟩
      fin_cases i <;> simp [f]
  · rintro ⟨hx0, hx1, gqZ⟩
    apply g2g _ x
      ![1 - x 0 - x 1, x 0, x 1]
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp
      ring
    · ext i
      fin_cases i <;> simp [aDL]
private theorem r0t (a b : ℝ) :
    a6d a b '' (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![aDL 0 0, aDL a 0, aDL 0 b] := by
  ext x
  simp [a6d]
  tauto
private theorem r0u (a b : ℝ) :
    a6d a b '' (({1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![aDL 1 0, aDL 0 1, aDL a 0] := by
  ext x
  simp [a6d]
  tauto
private theorem r0v (a b : ℝ) :
    a6d a b '' (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) =
      Set.range ![aDL 0 1, aDL a 0, aDL 0 b] := by
  ext x
  simp [a6d]
  tauto
theorem adFL (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (⋃ t ∈ ek7,
      convexHull ℝ (a6d a b '' (t : Set (Fin 5)))) =
      convexHull ℝ (Set.range ![aDL 0 0, aDL 1 0, aDL 0 1]) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    have ht' : t = {0, 3, 4} ∨ t = {1, 2, 3} ∨ t = {2, 3, 4} := by
      simpa only [ek7, Finset.mem_insert, Finset.mem_singleton] using ht
    rcases ht' with rfl | rfl | rfl
    · rw [r0t] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (ghn _).mpr <;>
        simp [ha0.le, ha1.le, hb0.le, hb1.le]
    · rw [r0u] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (ghn _).mpr <;>
        simp [ha0.le, ha1.le]
    · rw [r0v] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (ghn _).mpr <;>
        simp [ha0.le, ha1.le, hb0.le, hb1.le]
  · intro hx
    obtain ⟨hx0, hx1, gqZ⟩ := (ghn x).mp hx
    by_cases o9 : x 0 / a + x 1 / b ≤ 1
    · refine ⟨{0, 3, 4}, Finset.mem_insert_self _ _, ?_⟩
      rw [r0t]
      apply g2g _ x
        ![1 - x 0 / a - x 1 / b, x 0 / a, x 1 / b]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
          linarith
        · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          exact div_nonneg hx0 ha0.le
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg hx1 hb0.le
      · simp
        ring
      · ext i
        fin_cases i <;> simp [aDL] <;> field_simp
    · have gFv : 1 ≤ x 0 / a + x 1 / b := le_of_not_ge o9
      by_cases hdiag : 0 ≤ x 0 + a * x 1 - a
      · have h1a : 1 - a ≠ 0 := by linarith
        refine ⟨{1, 2, 3}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_⟩
        rw [r0u]
        apply g2g _ x
          ![(x 0 + a * x 1 - a) / (1 - a), x 1,
            (1 - x 0 - x 1) / (1 - a)]
        · intro i
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
            exact div_nonneg hdiag (by linarith)
          · simpa using hx1
          · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
            exact div_nonneg (by linarith) (by linarith)
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          field_simp [h1a]
          ring
        · ext i
          fin_cases i <;> simp [aDL] ; field_simp [h1a] ; ring
      · have fQS : x 0 + a * x 1 - a ≤ 0 := le_of_not_ge hdiag
        have h1b : 1 - b ≠ 0 := by linarith
        have adFM : 0 ≤ x 1 - b + b * (x 0 / a) := by
          have hy : 1 - x 0 / a ≤ x 1 / b := by linarith
          have hy' : (1 - x 0 / a) * b ≤ x 1 := (le_div_iff₀ hb0).mp hy
          linarith
        have adFN : 0 ≤ 1 - x 1 - x 0 / a := by
          have dy4 : x 0 / a ≤ 1 - x 1 :=
            (div_le_iff₀ ha0).mpr (by nlinarith [fQS])
          linarith
        refine ⟨{2, 3, 4}, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
        rw [r0v]
        apply g2g _ x
          ![(x 1 - b + b * (x 0 / a)) / (1 - b), x 0 / a,
            (1 - x 1 - x 0 / a) / (1 - b)]
        · intro i
          fin_cases i
          · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
            exact div_nonneg adFM (by linarith)
          · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact div_nonneg hx0 ha0.le
          · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
            exact div_nonneg adFN (by linarith)
        · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [h1b, ha0.ne']
          ring
        · ext i
          fin_cases i <;> simp [aDL] <;>
            field_simp [h1b, ha0.ne']; ring
theorem adFO (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    (i8s a b ha0 ha1 hb0 hb1).tobzA.support =
      convexHull ℝ (Set.range ![aDL 0 0, aDL 1 0, aDL 0 1]) := by
  rw [vE.toPlaneComplex_support]
  change (⋃ t ∈ ek7,
    convexHull ℝ (a6d a b '' (t : Set (Fin 5)))) = _
  exact adFL a b ha0 ha1 hb0 hb1
def bRx (c : ℝ) : Fin 4 → Plane :=
  ![aDL 0 0, aDL 1 0, aDL 0 1, aDL c 0]
def ek8 : Finset (Finset (Fin 4)) :=
  {{0, 2, 3}, {1, 2, 3}}
theorem kzo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Function.Injective (bRx c) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp [bRx] at hij
    have h0 := congrArg (fun x : Plane => x 0) hij
    have h1 := congrArg (fun x : Plane => x 1) hij
    simp only [fAd] at h0
    simp only [fAe] at h1
    linarith
private theorem adFP {c : ℝ} (hc0 : 0 < c) :
    Qb ℝ fun v : ({0, 2, 3} : Finset (Fin 4)) =>
      bRx c v := by
  let e := (Fin.orderIsoTriple (0 : Fin 4) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : Qb ℝ ![aDL 0 0, aDL 0 1, aDL c 0] := by
    apply fF6
    simp only [fAd, fAe, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({0, 2, 3} : Finset (Fin 4)) =>
      bRx c v) ∘ e) =
      ![aDL 0 0, aDL 0 1, aDL c 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
private theorem adFQ {c : ℝ} (hc1 : c < 1) :
    Qb ℝ fun v : ({1, 2, 3} : Finset (Fin 4)) =>
      bRx c v := by
  let e := (Fin.orderIsoTriple (1 : Fin 4) 2 3 (by decide) (by decide)).toEquiv
  apply (affineIndependent_equiv e).mp
  have h : Qb ℝ ![aDL 1 0, aDL 0 1, aDL c 0] := by
    apply fF6
    simp only [fAd, fAe, PiLp.sub_apply]
    nlinarith
  have heq : ((fun v : ({1, 2, 3} : Finset (Fin 4)) =>
      bRx c v) ∘ e) =
      ![aDL 1 0, aDL 0 1, aDL c 0] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
noncomputable def kzp (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    vE where
  Vertex := Fin 4
  position := bRx c
  be9 := kzo hc0 hc1
  triangles := ek8
  bkc := by
    intro t ht
    simp only [ek8, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> decide
  bRu := by
    intro t ht
    simp only [ek8, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact adFP hc0
    · exact adFQ hc1
  b0j := by
    intro s hs t ht
    simp only [ek8, Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · simp
    · apply fAc _
        (kzo hc0 hc1) _ _ (-i8r c)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [bRx, c6v]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [bRx, c6v]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [bRx, c6v] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [bRx, c6v] at hx ⊢;
          nlinarith
    · rw [Set.inter_comm]
      apply fAc _
        (kzo hc0 hc1) _ _ (-i8r c)
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [bRx, c6v]; nlinarith
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          simp [bRx, c6v]; nlinarith
      · intro x hx
        fin_cases x <;>
          simp [bRx, c6v] at hx ⊢;
          nlinarith
      · intro x hx
        fin_cases x <;>
          simp [bRx, c6v] at hx ⊢;
          nlinarith
    · simp
private theorem r0x (c : ℝ) :
    bRx c '' (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range ![aDL 0 0, aDL 0 1, aDL c 0] := by
  ext x
  simp [bRx]
  tauto
private theorem r0y (c : ℝ) :
    bRx c '' (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) =
      Set.range ![aDL 1 0, aDL 0 1, aDL c 0] := by
  ext x
  simp [bRx]
  tauto
theorem adFR (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (⋃ t ∈ ek8,
      convexHull ℝ (bRx c '' (t : Set (Fin 4)))) =
      convexHull ℝ (Set.range ![aDL 0 0, aDL 1 0, aDL 0 1]) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    have ht' : t = {0, 2, 3} ∨ t = {1, 2, 3} := by
      simpa only [ek8, Finset.mem_insert,
        Finset.mem_singleton, or_false] using ht
    rcases ht' with rfl | rfl
    · rw [r0x] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (ghn _).mpr <;> simp [hc0.le, hc1.le]
    · rw [r0y] at hxt
      apply convexHull_min _ (convex_convexHull ℝ _) hxt
      rintro p ⟨i, rfl⟩
      fin_cases i <;> apply (ghn _).mpr <;> simp [hc0.le, hc1.le]
  · intro hx
    obtain ⟨hx0, hx1, gqZ⟩ := (ghn x).mp hx
    by_cases hd : x 0 + c * x 1 - c ≤ 0
    · refine ⟨{0, 2, 3}, Finset.mem_insert_self _ _, ?_⟩
      rw [r0x]
      apply g2g _ x
        ![1 - x 1 - x 0 / c, x 1, x 0 / c]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, sub_nonneg]
          have dy4 : x 0 / c ≤ 1 - x 1 :=
            (div_le_iff₀ hc0).mpr (by nlinarith [hd])
          have : x 0 / c + x 1 ≤ 1 := by linarith
          linarith
        · simpa using hx1
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg hx0 hc0.le
      · simp
        ring
      · ext i
        fin_cases i <;> simp [aDL] ; field_simp [hc0.ne']
    · have hd' : 0 ≤ x 0 + c * x 1 - c := le_of_not_ge hd
      have h1c : 1 - c ≠ 0 := by linarith
      refine ⟨{1, 2, 3}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [r0y]
      apply g2g _ x
        ![(x 0 + c * x 1 - c) / (1 - c), x 1,
          (1 - x 0 - x 1) / (1 - c)]
      · intro i
        fin_cases i
        · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
          exact div_nonneg hd' (by linarith)
        · simpa using hx1
        · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val]
          exact div_nonneg (by linarith) (by linarith)
      · simp
        field_simp [h1c]
        ring
      · ext i
        fin_cases i <;> simp [aDL] ; field_simp [h1c] ; ring
theorem adFS (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (kzp c hc0 hc1).tobzA.support =
      convexHull ℝ (Set.range ![aDL 0 0, aDL 1 0, aDL 0 1]) := by
  rw [vE.toPlaneComplex_support]
  change (⋃ t ∈ ek8,
    convexHull ℝ (bRx c '' (t : Set (Fin 4)))) = _
  exact adFR c hc0 hc1
noncomputable def auZ (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) : Plane :=
  AffineMap.lineMap p q (f p / (f p - f q))
namespace auZ
variable (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane)
theorem cPn (hp : 0 < f p) (hq : f q < 0) :
    0 < f p / (f p - f q) := by
  exact div_pos hp (by linarith)
theorem cPo (hp : 0 < f p) (hq : f q < 0) :
    f p / (f p - f q) < 1 := by
  apply (div_lt_one (by linarith : 0 < f p - f q)).mpr
  linarith
theorem adFT (hp : 0 < f p) (hq : f q < 0) :
    f p / (f p - f q) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(cPn f p q hp hq).le, (cPo f p q hp hq).le⟩
theorem mem_segment (hp : 0 < f p) (hq : f q < 0) :
    auZ f p q ∈ segment ℝ p q := by
  rw [segment_eq_image_lineMap]
  exact ⟨f p / (f p - f q), adFT f p q hp hq, rfl⟩
@[simp] theorem apply_eq_zero (hp : 0 < f p) (hq : f q < 0) :
    f (auZ f p q) = 0 := by
  rw [auZ, f.apply_lineMap, AffineMap.lineMap_apply_module]
  have hden : f p - f q ≠ 0 := by linarith
  field_simp [hden]
  ring
theorem ne_left (hp : 0 < f p) (hq : f q < 0) : auZ f p q ≠ p := by
  intro h
  have := congrArg f h
  rw [apply_eq_zero f p q hp hq] at this
  linarith
theorem ne_right (hp : 0 < f p) (hq : f q < 0) : auZ f p q ≠ q := by
  intro h
  have := congrArg f h
  rw [apply_eq_zero f p q hp hq] at this
  linarith
theorem jl5 (hp : 0 < f p) (hq : f q < 0) :
    auZ f p q = auZ f q p := by
  unfold auZ
  rw [← AffineMap.lineMap_apply_one_sub p q]
  congr 1
  have hden : f p - f q ≠ 0 := by linarith
  have jMI : f q - f p ≠ 0 := by linarith
  field_simp [hden, jMI]
  ring
theorem adFU (hp : 0 < f p) (hq : f q < 0)
    {x : Plane} (hx : x ∈ segment ℝ p q) (hfx : f x = 0) :
    x = auZ f p q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [f.apply_lineMap, AffineMap.lineMap_apply_module] at hfx
  have hden : f p - f q ≠ 0 := by linarith
  unfold auZ
  congr 1
  apply (eq_div_iff hden).mpr
  simp only [smul_eq_mul] at hfx
  linarith
theorem neg (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) :
    auZ (-f) p q = auZ f p q := by
  unfold auZ
  congr 1
  simp only [AffineMap.coe_neg, Pi.neg_apply]
  by_cases h : f p - f q = 0
  · have hpq : f p = f q := sub_eq_zero.mp h
    rw [hpq]
    simp
  · have hneg : -f p + f q ≠ 0 := by
      intro hneg
      apply h
      linarith
    field_simp [h, hneg]
    ring
end auZ
def buE : Fin 3 → Plane :=
  ![aDL 0 0, aDL 1 0, aDL 0 1]
theorem cdR :
    Qb ℝ buE := by
  apply fF6
  norm_num [buE, fAd, fAe, PiLp.sub_apply]
noncomputable def bSh (f : Plane →ᵃ[ℝ] ℝ) (p q : Plane) : ℝ :=
  f p / (f p - f q)
namespace vE
variable (M : vE) (f : Plane →ᵃ[ℝ] ℝ)
abbrev Triangle := {t : Finset M.Vertex // t ∈ M.triangles}
noncomputable def i8t (t : M.Triangle) : t.1 ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, M.bkc t.1 t.2])
noncomputable def akA (t : M.Triangle) : Fin 3 → M.Vertex :=
  fun i => ((M.i8t t).symm i).1
theorem r0z (t : M.Triangle) :
    Function.Injective (M.akA t) := by
  intro i j hij
  exact (M.i8t t).symm.injective (Subtype.ext hij)
theorem b0h (t : M.Triangle) :
    Set.range (M.akA t) = (t.1 : Set M.Vertex) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ((M.i8t t).symm i).2
  · intro hv
    let vt : t.1 := ⟨v, hv⟩
    exact ⟨M.i8t t vt, by
      simp only [akA, Equiv.symm_apply_apply, vt]⟩
theorem bbU (t : M.Triangle) (i : Fin 3) : M.akA t i ∈ t.1 := by
  have h : M.akA t i ∈ Set.range (M.akA t) := Set.mem_range_self i
  rwa [M.b0h t] at h
theorem ek9 (t : M.Triangle) :
    Qb ℝ (M.position ∘ M.akA t) := by
  let e : Fin 3 ≃ t.1 := (M.i8t t).symm
  have h := (affineIndependent_equiv e).mpr (M.bRu t.1 t.2)
  have heq : ((fun v : t.1 => M.position v) ∘ e) =
      M.position ∘ M.akA t := by
    rfl
  rw [← heq]
  exact h
noncomputable def kzq : Finset (M.Vertex × M.Vertex) :=
  (Finset.univ ×ˢ Finset.univ).filter fun uv =>
    f (M.position uv.1) * f (M.position uv.2) < 0
noncomputable def gho (u v : M.Vertex) : Plane :=
  auZ f (M.position u) (M.position v)
noncomputable def ghh : Finset Plane :=
  Finset.univ.image M.position ∪
    (M.kzq f).image fun uv => M.gho f uv.1 uv.2
abbrev anq := {p : Plane // p ∈ M.ghh f}
noncomputable def bmc (v : M.Vertex) : M.anq f :=
  ⟨M.position v, by
    unfold ghh
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
noncomputable def e6V (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) : M.anq f :=
  ⟨M.gho f u v, by
    unfold ghh
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨(u, v), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩, rfl⟩⟩
@[simp] theorem afEC (v : M.Vertex) :
    (M.bmc f v : Plane) = M.position v := rfl
@[simp] theorem afED (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    (M.e6V f u v huv : Plane) = M.gho f u v := rfl
theorem adFV (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    M.gho f u v = M.gho f v u := by
  rcases mul_neg_iff.mp huv with huv | huv
  · exact auZ.jl5 f (M.position u) (M.position v) huv.1 huv.2
  · exact (auZ.jl5 f (M.position v) (M.position u) huv.2 huv.1).symm
theorem g2d (u v : M.Vertex)
    (huv : f (M.position u) * f (M.position v) < 0) :
    f (M.gho f u v) = 0 := by
  rcases mul_neg_iff.mp huv with huv | huv
  · exact auZ.apply_eq_zero f (M.position u) (M.position v) huv.1 huv.2
  · rw [M.adFV f u v (mul_neg_iff.mpr (Or.inr huv))]
    exact auZ.apply_eq_zero f (M.position v) (M.position u) huv.2 huv.1
theorem adFW : M.kzq (-f) = M.kzq f := by
  classical
  unfold kzq
  apply Finset.filter_congr
  intro uv huv
  simp only [AffineMap.coe_neg, Pi.neg_apply]
  ring_nf
theorem r0A : M.ghh (-f) = M.ghh f := by
  classical
  unfold ghh gho
  rw [M.adFW f]
  congr 1
  apply Finset.image_congr
  intro uv huv
  exact auZ.neg f (M.position uv.1) (M.position uv.2)
noncomputable def i8u : M.anq (-f) ≃ M.anq f where
  toFun v := ⟨v.1, by rw [← M.r0A f]; exact v.2⟩
  invFun v := ⟨v.1, by rw [M.r0A f]; exact v.2⟩
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext rfl
@[simp] theorem afEE (v : M.anq (-f)) :
    (M.i8u f v : Plane) = v := rfl
noncomputable def r0B (t : M.Triangle)
    (h0 : 0 < f (M.position (M.akA t 0)))
    (h1 : f (M.position (M.akA t 1)) < 0)
    (h2 : f (M.position (M.akA t 2)) < 0) : Fin 5 → M.anq f :=
  ![M.bmc f (M.akA t 0),
    M.bmc f (M.akA t 1),
    M.bmc f (M.akA t 2),
    M.e6V f (M.akA t 0) (M.akA t 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩)),
    M.e6V f (M.akA t 0) (M.akA t 2)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))]
noncomputable def dyw (p : Fin 3 → Plane) (f : Plane →ᵃ[ℝ] ℝ) : Fin 5 → Plane :=
  ![p 0, p 1, p 2, auZ f (p 0) (p 1), auZ f (p 0) (p 2)]
theorem nwn (t : M.Triangle)
    (h0 : 0 < f (M.position (M.akA t 0)))
    (h1 : f (M.position (M.akA t 1)) < 0)
    (h2 : f (M.position (M.akA t 2)) < 0) (i : Fin 5) :
    (M.r0B f t h0 h1 h2 i : Plane) =
      dyw (M.position ∘ M.akA t) f i := by
  fin_cases i <;> rfl
theorem ghp (p : Fin 3 → Plane)
    (hp : Qb ℝ p) (_ : 0 < f (p 0)) (_ : f (p 1) < 0)
    (_ : f (p 2) < 0) (i : Fin 5) :
    dyw p f i =
      b4X buE p cdR hp
        (a6d (bSh f (p 0) (p 1))
          (bSh f (p 0) (p 2)) i) := by
  let e := b4X buE p
    cdR hp
  fin_cases i
  · simp only [dyw, a6d]
    exact (d4u buE p
      cdR hp 0).symm
  · simp only [dyw, a6d]
    exact (d4u buE p
      cdR hp 1).symm
  · simp only [dyw, a6d]
    exact (d4u buE p
      cdR hp 2).symm
  · simp only [dyw, a6d]
    change auZ f (p 0) (p 1) =
      e (aDL (bSh f (p 0) (p 1)) 0)
    rw [show aDL (bSh f (p 0) (p 1)) 0 =
        AffineMap.lineMap (buE 0) (buE 1)
          (bSh f (p 0) (p 1)) by
      ext j; fin_cases j <;> simp [buE, aDL,
        AffineMap.lineMap_apply_module]]
    exact (nwk buE p
      cdR hp 0 1
        (bSh f (p 0) (p 1))).symm
  · simp only [dyw, a6d]
    change auZ f (p 0) (p 2) =
      e (aDL 0 (bSh f (p 0) (p 2)))
    rw [show aDL 0 (bSh f (p 0) (p 2)) =
        AffineMap.lineMap (buE 0) (buE 2)
          (bSh f (p 0) (p 2)) by
      ext j; fin_cases j <;> simp [buE, aDL,
        AffineMap.lineMap_apply_module]]
    exact (nwk buE p
      cdR hp 0 2
        (bSh f (p 0) (p 2))).symm
noncomputable def r0C (t : M.Triangle)
    (h0 : 0 < f (M.position (M.akA t 0)))
    (h1 : f (M.position (M.akA t 1)) < 0)
    (h2 : f (M.position (M.akA t 2)) < 0) : Fin 5 ↪ M.anq f where
  toFun := M.r0B f t h0 h1 h2
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.nwn f t h0 h1 h2,
      M.nwn f t h0 h1 h2,
      ghp f _ (M.ek9 t) h0 h1 h2,
      ghp f _ (M.ek9 t) h0 h1 h2]
      at hpos
    apply (e6U
      (auZ.cPn f _ _ h0 h1)
      (auZ.cPo f _ _ h0 h1)
      (auZ.cPn f _ _ h0 h2)
      (auZ.cPo f _ _ h0 h2))
    exact (b4X buE (M.position ∘ M.akA t)
      cdR
        (M.ek9 t)).injective hpos
noncomputable def afEF (t : M.Triangle)
    (h0 : 0 < f (M.position (M.akA t 0)))
    (h1 : f (M.position (M.akA t 1)) < 0)
    (h2 : f (M.position (M.akA t 2)) < 0) : vE :=
  let a := bSh f (M.position (M.akA t 0))
    (M.position (M.akA t 1))
  let b := bSh f (M.position (M.akA t 0))
    (M.position (M.akA t 2))
  let R := i8s a b
    (auZ.cPn f _ _ h0 h1)
    (auZ.cPo f _ _ h0 h1)
    (auZ.cPn f _ _ h0 h2)
    (auZ.cPo f _ _ h0 h2)
  let e := b4X buE (M.position ∘ M.akA t)
    cdR (M.ek9 t)
  (R.diU e).reindex ((↑) : M.anq f → Plane) Subtype.val_injective
    (M.r0C f t h0 h1 h2) (by
      intro i
      calc
        ((M.r0C f t h0 h1 h2 i : M.anq f) : Plane) =
            dyw (M.position ∘ M.akA t) f i :=
          M.nwn f t h0 h1 h2 i
        _ = e (a6d a b i) :=
          ghp f _ (M.ek9 t)
            h0 h1 h2 i
        _ = (R.diU e).position i := rfl)
noncomputable def bSg (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : Fin 5 → M.anq f :=
  ![M.bmc f (v 0), M.bmc f (v 1), M.bmc f (v 2),
    M.e6V f (v 0) (v 1) (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩)),
    M.e6V f (v 0) (v 2) (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))]
theorem hs7 (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 5) :
    (M.bSg f v h0 h1 h2 i : Plane) = dyw (M.position ∘ v) f i := by
  fin_cases i <;> rfl
noncomputable def eJ0 (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : Fin 5 ↪ M.anq f where
  toFun := M.bSg f v h0 h1 h2
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.hs7 f v h0 h1 h2, M.hs7 f v h0 h1 h2,
      ghp f _ hv h0 h1 h2,
      ghp f _ hv h0 h1 h2] at hpos
    apply e6U
      (auZ.cPn f _ _ h0 h1)
      (auZ.cPo f _ _ h0 h1)
      (auZ.cPn f _ _ h0 h2)
      (auZ.cPo f _ _ h0 h2)
    exact (b4X buE (M.position ∘ v)
      cdR hv).injective hpos
noncomputable def b9y (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) : vE :=
  let a := bSh f (M.position (v 0)) (M.position (v 1))
  let b := bSh f (M.position (v 0)) (M.position (v 2))
  let R := i8s a b
    (auZ.cPn f _ _ h0 h1)
    (auZ.cPo f _ _ h0 h1)
    (auZ.cPn f _ _ h0 h2)
    (auZ.cPo f _ _ h0 h2)
  let e := b4X buE (M.position ∘ v)
    cdR hv
  (R.diU e).reindex ((↑) : M.anq f → Plane) Subtype.val_injective
    (M.eJ0 f v hv h0 h1 h2) (by
      intro i
      calc
        ((M.eJ0 f v hv h0 h1 h2 i : M.anq f) : Plane) =
            dyw (M.position ∘ v) f i := M.hs7 f v h0 h1 h2 i
        _ = e (a6d a b i) :=
          ghp f _ hv h0 h1 h2 i
        _ = (R.diU e).position i := rfl)
theorem nwo (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.b9y f v hv h0 h1 h2).tobzA.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  let a := bSh f (M.position (v 0)) (M.position (v 1))
  let b := bSh f (M.position (v 0)) (M.position (v 2))
  let R := i8s a b
    (auZ.cPn f _ _ h0 h1)
    (auZ.cPo f _ _ h0 h1)
    (auZ.cPn f _ _ h0 h2)
    (auZ.cPo f _ _ h0 h2)
  let e := b4X buE (M.position ∘ v)
    cdR hv
  rw [show M.b9y f v hv h0 h1 h2 =
      (R.diU e).reindex ((↑) : M.anq f → Plane)
        Subtype.val_injective (M.eJ0 f v hv h0 h1 h2) (by
          intro i
          calc
            ((M.eJ0 f v hv h0 h1 h2 i : M.anq f) : Plane) =
                dyw (M.position ∘ v) f i :=
              M.hs7 f v h0 h1 h2 i
            _ = e (a6d a b i) :=
              ghp f _ hv h0 h1 h2 i
            _ = (R.diU e).position i := rfl) by rfl]
  rw [vE.i8q, vE.r0k,
    adFO]
  change e '' convexHull ℝ (Set.range buE) =
    convexHull ℝ (Set.range (M.position ∘ v))
  exact kRb buE (M.position ∘ v)
    cdR hv
noncomputable def dk0 (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) : vE :=
  let N := M.b9y (-f) v hv (by simpa) (by simpa) (by simpa)
  N.reindex ((↑) : M.anq f → Plane) Subtype.val_injective
    (M.i8u f).toEmbedding (fun _ => rfl)
theorem r0D (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) :
    (M.dk0 f v hv h0 h1 h2).tobzA.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.dk0 f v hv h0 h1 h2 =
      (M.b9y (-f) v hv (by simpa) (by simpa) (by simpa)).reindex
        ((↑) : M.anq f → Plane) Subtype.val_injective
        (M.i8u f).toEmbedding (fun _ => rfl) by rfl]
  rw [vE.i8q]
  exact M.nwo (-f) v hv (by simpa) (by simpa) (by simpa)
noncomputable def eoU (p : Fin 3 → Plane) (f : Plane →ᵃ[ℝ] ℝ) : Fin 4 → Plane :=
  ![p 0, p 1, p 2, auZ f (p 0) (p 1)]
theorem kzr (p : Fin 3 → Plane)
    (hp : Qb ℝ p) (_ : 0 < f (p 0)) (_ : f (p 1) < 0)
    (i : Fin 4) :
    eoU p f i =
      b4X buE p cdR hp
        (bRx (bSh f (p 0) (p 1)) i) := by
  let e := b4X buE p
    cdR hp
  fin_cases i
  · simp only [eoU, bRx]
    exact (d4u buE p
      cdR hp 0).symm
  · simp only [eoU, bRx]
    exact (d4u buE p
      cdR hp 1).symm
  · simp only [eoU, bRx]
    exact (d4u buE p
      cdR hp 2).symm
  · simp only [eoU, bRx]
    change auZ f (p 0) (p 1) =
      e (aDL (bSh f (p 0) (p 1)) 0)
    rw [show aDL (bSh f (p 0) (p 1)) 0 =
        AffineMap.lineMap (buE 0) (buE 1)
          (bSh f (p 0) (p 1)) by
      ext j; fin_cases j <;> simp [buE, aDL,
        AffineMap.lineMap_apply_module]]
    exact (nwk buE p
      cdR hp 0 1
        (bSh f (p 0) (p 1))).symm
noncomputable def aq4 (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Fin 4 → M.anq f :=
  ![M.bmc f (v 0), M.bmc f (v 1), M.bmc f (v 2),
    M.e6V f (v 0) (v 1) (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))]
theorem ht7 (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) (i : Fin 4) :
    (M.aq4 f v h0 h1 i : Plane) = eoU (M.position ∘ v) f i := by
  fin_cases i <;> rfl
noncomputable def eJ4 (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Fin 4 ↪ M.anq f where
  toFun := M.aq4 f v h0 h1
  inj' := by
    intro i j hij
    have hpos := congrArg Subtype.val hij
    rw [M.ht7 f v h0 h1, M.ht7 f v h0 h1,
      kzr f _ hv h0 h1,
      kzr f _ hv h0 h1] at hpos
    apply kzo
      (auZ.cPn f _ _ h0 h1)
      (auZ.cPo f _ _ h0 h1)
    exact (b4X buE (M.position ∘ v)
      cdR hv).injective hpos
noncomputable def ce6 (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) : vE :=
  let c := bSh f (M.position (v 0)) (M.position (v 1))
  let R := kzp c
    (auZ.cPn f _ _ h0 h1)
    (auZ.cPo f _ _ h0 h1)
  let e := b4X buE (M.position ∘ v)
    cdR hv
  (R.diU e).reindex ((↑) : M.anq f → Plane) Subtype.val_injective
    (M.eJ4 f v hv h0 h1) (by
      intro i
      calc
        ((M.eJ4 f v hv h0 h1 i : M.anq f) : Plane) =
            eoU (M.position ∘ v) f i := M.ht7 f v h0 h1 i
        _ = e (bRx c i) :=
          kzr f _ hv h0 h1 i
        _ = (R.diU e).position i := rfl)
theorem nwp (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    (M.ce6 f v hv h0 h1).tobzA.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  let c := bSh f (M.position (v 0)) (M.position (v 1))
  let R := kzp c
    (auZ.cPn f _ _ h0 h1)
    (auZ.cPo f _ _ h0 h1)
  let e := b4X buE (M.position ∘ v)
    cdR hv
  rw [show M.ce6 f v hv h0 h1 =
      (R.diU e).reindex ((↑) : M.anq f → Plane)
        Subtype.val_injective (M.eJ4 f v hv h0 h1) (by
          intro i
          calc
            ((M.eJ4 f v hv h0 h1 i : M.anq f) : Plane) =
                eoU (M.position ∘ v) f i := M.ht7 f v h0 h1 i
            _ = e (bRx c i) :=
              kzr f _ hv h0 h1 i
            _ = (R.diU e).position i := rfl) by rfl]
  rw [vE.i8q, vE.r0k,
    adFS]
  change e '' convexHull ℝ (Set.range buE) =
    convexHull ℝ (Set.range (M.position ∘ v))
  exact kRb buE (M.position ∘ v)
    cdR hv
noncomputable def dk1 (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) : vE :=
  let N := M.ce6 (-f) v hv (by simpa) (by simpa)
  N.reindex ((↑) : M.anq f → Plane) Subtype.val_injective
    (M.i8u f).toEmbedding (fun _ => rfl)
theorem r0E (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1))) :
    (M.dk1 f v hv h0 h1).tobzA.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.dk1 f v hv h0 h1 =
      (M.ce6 (-f) v hv (by simpa) (by simpa)).reindex
        ((↑) : M.anq f → Plane) Subtype.val_injective
        (M.i8u f).toEmbedding (fun _ => rfl) by rfl]
  rw [vE.i8q]
  exact M.nwp (-f) v hv (by simpa) (by simpa)
theorem crJ (t : M.Triangle) (σ : Equiv.Perm (Fin 3)) :
    Qb ℝ (M.position ∘ M.akA t ∘ σ) := by
  exact (M.ek9 t).comp_embedding σ.toEmbedding
theorem d4z (t : M.Triangle) (σ : Equiv.Perm (Fin 3)) :
    Set.range (M.position ∘ M.akA t ∘ σ) =
      M.position '' (t.1 : Set M.Vertex) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨M.akA t (σ i), ?_, rfl⟩
    have hmem : M.akA t (σ i) ∈ Set.range (M.akA t) :=
      Set.mem_range_self (σ i)
    rw [M.b0h t] at hmem
    exact hmem
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Set.range (M.akA t) := by
      rw [M.b0h t]
      exact hv
    obtain ⟨j, rfl⟩ := hv'
    exact ⟨σ.symm j, by simp⟩
structure gpB (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  positive : 0 < f (M.position (M.akA t (perm 0)))
  dNQ : f (M.position (M.akA t (perm 1))) < 0
  eoS : f (M.position (M.akA t (perm 2))) < 0
structure gpC (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  negative : f (M.position (M.akA t (perm 0))) < 0
  cY0 : 0 < f (M.position (M.akA t (perm 1)))
  dkZ : 0 < f (M.position (M.akA t (perm 2)))
structure gpD (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  positive : 0 < f (M.position (M.akA t (perm 0)))
  negative : f (M.position (M.akA t (perm 1))) < 0
  zero : f (M.position (M.akA t (perm 2))) = 0
structure gpE (t : M.Triangle) where
  perm : Equiv.Perm (Fin 3)
  negative : f (M.position (M.akA t (perm 0))) < 0
  positive : 0 < f (M.position (M.akA t (perm 1)))
  zero : f (M.position (M.akA t (perm 2))) = 0
noncomputable def nwq (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v)) : Fin 3 ↪ M.anq f where
  toFun i := M.bmc f (v i)
  inj' := by
    intro i j hij
    apply hv.injective
    exact congrArg Subtype.val hij
noncomputable def c8w (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v)) : vE :=
  (vE.single (M.position ∘ v) hv).reindex
    ((↑) : M.anq f → Plane) Subtype.val_injective
      (M.nwq f v hv) (fun _ => rfl)
theorem r0F (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v)) :
    (M.c8w f v hv).tobzA.support =
      convexHull ℝ (Set.range (M.position ∘ v)) := by
  rw [show M.c8w f v hv =
      (vE.single (M.position ∘ v) hv).reindex
        ((↑) : M.anq f → Plane) Subtype.val_injective
          (M.nwq f v hv) (fun _ => rfl) by rfl]
  rw [vE.i8q, vE.bH4]
noncomputable def b9w (t : M.Triangle) : vE := by
  classical
  exact if hp : Nonempty (M.gpB f t) then
    let o := Classical.choice hp
    M.b9y f (M.akA t ∘ o.perm)
      (M.crJ t o.perm)
      o.positive o.dNQ o.eoS
  else if hn : Nonempty (M.gpC f t) then
    let o := Classical.choice hn
    M.dk0 f (M.akA t ∘ o.perm)
      (M.crJ t o.perm)
      o.negative o.cY0 o.dkZ
  else if hep : Nonempty (M.gpD f t) then
    let o := Classical.choice hep
    M.ce6 f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) o.positive o.negative
  else if hen : Nonempty (M.gpE f t) then
    let o := Classical.choice hen
    M.dk1 f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) o.negative o.positive
  else
    M.c8w f (M.akA t) (M.ek9 t)
theorem n5V (t : M.Triangle) :
    (M.b9w f t).tobzA.support =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  classical
  unfold b9w
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.nwo]
    exact congrArg (convexHull ℝ) (M.d4z t o.perm)
  · let o := Classical.choice hn
    rw [M.r0D]
    exact congrArg (convexHull ℝ) (M.d4z t o.perm)
  · let o := Classical.choice hep
    rw [M.nwp]
    exact congrArg (convexHull ℝ) (M.d4z t o.perm)
  · let o := Classical.choice hen
    rw [M.r0E]
    exact congrArg (convexHull ℝ) (M.d4z t o.perm)
  · rw [M.r0F]
    congr 1
    rw [Set.range_comp, M.b0h t]
def aFJ (N : vE) (f : Plane →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ∈ N.triangles,
    (∀ v ∈ s, 0 ≤ f (N.position v)) ∨ (∀ v ∈ s, f (N.position v) ≤ 0)
theorem ela (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 5) :
    f (M.bSg f v h0 h1 h2 i : Plane) =
      ![f (M.position (v 0)), f (M.position (v 1)), f (M.position (v 2)), 0, 0] i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact M.g2d f (v 0) (v 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))
  · exact M.g2d f (v 0) (v 2)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h2⟩))
theorem fAh (v : Fin 3 → M.Vertex)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (hzero : f (M.position (v 2)) = 0) (i : Fin 4) :
    f (M.aq4 f v h0 h1 i : Plane) =
      ![f (M.position (v 0)), f (M.position (v 1)), 0, 0] i := by
  fin_cases i
  · rfl
  · rfl
  · exact hzero
  · exact M.g2d f (v 0) (v 1)
      (mul_neg_iff.mpr (Or.inl ⟨h0, h1⟩))
def ghq (T : Finset (Finset (M.anq f))) : Prop :=
  ∀ s ∈ T,
    (∀ x ∈ s, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ s, f (x : Plane) ≤ 0)
theorem adFX (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    M.ghq f
      (ek7.image fun t =>
        t.map (M.eJ0 f v hv h0 h1 h2)) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr' : r = {0, 3, 4} ∨ r = {1, 2, 3} ∨ r = {2, 3, 4} := by
    simpa only [ek7, Finset.mem_insert, Finset.mem_singleton] using hr
  rcases hr' with rfl | rfl | rfl
  · left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0.le
    · change 0 ≤ f (M.bSg f v h0 h1 h2 3 : Plane)
      rw [M.ela f v h0 h1 h2]
      change 0 ≤ (0 : ℝ)
      norm_num
    · change 0 ≤ f (M.bSg f v h0 h1 h2 4 : Plane)
      rw [M.ela f v h0 h1 h2]
      change 0 ≤ (0 : ℝ)
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1.le
    · exact h2.le
    · change f (M.bSg f v h0 h1 h2 3 : Plane) ≤ 0
      rw [M.ela f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h2.le
    · change f (M.bSg f v h0 h1 h2 3 : Plane) ≤ 0
      rw [M.ela f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
    · change f (M.bSg f v h0 h1 h2 4 : Plane) ≤ 0
      rw [M.ela f v h0 h1 h2]
      change (0 : ℝ) ≤ 0
      norm_num
theorem adFY (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (hzero : f (M.position (v 2)) = 0) :
    M.ghq f
      (ek8.image fun t =>
        t.map (M.eJ4 f v hv h0 h1)) := by
  intro s hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr' : r = {0, 2, 3} ∨ r = {1, 2, 3} := by
    simpa only [ek8, Finset.mem_insert,
      Finset.mem_singleton, or_false] using hr
  rcases hr' with rfl | rfl
  · left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h0.le
    · change 0 ≤ f (M.aq4 f v h0 h1 2 : Plane)
      rw [M.fAh f v h0 h1 hzero]
      change 0 ≤ (0 : ℝ)
      norm_num
    · change 0 ≤ f (M.aq4 f v h0 h1 3 : Plane)
      rw [M.fAh f v h0 h1 hzero]
      change 0 ≤ (0 : ℝ)
      norm_num
  · right
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h1.le
    · change f (M.aq4 f v h0 h1 2 : Plane) ≤ 0
      rw [M.fAh f v h0 h1 hzero]
      change (0 : ℝ) ≤ 0
      norm_num
    · change f (M.aq4 f v h0 h1 3 : Plane) ≤ 0
      rw [M.fAh f v h0 h1 hzero]
      change (0 : ℝ) ≤ 0
      norm_num
def fbF {V : Type*} [Qs V] (z : Fin 5 → V) :
    Finset (Finset V) :=
  {{z 0, z 3, z 4}, {z 1, z 2, z 3}, {z 2, z 3, z 4}}
def fbH {V : Type*} [Qs V] (z : Fin 4 → V) :
    Finset (Finset V) :=
  {{z 0, z 2, z 3}, {z 1, z 2, z 3}}
theorem jma {V : Type*} [Qs V]
    (z : Fin 5 → V) {s : Finset V} (hs : s ∈ fbF z)
    {x : V} (hx : x ∈ s) : ∃ i, x = z i := by
  simp only [fbF, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
theorem jmb {V : Type*} [Qs V]
    (z : Fin 4 → V) {s : Finset V} (hs : s ∈ fbH z)
    {x : V} (hx : x ∈ s) : ∃ i, x = z i := by
  simp only [fbH, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
theorem fGi (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    (M.b9y f v hv h0 h1 h2).triangles =
      fbF (M.bSg f v h0 h1 h2) := by
  ext s
  simp [b9y, fbF, i8s,
    ek7, vE.reindex, vE.diU,
    eJ0]
theorem fGj (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    (M.ce6 f v hv h0 h1).triangles =
      fbH (M.aq4 f v h0 h1) := by
  simp [ce6, fbH, kzp,
    ek8, vE.reindex, vE.diU,
    eJ4]
theorem adFZ (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : 0 < f (M.position (v 2))) :
    M.ghq f
      (M.dk0 f v hv h0 h1 h2).triangles := by
  intro s hs
  unfold dk0 at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hm := M.adFX (-f) v hv (by simpa) (by simpa) (by simpa) r
  have hr' : r ∈ ek7.image (fun t ↦
      t.map (M.eJ0 (-f) v hv (by simpa) (by simpa) (by simpa))) := hr
  rcases hm hr' with hm | hm
  · right
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f ((M.b9y (-f) v hv (by simpa) (by simpa) (by simpa)).position y) ≤ 0
    simpa only [b9y, vE.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonneg] using hm y hy
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ f ((M.b9y (-f) v hv (by simpa) (by simpa) (by simpa)).position y)
    simpa only [b9y, vE.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonpos] using hm y hy
theorem adF0 (v : Fin 3 → M.Vertex)
    (hv : Qb ℝ (M.position ∘ v))
    (h0 : f (M.position (v 0)) < 0) (h1 : 0 < f (M.position (v 1)))
    (h2 : f (M.position (v 2)) = 0) :
    M.ghq f
      (M.dk1 f v hv h0 h1).triangles := by
  intro s hs
  unfold dk1 at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hm := M.adFY (-f) v hv (by simpa) (by simpa) (by simpa) r
  have hr' : r ∈ ek8.image (fun t ↦
      t.map (M.eJ4 (-f) v hv (by simpa) (by simpa))) := hr
  rcases hm hr' with hm | hm
  · right
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f ((M.ce6 (-f) v hv (by simpa) (by simpa)).position y) ≤ 0
    simpa only [ce6, vE.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonneg] using hm y hy
  · left
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 ≤ f ((M.ce6 (-f) v hv (by simpa) (by simpa)).position y)
    simpa only [ce6, vE.reindex, AffineMap.coe_neg, Pi.neg_apply,
      neg_nonpos] using hm y hy
theorem adF1 (z : Fin 5 → M.anq f)
    (h0 : 0 ≤ f (z 0 : Plane)) (h1 : f (z 1 : Plane) ≤ 0)
    (h2 : f (z 2 : Plane) ≤ 0) (h3 : f (z 3 : Plane) = 0)
    (h4 : f (z 4 : Plane) = 0) :
    M.ghq f (fbF z) := by
  intro s hs
  simp only [fbF, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
theorem adF2 (z : Fin 4 → M.anq f)
    (h0 : 0 ≤ f (z 0 : Plane)) (h1 : f (z 1 : Plane) ≤ 0)
    (h2 : f (z 2 : Plane) = 0) (h3 : f (z 3 : Plane) = 0) :
    M.ghq f (fbH z) := by
  intro s hs
  simp only [fbH, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · left
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · right
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
private theorem adF3 {a b c : ℝ}
    (hab : 0 ≤ a * b) (hac : 0 ≤ a * c) (hbc : 0 ≤ b * c) :
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ c
      · exact Or.inl ⟨ha, hb, hc⟩
      · have hc' : c < 0 := lt_of_not_ge hc
        have ha0 : a = 0 := by nlinarith [hac]
        have hb0 : b = 0 := by nlinarith [hbc]
        exact Or.inr ⟨ha0.le, hb0.le, hc'.le⟩
    · have hb' : b < 0 := lt_of_not_ge hb
      have ha0 : a = 0 := by nlinarith [hab]
      have hc : c ≤ 0 := by
        by_contra hc
        have hc' : 0 < c := lt_of_not_ge hc
        nlinarith [hbc]
      exact Or.inr ⟨ha0.le, hb'.le, hc⟩
  · have ha' : a < 0 := lt_of_not_ge ha
    have hb : b ≤ 0 := by
      by_contra hb
      have hb' : 0 < b := lt_of_not_ge hb
      nlinarith [hab]
    have hc : c ≤ 0 := by
      by_contra hc
      have hc' : 0 < c := lt_of_not_ge hc
      nlinarith [hac]
    exact Or.inr ⟨ha'.le, hb, hc⟩
noncomputable def adF4 (t : M.Triangle) (i : Fin 3) : M.anq f :=
  M.bmc f (M.akA t i)
@[simp] theorem afEG (t : M.Triangle) (i : Fin 3) :
    (M.adF4 f t i : Plane) = M.position (M.akA t i) := rfl
private theorem adF5 (t : M.Triangle)
    (hp : ¬ Nonempty (M.gpB f t))
    (hn : ¬ Nonempty (M.gpC f t))
    (hep : ¬ Nonempty (M.gpD f t))
    (hen : ¬ Nonempty (M.gpE f t)) :
    0 ≤ f (M.position (M.akA t 0)) * f (M.position (M.akA t 1)) ∧
    0 ≤ f (M.position (M.akA t 0)) * f (M.position (M.akA t 2)) ∧
    0 ≤ f (M.position (M.akA t 1)) * f (M.position (M.akA t 2)) := by
  let a := f (M.position (M.akA t 0))
  let b := f (M.position (M.akA t 1))
  let c := f (M.position (M.akA t 2))
  have h01 : ¬ a * b < 0 := by
    intro hab
    rcases mul_neg_iff.mp hab with hab | hab
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · apply hp
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hep
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hn
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hab.2
        · simpa [a, Equiv.swap_apply_def] using hab.1
        · simpa [c, Equiv.swap_apply_def] using hc
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · apply hp
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hab.2
        · simpa [a, Equiv.swap_apply_def] using hab.1
        · simpa [c, Equiv.swap_apply_def] using hc
      · apply hen
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
      · apply hn
        exact ⟨⟨Equiv.refl _, hab.1, hab.2, hc⟩⟩
  have h02 : ¬ a * c < 0 := by
    intro hac
    rcases mul_neg_iff.mp hac with hac | hac
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · apply hp
        exact ⟨⟨Equiv.refl _, hac.1, hb, hac.2⟩⟩
      · apply hep
        refine ⟨⟨Equiv.swap 1 2, ?_, ?_, ?_⟩⟩
        · simpa [a, Equiv.swap_apply_def] using hac.1
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
      · apply hn
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
        · simpa [a, Equiv.swap_apply_def] using hac.1
    · rcases lt_trichotomy b 0 with hb | hb | hb
      · apply hp
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
        · simpa [a, Equiv.swap_apply_def] using hac.1
      · apply hen
        refine ⟨⟨Equiv.swap 1 2, ?_, ?_, ?_⟩⟩
        · simpa [a, Equiv.swap_apply_def] using hac.1
        · simpa [c, Equiv.swap_apply_def] using hac.2
        · simpa [b, Equiv.swap_apply_def] using hb
      · apply hn
        exact ⟨⟨Equiv.refl _, hac.1, hb, hac.2⟩⟩
  have h12 : ¬ b * c < 0 := by
    intro hbc
    rcases mul_neg_iff.mp hbc with hbc | hbc
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · apply hp
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
        · simpa [c, Equiv.swap_apply_def] using hbc.2
      · apply hen
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hn
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
    · rcases lt_trichotomy a 0 with ha | ha | ha
      · apply hp
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hep
        refine ⟨⟨Equiv.swap 0 2, ?_, ?_, ?_⟩⟩
        · simpa [c, Equiv.swap_apply_def] using hbc.2
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
      · apply hn
        refine ⟨⟨Equiv.swap 0 1, ?_, ?_, ?_⟩⟩
        · simpa [b, Equiv.swap_apply_def] using hbc.1
        · simpa [a, Equiv.swap_apply_def] using ha
        · simpa [c, Equiv.swap_apply_def] using hbc.2
  exact ⟨not_lt.mp h01, not_lt.mp h02, not_lt.mp h12⟩
noncomputable def bme (t : M.Triangle) :
    Finset (Finset (M.anq f)) := by
  classical
  exact if hp : Nonempty (M.gpB f t) then
    let o := Classical.choice hp
    (M.b9y f (M.akA t ∘ o.perm)
      (M.crJ t o.perm)
      o.positive o.dNQ o.eoS).triangles
  else if hn : Nonempty (M.gpC f t) then
    let o := Classical.choice hn
    (M.dk0 f (M.akA t ∘ o.perm)
      (M.crJ t o.perm)
      o.negative o.cY0 o.dkZ).triangles
  else if hep : Nonempty (M.gpD f t) then
    let o := Classical.choice hep
    (M.ce6 f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) o.positive o.negative).triangles
  else if hen : Nonempty (M.gpE f t) then
    let o := Classical.choice hen
    (M.dk1 f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) o.negative o.positive).triangles
  else
    (M.c8w f (M.akA t)
      (M.ek9 t)).triangles
theorem adF6 (t : M.Triangle)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t) : s.card = 3 := by
  classical
  unfold bme at hs
  split_ifs at hs with hp hn hep hen
  · exact (M.b9y f _ _ _ _ _).bkc s hs
  · exact (M.dk0 f _ _ _ _ _).bkc s hs
  · exact (M.ce6 f _ _ _ _).bkc s hs
  · exact (M.dk1 f _ _ _ _).bkc s hs
  · exact (M.c8w f _ _).bkc s hs
theorem adF7 (t : M.Triangle)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t) :
    Qb ℝ fun v : s => (v.1 : Plane) := by
  classical
  unfold bme at hs
  split_ifs at hs with hp hn hep hen
  · exact (M.b9y f _ _ _ _ _).bRu s hs
  · exact (M.dk0 f _ _ _ _ _).bRu s hs
  · exact (M.ce6 f _ _ _ _).bRu s hs
  · exact (M.dk1 f _ _ _ _).bRu s hs
  · exact (M.c8w f _ _).bRu s hs
theorem r0G (t : M.Triangle) :
    M.ghq f (M.bme f t) := by
  classical
  unfold bme
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.fGi]
    apply M.adF1
    · simpa [o, bSg, Function.comp_apply] using o.positive.le
    · simpa [o, bSg, Function.comp_apply] using o.dNQ.le
    · simpa [o, bSg, Function.comp_apply] using o.eoS.le
    · rw [M.ela]
      simp
    · rw [M.ela]
      simp
  · let o := Classical.choice hn
    exact M.adFZ f _ _
      o.negative o.cY0 o.dkZ
  · let o := Classical.choice hep
    rw [M.fGj]
    apply M.adF2
    · simpa [o, aq4, Function.comp_apply] using o.positive.le
    · simpa [o, aq4, Function.comp_apply] using o.negative.le
    · rw [M.fAh f _ o.positive o.negative o.zero]
      rfl
    · rw [M.fAh f _ o.positive o.negative o.zero]
      rfl
  · let o := Classical.choice hen
    exact M.adF0 f _ _ o.negative o.positive o.zero
  · have hpair := adF5 M f t hp hn hep hen
    have hsign := adF3 hpair.1 hpair.2.1 hpair.2.2
    intro s hs
    unfold c8w at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have hr : r = Finset.univ := Finset.mem_singleton.mp hr
    subst r
    rcases hsign with h | h
    · left
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      fin_cases i
      · change 0 ≤ f (M.position (M.akA t 0)); exact h.1
      · change 0 ≤ f (M.position (M.akA t 1)); exact h.2.1
      · change 0 ≤ f (M.position (M.akA t 2)); exact h.2.2
    · right
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
      fin_cases i
      · change f (M.position (M.akA t 0)) ≤ 0; exact h.1
      · change f (M.position (M.akA t 1)) ≤ 0; exact h.2.1
      · change f (M.position (M.akA t 2)) ≤ 0; exact h.2.2
theorem adF8 (t : M.Triangle)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    {x : M.anq f} (hx : x ∈ s) :
    (∃ v ∈ t.1, (x : Plane) = M.position v) ∨ f (x : Plane) = 0 := by
  classical
  unfold bme at hs
  split_ifs at hs with hp hn hep hen
  · let o := Classical.choice hp
    rw [M.fGi] at hs
    obtain ⟨i, rfl⟩ := jma _ hs hx
    fin_cases i
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · right
      rw [M.ela]
      rfl
    · right
      rw [M.ela]
      rfl
  · let o := Classical.choice hn
    unfold dk0 at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.fGi] at hr
    obtain ⟨i, rfl⟩ := jma _ hr hy
    fin_cases i
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · right
      change f (M.bSg (-f) (M.akA t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.cY0)
        (by simpa using o.dkZ) 3 : Plane) = 0
      have h := M.ela (-f) (M.akA t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.cY0)
        (by simpa using o.dkZ) 3
      simpa using h
    · right
      change f (M.bSg (-f) (M.akA t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.cY0)
        (by simpa using o.dkZ) 4 : Plane) = 0
      have h := M.ela (-f) (M.akA t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.cY0)
        (by simpa using o.dkZ) 4
      simpa using h
  · let o := Classical.choice hep
    rw [M.fGj] at hs
    obtain ⟨i, rfl⟩ := jmb _ hs hx
    fin_cases i
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · right
      rw [M.fAh f _ o.positive o.negative o.zero]
      rfl
  · let o := Classical.choice hen
    unfold dk1 at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [M.fGj] at hr
    obtain ⟨i, rfl⟩ := jmb _ hr hy
    fin_cases i
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · left; exact ⟨_, M.bbU t _, rfl⟩
    · right
      change f (M.aq4 (-f) (M.akA t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive) 3 : Plane) = 0
      have h := M.fAh (-f) (M.akA t ∘ o.perm)
        (by simpa using o.negative) (by simpa using o.positive) (by simpa using o.zero) 3
      simpa using h
  · unfold c8w at hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have hr : r = Finset.univ := Finset.mem_singleton.mp hr
    subst r
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    left
    exact ⟨_, M.bbU t i, rfl⟩
theorem jl0 (t : M.Triangle) :
    (⋃ s ∈ M.bme f t,
      convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f)))) =
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  classical
  unfold bme
  split_ifs with hp hn hep hen
  · let o := Classical.choice hp
    dsimp only [Function.comp_apply]
    have h := M.nwo f (M.akA t ∘ o.perm)
      (M.crJ t o.perm)
      o.positive o.dNQ o.eoS
    rw [(M.b9y f (M.akA t ∘ o.perm) _
      o.positive o.dNQ o.eoS).toPlaneComplex_support] at h
    rw [M.d4z t o.perm] at h
    exact h
  · let o := Classical.choice hn
    dsimp only [Function.comp_apply]
    have h := M.r0D f (M.akA t ∘ o.perm)
      (M.crJ t o.perm)
      o.negative o.cY0 o.dkZ
    rw [(M.dk0 f (M.akA t ∘ o.perm) _
      o.negative o.cY0 o.dkZ).toPlaneComplex_support] at h
    rw [M.d4z t o.perm] at h
    exact h
  · let o := Classical.choice hep
    dsimp only [Function.comp_apply]
    have h := M.nwp f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) o.positive o.negative
    rw [(M.ce6 f (M.akA t ∘ o.perm) _
      o.positive o.negative).toPlaneComplex_support] at h
    rw [M.d4z t o.perm] at h
    exact h
  · let o := Classical.choice hen
    dsimp only [Function.comp_apply]
    have h := M.r0E f (M.akA t ∘ o.perm)
      (M.crJ t o.perm) o.negative o.positive
    rw [(M.dk1 f (M.akA t ∘ o.perm) _
      o.negative o.positive).toPlaneComplex_support] at h
    rw [M.d4z t o.perm] at h
    exact h
  · simp only [c8w, vE.reindex, vE.single,
      nwq]
    have h := M.r0F f (M.akA t)
      (M.ek9 t)
    rw [(M.c8w f (M.akA t) _).toPlaneComplex_support] at h
    rw [Set.range_comp, M.b0h t] at h
    exact h
theorem adF9 (t : M.Triangle)
    {s u : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    (hu : u ∈ M.bme f t) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (u : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((s ∩ u : Finset (M.anq f)) : Set (M.anq f))) := by
  classical
  unfold bme at hs hu
  split_ifs at hs hu with hp hn hep hen
  · exact (M.b9y f _ _ _ _ _).b0j s hs u hu
  · exact (M.dk0 f _ _ _ _ _).b0j s hs u hu
  · exact (M.ce6 f _ _ _ _).b0j s hs u hu
  · exact (M.dk1 f _ _ _ _).b0j s hs u hu
  · exact (M.c8w f _ _).b0j s hs u hu
theorem d4x (t : M.Triangle)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ⊆
      convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  rw [← M.jl0 f t]
  exact Set.subset_iUnion_of_subset s
    (Set.subset_iUnion_of_subset hs subset_rfl)
theorem eFB (t : M.Triangle)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    {v : M.anq f} (hv : v ∈ s) :
    (v : Plane) ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) := by
  apply M.d4x f t hs
  exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
noncomputable def cqn (t : M.Triangle) (k : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  (a9Z (M.position ∘ M.akA t)
    (M.ek9 t)).coord k
@[simp] theorem ghr (t : M.Triangle) (k i : Fin 3) :
    M.cqn t k (M.position (M.akA t i)) = if k = i then 1 else 0 := by
  exact AffineBasis.coord_apply _ _ _
noncomputable def bZi (t : M.Triangle) (k : Fin 3) : Finset Plane :=
  (Finset.univ.erase k).image (M.position ∘ M.akA t)
theorem adGa (t : M.Triangle) (k : Fin 3)
    {x : Plane} (hx : x ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex))) :
    0 ≤ M.cqn t k x := by
  have hrange : Set.range (M.position ∘ M.akA t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.b0h t]
  rw [← hrange] at hx
  apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage (M.cqn t k)) hx
  rintro x ⟨i, rfl⟩
  change 0 ≤ M.cqn t k (M.position (M.akA t i))
  rw [M.ghr]
  split_ifs <;> norm_num
theorem kzs (t : M.Triangle) (k : Fin 3) :
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩
        {x | M.cqn t k x = 0} =
      convexHull ℝ ((M.bZi t k : Finset Plane) : Set Plane) := by
  let p : Fin 3 → Plane := M.position ∘ M.akA t
  have hp : Function.Injective p :=
    M.be9.comp (M.r0z t)
  have hrange : M.position '' (t.1 : Set M.Vertex) =
      ((Finset.univ.image p : Finset Plane) : Set Plane) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      M.b0h t]
  rw [hrange]
  rw [fbE]
  · apply congrArg (convexHull ℝ)
    ext x
    change x ∈ (Finset.univ.image p).filter (fun x ↦ M.cqn t k x = 0) ↔
      x ∈ M.bZi t k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      bZi, Finset.mem_erase]
    constructor
    · rintro ⟨⟨i, hix⟩, hi⟩
      refine ⟨i, ⟨?_, trivial⟩, hix⟩
      intro hki
      subst i
      have hzero : M.cqn t k (M.position (M.akA t k)) = 0 := by
        change M.cqn t k (p k) = 0
        rw [hix]
        exact hi
      rw [M.ghr] at hzero
      norm_num at hzero
    · rintro ⟨i, ⟨hik, -⟩, hix⟩
      refine ⟨⟨i, hix⟩, ?_⟩
      rw [← hix]
      change M.cqn t k (M.position (M.akA t i)) = 0
      rw [M.ghr]
      simp [Ne.symm hik]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ M.cqn t k (M.position (M.akA t i))
    rw [M.ghr]
    split_ifs <;> norm_num
noncomputable def d1k (t : M.Triangle) (k : Fin 3)
    (s : Finset (M.anq f)) : Finset (M.anq f) :=
  s.filter fun v => M.cqn t k (v : Plane) = 0
theorem r0H (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ∩
        convexHull ℝ ((M.bZi t k : Finset Plane) : Set Plane) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        (M.d1k f t k s : Set (M.anq f))) := by
  classical
  let A := convexHull ℝ
    (((↑) : M.anq f → Plane) '' (s : Set (M.anq f)))
  let P := convexHull ℝ (M.position '' (t.1 : Set M.Vertex))
  let Z : Set Plane := {x | M.cqn t k x = 0}
  have hAP : A ⊆ P := M.d4x f t hs
  have u6 : P ∩ Z =
      convexHull ℝ ((M.bZi t k : Finset Plane) : Set Plane) :=
    M.kzs t k
  rw [← u6]
  have hinter : A ∩ (P ∩ Z) = A ∩ Z := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hx.2.2⟩
    · exact fun hx => ⟨hx.1, hAP hx.1, hx.2⟩
  rw [hinter]
  dsimp only [A]
  simp only [← Finset.coe_image]
  rw [fbE]
  · apply congrArg (convexHull ℝ)
    ext x
    change x ∈ (s.image ((↑) : M.anq f → Plane)).filter
        (fun x ↦ M.cqn t k x = 0) ↔
      x ∈ (M.d1k f t k s).image ((↑) : M.anq f → Plane)
    simp only [Finset.mem_filter, Finset.mem_image, d1k]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact ⟨v, ⟨hv, hz⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv.1, rfl⟩, hv.2⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact M.adGa t k
      (M.eFB f t hs hv)
theorem kzt (t : M.Triangle) {e : Finset M.Vertex}
    (het : e ⊆ t.1) (bgi : e.card = 2) :
    ∃ k : Fin 3, M.bZi t k = e.image M.position := by
  have hne : e ≠ t.1 := by
    intro h
    have hc := bgi
    rw [h, M.bkc t.1 t.2] at hc
    omega
  have hss : e ⊂ t.1 := Finset.ssubset_iff_subset_ne.mpr ⟨het, hne⟩
  obtain ⟨w, hwt, hwe⟩ := Finset.exists_of_ssubset hss
  have adGb : w ∈ Set.range (M.akA t) := by
    rw [M.b0h t]
    exact hwt
  obtain ⟨k, hwk⟩ := adGb
  have bM5 : t.1.erase w = e := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact Finset.mem_erase.mpr ⟨fun hvw => hwe (hvw ▸ hv), het hv⟩
    · rw [Finset.card_erase_of_mem hwt, M.bkc t.1 t.2, bgi]
  refine ⟨k, ?_⟩
  apply Finset.ext
  intro x
  simp only [bZi, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨i, hik, rfl⟩
    refine ⟨M.akA t i, ?_, rfl⟩
    rw [← bM5]
    exact Finset.mem_erase.mpr ⟨fun hiw => hik (M.r0z t
      (hiw.trans hwk.symm)), M.bbU t i⟩
  · rintro ⟨v, hve, rfl⟩
    have hvt : v ∈ t.1 := het hve
    have e4P : v ∈ Set.range (M.akA t) := by
      rw [M.b0h t]
      exact hvt
    obtain ⟨i, rfl⟩ := e4P
    refine ⟨i, ?_, rfl⟩
    intro hik
    subst i
    apply hwe
    simpa [hwk] using hve
theorem adGc
    {g : Plane →ᵃ[ℝ] ℝ} {p q x : Plane}
    (hprod : 0 ≤ g p * g q) (b0i : ¬ (g p = 0 ∧ g q = 0))
    (hx : x ∈ segment ℝ p q) (hzero : g x = 0) : x = p ∨ x = q := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [g.apply_lineMap, AffineMap.lineMap_apply_module] at hzero
  simp only [smul_eq_mul] at hzero
  by_cases hp : g p = 0
  · have hq : g q ≠ 0 := fun hq => b0i ⟨hp, hq⟩
    have ht0 : t = 0 := by
      rw [hp] at hzero
      apply (mul_eq_zero.mp (by linarith : t * g q = 0)).resolve_right hq
    left
    simp [ht0, AffineMap.lineMap_apply_module]
  · by_cases hq : g q = 0
    · have ht1 : t = 1 := by
        rw [hq] at hzero
        have : (1 - t) * g p = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hp
        linarith
      right
      simp [ht1, AffineMap.lineMap_apply_module]
    · have hpos : 0 < g p * g q := lt_of_le_of_ne hprod (mul_ne_zero hp hq).symm
      rcases mul_pos_iff.mp hpos with hsign | hsign
      · have ht0 := ht.1
        have ht1 := ht.2
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hsign.1.le,
          mul_nonneg ht0 hsign.2.le]
      · have ht0 := ht.1
        have ht1 := ht.2
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (neg_nonneg.mpr hsign.1.le),
          mul_nonneg ht0 (neg_nonneg.mpr hsign.2.le)]
theorem nwr {p q : Plane} (hpq : p ≠ q)
    {s : Set Plane} (hs : s ⊆ {p, q}) :
    Qb ℝ ((↑) : s → Plane) := by
  have h := (affineIndependent_of_ne (k := ℝ) hpq).range
  apply h.mono
  simpa [Set.pair_comm] using hs
theorem adGd (t : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex} (u6 : M.bZi t k = e.image M.position)
    {v : M.Vertex} (hvt : v ∈ t.1)
    (hzero : M.cqn t k (M.position v) = 0) : v ∈ e := by
  have e4P : v ∈ Set.range (M.akA t) := by
    rw [M.b0h t]
    exact hvt
  obtain ⟨i, rfl⟩ := e4P
  have hik : k ≠ i := by
    intro hki
    subst i
    rw [M.ghr] at hzero
    norm_num at hzero
  have hp : M.position (M.akA t i) ∈ M.bZi t k := by
    unfold bZi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ _⟩, rfl⟩
  rw [u6] at hp
  obtain ⟨w, hwe, hw⟩ := Finset.mem_image.mp hp
  exact M.be9 hw |>.symm ▸ hwe
theorem r0I (t : M.Triangle) (k : Fin 3)
    {e : Finset M.Vertex} (u6 : M.bZi t k = e.image M.position)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    {x : M.anq f} (hx : x ∈ M.d1k f t k s) :
    (∃ v ∈ e, (x : Plane) = M.position v) ∨ f (x : Plane) = 0 := by
  have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
  have beQ : M.cqn t k (x : Plane) = 0 := (Finset.mem_filter.mp hx).2
  rcases M.adF8 f t hs hxs with hold | hzero
  · obtain ⟨v, hvt, hxv⟩ := hold
    left
    refine ⟨v, M.adGd t k u6 hvt ?_, hxv⟩
    rw [← hxv]
    exact beQ
  · exact Or.inr hzero
theorem r0J (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    {x : M.anq f} (hx : x ∈ M.d1k f t k s) :
    (x : Plane) ∈ convexHull ℝ ((M.bZi t k : Finset Plane) : Set Plane) := by
  rw [← M.kzs t k]
  exact ⟨M.eFB f t hs (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hx).2⟩
theorem kzu (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (hab : a ≠ b)
    (u6 : M.bZi t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    (ha : 0 < f (M.position a)) (hb : f (M.position b) < 0)
    {x : M.anq f} (hx : x ∈ M.d1k f t k s) :
    x = M.bmc f a ∨ x = M.bmc f b ∨
      x = M.e6V f a b (mul_neg_of_pos_of_neg ha hb) := by
  rcases M.r0I f t k u6 hs hx with hold | hzero
  · obtain ⟨v, hv, hxv⟩ := hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Subtype.ext hxv)
    · exact Or.inr (Or.inl (Subtype.ext hxv))
  · right; right
    apply Subtype.ext
    apply auZ.adFU f (M.position a) (M.position b)
      ha hb
    · have biI := M.r0J f t k hs hx
      rw [u6] at biI
      simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_singleton] at biI
      rwa [convexHull_pair] at biI
    · exact hzero
theorem r0K (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (hab : a ≠ b)
    (u6 : M.bZi t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    (hprod : 0 ≤ f (M.position a) * f (M.position b))
    (b0i : ¬ (f (M.position a) = 0 ∧ f (M.position b) = 0))
    {x : M.anq f} (hx : x ∈ M.d1k f t k s) :
    x = M.bmc f a ∨ x = M.bmc f b := by
  rcases M.r0I f t k u6 hs hx with hold | hzero
  · obtain ⟨v, hv, hxv⟩ := hold
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl (Subtype.ext hxv)
    · exact Or.inr (Subtype.ext hxv)
  · have biI := M.r0J f t k hs hx
    rw [u6] at biI
    simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] at biI
    rw [convexHull_pair] at biI
    rcases adGc hprod b0i biI hzero
      with hxa | hxb
    · exact Or.inl (Subtype.ext hxa)
    · exact Or.inr (Subtype.ext hxb)
theorem r0L (t : M.Triangle) (k j : Fin 3)
    {a b : M.Vertex}
    (u6 : M.bZi t k = ({a, b} : Finset M.Vertex).image M.position)
    (hjk : j ≠ k) : M.akA t j = a ∨ M.akA t j = b := by
  have hp : M.position (M.akA t j) ∈ M.bZi t k := by
    unfold bZi
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩, rfl⟩
  rw [u6] at hp
  obtain ⟨v, hv, hpos⟩ := Finset.mem_image.mp hp
  have hvj : v = M.akA t j := M.be9 hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Or.inl hvj.symm
  · exact Or.inr hvj.symm
theorem r0M (t : M.Triangle) (k : Fin 3)
    {a b : M.Vertex} (_ : a ≠ b)
    (u6 : M.bZi t k = ({a, b} : Finset M.Vertex).image M.position)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    (ha : f (M.position a) = 0) (hb : f (M.position b) = 0)
    {x : M.anq f} (hx : x ∈ M.d1k f t k s) :
    x = M.bmc f a ∨ x = M.bmc f b := by
  classical
  have hzero (j : Fin 3) (hjk : j ≠ k) :
      f (M.position (M.akA t j)) = 0 := by
    rcases M.r0L t k j u6 hjk with hj | hj
    · simpa [hj] using ha
    · simpa [hj] using hb
  have hp : ¬ Nonempty (M.gpB f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.dNQ]
    · linarith [hzero (o.perm 0) h0k, o.positive]
  have hn : ¬ Nonempty (M.gpC f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.cY0]
    · linarith [hzero (o.perm 0) h0k, o.negative]
  have hep : ¬ Nonempty (M.gpD f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.negative]
    · linarith [hzero (o.perm 0) h0k, o.positive]
  have hen : ¬ Nonempty (M.gpE f t) := by
    rintro ⟨o⟩
    have hne : o.perm 0 ≠ o.perm 1 := o.perm.injective.ne (by decide)
    by_cases h0k : o.perm 0 = k
    · have h1k : o.perm 1 ≠ k := fun h => hne (h0k.trans h.symm)
      linarith [hzero (o.perm 1) h1k, o.positive]
    · linarith [hzero (o.perm 0) h0k, o.negative]
  unfold bme at hs
  simp only [hp, hn, hep, hen, ↓reduceDIte] at hs
  unfold c8w at hs
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
  have hr : r = Finset.univ := Finset.mem_singleton.mp hr
  subst r
  have hxs := (Finset.mem_filter.mp hx).1
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hxs
  have hjk : j ≠ k := by
    intro hjk
    subst j
    have hz := (Finset.mem_filter.mp hx).2
    change M.cqn t k
        (M.bmc f (M.akA t k) : Plane) = 0 at hz
    change M.cqn t k (M.position (M.akA t k)) = 0 at hz
    rw [M.ghr] at hz
    norm_num at hz
  rcases M.r0L t k j u6 hjk with hj | hj
  · left
    change M.bmc f (M.akA t j) = M.bmc f a
    rw [hj]
  · right
    change M.bmc f (M.akA t j) = M.bmc f b
    rw [hj]
theorem kzv (t : M.Triangle) (k : Fin 3)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t) :
    (∀ x ∈ M.d1k f t k s, 0 ≤ f (x : Plane)) ∨
      (∀ x ∈ M.d1k f t k s, f (x : Plane) ≤ 0) := by
  rcases M.r0G f t s hs with h | h
  · exact Or.inl fun x hx => h x (Finset.mem_filter.mp hx).1
  · exact Or.inr fun x hx => h x (Finset.mem_filter.mp hx).1
private theorem adGe
    {a b z : M.anq f}
    (ha : 0 < f (a : Plane)) (hb : f (b : Plane) < 0) (hz : f (z : Plane) = 0)
    {C D : Finset (M.anq f)}
    (kzw : ∀ x ∈ C, x = a ∨ x = b ∨ x = z)
    (kzx : ∀ x ∈ D, x = a ∨ x = b ∨ x = z)
    (hC : ∀ x ∈ C, 0 ≤ f (x : Plane)) (hD : ∀ x ∈ D, f (x : Plane) ≤ 0) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (C : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (D : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((C ∩ D : Finset (M.anq f)) : Set (M.anq f))) := by
  classical
  let val : M.anq f → Plane := (↑)
  simp only [← Finset.coe_image]
  have aBf : C ⊆ {a, z} := by
    intro x hx
    rcases kzw x hx with rfl | rfl | rfl
    · simp
    · exfalso; linarith [hC _ hx]
    · simp
  have aBz : D ⊆ {b, z} := by
    intro x hx
    rcases kzx x hx with rfl | rfl | rfl
    · exfalso; linarith [hD _ hx]
    · simp
    · simp
  by_cases hzC : z ∈ C
  · by_cases hzD : z ∈ D
    · have bWl : (C.image val).filter (fun p ↦ f p = 0) = {(z : Plane)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, amE⟩
          rcases kzw x hx with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        · rintro rfl
          exact ⟨⟨z, hzC, rfl⟩, hz⟩
      have asP : (D.image val).filter (fun p ↦ f p = 0) = {(z : Plane)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, amE⟩
          rcases kzx x hx with rfl | rfl | rfl
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        · rintro rfl
          exact ⟨⟨z, hzD, rfl⟩, hz⟩
      have hinter := r0s
        (C.image val) (D.image val) ({(z : Plane)} : Finset Plane) f
        (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact hC x hx)
        (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          exact hD x hx)
        bWl asP
      have hCD : C ∩ D = {z} := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxC, hxD⟩
          have cVa := aBf hxC
          simp only [Finset.mem_insert, Finset.mem_singleton] at cVa
          rcases cVa with hxa | hxz
          · subst x
            exfalso
            linarith [hD a hxD]
          · exact hxz
        · rintro rfl
          exact ⟨hzC, hzD⟩
      rw [hCD]
      simpa [val] using hinter
    · have r0N : D ⊆ {b} := by
        intro x hx
        have cVa := aBz hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at cVa
        rcases cVa with hxb | hxz
        · simp [hxb]
        · exact False.elim (hzD (hxz ▸ hx))
      have adGf : convexHull ℝ ((D.image val : Finset Plane) : Set Plane) ⊆ {(b : Plane)} :=
        convexHull_min (by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
          simpa [val] using r0N hx) (convex_singleton _)
      have bdI : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ⊆
          {p | 0 ≤ f p} := convexHull_min (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        exact hC x hx) ((convex_Ici (0 : ℝ)).affine_preimage f)
      have hleft : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
          convexHull ℝ ((D.image val : Finset Plane) : Set Plane) = ∅ := by
        apply Set.Subset.antisymm
        · intro p hp
          have hpb := adGf hp.2
          simp only [Set.mem_singleton_iff] at hpb
          subst p
          exfalso
          have cGP : 0 ≤ f (b : Plane) := bdI hp.1
          linarith
        · exact Set.empty_subset _
      have hCD : C ∩ D = ∅ := by
        ext x
        constructor
        · intro hx
          have hx' := Finset.mem_inter.mp hx
          have hxb := r0N hx'.2
          simp only [Finset.mem_singleton] at hxb
          subst x
          exfalso
          linarith [hC b hx'.1]
        · intro hx
          simp at hx
      rw [hleft, hCD]
      simp
  · have r0O : C ⊆ {a} := by
      intro x hx
      have cVa := aBf hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at cVa
      rcases cVa with hxa | hxz
      · simp [hxa]
      · exact False.elim (hzC (hxz ▸ hx))
    have adGg : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ⊆ {(a : Plane)} :=
      convexHull_min (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        simpa [val] using r0O hx) (convex_singleton _)
    have adGh : convexHull ℝ ((D.image val : Finset Plane) : Set Plane) ⊆
        {p | f p ≤ 0} := convexHull_min (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hD x hx) ((convex_Iic (0 : ℝ)).affine_preimage f)
    have hleft : convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
        convexHull ℝ ((D.image val : Finset Plane) : Set Plane) = ∅ := by
      apply Set.Subset.antisymm
      · intro p hp
        have hpa := adGg hp.1
        simp only [Set.mem_singleton_iff] at hpa
        subst p
        exfalso
        have afEH : f (a : Plane) ≤ 0 := adGh hp.2
        linarith
      · exact Set.empty_subset _
    have hCD : C ∩ D = ∅ := by
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_inter.mp hx
        have hxa := r0O hx'.1
        simp only [Finset.mem_singleton] at hxa
        subst x
        exfalso
        linarith [hD a hx'.2]
      · intro hx
        simp at hx
    rw [hleft, hCD]
    simp
theorem r0P
    {a b z : M.anq f}
    (ha : 0 < f (a : Plane)) (hb : f (b : Plane) < 0) (hz : f (z : Plane) = 0)
    {A B : Finset (M.anq f)}
    (kzy : ∀ x ∈ A, x = a ∨ x = b ∨ x = z)
    (kzz : ∀ x ∈ B, x = a ∨ x = b ∨ x = z)
    (f0M : (∀ x ∈ A, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ A, f (x : Plane) ≤ 0))
    (l3l : (∀ x ∈ B, 0 ≤ f (x : Plane)) ∨ (∀ x ∈ B, f (x : Plane) ≤ 0)) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (A : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (B : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((A ∩ B : Finset (M.anq f)) : Set (M.anq f))) := by
  classical
  let val : M.anq f → Plane := (↑)
  let AP : Finset Plane := A.image val
  let BP : Finset Plane := B.image val
  have adGi : (a : Plane) ≠ (z : Plane) := by
    intro h
    have := congrArg f h
    linarith
  have adGj : (b : Plane) ≠ (z : Plane) := by
    intro h
    have := congrArg f h
    linarith
  have adGk
      (hA : ∀ x ∈ A, 0 ≤ f (x : Plane))
      (hB : ∀ x ∈ B, 0 ≤ f (x : Plane)) :
      convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
        convexHull ℝ ((AP ∩ BP : Finset Plane) : Set Plane) := by
    have bj6 : A ⊆ {a, z} := by
      intro x hx
      rcases kzy x hx with rfl | rfl | rfl
      · simp
      · exfalso; linarith [hA _ hx]
      · simp
    have hBsub : B ⊆ {a, z} := by
      intro x hx
      rcases kzz x hx with rfl | rfl | rfl
      · simp
      · exfalso; linarith [hB _ hx]
      · simp
    have aFO : (AP ∪ BP : Finset Plane) ⊆ {(a : Plane), (z : Plane)} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using bj6 hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hBsub hv
    have hAI : Qb ℝ
        ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
      apply nwr adGi
      intro x hx
      change x = (a : Plane) ∨ x = (z : Plane)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using aFO hx
    simpa only [Finset.coe_inter] using (hAI.convexHull_inter').symm
  have adGl
      (hA : ∀ x ∈ A, f (x : Plane) ≤ 0)
      (hB : ∀ x ∈ B, f (x : Plane) ≤ 0) :
      convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
        convexHull ℝ ((AP ∩ BP : Finset Plane) : Set Plane) := by
    have bj6 : A ⊆ {b, z} := by
      intro x hx
      rcases kzy x hx with rfl | rfl | rfl
      · exfalso; linarith [hA _ hx]
      · simp
      · simp
    have hBsub : B ⊆ {b, z} := by
      intro x hx
      rcases kzz x hx with rfl | rfl | rfl
      · exfalso; linarith [hB _ hx]
      · simp
      · simp
    have aFO : (AP ∪ BP : Finset Plane) ⊆ {(b : Plane), (z : Plane)} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using bj6 hv
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        simpa [val] using hBsub hv
    have hAI : Qb ℝ
        ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
      apply nwr adGj
      intro x hx
      change x = (b : Plane) ∨ x = (z : Plane)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using aFO hx
    simpa only [Finset.coe_inter] using (hAI.convexHull_inter').symm
  have r0Q {C D : Finset (M.anq f)}
      (kzw : ∀ x ∈ C, x = a ∨ x = b ∨ x = z)
      (kzx : ∀ x ∈ D, x = a ∨ x = b ∨ x = z)
      (hC : ∀ x ∈ C, 0 ≤ f (x : Plane))
      (hD : ∀ x ∈ D, f (x : Plane) ≤ 0) :
      convexHull ℝ ((C.image val : Finset Plane) : Set Plane) ∩
          convexHull ℝ ((D.image val : Finset Plane) : Set Plane) =
        convexHull ℝ (((C ∩ D).image val : Finset Plane) : Set Plane) := by
    simpa only [← Finset.coe_image] using
      adGe (M := M) (f := f)
        ha hb hz kzw kzx hC hD
  simp only [← Finset.coe_image]
  change convexHull ℝ (AP : Set Plane) ∩ convexHull ℝ (BP : Set Plane) =
    convexHull ℝ (((A ∩ B).image val : Finset Plane) : Set Plane)
  have r0R : (A ∩ B).image val = AP ∩ BP := by
    exact Finset.image_inter _ _ Subtype.val_injective
  rcases f0M with hA | hA <;> rcases l3l with hB | hB
  · exact (adGk hA hB).trans (congrArg (fun S : Set Plane => convexHull ℝ S)
      (by simpa only [Finset.coe_inj] using r0R.symm))
  · exact r0Q kzy kzz hA hB
  · rw [Set.inter_comm, Finset.inter_comm]
    exact r0Q kzz kzy hB hA
  · exact (adGl hA hB).trans (congrArg (fun S : Set Plane => convexHull ℝ S)
      (by simpa only [Finset.coe_inj] using r0R.symm))
theorem adGm
    {a b : M.anq f} (hab : (a : Plane) ≠ (b : Plane))
    {A B : Finset (M.anq f)}
    (hA : ∀ x ∈ A, x = a ∨ x = b) (hB : ∀ x ∈ B, x = a ∨ x = b) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (A : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (B : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((A ∩ B : Finset (M.anq f)) : Set (M.anq f))) := by
  classical
  let AP := A.image ((↑) : M.anq f → Plane)
  let BP := B.image ((↑) : M.anq f → Plane)
  have hsub : (AP ∪ BP : Finset Plane) ⊆ {(a : Plane), (b : Plane)} := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simpa using hA x hx
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      simpa using hB x hx
  have hAI : Qb ℝ ((↑) : (AP ∪ BP : Finset Plane) → Plane) := by
    apply nwr hab
    intro p hp
    change p = (a : Plane) ∨ p = (b : Plane)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub hp
  have hinter := (hAI.convexHull_inter').symm
  simp only [← Finset.coe_image]
  have hi : (A ∩ B).image ((↑) : M.anq f → Plane) = AP ∩ BP :=
    Finset.image_inter _ _ Subtype.val_injective
  exact hinter.trans (congrArg (fun S : Set Plane => convexHull ℝ S)
    (by simpa only [Finset.coe_inter] using
      congrArg ((↑) : Finset Plane → Set Plane) hi.symm))
theorem adGn
    (T U : M.Triangle)
    (hcard : (T.1 ∩ U.1).card = 2)
    {s q : Finset (M.anq f)} (hs : s ∈ M.bme f T)
    (hq : q ∈ M.bme f U) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (q : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((s ∩ q : Finset (M.anq f)) : Set (M.anq f))) := by
  classical
  let e : Finset M.Vertex := T.1 ∩ U.1
  have heT : e ⊆ T.1 := Finset.inter_subset_left
  have heU : e ⊆ U.1 := Finset.inter_subset_right
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  have he' : e = {a, b} := he
  obtain ⟨kT, hkT⟩ := M.kzt T heT hcard
  obtain ⟨kU, hkU⟩ := M.kzt U heU hcard
  have kzA : M.bZi T kT = ({a, b} : Finset M.Vertex).image M.position := by
    rw [hkT, ← he']
  have kzB : M.bZi U kU = ({a, b} : Finset M.Vertex).image M.position := by
    rw [hkU, ← he']
  let A := M.d1k f T kT s
  let B := M.d1k f U kU q
  let S := convexHull ℝ (((↑) : M.anq f → Plane) ''
    (s : Set (M.anq f)))
  let Q := convexHull ℝ (((↑) : M.anq f → Plane) ''
    (q : Set (M.anq f)))
  let PT := convexHull ℝ (M.position '' (T.1 : Set M.Vertex))
  let PU := convexHull ℝ (M.position '' (U.1 : Set M.Vertex))
  let F := convexHull ℝ (M.position '' (e : Set M.Vertex))
  have bkd : PT ∩ PU = F := M.b0j T.1 T.2 U.1 U.2
  have hSsub : S ⊆ PT := M.d4x f T hs
  have a1B : Q ⊆ PU := M.d4x f U hq
  have arT : S ∩ Q = (S ∩ F) ∩ (Q ∩ F) := by
    ext x
    constructor
    · intro hx
      have hxF : x ∈ F := by
        rw [← bkd]
        exact ⟨hSsub hx.1, a1B hx.2⟩
      exact ⟨⟨hx.1, hxF⟩, hx.2, hxF⟩
    · intro hx
      exact ⟨hx.1.1, hx.2.1⟩
  have hTF : convexHull ℝ ((M.bZi T kT : Finset Plane) : Set Plane) = F := by
    dsimp only [F]
    rw [hkT]
    simp only [Finset.coe_image]
  have hUF : convexHull ℝ ((M.bZi U kU : Finset Plane) : Set Plane) = F := by
    dsimp only [F]
    rw [hkU]
    simp only [Finset.coe_image]
  have hST := M.r0H f T kT hs
  have hQU := M.r0H f U kU hq
  rw [hTF] at hST
  rw [hUF] at hQU
  have adGo : s ∩ q = A ∩ B := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · intro hx
      have daD : (x : Plane) ∈ PT ∩ PU :=
        ⟨M.eFB f T hs hx.1,
          M.eFB f U hq hx.2⟩
      rw [bkd] at daD
      have adGp : M.cqn T kT (x : Plane) = 0 := by
        have biI : (x : Plane) ∈
            convexHull ℝ ((M.bZi T kT : Finset Plane) : Set Plane) := by
          rw [hTF]
          exact daD
        rw [← M.kzs T kT] at biI
        exact biI.2
      have adGq : M.cqn U kU (x : Plane) = 0 := by
        have biI : (x : Plane) ∈
            convexHull ℝ ((M.bZi U kU : Finset Plane) : Set Plane) := by
          rw [hUF]
          exact daD
        rw [← M.kzs U kU] at biI
        exact biI.2
      exact ⟨Finset.mem_filter.mpr ⟨hx.1, adGp⟩,
        Finset.mem_filter.mpr ⟨hx.2, adGq⟩⟩
    · intro hx
      exact ⟨(Finset.mem_filter.mp hx.1).1, (Finset.mem_filter.mp hx.2).1⟩
  have hAB :
      convexHull ℝ (((↑) : M.anq f → Plane) '' (A : Set (M.anq f))) ∩
          convexHull ℝ (((↑) : M.anq f → Plane) '' (B : Set (M.anq f))) =
        convexHull ℝ (((↑) : M.anq f → Plane) ''
          ((A ∩ B : Finset (M.anq f)) : Set (M.anq f))) := by
    by_cases mD : f (M.position a) * f (M.position b) < 0
    · rcases mul_neg_iff.mp mD with hsign | hsign
      · let z := M.e6V f a b mD
        apply M.r0P f
          (a := M.bmc f a) (b := M.bmc f b) (z := z)
          hsign.1 hsign.2
          (by simpa [z] using M.g2d f a b mD)
        · intro x hx
          exact M.kzu f T kT hab kzA hs hsign.1 hsign.2 hx
        · intro x hx
          exact M.kzu f U kU hab kzB hq hsign.1 hsign.2 hx
        · exact M.kzv f T kT hs
        · exact M.kzv f U kU hq
      · have bn2 : f (M.position b) * f (M.position a) < 0 := by
          simpa [mul_comm] using mD
        let z := M.e6V f b a bn2
        apply M.r0P f
          (a := M.bmc f b) (b := M.bmc f a) (z := z)
          hsign.2 hsign.1
          (by simpa [z] using M.g2d f b a bn2)
        · intro x hx
          exact M.kzu f T kT hab.symm
            (by simpa [Finset.pair_comm] using kzA) hs hsign.2 hsign.1 hx
        · intro x hx
          exact M.kzu f U kU hab.symm
            (by simpa [Finset.pair_comm] using kzB) hq hsign.2 hsign.1 hx
        · exact M.kzv f T kT hs
        · exact M.kzv f U kU hq
    · apply M.adGm f
          (a := M.bmc f a) (b := M.bmc f b)
          (fun h => hab (M.be9 h))
      · intro x hx
        by_cases hboth : f (M.position a) = 0 ∧ f (M.position b) = 0
        · exact M.r0M f T kT hab kzA hs
            hboth.1 hboth.2 hx
        · exact M.r0K f T kT hab kzA hs
            (not_lt.mp mD) hboth hx
      · intro x hx
        by_cases hboth : f (M.position a) = 0 ∧ f (M.position b) = 0
        · exact M.r0M f U kU hab kzB hq
            hboth.1 hboth.2 hx
        · exact M.r0K f U kU hab kzB hq
            (not_lt.mp mD) hboth hx
  rw [arT, hST, hQU, hAB, ← adGo]
noncomputable def dv0 (t : M.Triangle) (i : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Plane 1 - M.cqn t i
@[simp] theorem nws (t : M.Triangle) (i j : Fin 3) :
    M.dv0 t i (M.position (M.akA t j)) =
      if i = j then 0 else 1 := by
  change 1 - M.cqn t i (M.position (M.akA t j)) = _
  rw [M.ghr]
  split_ifs <;> ring
theorem adGr (t : M.Triangle) (i : Fin 3)
    {x : Plane} (hx : x ∈ convexHull ℝ (M.position '' (t.1 : Set M.Vertex))) :
    0 ≤ M.dv0 t i x := by
  have hrange : Set.range (M.position ∘ M.akA t) =
      M.position '' (t.1 : Set M.Vertex) := by
    rw [Set.range_comp, M.b0h t]
  rw [← hrange] at hx
  apply convexHull_min ?_
    ((convex_Ici (0 : ℝ)).affine_preimage (M.dv0 t i)) hx
  rintro x ⟨j, rfl⟩
  change 0 ≤ M.dv0 t i (M.position (M.akA t j))
  rw [M.nws]
  split_ifs <;> norm_num
theorem adGs (t : M.Triangle) (i : Fin 3) :
    convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩
        {x | M.dv0 t i x = 0} =
      {M.position (M.akA t i)} := by
  let p : Fin 3 → Plane := M.position ∘ M.akA t
  have hrange : M.position '' (t.1 : Set M.Vertex) =
      ((Finset.univ.image p : Finset Plane) : Set Plane) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp,
      M.b0h t]
  rw [hrange]
  rw [fbE]
  · have hfilter : (Finset.univ.image p).filter
        (fun x => M.dv0 t i x = 0) = {p i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj⟩, hzero⟩
        have hij : i = j := by
          by_contra hij
          have : M.dv0 t i (p j) = 1 := by
            change M.dv0 t i (M.position (M.akA t j)) = 1
            rw [M.nws, if_neg hij]
          have hzero' : M.dv0 t i (p j) = 0 := by
            rw [hj]
            exact hzero
          rw [this] at hzero'
          norm_num at hzero'
        subst j
        exact hj.symm
      · rintro rfl
        refine ⟨⟨i, rfl⟩, ?_⟩
        change M.dv0 t i (M.position (M.akA t i)) = 0
        simp
    rw [hfilter, Finset.coe_singleton, convexHull_singleton]
    simp [p]
  · intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    change 0 ≤ M.dv0 t i (M.position (M.akA t j))
    rw [M.nws]
    split_ifs <;> norm_num
theorem kRj (t : M.Triangle) (i : Fin 3)
    {s : Finset (M.anq f)} (hs : s ∈ M.bme f t)
    (hmem : M.position (M.akA t i) ∈
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        (s : Set (M.anq f)))) :
    M.bmc f (M.akA t i) ∈ s := by
  classical
  let g := M.dv0 t i
  let points : Finset Plane := s.image ((↑) : M.anq f → Plane)
  have hg : ∀ x ∈ points, 0 ≤ g x := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact M.adGr t i
      (M.eFB f t hs hv)
  have hinter := fbE points g hg
  have aij : M.position (M.akA t i) ∈
      convexHull ℝ (points.filter (fun x => g x = 0) : Set Plane) := by
    rw [← hinter]
    refine ⟨?_, ?_⟩
    · simpa [points, Finset.coe_image] using hmem
    · change M.dv0 t i (M.position (M.akA t i)) = 0
      simp
  have hne : (points.filter fun x => g x = 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at aij
    simp at aij
  obtain ⟨p, hp⟩ := hne
  have hp' := Finset.mem_filter.mp hp
  obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hp'.1
  have fAi := M.eFB f t hs hv
  have adGt : (v : Plane) = M.position (M.akA t i) := by
    have : (v : Plane) ∈
        convexHull ℝ (M.position '' (t.1 : Set M.Vertex)) ∩ {x | g x = 0} := by
      refine ⟨fAi, ?_⟩
      change g (v : Plane) = 0
      have hpzero := hp'.2
      rw [← hvp] at hpzero
      exact hpzero
    rw [show g = M.dv0 t i by rfl,
      M.adGs t i] at this
    simpa using this
  have cYi : v = M.bmc f (M.akA t i) := Subtype.ext adGt
  rwa [← cYi]
theorem adGu
    (T U : M.Triangle) (hcard : (T.1 ∩ U.1).card = 0)
    {s q : Finset (M.anq f)} (hs : s ∈ M.bme f T)
    (hq : q ∈ M.bme f U) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (q : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((s ∩ q : Finset (M.anq f)) : Set (M.anq f))) := by
  have he : T.1 ∩ U.1 = ∅ := Finset.card_eq_zero.mp hcard
  have aXV := M.b0j T.1 T.2 U.1 U.2
  rw [he] at aXV
  have hinter : convexHull ℝ (((↑) : M.anq f → Plane) ''
        (s : Set (M.anq f))) ∩
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        (q : Set (M.anq f))) = ∅ := by
    apply Set.Subset.antisymm
    · intro x hx
      have daD : x ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
          convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
        ⟨M.d4x f T hs hx.1,
          M.d4x f U hq hx.2⟩
      rw [aXV] at daD
      simp at daD
    · exact Set.empty_subset _
  have hsq : s ∩ q = ∅ := by
    ext v
    constructor
    · intro hv
      have hv' := Finset.mem_inter.mp hv
      have fAi : (v : Plane) ∈
          convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
            convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
        ⟨M.eFB f T hs hv'.1,
          M.eFB f U hq hv'.2⟩
      rw [aXV] at fAi
      simp at fAi
    · intro hv
      simp at hv
  rw [hinter, hsq]
  simp
theorem adGv
    (T U : M.Triangle) (hcard : (T.1 ∩ U.1).card = 1)
    {s q : Finset (M.anq f)} (hs : s ∈ M.bme f T)
    (hq : q ∈ M.bme f U) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (q : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((s ∩ q : Finset (M.anq f)) : Set (M.anq f))) := by
  classical
  obtain ⟨a, hea⟩ := Finset.card_eq_one.mp hcard
  have haT : a ∈ T.1 := Finset.mem_of_mem_inter_left (by rw [hea]; simp)
  have haU : a ∈ U.1 := Finset.mem_of_mem_inter_right (by rw [hea]; simp)
  have adGw : a ∈ Set.range (M.akA T) := by
    rw [M.b0h T]
    exact haT
  have adGx : a ∈ Set.range (M.akA U) := by
    rw [M.b0h U]
    exact haU
  obtain ⟨iT, hiT⟩ := adGw
  obtain ⟨iU, hiU⟩ := adGx
  have aXV := M.b0j T.1 T.2 U.1 U.2
  rw [hea] at aXV
  simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at aXV
  apply Set.Subset.antisymm
  · intro x hx
    have daD : x ∈ convexHull ℝ (M.position '' (T.1 : Set M.Vertex)) ∩
        convexHull ℝ (M.position '' (U.1 : Set M.Vertex)) :=
      ⟨M.d4x f T hs hx.1,
        M.d4x f U hq hx.2⟩
    rw [aXV] at daD
    have hxa : x = M.position a := by simpa using daD
    have haS : M.bmc f a ∈ s := by
      rw [← hiT]
      apply M.kRj f T iT hs
      simpa [hiT, hxa] using hx.1
    have haQ : M.bmc f a ∈ q := by
      rw [← hiU]
      apply M.kRj f U iU hq
      simpa [hiU, hxa] using hx.2
    apply subset_convexHull ℝ
    exact ⟨M.bmc f a, Finset.mem_inter.mpr ⟨haS, haQ⟩,
      by simpa using hxa.symm⟩
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
      convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩
noncomputable def ghs : Finset (Finset (M.anq f)) :=
  Finset.univ.biUnion fun t : M.Triangle => M.bme f t
theorem dkY {s : Finset (M.anq f)} :
    s ∈ M.ghs f ↔
      ∃ t : M.Triangle, s ∈ M.bme f t := by
  constructor
  · intro hs
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp hs
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
theorem adGy {s : Finset (M.anq f)}
    (hs : s ∈ M.ghs f) : s.card = 3 := by
  obtain ⟨t, ht⟩ := M.dkY f |>.mp hs
  exact M.adF6 f t ht
theorem adGz
    {s : Finset (M.anq f)} (hs : s ∈ M.ghs f) :
    Qb ℝ fun v : s => (v.1 : Plane) := by
  obtain ⟨t, ht⟩ := M.dkY f |>.mp hs
  exact M.adF7 f t ht
theorem adGA :
    (⋃ s ∈ M.ghs f,
      convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f)))) =
      M.tobzA.support := by
  rw [M.toPlaneComplex_support]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨t, hst⟩ := M.dkY f |>.mp hs
    refine ⟨t.1, t.2, ?_⟩
    rw [← M.jl0 f t]
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hst, hxs⟩⟩
  · rintro ⟨t, ht, hxt⟩
    let T : M.Triangle := ⟨t, ht⟩
    rw [← M.jl0 f T] at hxt
    obtain ⟨s, hxt⟩ := Set.mem_iUnion.mp hxt
    obtain ⟨hs, hxs⟩ := Set.mem_iUnion.mp hxt
    exact ⟨s, M.dkY f |>.mpr ⟨T, hs⟩, hxs⟩
theorem adGB
    {s q : Finset (M.anq f)} (hs : s ∈ M.ghs f)
    (hq : q ∈ M.ghs f) :
    convexHull ℝ (((↑) : M.anq f → Plane) '' (s : Set (M.anq f))) ∩
        convexHull ℝ (((↑) : M.anq f → Plane) '' (q : Set (M.anq f))) =
      convexHull ℝ (((↑) : M.anq f → Plane) ''
        ((s ∩ q : Finset (M.anq f)) : Set (M.anq f))) := by
  obtain ⟨T, hsT⟩ := M.dkY f |>.mp hs
  obtain ⟨U, hqU⟩ := M.dkY f |>.mp hq
  by_cases hTU : T = U
  · subst U
    exact M.adF9 f T hsT hqU
  · have hle : (T.1 ∩ U.1).card ≤ 3 := by
      calc
        (T.1 ∩ U.1).card ≤ T.1.card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := M.bkc T.1 T.2
    have hne3 : (T.1 ∩ U.1).card ≠ 3 := by
      intro hc
      have hT : T.1 ∩ U.1 = T.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_left (by rw [M.bkc T.1 T.2, hc])
      have hU : T.1 ∩ U.1 = U.1 := Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (by rw [M.bkc U.1 U.2, hc])
      apply hTU
      apply Subtype.ext
      exact hT.symm.trans hU
    have hcases : (T.1 ∩ U.1).card = 0 ∨ (T.1 ∩ U.1).card = 1 ∨
        (T.1 ∩ U.1).card = 2 := by omega
    rcases hcases with hc | hc | hc
    · exact M.adGu f T U hc hsT hqU
    · exact M.adGv f T U hc hsT hqU
    · exact M.adGn f T U hc hsT hqU
noncomputable def aQn : vE where
  Vertex := M.anq f
  position := (↑)
  be9 := Subtype.val_injective
  triangles := M.ghs f
  bkc := fun _ hs => M.adGy f hs
  bRu := fun _ hs =>
    M.adGz f hs
  b0j := fun _ hs _ hq => M.adGB f hs hq
theorem eoR :
    (M.aQn f).tobzA.support = M.tobzA.support := by
  rw [vE.toPlaneComplex_support]
  exact M.adGA f
theorem adGC :
    (M.aQn f).tobzA.caI M.tobzA := by
  constructor
  · exact M.eoR f
  · intro s hs
    obtain ⟨-, u, hu, hsu⟩ :=
      (M.aQn f).cPp.mp hs
    obtain ⟨t, hut⟩ := M.dkY f |>.mp hu
    refine ⟨t.1, M.cPp.mpr ⟨?_, t.1, t.2, subset_rfl⟩, ?_⟩
    · exact Finset.card_pos.mp (by rw [M.bkc t.1 t.2]; omega)
    · exact (convexHull_mono (Set.image_mono hsu)).trans
        (M.d4x f t hut)
theorem adGD :
    (M.aQn f).aFJ f := by
  intro s hs
  obtain ⟨t, hst⟩ := M.dkY f |>.mp hs
  exact M.r0G f t s hst
theorem adGE (g : Plane →ᵃ[ℝ] ℝ)
    (hM : M.aFJ g) : (M.aQn f).aFJ g := by
  intro s hs
  obtain ⟨t, hst⟩ := M.dkY f |>.mp hs
  rcases hM t.1 t.2 with ht | ht
  · left
    intro v hv
    have fAi := M.eFB f t hst hv
    apply convexHull_min ?_ ((convex_Ici (0 : ℝ)).affine_preimage g) fAi
    rintro x ⟨w, hw, rfl⟩
    exact ht w hw
  · right
    intro v hv
    have fAi := M.eFB f t hst hv
    apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).affine_preimage g) fAi
    rintro x ⟨w, hw, rfl⟩
    exact ht w hw
noncomputable def ac7 : vE → List (Plane →ᵃ[ℝ] ℝ) → vE
  | M, [] => M
  | M, g :: gs => ac7 (M.aQn g) gs
theorem bxH (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    (M.ac7 lines).tobzA.support = M.tobzA.support := by
  induction lines generalizing M with
  | nil => rfl
  | cons g gs ih =>
      rw [ac7, ih, eoR]
theorem dQy (lines : List (Plane →ᵃ[ℝ] ℝ)) :
    (M.ac7 lines).tobzA.caI M.tobzA := by
  induction lines generalizing M with
  | nil => exact bzA.caI.refl M.tobzA
  | cons g gs ih =>
      change (M.aQn g).ac7 gs |>.tobzA |>.caI
        M.tobzA
      exact (ih (M := M.aQn g)).trans (M.adGC g)
theorem oHr
    (lines : List (Plane →ᵃ[ℝ] ℝ)) (g : Plane →ᵃ[ℝ] ℝ)
    (hM : M.aFJ g) : (M.ac7 lines).aFJ g := by
  induction lines generalizing M with
  | nil => exact hM
  | cons f fs ih =>
      exact ih (M := M.aQn f)
        (M.adGE f g hM)
theorem dNG
    (lines : List (Plane →ᵃ[ℝ] ℝ)) {g : Plane →ᵃ[ℝ] ℝ} (hg : g ∈ lines) :
    (M.ac7 lines).aFJ g := by
  induction lines generalizing M with
  | nil => simp at hg
  | cons h hs ih =>
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact (M.aQn g).oHr hs g
          (M.adGD g)
      · exact ih (M := M.aQn h) hg
end vE
end Poincare.Topology.Plane.anf
end
section
open Set Metric
open scoped ContDiff Topology Matrix
namespace Poincare.Topology.Plane.Triangles
variable {E : Type*} [Qd E] [Qh ℝ E]
noncomputable def kzc (f g : ℝ → E) (ε s : ℝ) : E :=
  dslope (dslope f 0) s ε + dslope (dslope g 0) (ε - s) ε
noncomputable def dvX (f g : ℝ → E) (ε : ℝ) (q : ℝ × ℝ) : E :=
  f q.1 + g q.2 - f 0 + (q.1 * q.2) • kzc f g ε q.1
theorem kzd (f g : ℝ → E) (hbase : g 0 = f 0) (ε s : ℝ) :
    dvX f g ε (s, 0) = f s := by
  simp [dvX, hbase]
theorem rZD (f g : ℝ → E) (ε t : ℝ) :
    dvX f g ε (0, t) = g t := by
  simp only [dvX, zero_mul, zero_smul, add_zero]
  abel
theorem adDF (f g : ℝ → E) (hbase : g 0 = f 0) (ε s : ℝ) :
    dvX f g ε (s, ε - s) =
      f 0 + s • dslope f 0 ε + (ε - s) • dslope g 0 ε := by
  have hA := sub_smul_dslope (dslope f 0) s ε
  have hB : s • dslope (dslope g 0) (ε - s) ε = dslope g 0 ε - dslope g 0 (ε - s) := by
    have he : ε - (ε - s) = s := by ring
    simpa only [he] using sub_smul_dslope (dslope g 0) (ε - s) ε
  have hK : (s * (ε - s)) • kzc f g ε s =
      s • (dslope f 0 ε - dslope f 0 s) +
        (ε - s) • (dslope g 0 ε - dslope g 0 (ε - s)) := by
    rw [kzc, smul_add]
    calc
      _ = s • ((ε - s) • dslope (dslope f 0) s ε) +
          (ε - s) • (s • dslope (dslope g 0) (ε - s) ε) := by module
      _ = _ := by rw [hA, hB]
  have hf := sub_smul_dslope f 0 s
  have hg := sub_smul_dslope g 0 (ε - s)
  simp only [sub_zero] at hf hg
  rw [hbase] at hg
  simp only [dvX, hK, smul_sub, hf, hg]
  abel
theorem adDG (f g : ℝ → E) (hbase : g 0 = f 0)
    (ε t : ℝ) :
    dvX f g ε (t * ε, (1 - t) * ε) =
      (1 - t) • g ε + t • f ε := by
  have he : (1 - t) * ε = ε - t * ε := by ring
  rw [he, adDF f g hbase]
  have hf := sub_smul_dslope f 0 ε
  have hg := sub_smul_dslope g 0 ε
  simp only [sub_zero] at hf hg
  rw [hbase] at hg
  have cra :
      (t * ε) • dslope f 0 ε + (ε - t * ε) • dslope g 0 ε =
        t • (f ε - f 0) + (1 - t) • (g ε - f 0) := by
    rw [← hf, ← hg]
    module
  rw [add_assoc, cra]
  module
variable [CompleteSpace E]
theorem rZE {f g : ℝ → E}
    (hf : Ql ℝ ∞ f) (hg : Ql ℝ ∞ g) :
    Ql ℝ ∞ (fun p : ℝ × ℝ => kzc f g p.1 p.2) := by
  exact ((Poincare.Analysis.kze
    (Poincare.Analysis.rZF hf 0)).comp
      (contDiff_snd.prodMk contDiff_fst)).add
    ((Poincare.Analysis.kze
      (Poincare.Analysis.rZF hg 0)).comp
        ((contDiff_fst.sub contDiff_snd).prodMk contDiff_fst))
theorem rZG {f g : ℝ → E}
    (hf : Ql ℝ ∞ f) (hg : Ql ℝ ∞ g) :
    Ql ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => dvX f g p.1 p.2) := by
  have hs : Ql ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have ht : Ql ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  exact (((hf.comp hs).add (hg.comp ht)).sub contDiff_const).add
    ((hs.mul ht).smul ((rZE hf hg).comp (contDiff_fst.prodMk hs)))
theorem rZH {f g : ℝ → E}
    (hf : Ql ℝ ∞ f) (hg : Ql ℝ ∞ g)
    (L : (ℝ × ℝ) ≃L[ℝ] E)
    (hL : ∀ q : ℝ × ℝ, L q = q.1 • deriv f 0 + q.2 • deriv g 0) :
    Qp (fun p : ℝ × (ℝ × ℝ) => dvX f g p.1 p.2)
      (L.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, (0, 0)) := by
  let o : ℝ × (ℝ × ℝ) := (0, (0, 0))
  have hs : Qp (fun p : ℝ × (ℝ × ℝ) => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) o :=
    hasStrictFDerivAt_fst.comp o hasStrictFDerivAt_snd
  have ht : Qp (fun p : ℝ × (ℝ × ℝ) => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) o :=
    hasStrictFDerivAt_snd.comp o hasStrictFDerivAt_snd
  have hK := ((rZE hf hg).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).hasStrictFDerivAt
      (x := o) (by simp)
  convert! ((((hf.hasStrictDerivAt (x := 0) (by simp)).hasStrictFDerivAt.comp o hs).add
    ((hg.hasStrictDerivAt (x := 0) (by simp)).hasStrictFDerivAt.comp o ht)).sub
      (hasStrictFDerivAt_const (f 0) o)).add ((hs.mul ht).smul hK) using 1
  apply ContinuousLinearMap.ext
  intro q
  simpa [o] using hL q.2
private theorem adDH
    {v w : Qa ℝ (Fin 2)}
    (hind : LinearIndependent ℝ (![v, w] : Fin 2 → Qa ℝ (Fin 2))) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2),
      ∀ q : ℝ × ℝ, L q = q.1 • v + q.2 • w := by
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    B.equivFun.toContinuousLinearEquiv.symm
  refine ⟨L, ?_⟩
  intro q
  change B.equivFun.symm ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp [B, Fin.sum_univ_succ, coe_basisOfLinearIndependentOfCardEqFinrank]
theorem adDI
    {f g : ℝ → Qa ℝ (Fin 2)}
    (hf : Ql ℝ ∞ f) (hg : Ql ℝ ∞ g) (hbase : g 0 = f 0)
    (hind : LinearIndependent ℝ (![deriv f 0, deriv g 0] : Fin 2 → Qa ℝ (Fin 2)))
    {U : Set (Qa ℝ (Fin 2))} (hU : IsOpen U) (hp : f 0 ∈ U) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ F : Qf (ℝ × ℝ) (Qa ℝ (Fin 2)),
      (∀ q, F q = dvX f g ε q) ∧
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source ∧
      F.target ⊆ U ∧
      Qk ℝ ∞ F F.source ∧ Qk ℝ ∞ F.symm F.target ∧
      (∀ s : ℝ, F (s, 0) = f s) ∧
      (∀ t : ℝ, F (0, t) = g t) ∧
      (∀ t : ℝ, F (t * ε, (1 - t) * ε) = (1 - t) • g ε + t • f ε) := by
  obtain ⟨L, hL⟩ := adDH hind
  let H (p : ℝ × (ℝ × ℝ)) := dvX f g p.1 p.2
  have hH : Ql ℝ ∞ H := rZG hf hg
  have hdH := rZH hf hg L hL
  obtain ⟨δ, hδ, aae⟩ := Poincare.Analysis.adDJ hH L hdH
  have hzero : H (0, (0, 0)) = f 0 := kzd f g hbase 0 0
  obtain ⟨η, hη, h9J⟩ := Metric.mem_nhds_iff.mp
    (hH.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hzero ▸ hp)))
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro ε hε au7
  have hεδ : ε < δ := au7.trans_le (min_le_left δ η)
  have hεη : ε < η := au7.trans_le (min_le_right δ η)
  obtain ⟨C, hC, bqH, bPr, aHi⟩ := aae ε (by simpa [abs_of_pos hε] using hεδ)
  let F := (C.symm.restrOpen U hU).symm
  have hF (q : ℝ × ℝ) : F q = H (ε, q) := hC q
  refine ⟨F, hF, ?_, fun _ hz => hz.2,
    bPr.mono (fun _ hz => hz.1), aHi.mono (fun _ hz => hz.1), ?_, ?_, ?_⟩
  · intro q hq
    have bHB : ‖q‖ ≤ ε := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hq.1, abs_of_nonneg hq.2.1]
      exact max_le (by linarith [hq.2.1, hq.2.2]) (by linarith [hq.1, hq.2.2])
    refine ⟨bqH ?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right] using bHB.trans_lt hεδ
    · change C q ∈ U
      rw [hC]
      apply h9J
      change dist (ε, q) (0 : ℝ × (ℝ × ℝ)) < η
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hε]
      exact max_lt hεη (bHB.trans_lt hεη)
  · intro s
    rw [hF]
    exact kzd f g hbase ε s
  · intro t
    rw [hF]
    exact rZD f g ε t
  · intro t
    rw [hF]
    exact adDG f g hbase ε t
end Poincare.Topology.Plane.Triangles
end
section
set_option autoImplicit true
namespace Poincare
open Filter Set
open scoped _root_.Topology
theorem p5b
    {X Y : ℕ → Type*} [∀ i, PseudoMetricSpace (Y i)]
    (f : ∀ i, ℕ → ℕ → X i → Y i) (g : ∀ i, X i → Y i)
    (K : ∀ i, ℕ → Set (X i)) (hK : ∀ i, Monotone (K i))
    (hconv : ∀ j i, i ≤ j → TendstoUniformlyOn (f i j) (g i) atTop (K i j))
    {P : ℕ → ℕ → Prop} (hP : ∀ j, ∀ᶠ k in atTop, P j k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ j, P j (σ j)) ∧
      ∀ i l, TendstoUniformlyOn (fun j => f i j (σ j)) (g i) atTop (K i l) := by
  have hrow (j : ℕ) : ∀ᶠ k in atTop,
      P j k ∧ ∀ i ≤ j, ∀ x ∈ K i j,
        dist (g i x) (f i j k x) < 1 / ((j : ℝ) + 1) := by
    have clt : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (j + 1), ∀ x ∈ K i j,
        dist (g i x) (f i j k x) < 1 / ((j : ℝ) + 1) := by
      apply (eventually_all_finset _).mpr
      intro i hi
      exact (Metric.tendstoUniformlyOn_iff.mp
        (hconv j i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) _ (by positivity)
    filter_upwards [hP j, clt] with k hk af3
    exact ⟨hk, fun i hi => af3 i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi))⟩
  obtain ⟨σ, hσ, ao3⟩ := dBC hrow
  refine ⟨σ, hσ, fun j => (ao3 j j le_rfl).1, fun i l => ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have cQ : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop l, cQ] with j hij hlj hj
  intro x hx
  exact ((ao3 j j le_rfl).2 i hij x (hK i hlj hx)).trans hj
end Poincare
end
section
namespace PoincareMT.Topology.Surface.Euler
open PoincareMT.Surface.Combinatorial.Incidence
theorem adKk {V E : Type*} [Qs V] (ends : E → V × V)
    (e : E) (a b : V) (h : ({(ends e).1, (ends e).2} : Set V) = {a, b})
    (v : V) : a4f ends e v =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  classical
  rcases Set.pair_eq_pair_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [a4f, h₁, h₂]
  · simp only [a4f, h₁, h₂, add_comm]
theorem adKl {E F : Type*} [Qs E]
    (bKz : F → Fin 3 → E) (adjacent : E → F × F)
    (hinj : ∀ f, Function.Injective (bKz f))
    (hdist : ∀ e, (adjacent e).1 ≠ (adjacent e).2)
    (hmem : ∀ e f, (∃ k, bKz f k = e) ↔
      f = (adjacent e).1 ∨ f = (adjacent e).2) (e : E) (f : F) :
    a4f adjacent e f =
      ∑ k : Fin 3, (if bKz f k = e then (1 : ZMod 2) else 0) := by
  classical
  by_cases he : ∃ k, bKz f k = e
  · obtain ⟨k, rfl⟩ := he
    have hs : (∑ j : Fin 3,
        if bKz f j = bKz f k then (1 : ZMod 2) else 0) = 1 := by
      simp only [(hinj f).eq_iff]
      simp
    rw [hs]
    rcases (hmem (bKz f k) f).mp ⟨k, rfl⟩ with h | h
    · have hne : (adjacent (bKz f k)).2 ≠ f := by
        intro hh
        exact hdist (bKz f k) (h.symm.trans hh.symm)
      simp only [a4f, if_pos h.symm, if_neg hne, add_zero]
    · have hne : (adjacent (bKz f k)).1 ≠ f := by
        intro hh
        exact hdist (bKz f k) (hh.trans h)
      simp only [a4f, if_pos h.symm, if_neg hne, zero_add]
  · have hf := not_or.mp (mt (hmem e f).mpr he)
    simp only [a4f, if_neg (Ne.symm hf.1), if_neg (Ne.symm hf.2),
      zero_add]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun hk => he ⟨k, hk⟩)
theorem adKm {V E F : Type*} [Fintype E]
    (bKz : F → Fin 3 → E) (corner : F → Fin 3 → V)
    (ends : E → V × V) (adjacent : E → F × F)
    (hinj : ∀ f, Function.Injective (bKz f))
    (hdist : ∀ e, (adjacent e).1 ≠ (adjacent e).2)
    (hmem : ∀ e f, (∃ k, bKz f k = e) ↔
      f = (adjacent e).1 ∨ f = (adjacent e).2)
    (rP : ∀ f k,
      ({(ends (bKz f k)).1, (ends (bKz f k)).2} : Set V) =
        {corner f (k.succAbove 0), corner f (k.succAbove 1)}) :
    (a4f ends).transpose * a4f adjacent = 0 := by
  classical
  ext v f
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  simp_rw [adKl bKz adjacent hinj hdist hmem,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  simp_rw [adKk ends _ _ _ (rP f _)]
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  change ((if corner f 1 = v then 1 else 0) + (if corner f 2 = v then 1 else 0)) +
    (((if corner f 0 = v then 1 else 0) + (if corner f 2 = v then 1 else 0)) +
    ((if corner f 0 = v then 1 else 0) + (if corner f 1 = v then 1 else 0))) = 0
  let a : ZMod 2 := if corner f 0 = v then 1 else 0
  let b : ZMod 2 := if corner f 1 = v then 1 else 0
  let c : ZMod 2 := if corner f 2 = v then 1 else 0
  change (b + c) + ((a + c) + (a + b)) = 0
  calc
    _ = (a + a) + (b + b) + (c + c) := by ring
    _ = 0 := by simp only [CharTwo.add_self_eq_zero]
theorem r2c {V E : Type*} (ends : E → V × V)
    (e : E) (a b : V) (h : ({(ends e).1, (ends e).2} : Set V) = {a, b}) :
    Relation.EqvGen (fun x y => ∃ e, ends e = (x, y)) a b := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .rel _ _ ⟨e, Prod.ext h₁ h₂⟩
  · exact .symm _ _ (.rel _ _ ⟨e, Prod.ext h₁ h₂⟩)
theorem kzL {V E F : Type*}
    (bKz : F → Fin 3 → E) (corner : F → Fin 3 → V) (ends : E → V × V)
    (rP : ∀ f k,
      ({(ends (bKz f k)).1, (ends (bKz f k)).2} : Set V) =
        {corner f (k.succAbove 0), corner f (k.succAbove 1)})
    (f : F) (i j : Fin 3) :
    Relation.EqvGen (fun x y => ∃ e, ends e = (x, y)) (corner f i) (corner f j) := by
  have h₁ := r2c ends (bKz f 2) _ _ (rP f 2)
  have h₂ := r2c ends (bKz f 1) _ _ (rP f 1)
  change Relation.EqvGen _ (corner f 0) (corner f 1) at h₁
  change Relation.EqvGen _ (corner f 0) (corner f 2) at h₂
  have hbase : ∀ k, Relation.EqvGen (fun x y => ∃ e, ends e = (x, y))
      (corner f 0) (corner f k) := by
    intro k
    fin_cases k
    · exact .refl _
    · exact h₁
    · exact h₂
  exact .trans _ _ _ (.symm _ _ (hbase i)) (hbase j)
theorem adKn {V E F : Type*}
    (bKz : F → Fin 3 → E) (corner : F → Fin 3 → V)
    (ends : E → V × V) (adjacent : E → F × F)
    (hmem : ∀ e f, (∃ k, bKz f k = e) ↔
      f = (adjacent e).1 ∨ f = (adjacent e).2)
    (rP : ∀ f k,
      ({(ends (bKz f k)).1, (ends (bKz f k)).2} : Set V) =
        {corner f (k.succAbove 0), corner f (k.succAbove 1)})
    (hsurj : ∀ v, ∃ f k, corner f k = v)
    (ays : ghw adjacent) : ghw ends := by
  have aij : ∀ e f, (f = (adjacent e).1 ∨ f = (adjacent e).2) →
      ∃ i, corner f i = (ends e).1 := by
    intro e f hf
    obtain ⟨k, hk⟩ := (hmem e f).mpr hf
    have hh : (ends e).1 ∈
        ({corner f (k.succAbove 0), corner f (k.succAbove 1)} : Set V) := by
      rw [← rP f k, hk]
      exact Set.mem_insert _ _
    rcases Set.mem_insert_iff.mp hh with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨_, (Set.mem_singleton_iff.mp h).symm⟩
  have hstep : ∀ f g, (∃ e, adjacent e = (f, g)) →
      Relation.EqvGen (fun x y => ∃ e, ends e = (x, y)) (corner f 0) (corner g 0) := by
    rintro f g ⟨e, he⟩
    obtain ⟨i, hi⟩ := aij e f (Or.inl (congrArg Prod.fst he).symm)
    obtain ⟨j, hj⟩ := aij e g (Or.inr (congrArg Prod.snd he).symm)
    have hf := kzL bKz corner ends rP f 0 i
    have hg := kzL bKz corner ends rP g j 0
    rw [hi] at hf
    rw [hj] at hg
    exact .trans _ _ _ hf hg
  have q7 : ∀ f g,
      Relation.EqvGen (fun x y => ∃ e, ends e = (x, y)) (corner f 0) (corner g 0) := by
    intro f g
    induction ays f g with
    | rel a b hab => exact hstep a b hab
    | refl a => exact .refl _
    | symm a b hab ih => exact .symm _ _ ih
    | trans a b c hab hbc ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  intro v w
  obtain ⟨f, i, rfl⟩ := hsurj v
  obtain ⟨g, j, rfl⟩ := hsurj w
  exact .trans _ _ _ (kzL bKz corner ends rP f i 0)
    (.trans _ _ _ (q7 f g) (kzL bKz corner ends rP g 0 j))
end PoincareMT.Topology.Surface.Euler
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
structure aVx (M : Type u) [Qe M]
    [ChartedSpace (Qa ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] where
  map : ℝ → M
  smooth : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 2) ∞ map (Icc (0 : ℝ) 1)
  regular : ∀ t ∈ Ioo (0 : ℝ) 1,
    Function.Injective (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) map t)
structure auq (M : Type u) [Qe M]
    [ChartedSpace (Qa ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] where
  map : Qa ℝ (Fin 2) → M
  source : Set (Qa ℝ (Fin 2))
  hw7 : Qj source
  nw4 : ∃ a b c : Qa ℝ (Fin 2),
    source = convexHull ℝ ({a, b, c} : Set (Qa ℝ (Fin 2)))
  smooth : ContMDiffOn (𝓘(ℝ, Qa ℝ (Fin 2))) (𝓡 2) ∞ map source
  carrier : Set M
  bOw : carrier = map '' source
  chart : M
  cGO : carrier ⊆ (chartAt (Qa ℝ (Fin 2)) chart).source
  boundary : Fin 3 → aVx M
  bLg : frontier carrier = ⋃ i, (boundary i).map '' Icc (0 : ℝ) 1
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qe M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
def acU (s : Finset M) (r : M → ℝ) : Set M :=
  ⋃ p ∈ s, frontier ((chartAt (Qa ℝ (Fin 2)) p).symm ''
    closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p))
variable [T2Space M]
theorem r2f
    (s : Finset M) (r : M → ℝ) (hpos : ∀ p ∈ s, 0 < r p)
    (htarget : ∀ p ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).target)
    (hcover : (⋃ p ∈ s, (chartAt (Qa ℝ (Fin 2)) p).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) p p) (r p)) = (univ : Set M))
    (x : M) (hx : x ∉ acU s r) :
    ∃ p ∈ s,
      connectedComponentIn (acU s r)ᶜ x ⊆
        (chartAt (Qa ℝ (Fin 2)) p).symm ''
          ball (chartAt (Qa ℝ (Fin 2)) p p) (r p) ∧
      closure (connectedComponentIn (acU s r)ᶜ x) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).symm ''
          closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) ∧
      Qj (closure (connectedComponentIn (acU s r)ᶜ x)) ∧
      closure (connectedComponentIn (acU s r)ᶜ x) ⊆
        (chartAt (Qa ℝ (Fin 2)) p).source := by
  have bci : x ∈ ⋃ p ∈ s, (chartAt (Qa ℝ (Fin 2)) p).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) p p) (r p) := by
    rw [hcover]
    exact mem_univ x
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp bci
  have hinterior : interior ((chartAt (Qa ℝ (Fin 2)) p).symm ''
      closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p)) =
      (chartAt (Qa ℝ (Fin 2)) p).symm ''
        ball (chartAt (Qa ℝ (Fin 2)) p p) (r p) := by
    rw [nw5 p (htarget p hp), interior_closedBall _ (hpos p hp).ne']
  have xO : connectedComponentIn (acU s r)ᶜ x ⊆
      (chartAt (Qa ℝ (Fin 2)) p).symm ''
        ball (chartAt (Qa ℝ (Fin 2)) p p) (r p) := by
    rw [← hinterior]
    apply Poincare.Topology.beV
      isPreconnected_connectedComponentIn
    · apply disjoint_left.mpr
      intro y hy auv
      exact connectedComponentIn_subset (acU s r)ᶜ x hy
        (mem_iUnion₂.mpr ⟨p, hp, auv⟩)
    · exact ⟨x, mem_connectedComponentIn hx, hinterior.symm ▸ hxp⟩
  have hclosure : closure (connectedComponentIn (acU s r)ᶜ x) ⊆
      (chartAt (Qa ℝ (Fin 2)) p).symm ''
        closedBall (chartAt (Qa ℝ (Fin 2)) p p) (r p) := by
    rw [← r2g p (hpos p hp) (htarget p hp)]
    exact closure_mono xO
  exact ⟨p, hp, xO, hclosure,
    (e6u p (htarget p hp)).of_isClosed_subset isClosed_closure hclosure,
    hclosure.trans (adKx p (htarget p hp))⟩
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Topology
namespace Poincare.VectorBundle
variable {B : Type*} [Qe B]
  {F : Type*} [Qd F] [Qh ℝ F]
  {E : B → Type*} [Qe (TotalSpace F E)]
  [∀ x, Qd (E x)] [∀ x, Qo ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [Qq F E]
  {I : Type*}
def dcC (I : Type*) : Set (B × (I → TotalSpace F E)) :=
  {q | ∀ i, (q.2 i).1 = q.1}
namespace bmX
def vector (q : dcC (F := F) (E := E) I) (i : I) : E q.val.1 :=
  cast (congrArg E (q.property i)) (q.val.2 i).2
omit [Qe B] [Qd F] [Qh ℝ F]
  [Qe (TotalSpace F E)] [∀ x, Qo ℝ (E x)]
  [∀ x, Qd (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [Qq F E] in
lemma r5f (q : dcC (F := F) (E := E) I) (i : I) :
    (⟨q.val.1, vector q i⟩ : TotalSpace F E) = q.val.2 i := by
  exact TotalSpace.mk_cast (q.property i) (q.val.2 i).2
omit [Qd F] [Qh ℝ F]
  [∀ x, Qo ℝ (E x)] [∀ x, Qd (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [Qq F E] in
lemma lG4 (i : I) :
    Qc (fun q : dcC (F := F) (E := E) I =>
      (⟨q.val.1, vector q i⟩ : TotalSpace F E)) := by
  simp only [r5f]
  exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
lemma continuous_inner (i j : I) :
    Qc (fun q : dcC (F := F) (E := E) I =>
      inner ℝ (vector q i) (vector q j)) :=
  (lG4 i).inner_bundle (lG4 j)
end bmX
omit [Qh ℝ F] [∀ x, Qo ℝ (E x)]
  [VectorBundle ℝ F E] [Qq F E] in
lemma adQ6 [T2Space B] :
    IsClosed (dcC (F := F) (E := E) I) := by
  have heq : dcC (F := F) (E := E) I =
      ⋂ i, {q : B × (I → TotalSpace F E) | (q.2 i).1 = q.1} := by
    ext q
    simp only [dcC, mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_eq
    ((FiberBundle.continuous_proj F E).comp ((continuous_apply i).comp continuous_snd))
    continuous_fst
theorem wnj [Fintype I] [T2Space B]
    [LocallyCompactSpace B] [FiniteDimensional ℝ F]
    {K : Set B} (hK : Qj K) :
    Qj {q : dcC (F := F) (E := E) I |
      q.val.1 ∈ K ∧ Orthonormal ℝ (bmX.vector q)} := by
  classical
  let D : Set (TotalSpace F E) := {q | q.1 ∈ K ∧ ‖q.2‖ ≤ 1}
  have hD : Qj D := kJU hK 1
  have ad7 : Qj (K ×ˢ Set.pi univ (fun _ : I => D)) :=
    hK.prod (isCompact_univ_pi fun _ => hD)
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val : dcC (F := F) (E := E) I → B × (I → TotalSpace F E)) :=
    adQ6.isClosedEmbedding_subtypeVal
  have horth : IsClosed {q : dcC (F := F) (E := E) I |
      Orthonormal ℝ (bmX.vector q)} := by
    have heq : {q : dcC (F := F) (E := E) I |
        Orthonormal ℝ (bmX.vector q)} =
        ⋂ i, ⋂ j, {q | inner ℝ (bmX.vector q i) (bmX.vector q j) =
          if i = j then 1 else 0} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, orthonormal_iff_ite]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (bmX.continuous_inner i j) continuous_const
  have hclosed : IsClosed {q : dcC (F := F) (E := E) I |
      q.val.1 ∈ K ∧ Orthonormal ℝ (bmX.vector q)} :=
    (hK.isClosed.preimage (continuous_fst.comp continuous_subtype_val)).inter horth
  apply (hemb.isCompact_preimage ad7).of_isClosed_subset hclosed
  intro q hq
  refine ⟨hq.1, ?_⟩
  intro i _
  refine ⟨(q.property i).symm ▸ hq.1, ?_⟩
  have hnorm : ‖(q.val.2 i).2‖ = ‖bmX.vector q i‖ :=
    congrArg (fun z : TotalSpace F E => ‖z.2‖) (bmX.r5f q i).symm
  rw [hnorm, hq.2.norm_eq_one i]
end Poincare.VectorBundle
end
