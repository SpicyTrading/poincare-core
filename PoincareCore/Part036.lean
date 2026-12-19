/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors
Copyright 2026 Scott Armstrong and Julia Kempe -/
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Algebra.Field.Periodic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Data.Real.Pointwise
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic.Module
import PoincareCore.Part031
import PoincareCore.Part032
import PoincareCore.Part033
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => HasCompactSupport
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ContDiff
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => IsManifold
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => IsCompact
local notation:max "Qk" => DifferentiableAt
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => NormedSpace
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => TendstoUniformlyOn
local notation:max "Qr" => Continuous
local notation:max "Qs" => CompleteSpace
local notation:max "Qt" => MDifferentiableAt
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => ConnectedSpace
local notation:max "Qx" => FundamentalGroup
local notation:max "Qy" => BoundedContinuousFunction
local notation:max "Qz" => OpenPartialHomeomorph
local notation:max "Ja" => MeasurableSet
local notation:max "Jb" => IsSimplyConnected
local notation:max "Jc" => IsLocalDiffeomorphOn
local notation:max "Jd" => StrictMono
local notation:max "Je" => ContMDiffAt
local notation:max "Jf" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped unitInterval
namespace VanKampen
variable {X G : Type*} [Qc X] [Group G]
  (U V : Set X) (hUV : Jb (U ∩ V))
  (b : U) (hb : b.1 ∈ V)
private def djp {U : Set X} (V : Set X) (b : U) (hb : b.1 ∈ V) : V := ⟨b.1, hb⟩
private noncomputable def jdF
    (f : Qx U b →* G)
    (g : Qx V (djp V b hb) →* G) :
    buB (cover U V) Gᵐᵒᵖ where
  value p := f.op ((d2m U V hUV b hb).value p) *
    g.op ((d2m V U (inter_comm U V ▸ hUV) (djp V b hb) b.2).value p)
  map_const x := by simp only [buB.map_const, map_one, one_mul]
  square H i hH := by
    cases i with
    | false =>
      have hU : ∀ z, H z ∈ U := hH
      simp only [d2m,
        dwS V U _ _ _ (H.bNJ 0) (fun t => hU (t, 0)),
        dwS V U _ _ _ (H.bNK 1) (fun t => hU (1, t)),
        dwS V U _ _ _ (H.bNK 0) (fun t => hU (0, t)),
        dwS V U _ _ _ (H.bNJ 1) (fun t => hU (t, 1)), map_one, mul_one]
      exact (map_mul f.op _ _).symm.trans
        ((congrArg f.op ((d2m U V hUV b hb).square H false hH)).trans
          (map_mul f.op _ _))
    | true =>
      have hV : ∀ z, H z ∈ V := hH
      simp only [d2m,
        dwS U V _ _ _ (H.bNJ 0) (fun t => hV (t, 0)),
        dwS U V _ _ _ (H.bNK 1) (fun t => hV (1, t)),
        dwS U V _ _ _ (H.bNK 0) (fun t => hV (0, t)),
        dwS U V _ _ _ (H.bNJ 1) (fun t => hV (t, 1)), map_one, one_mul]
      exact (map_mul g.op _ _).symm.trans
        ((congrArg g.op ((d2m V U (inter_comm U V ▸ hUV)
          (djp V b hb) b.2).square H false hH)).trans (map_mul g.op _ _))
variable (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
  (f : Qx U b →* G)
  (g : Qx V (djp V b hb) →* G)
private noncomputable def nK9 : Qx X b.1 →* G :=
  ((jdF U V hUV b hb f g).global (dvo U V hU hV)
    (dvp U V hcover)).toMonoidHom b.1
private theorem aeVP (a : Qx U b) :
    nK9 U V hUV b hb hU hV hcover f g (FundamentalGroup.map (inclusion U) b a) =
      f (jdD U V hU hV hcover hUV b hb
        (FundamentalGroup.map (inclusion U) b a)) := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk a =>
    change MulOpposite.unop ((jdF U V hUV b hb f g).extend _ _
      (a.map (inclusion U).continuous).toContinuousMap) =
        f (MulOpposite.unop ((d2m U V hUV b hb).extend _ _
          (a.map (inclusion U).continuous).toContinuousMap))
    rw [buB.fyw _ _ _ _ false (fun t => (a t).2),
      buB.fyw _ _ _ _ false (fun t => (a t).2)]
    simp only [jdF, d2m,
      dwS V U _ _ _ (a.map (inclusion U).continuous).toContinuousMap
        (fun t => (a t).2), map_one, mul_one]
    rfl
private theorem aeVQ (a : Qx V (djp V b hb)) :
    nK9 U V hUV b hb hU hV hcover f g
      (FundamentalGroup.map (inclusion V) (djp V b hb) a) =
      g (jdD V U hV hU (union_comm U V ▸ hcover)
        (inter_comm U V ▸ hUV) (djp V b hb) b.2
          (FundamentalGroup.map (inclusion V) (djp V b hb) a)) := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk a =>
    change MulOpposite.unop ((jdF U V hUV b hb f g).extend _ _
      (a.map (inclusion V).continuous).toContinuousMap) =
        g (MulOpposite.unop ((d2m V U (inter_comm U V ▸ hUV)
          (djp V b hb) b.2).extend _ _
            (a.map (inclusion V).continuous).toContinuousMap))
    rw [buB.fyw _ _ _ _ true (fun t => (a t).2),
      buB.fyw _ _ _ _ false (fun t => (a t).2)]
    simp only [jdF, d2m,
      dwS U V _ _ _ (a.map (inclusion V).continuous).toContinuousMap
        (fun t => (a t).2), map_one, one_mul]
    rfl
include hUV hb hU hV hcover in
theorem adrT :
    ∃ φ : Qx X b.1 →* G,
      f.range ≤ φ.range ∧ g.range ≤ φ.range := by
  refine ⟨nK9 U V hUV b hb hU hV hcover f g, ?_, ?_⟩
  · rintro z ⟨a, rfl⟩
    let e := MulAut.conj (G := Qx U b) (nK5 U V hUV b hb)⁻¹
    refine ⟨FundamentalGroup.map (inclusion U) b (e.symm a), ?_⟩
    rw [aeVP]
    have he := DFunLike.congr_fun
      (snb U V hU hV hcover hUV b hb) (e.symm a)
    change jdD U V hU hV hcover hUV b hb
      (FundamentalGroup.map (inclusion U) b (e.symm a)) = e (e.symm a) at he
    rw [he, e.apply_symm_apply]
  · rintro z ⟨a, rfl⟩
    let e := MulAut.conj (G := Qx V (djp V b hb))
      (nK5 V U (inter_comm U V ▸ hUV) (djp V b hb) b.2)⁻¹
    refine ⟨FundamentalGroup.map (inclusion V) (djp V b hb) (e.symm a), ?_⟩
    rw [aeVQ]
    have he := DFunLike.congr_fun
      (snb V U hV hU (union_comm U V ▸ hcover)
        (inter_comm U V ▸ hUV) (djp V b hb) b.2) (e.symm a)
    change jdD V U hV hU (union_comm U V ▸ hcover)
      (inter_comm U V ▸ hUV) (djp V b hb) b.2
      (FundamentalGroup.map (inclusion V) (djp V b hb) (e.symm a)) =
        e (e.symm a) at he
    rw [he, e.apply_symm_apply]
end VanKampen
end
end
section
open Set
open scoped unitInterval
namespace VanKampen
variable {X : Type*} [Qc X] (U V : Set X)
noncomputable def anchor (b : U) (x : X) : U := by
  classical
  exact if hx : x ∈ U then ⟨x, hx⟩ else b
omit [Qc X] in
theorem d0j (b : U) (x : X) (hx : x ∈ U) : anchor U b x = ⟨x, hx⟩ := by
  simp only [anchor, dif_pos hx]
omit [Qc X] in
theorem gXU (b : U) (hb : b.1 ∈ V) (x : X) (hx : x ∈ V) :
    (anchor U b x).1 ∈ V := by
  classical
  by_cases hxU : x ∈ U
  · simpa only [anchor, dif_pos hxU] using hx
  · simpa only [anchor, dif_neg hxU] using hb
omit [Qc X] in
private theorem aeVO (hcover : U ∪ V = univ) (x : X) (hx : x ∉ U) :
    x ∈ V := (show x ∈ U ∪ V from hcover.symm ▸ mem_univ x).resolve_left hx
noncomputable def eP7 (hcover : U ∪ V = univ) (hV : Jb V)
    (b : U) (hb : b.1 ∈ V) (x : X) : Path (anchor U b x).1 x := by
  classical
  let : SimplyConnectedSpace V := hV
  exact if hx : x ∈ U then
    (Path.refl x).cast (congrArg Subtype.val (d0j U b x hx)) rfl
  else
    ((PathConnectedSpace.somePath (⟨b.1, hb⟩ : V)
      ⟨x, aeVO U V hcover x hx⟩).map continuous_subtype_val).cast
        (by simp only [anchor, dif_neg hx]) rfl
theorem e4T (hcover : U ∪ V = univ) (hV : Jb V)
    (b : U) (hb : b.1 ∈ V) (x : X) (hx : x ∈ U) (t : unitInterval) :
    eP7 U V hcover hV b hb x t = x := by
  simp only [eP7, dif_pos hx, Path.cast_coe, Path.refl_apply]
theorem kpv (hcover : U ∪ V = univ) (hV : Jb V)
    (b : U) (hb : b.1 ∈ V) (x : X) (hx : x ∈ V) (t : unitInterval) :
    eP7 U V hcover hV b hb x t ∈ V := by
  classical
  by_cases hxU : x ∈ U
  · simpa only [e4T U V hcover hV b hb x hxU t] using hx
  · simp only [eP7, dif_neg hxU, Path.cast_coe, Path.map_coe, Function.comp_apply]
    exact Subtype.prop _
set_option backward.isDefEq.respectTransparency false in
theorem aeVM (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hVs : Jb V) (hW : Jb (U ∩ V))
    (b : U) (hb : b.1 ∈ V) (x y : U) (q : Path.Homotopic.Quotient x.1 y.1) :
    ∃ p : Path.Homotopic.Quotient x y, p.map (inclusion U) = q := by
  classical
  let c := eP7 U V hcover hVs b hb
  let P : ∀ {x y : X}, Path.Homotopic.Quotient x y → Prop := fun {x y} p =>
    ∃ r : Path.Homotopic.Quotient (anchor U b x) (anchor U b y),
      p = (Path.Homotopic.Quotient.mk (c x)).symm.trans
        ((r.map (inclusion U)).trans (Path.Homotopic.Quotient.mk (c y)))
  have hgen : ∀ {a d : X} (p : Path.Homotopic.Quotient a d), P p := by
    intro a d p
    refine Path.kpu (cover U V)
      (dvo U V hU hV) (eq_univ_of_univ_subset (dvp U V hcover))
      P ?_ ?_ ?_ p
    · intro a
      refine ⟨Path.Homotopic.Quotient.refl (anchor U b a), ?_⟩
      simp only [Path.Homotopic.Quotient.map_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.symm_trans]
    · intro a d e p q hp hq
      obtain ⟨p', hp⟩ := hp
      obtain ⟨q', hq⟩ := hq
      refine ⟨p'.trans q', ?_⟩
      rw [hp, hq, Path.Homotopic.Quotient.map_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.iZ2]
    · intro a d p i hp
      cases i with
      | false =>
        change ∀ t, p t ∈ U at hp
        have ha : a ∈ U := by simpa using hp 0
        have hd : d ∈ U := by simpa using hp 1
        let pU : Path (anchor U b a) (anchor U b d) :=
          ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩,
            Subtype.ext (by simpa only [d0j U b a ha] using p.source),
            Subtype.ext (by simpa only [d0j U b d hd] using p.target)⟩
        refine ⟨Path.Homotopic.Quotient.mk pU, ?_⟩
        exact (Path.Homotopic.Quotient.eq.mpr
          (Path.Homotopic.iZ3 (c a) (c d) (pU.map (inclusion U).continuous) p
            (e4T U V hcover hVs b hb a ha)
            (e4T U V hcover hVs b hb d hd) (fun _ => rfl))).symm
      | true =>
        change ∀ t, p t ∈ V at hp
        have ha : a ∈ V := by simpa using hp 0
        have hd : d ∈ V := by simpa using hp 1
        let : SimplyConnectedSpace (U ∩ V : Set X) := hW
        let pW := PathConnectedSpace.somePath
          (⟨(anchor U b a).1, (anchor U b a).2, gXU U V b hb a ha⟩ :
            (U ∩ V : Set X))
          ⟨(anchor U b d).1, (anchor U b d).2, gXU U V b hb d hd⟩
        let pU : Path (anchor U b a) (anchor U b d) :=
          pW.map (dvr U V).continuous
        let r := (c a).symm.trans ((pU.map (inclusion U).continuous).trans (c d))
        have hrange : Set.range r ⊆ V := by
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact union_subset
            (range_subset_iff.mpr (kpv U V hcover hVs b hb a ha))
            (union_subset (range_subset_iff.mpr (fun t => (pW t).2.2))
              (range_subset_iff.mpr (kpv U V hcover hVs b hb d hd)))
        refine ⟨Path.Homotopic.Quotient.mk pU, ?_⟩
        exact Path.Homotopic.Quotient.eq.mpr
          (hVs.rpb p r hp (range_subset_iff.mp hrange))
  obtain ⟨r, hr⟩ := hgen q
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  let r' : Path x y := r.cast (d0j U b x.1 x.2).symm (d0j U b y.1 y.2).symm
  refine ⟨Path.Homotopic.Quotient.mk r', ?_⟩
  have h := Path.Homotopic.iZ3 (c x.1) (c y.1)
    (r.map (inclusion U).continuous) (r'.map (inclusion U).continuous)
    (e4T U V hcover hVs b hb x.1 x.2)
    (e4T U V hcover hVs b hb y.1 y.2) (fun _ => rfl)
  exact (hr.trans (Path.Homotopic.Quotient.eq.mpr h)).symm
end VanKampen
end
section
open CategoryTheory Limits
open scoped BigOperators
universe u
namespace Poincare.Topology
noncomputable section
variable {X Y : Type u} [Qc X] [Qc Y]
private theorem nKK (n : Nat) (f : C(X, Y))
    (s : C(anC n, X)) (a : ULift.{u} Int) :
    (aju.map (TopCat.ofHom f)).f n (ako s a) =
      ako (f.comp s) a :=
  congrArg (fun k => k a) (ekU s f)
private theorem cXS {A B : ModuleCat.{u} Int} (f : A ⟶ B)
    (a : Int) (z : A) : f (a • z) = a • f z :=
  map_zsmul f.hom.toAddMonoidHom a z
theorem aeUb (f : C(X, Y)) (p q : Nat)
    (c : (zY X).X (p + q)) (phi : (aWQ Y).X q) :
    (aju.map (TopCat.ofHom f)).f p
      (aMR p q c ((ao1
        (aju.map (TopCat.ofHom f))).f q phi)) =
    aMR p q ((aju.map (TopCat.ofHom f)).f (p + q) c) phi := by
  classical
  rw [cFP (p + q) c]
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  let a := aCU X (p + q) c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • ako s (ULift.up 1) := by
    conv_lhs => rw [ha, cXS]
  change (aju.map (TopCat.ofHom f)).f p
    (aMR p q (ako s a) _) =
      aMR p q ((aju.map (TopCat.ofHom f)).f (p + q)
        (ako s a)) phi
  rw [hg, cqD, cXS, cXS,
    cqD, nKK, gkk,
    gkk, cXS, nKK]
  congr 1
  rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
  congr 1
  change ((show (zY Y).X q ⟶ akY from phi)
      ((aju.map (TopCat.ofHom f)).f q
        (ako (s.comp (cFT p q)) (ULift.up 1)))).down = _
  rw [nKK]
end
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory Limits
universe u v
namespace Poincare.Topology
variable {X : Type u} [Qc X] {I : Type v}
private theorem aeVj (U : I → Set X) (A : Set X)
    (n : Nat) (c : (zY A).X n)
    (hc : c ∈ awu (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (ahU A).f n c ∈ awu U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : awu V n ≤
      (awu U n).comap ((ahU A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (ekU s.val v)
    change (ahU A).f n (ako s.val (ULift.up 1)) =
      ako (v.comp s.val) (ULift.up 1) at he
    change (ahU A).f n (ako s.val (ULift.up 1))
      ∈ awu U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc
def e8t (U : I → Set X) (A : Set X) :
    bYM (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      bYM U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (awu V n) := (awu V n).module
    letI : Module Int (awu U n) := (awu U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (awu U n)
      (((ahU A).f n).hom.domRestrict (awu V n))
      (fun c => aeVj U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((ahU A).comm i j)
theorem kE9 (U : I → Set X) (A : Set X) :
    e8t U A ≫ a8l U =
      a8l (fun i => (Subtype.val : A → X) ⁻¹' U i) ≫
        ahU A := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl
theorem aeVk (U : I → Set X) (A : Set X) :
    Mono (e8t U A) := by
  let : Mono (ahU A) := cNN A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((ahU A).f n)).mp inferInstance
  exact congrArg Subtype.val h
abbrev nKZ (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (e8t U A)
abbrev nK0 (U : I → Set X) (A : Set X) :
    bYM U ⟶ nKZ U A :=
  cokernel.π (e8t U A)
def g5I (U : I → Set X) (A : Set X) :
    nKZ U A ⟶ ahz A :=
  cokernel.map (e8t U A) (ahU A)
    (a8l (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (a8l U) (kE9 U A)
theorem nK1 (U : I → Set X) (A : Set X) :
    nK0 U A ≫ g5I U A =
      a8l U ≫ agk A :=
  cokernel.π_desc _ _ _
theorem aeVl
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (g5I U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have dUY : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (e8t U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := aeVk U A }
  let φ : S ⟶ cqf A :=
    { τ₁ := a8l V
      τ₂ := a8l U
      τ₃ := g5I U A
      comm₁₂ := kE9 U A
      comm₂₃ := (nK1 U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (bRw A)
    (nJ1 V hV dUY)
    (nJ1 U hU hcover)
theorem smY
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (g5I U A) n) := by
  let := aeVl U hU hcover A
  infer_instance
end Poincare.Topology
end
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem dPG
    {E F : ℕ → Type*}
    [∀ i, Qi (E i)] [∀ i, Qo ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, Qi (F i)] [∀ i, Qo ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    {Ω : ∀ i, Set (E i)} (hΩ : ∀ i, IsOpen (Ω i))
    (f : ∀ i, ℕ → E i → F i)
    (hf : ∀ i k, Qh ℝ ∞ (f i k) (Ω i))
    (hbound : ∀ i K, Qj K → K ⊆ Ω i →
      ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (f i k) x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, Jd σ ∧ ∃ f₀ : ∀ i, E i → F i,
      (∀ i, Qh ℝ ∞ (f₀ i) (Ω i)) ∧
        ∀ i m K, Qj K → K ⊆ Ω i → Qq
          (fun k => iteratedFDeriv ℝ m (f i (σ k)))
          (iteratedFDeriv ℝ m (f₀ i)) atTop K := by
  let e : ∀ i, Qa ℝ (Fin (Module.finrank ℝ (E i))) ≃L[ℝ] E i :=
    fun i => (toEuclidean (E := E i)).symm
  have aWT (i : ℕ) : ax4
      ((e i) ⁻¹' Ω i) (fun k => f i k ∘ e i) := by
    intro K hK hKΩ m
    obtain ⟨B, hB⟩ := hbound i (e i '' K) (hK.image (e i).continuous)
      (image_subset_iff.mpr hKΩ) m
    refine ⟨B * ‖(e i).toContinuousLinearMap‖ ^ m, ?_⟩
    filter_upwards [hB] with k hk x hx
    exact (fgZ (e i) (f i k) m x).trans
      (mul_le_mul_of_nonneg_right (hk (e i x) (mem_image_of_mem (e i) hx)) (by positivity))
  obtain ⟨σ, hσ, G, hG, nQ⟩ := llP
    (fun i => (hΩ i).preimage (e i).continuous) (fun i k => f i k ∘ e i)
    (fun i k => (hf i k).comp_continuousLinearMap (e i).toContinuousLinearMap) aWT
  refine ⟨σ, hσ, (fun i => G i ∘ (e i).symm), ?_, ?_⟩
  · intro i
    have h := (hG i).comp_continuousLinearMap (e i).symm.toContinuousLinearMap
    simpa [Function.comp_def, ContinuousLinearEquiv.coe_coe] using h
  · intro i
    have h := eSi (e i).symm (nQ i)
    simpa [Function.comp_def] using h
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {E : Type*} [Qi E] [Qo ℝ E]
theorem aeK6
    {U : Set E} (hU : IsOpen U) {a : ℕ → E → E}
    (cC4 : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (a k) W)
    (bDe : ∀ m K, Qj K → K ⊆ U → Qq
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop K) :
    (∀ z ∈ (Prod.snd : ℝ × E → E) ⁻¹' U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (fun y : ℝ × E => (y.1, a k y.2)) W) ∧
      ∀ m K, Qj K → K ⊆ (Prod.snd : ℝ × E → E) ⁻¹' U → Qq
        (fun k => iteratedFDeriv ℝ m (fun y : ℝ × E => (y.1, a k y.2)))
        (iteratedFDeriv ℝ m id) atTop K := by
  obtain ⟨si3, aeK7⟩ := j3U
    (ContinuousLinearMap.snd ℝ ℝ E) hU contDiff_id.contDiffOn cC4 bDe
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨W, hW, hzW, hks⟩ := si3 z hz
    exact ⟨W, hW, hzW, hks.mono fun k hk => contDiff_fst.contDiffOn.prodMk hk⟩
  · intro m K hK hKU
    have hpair : Qq
        (fun k z => (iteratedFDeriv ℝ m (Prod.fst : ℝ × E → ℝ) z,
          iteratedFDeriv ℝ m (fun y : ℝ × E => a k y.2) z))
        (fun z => (iteratedFDeriv ℝ m (Prod.fst : ℝ × E → ℝ) z,
          iteratedFDeriv ℝ m (Prod.snd : ℝ × E → E) z)) atTop K := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (aeK7 m K hK hKU) ε hε]
        with k hk z hz
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
        Function.comp_def, id_eq, ContinuousLinearMap.coe_snd'] using hk z hz
    let prod := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => ℝ × E) ℝ E
    have hprod := prod.isometry.uniformContinuous.comp_tendstoUniformlyOn hpair
    apply (hprod.congr ?_).congr_right ?_
    · filter_upwards [b6v hK hKU si3]
        with k hk z hz
      exact (iteratedFDeriv_prodMk contDiffAt_fst (hk z hz)
        (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).symm
    · intro z _
      exact (iteratedFDeriv_prodMk contDiffAt_fst
        (contDiffAt_snd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) z)
        (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).symm
theorem zov
    [FiniteDimensional ℝ E]
    {J : Set ℝ} {U : Set E} (hJ : IsOpen J) (hU : IsOpen U)
    {a : ℕ → E → E}
    {B : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    {B₀ : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB₀ : Qh ℝ ∞ B₀ (J ×ˢ U))
    (cC4 : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (a k) W)
    (bfK : ∀ z ∈ J ×ˢ U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (B k) W)
    (bDe : ∀ m K, Qj K → K ⊆ U → Qq
      (fun k => iteratedFDeriv ℝ m (a k)) (iteratedFDeriv ℝ m id) atTop K)
    (bfW : ∀ m K, Qj K → K ⊆ J ×ˢ U → Qq
      (fun k => iteratedFDeriv ℝ m (B k)) (iteratedFDeriv ℝ m B₀) atTop K) :
    (∀ z ∈ J ×ˢ U, ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ J ×ˢ U ∧ ∀ᶠ k in atTop,
      Qh ℝ ∞ (fun y : ℝ × E => (B k (y.1, a k y.2)).bilinearComp
        (fderiv ℝ (a k) y.2) (fderiv ℝ (a k) y.2)) W) ∧
      ∀ m K, Qj K → K ⊆ J ×ˢ U → Qq
        (fun k => iteratedFDeriv ℝ m (fun y : ℝ × E => (B k (y.1, a k y.2)).bilinearComp
          (fderiv ℝ (a k) y.2) (fderiv ℝ (a k) y.2)))
        (iteratedFDeriv ℝ m B₀) atTop K := by
  let T := E →L[ℝ] E →L[ℝ] ℝ
  let : Qi T := inferInstance
  let : Qo ℝ T := inferInstance
  let : Qi (E →L[ℝ] E) := inferInstance
  let : Qo ℝ (E →L[ℝ] E) := inferInstance
  let flip : T →L[ℝ] T :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let op : T →L[ℝ] (E →L[ℝ] E) →L[ℝ] T :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] E) T T flip).comp
      (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
  have hop (b : T) (A : E →L[ℝ] E) : op b A = (b.comp A).flip := rfl
  have hJU := hJ.prod hU
  obtain ⟨aeK8, aeK9⟩ := aeK6 hU cC4 bDe
  obtain ⟨c3u, dUs⟩ := jN0 hJU hJU
    hB₀ contDiff_id.contDiffOn (fun _ hz => hz) bfK
    (fun z hz => aeK8 z hz.2)
    (bfW) (fun m K hK hKU => aeK9 m K hK (fun z hz => (hKU hz).2))
  have czL : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (fderiv ℝ (a k)) W := by
    intro x hx
    obtain ⟨W, hW, hxW, hks⟩ := cC4 x hx
    exact ⟨W, hW, hxW, hks.mono fun k hk => hk.fderiv_of_isOpen hW (by simp)⟩
  have cTa : ∀ m K, Qj K → K ⊆ U → Qq
      (fun k => iteratedFDeriv ℝ m (fderiv ℝ (a k)))
      (iteratedFDeriv ℝ m (fun _ : E => ContinuousLinearMap.id ℝ E)) atTop K := by
    intro m K hK hKU
    have hid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun x => fderiv_id
    simpa only [hid] using dj5 m (bDe (m + 1) K hK hKU)
  obtain ⟨aeLa, aeLb⟩ := j3U
    (ContinuousLinearMap.snd ℝ ℝ E) hU contDiff_const.contDiffOn czL cTa
  have si4 : ∀ z ∈ J ×ˢ U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (fun y : ℝ × E => fderiv ℝ (a k) y.2) W :=
    fun z hz => aeLa z hz.2
  have si5 : ∀ m K, Qj K → K ⊆ J ×ˢ U → Qq
      (fun k => iteratedFDeriv ℝ m (fun y : ℝ × E => fderiv ℝ (a k) y.2))
      (iteratedFDeriv ℝ m (fun _ : ℝ × E => ContinuousLinearMap.id ℝ E)) atTop K :=
    fun m K hK hKU => aeLb m K hK (fun z hz => (hKU hz).2)
  obtain ⟨eWO, dEz⟩ := fkf hJU op
    hB₀ contDiff_const.contDiffOn
    (fun z hz => let ⟨W, hW, hzW, _, hks⟩ := c3u z hz; ⟨W, hW, hzW, hks⟩)
    si4 dUs si5
  have cIQ : Qh ℝ ∞ (fun y => op (B₀ y) (ContinuousLinearMap.id ℝ E)) (J ×ˢ U) :=
    op.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hB₀ contDiff_const.contDiffOn
  have kJ := fkf hJU op cIQ
    contDiff_const.contDiffOn
    (fun z hz => let ⟨W, hW, hzW, _, hks⟩ := eWO z hz; ⟨W, hW, hzW, hks⟩)
    si4 dEz si5
  simpa only [hop, Function.comp_apply, ContinuousLinearMap.bilinearComp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_flip] using kJ
end Poincare.Analysis.Calculus
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem lDm
    {E : Type*} [Qi E] [Qo ℝ E] [FiniteDimensional ℝ E]
    {U V : Set E} (hV : IsOpen V)
    {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {a : ℕ → E → E}
    (bfK : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (B k) W)
    (cC4 : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (a k) W)
    (bfW : ∀ m K, Qj K → K ⊆ U → Qq
      (fun k => iteratedFDeriv ℝ m (B k)) (fun _ => 0) atTop K)
    (aHQ : ∀ K, Qj K → K ⊆ V → ∀ m, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (a k) x‖ ≤ C)
    (lgr : ∀ K, Qj K → K ⊆ V → ∃ T,
      Qj T ∧ T ⊆ U ∧ ∀ᶠ k in atTop, MapsTo (a k) K T) :
    (∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (fun y => (B k (a k y)).bilinearComp
        (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)) W) ∧
      ∀ m K, Qj K → K ⊆ V → Qq
        (fun k => iteratedFDeriv ℝ m (fun y => (B k (a k y)).bilinearComp
          (fderiv ℝ (a k) y) (fderiv ℝ (a k) y)))
        (fun _ => 0) atTop K := by
  let T := E →L[ℝ] E →L[ℝ] ℝ
  let : Qi T := inferInstance
  let : Qo ℝ T := inferInstance
  let : Qi (E →L[ℝ] E) := inferInstance
  let : Qo ℝ (E →L[ℝ] E) := inferInstance
  let flip : T →L[ℝ] T :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let op : T →L[ℝ] (E →L[ℝ] E) →L[ℝ] T :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] E) T T flip).comp
      (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
  have hop (b : T) (A : E →L[ℝ] E) : op b A = (b.comp A).flip := rfl
  obtain ⟨c3u, dUs⟩ := aeLf hV
    bfK cC4 (fun m K hK hKU => (bfW m K hK hKU).congr_right (fun _ _ => by simp))
    aHQ lgr
  have czL : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ᶠ k in atTop, Qh ℝ ∞ (fderiv ℝ (a k)) W := by
    intro x hx
    obtain ⟨W, hW, hxW, hks⟩ := cC4 x hx
    exact ⟨W, hW, hxW, hks.mono fun k hk => hk.fderiv_of_isOpen hW (by simp)⟩
  have crV : ∀ K, Qj K → K ⊆ V → ∀ m, ∃ C : ℝ,
      ∀ᶠ k in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (fderiv ℝ (a k)) x‖ ≤ C := by
    intro K hK hKV m
    simpa only [norm_iteratedFDeriv_fderiv] using aHQ K hK hKV (m + 1)
  obtain ⟨eWO, dEz⟩ := si6 hV op
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := c3u x hx; ⟨W, hW, hxW, hks⟩)
    czL (fun m K hK hKV => (dUs m K hK hKV).congr_right (fun _ _ => by simp)) crV
  have kJ := si6 hV op
    (fun x hx => let ⟨W, hW, hxW, _, hks⟩ := eWO x hx; ⟨W, hW, hxW, hks⟩)
    czL dEz crV
  simpa only [hop, Function.comp_apply, ContinuousLinearMap.bilinearComp] using kJ
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
  RealInnerProductSpace
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem nAN
    {Ω : Set E} (asU : IsOpen Ω)
    {Ω'' : Set E} (cqr : IsOpen Ω'')
    (cqs : Qj (closure Ω''))
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (dws : Metric.cthickening h₀ (closure Ω'') ⊆ Ω)
    {w : E → ℝ}
    (bik : MemLp w 2 ((volume : Measure E).restrict Ω))
    (k : Fin d) {M : ℝ} (aRD : 0 ≤ M)
    (h_bdd : ∀ h : ℝ, 0 < |h| → |h| ≤ h₀ →
      eLpNorm (oI k h w) 2 ((volume : Measure E).restrict Ω'')
        ≤ ENNReal.ofReal M) :
    ∃ g : E → ℝ,
      MemLp g 2 ((volume : Measure E).restrict Ω'') ∧
      (∀ φ : E → ℝ, Qe ℝ (⊤ : ℕ∞) φ → Qb φ →
        tsupport φ ⊆ Ω'' →
        (∫ x in Ω'', w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)) =
          -(∫ x in Ω'', g x * φ x)) ∧
      eLpNorm g 2 ((volume : Measure E).restrict Ω'') ≤ ENNReal.ofReal M := by
  have aesv : closure Ω'' ⊆ Ω :=
    (Metric.self_subset_cthickening (δ := h₀) (closure Ω'')).trans dws
  set cFK : Lp ℝ 2 ((volume : Measure E).restrict Ω'') :=
    jbr (d := d) (Ω := Ω) (Ω'' := Ω'') bik k with aesw
  refine ⟨⇑cFK, ?_, ?_, ?_⟩
  · exact Lp.memLp cFK
  · intro φ aBv aBu seN
    set elW : cdT (d := d) Ω'' :=
      ⟨φ, aBv, aBu, seN⟩ with afIr
    have aesx :=
      aerC (d := d) asU cqr
        cqs hh₀ dws bik k aRD h_bdd elW
    have aesy :=
      aerE (d := d) (Ω := Ω) (Ω'' := Ω'') bik k
        (cFJ (d := d) Ω'' elW)
    have aesz :
        giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k elW =
          -∫ x in Ω, w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
            ∂(volume : Measure E) := by
      rw [seu]
    have aesA := L2.inner_def (𝕜 := ℝ) cFK
      (cFJ (d := d) Ω'' elW)
    have aesB :
        ⇑(cFJ (d := d) Ω'' elW) =ᵐ[
          (volume : Measure E).restrict Ω''] φ := by
      simp only [sdS]
      exact MemLp.coeFn_toLp _
    have h_int_eq :
        ∫ x, ⟪cFK x, (cFJ (d := d) Ω'' elW) x⟫_ℝ
          ∂((volume : Measure E).restrict Ω'') =
          ∫ x in Ω'', cFK x * φ x ∂(volume : Measure E) := by
      have h_eq : ∫ x, ⟪cFK x,
            (cFJ (d := d) Ω'' elW) x⟫_ℝ
          ∂((volume : Measure E).restrict Ω'') =
          ∫ x, cFK x * φ x ∂((volume : Measure E).restrict Ω'') := by
        refine integral_congr_ae ?_
        filter_upwards [aesB] with x hx
        have nEY :
            ⟪(cFK x : ℝ), (cFJ (d := d) Ω'' elW) x⟫_ℝ =
              (cFJ (d := d) Ω'' elW) x * (cFK x : ℝ) :=
          RCLike.inner_apply (𝕜 := ℝ) (cFK x)
            ((cFJ (d := d) Ω'' elW) x)
        rw [nEY, hx]; ring
      rw [h_eq]
    have h_chain :
        giZ (d := d) (Ω := Ω) (Ω'' := Ω'') bik k elW =
          ∫ x in Ω'', cFK x * φ x ∂(volume : Measure E) := by
      rw [← aesx, aesy, aesA, h_int_eq]
    rw [aesz] at h_chain
    have aesC :
        ∫ x in Ω, w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
            ∂(volume : Measure E) =
          ∫ x in Ω'', w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
            ∂(volume : Measure E) := by
      have aesD : ∀ x ∉ Ω'',
          (fderiv ℝ φ x) (EuclideanSpace.single k 1) = 0 := by
        intro x hx
        have hxnot : x ∉ tsupport φ := fun hxt => hx (seN hxt)
        have h_eq_zero : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          have h_open := isClosed_tsupport φ |>.isOpen_compl
          have nFj := h_open.mem_nhds hxnot
          filter_upwards [nFj] with y hy
          have aesE : y ∉ Function.support φ := fun aesF =>
            hy (subset_tsupport _ aesF)
          rwa [Function.mem_support, not_not] at aesE
        have jaK : fderiv ℝ φ x = fderiv ℝ (fun _ : E => (0 : ℝ)) x :=
          h_eq_zero.fderiv_eq
        rw [jaK]
        simp
      have h_split : ∫ x in Ω,
            w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
              ∂(volume : Measure E) =
          ∫ x in Ω'',
            w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
              ∂(volume : Measure E) := by
        have nCb : ∀ x ∉ Ω'',
            w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1) = 0 := by
          intro x hx
          rw [aesD x hx, mul_zero]
        have aesG : ∫ x in Ω,
              w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
                ∂(volume : Measure E) =
            ∫ x, Ω.indicator (fun y => w y *
                (fderiv ℝ φ y) (EuclideanSpace.single k 1)) x
              ∂(volume : Measure E) :=
          (integral_indicator asU.measurableSet).symm
        have aesH : ∫ x in Ω'',
              w x * (fderiv ℝ φ x) (EuclideanSpace.single k 1)
                ∂(volume : Measure E) =
            ∫ x, Ω''.indicator (fun y => w y *
                (fderiv ℝ φ y) (EuclideanSpace.single k 1)) x
              ∂(volume : Measure E) :=
          (integral_indicator cqr.measurableSet).symm
        rw [aesG, aesH]
        refine integral_congr_ae ?_
        refine Filter.Eventually.of_forall ?_
        intro x
        by_cases fBg : x ∈ Ω''
        · have fA9 : x ∈ Ω := aesv (subset_closure fBg)
          rw [Set.indicator_of_mem fA9, Set.indicator_of_mem fBg]
        · rw [Set.indicator_of_notMem fBg]
          by_cases fA9 : x ∈ Ω
          · rw [Set.indicator_of_mem fA9]
            exact nCb x fBg
          · rw [Set.indicator_of_notMem fA9]
      exact h_split
    rw [aesC] at h_chain
    linarith
  · have e7x := aerD (d := d) (Ω := Ω)
      (Ω'' := Ω'') bik k
    have nFk := aerB (d := d) asU
      cqr cqs hh₀ dws bik k aRD h_bdd
    have aesI : ‖cFK‖ ≤ M := by
      rw [aesw]
      rw [e7x]
      exact nFk
    have afIs : 0 ≤ ‖cFK‖ := norm_nonneg _
    have aesJ : (‖cFK‖ₑ : ℝ≥0∞) ≤ ENNReal.ofReal M := by
      have nE2 : (‖cFK‖ₑ : ℝ≥0∞) = ENNReal.ofReal ‖cFK‖ :=
        (ofReal_norm _).symm
      rw [nE2]
      exact ENNReal.ofReal_le_ofReal aesI
    have aesK : ‖cFK‖ₑ =
        eLpNorm (⇑cFK) 2 ((volume : Measure E).restrict Ω'') :=
      Lp.enorm_def cFK
    rw [← aesK]
    exact aesJ
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.beM


open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.eF5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
lemma saH
    {v : E → ℝ} (hv : Qe ℝ (⊤ : ℕ∞) v) (k : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Qr (oI k h v) :=
  (ad7d (d := d) hv k hh).continuous
end Poincare.Analysis.Sobolev.eF5
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.beM


open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.eF5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem ad7e
    {g : E → ℝ} (hg : Qe ℝ 1 g) (k : Fin d) (h : ℝ)
    {x : E} {M : ℝ}
    (hM : ∀ y ∈ Metric.cthickening |h| ({x} : Set E),
      |(fderiv ℝ g y) (EuclideanSpace.single k 1)| ≤ M) :
    |oI k h g x| ≤ M := by
  by_cases hh : h = 0
  · subst hh
    rw [dkv]
    have hx0 : x ∈ Metric.cthickening |0| ({x} : Set E) := by
      have : x ∈ ({x} : Set E) := rfl
      exact self_subset_cthickening _ this
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x hx0)
    simp only [Pi.zero_apply, abs_zero]
    exact hM0
  set e : E := EuclideanSpace.single k (1 : ℝ) with he
  have avp := saI (d := d) hg k hh x
  rw [avp]
  have hpt : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 →
      |(fderiv ℝ g (x + (s * h) • e)) e| ≤ M := by
    intro s hs
    have hin : x + (s * h) • e ∈ Metric.cthickening |h| ({x} : Set E) := by
      refine Metric.mem_cthickening_of_dist_le _ x |h| ({x} : Set E) rfl ?_
      have dLj : ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
      have gis :
          dist (x + (s * h) • e) x = |s * h| := by
        rw [dist_eq_norm]
        change ‖(x + (s * h) • e) - x‖ = |s * h|
        rw [add_sub_cancel_left, norm_smul, dLj, mul_one,
          Real.norm_eq_abs]
      rw [gis]
      have e7q : 0 ≤ s := le_of_lt hs.1
      have ad7f : s ≤ 1 := hs.2
      have ad7g : |s * h| = s * |h| := by
        rw [abs_mul, abs_of_nonneg e7q]
      rw [ad7g]
      have ad7h : 0 ≤ |h| := abs_nonneg h
      calc s * |h| ≤ 1 * |h| :=
              mul_le_mul_of_nonneg_right ad7f ad7h
        _ = |h| := one_mul _
    exact hM _ hin
  have nAW : Qr (fun s : ℝ =>
      (fderiv ℝ g (x + (s * h) • e)) e) := by
    have giu : Qr (fun y : E => fderiv ℝ g y) :=
      hg.continuous_fderiv one_ne_zero
    have ad7i : Qr (fun s : ℝ => x + (s * h) • e) :=
      continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const)
    exact (giu.comp ad7i).clm_apply continuous_const
  have ad7j : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 → 0 ≤ M :=
    fun s hs => le_trans (abs_nonneg _) (hpt s hs)
  have h1 : 0 ∈ Set.Ioc (0 : ℝ) 1 ∨ ¬ (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := em _
  have ely : 0 ≤ M := by
    have hs1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_refl _⟩
    exact ad7j 1 hs1
  have h_int :
      Integrable (fun s : ℝ => (fderiv ℝ g (x + (s * h) • e)) e)
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    nAW.integrableOn_Ioc (a := 0) (b := 1)
  have ad7k :
      Integrable (fun s : ℝ => |(fderiv ℝ g (x + (s * h) • e)) e|)
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
    h_int.abs
  have ad7l :
      Integrable (fun _ : ℝ => M)
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
    have ad7m : Qr (fun _ : ℝ => M) := continuous_const
    exact ad7m.integrableOn_Ioc (a := 0) (b := 1)
  have dLk :
      |∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ g (x + (s * h) • e)) e| ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, |(fderiv ℝ g (x + (s * h) • e)) e| := by
    exact abs_integral_le_integral_abs (μ := (volume : Measure ℝ).restrict _)
  have h_mono :
      ∫ s in Set.Ioc (0 : ℝ) 1, |(fderiv ℝ g (x + (s * h) • e)) e| ≤
        ∫ _s in Set.Ioc (0 : ℝ) 1, M := by
    refine integral_mono_ae ad7k ad7l ?_
    refine ae_restrict_iff_subtype measurableSet_Ioc |>.mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro ⟨s, hs⟩
    exact hpt s hs
  have i98 :
      ∫ _s in Set.Ioc (0 : ℝ) 1, M = M := by
    rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ]
    simp [Real.volume_Ioc]
  rw [i98] at h_mono
  exact le_trans dLk h_mono
omit [NeZero d] in
theorem saJ
    {a : E → ℝ} (ha : Qe ℝ 1 a) (k : Fin d) (h : ℝ)
    {K : Set E} {M : ℝ}
    (hM : ∀ y ∈ K, |(fderiv ℝ a y) (EuclideanSpace.single k 1)| ≤ M)
    {x : E} (hx : Metric.cthickening |h| ({x} : Set E) ⊆ K) :
    |oI k h a x| ≤ M := by
  refine ad7e (d := d) ha k h ?_
  intro y hy
  exact hM y (hx hy)
omit [NeZero d] in
theorem saK
    (η : E → ℝ) {h h₀ : ℝ}
    {Ω' : Set E}
    (bxe : Metric.cthickening h₀ (tsupport η) ⊆ Ω')
    (h_abs : |h| ≤ h₀)
    {x : E} (hx : x ∈ tsupport η) :
    Metric.cthickening |h| ({x} : Set E) ⊆ Ω' := by
  intro y hy
  rw [Metric.mem_cthickening_iff] at hy
  refine bxe ?_
  rw [Metric.mem_cthickening_iff]
  have hsub : ({x} : Set E) ⊆ tsupport η := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]; exact hx
  have h_anti : Metric.infEDist y (tsupport η) ≤ Metric.infEDist y ({x} : Set E) :=
    Metric.infEDist_anti hsub
  refine le_trans h_anti ?_
  refine le_trans hy ?_
  exact_mod_cast ENNReal.ofReal_le_ofReal h_abs
end Poincare.Analysis.Sobolev.eF5
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.Euclidean
namespace Poincare.Analysis.Elliptic
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def bxC (k : ℕ) (u : E → ℝ) (O : Set E) : Prop :=
  ∀ x ∈ O, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ac4 k 2 u V
theorem g32 {O : Set E} (hO : IsOpen O) {k : ℕ} {u : E → ℝ}
    (hu : ac4 k 2 u O) : bxC k u O :=
  fun _ hx => ⟨O, hO, hx, Subset.rfl, hu⟩
theorem bxC.b4F {O : Set E} {k l : ℕ} {u : E → ℝ}
    (hu : bxC l u O) (hkl : k ≤ l) : bxC k u O := by
  intro x hx
  obtain ⟨V, hV, hxV, hVO, huV⟩ := hu x hx
  exact ⟨V, hV, hxV, hVO, huV.le_of_le hkl⟩
theorem bxC.zero {O : Set E} (hO : IsOpen O) (k : ℕ) :
    bxC k (fun _ : E => 0) O :=
  g32 hO (nEm (by norm_num) hO)
theorem bxC.add {O : Set E} {k : ℕ} {u v : E → ℝ}
    (hu : bxC k u O) (hv : bxC k v O) :
    bxC k (fun x => u x + v x) O := by
  intro x hx
  obtain ⟨U, hU, hxU, hUO, huU⟩ := hu x hx
  obtain ⟨V, hV, hxV, _, hvV⟩ := hv x hx
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, inter_subset_left.trans hUO, ?_⟩
  exact ac4.add (by norm_num) (hU.inter hV)
    (huU.mono_set (by norm_num) (hU.inter hV) inter_subset_left)
    (hvV.mono_set (by norm_num) (hU.inter hV) inter_subset_right)
theorem bxC.sum {ι : Type*} {O : Set E} (hO : IsOpen O)
    {k : ℕ} (s : Finset ι) {u : ι → E → ℝ}
    (hu : ∀ i ∈ s, bxC k (u i) O) :
    bxC k (fun x => ∑ i ∈ s, u i x) O := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bxC.zero hO k
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hu i (Finset.mem_insert_self i s)).add
          (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
theorem bxC.aesS {ι : Type*} [Fintype ι]
    {O : Set E} (hO : IsOpen O) {k : ℕ} {u : ι → E → ℝ}
    (hu : ∀ i, bxC k (u i) O) {x : E} (hx : x ∈ O) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ∀ i, ac4 k 2 (u i) V := by
  classical
  choose V hV hxV hVO huV using fun i => hu i x hx
  let W := O ∩ ⋂ i, V i
  have hW : IsOpen W := hO.inter (isOpen_iInter_of_finite hV)
  refine ⟨W, hW, ⟨hx, mem_iInter.mpr hxV⟩, inter_subset_left, fun i => ?_⟩
  exact (huV i).mono_set (by norm_num) hW
    (fun y hy => mem_iInter.mp hy.2 i)
private theorem aesT {a : E → ℝ}
    (ha : Qe ℝ (⊤ : ℕ∞) a) {K : Set E} (hK : Qj K) (k : ℕ) :
    ∃ C : ℝ, ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j a x‖ ≤ C := by
  classical
  have hbound (j : ℕ) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j a x‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      (ha.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using hbound
  refine ⟨∑ j ∈ Finset.range (k + 1), max 0 (C j), ?_⟩
  intro j hj x hx
  exact (hC j x hx).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun i _ => le_max_left 0 (C i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))
theorem bxC.nFl {O : Set E} {k : ℕ} {u a : E → ℝ}
    (hu : bxC k u O) (ha : Qe ℝ (⊤ : ℕ∞) a) :
    bxC k (fun x => a x * u x) O := by
  intro x hx
  obtain ⟨V, hV, hxV, hVO, huV⟩ := hu x hx
  obtain ⟨C, hC⟩ := aesT ha (isCompact_closedBall x 1) k
  let W := V ∩ ball x 1
  have hW : IsOpen W := hV.inter isOpen_ball
  refine ⟨W, hW, ⟨hxV, mem_ball_self (by norm_num)⟩,
    inter_subset_left.trans hVO, ?_⟩
  exact ac4.nCD k (by norm_num) hW ha
    (fun j hj y hy => hC j hj y (ball_subset_closedBall hy.2))
    (huV.mono_set (by norm_num) hW inter_subset_left)
theorem aesU {O : Set E} (hO : IsOpen O)
    {k : ℕ} {u : E → ℝ} {p : Fin d → E → ℝ}
    (hu : bxC 0 u O) (hp : ∀ i, bxC k (p i) O)
    (aaj : ∀ i, Weak.aaK i (p i) u O) :
    bxC (k + 1) u O := by
  intro x hx
  obtain ⟨U, hU, hxU, hUO, huU⟩ := hu x hx
  obtain ⟨V, hV, hxV, _, hpV⟩ := bxC.aesS hO hp hx
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hWO : W ⊆ O := inter_subset_left.trans hUO
  refine ⟨W, hW, ⟨hxU, hxV⟩, hWO, ?_⟩
  exact i90 hW (by norm_num)
    ((huU.mono_set (by norm_num) hW inter_subset_left).memLp)
    (fun i => (hpV i).mono_set (by norm_num) hW inter_subset_right)
    (fun i => (aaj i).restrict hW hWO)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Function Filter Topology
open scoped ENNReal ContDiff
namespace Poincare.Analysis.Elliptic.Iteration
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
def aeK (i : Fin n) (f : E → ℝ) : E → ℝ :=
  fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)
theorem aF7 {f : E → ℝ} (hf : Qe ℝ ∞ f) (i : Fin n) :
    Qe ℝ ∞ (aeK i f) :=
  Sobolev.Euclidean.nEv hf i
theorem eIl {f : E → ℝ} (hf : Qb f) (i : Fin n) :
    Qb (aeK i f) := hf.fderiv_apply (𝕜 := ℝ) _
theorem eIm (i : Fin n) (f : E → ℝ) :
    tsupport (aeK i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _
theorem fDY {f : E → ℝ} (hf : Qe ℝ ∞ f) (i j : Fin n) :
    aeK i (aeK j f) = aeK j (aeK i f) := by
  funext x
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_infty_iff_fderiv.1 hf).2).differentiable (by simp)
  have aCw : ∀ k : Fin n, fderiv ℝ (aeK k f) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single k 1) := by
    intro k
    unfold aeK
    rw [fderiv_clm_apply (hfd x) (differentiableAt_const _)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      decide)
  change (fderiv ℝ (aeK j f) x) (EuclideanSpace.single i 1) =
    (fderiv ℝ (aeK i f) x) (EuclideanSpace.single j 1)
  rw [aCw j, aCw i]
  exact hsymm _ _
theorem buY {O : Set E} {f φ : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict O))
    (hφ : Qe ℝ ∞ φ) (hφc : Qb φ) :
    Integrable (fun x => f x * φ x) (volume.restrict O) := by
  simpa only [smul_eq_mul] using
    hf.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
theorem enH {O : Set E} {f φ : E → ℝ}
    (hf : LocallyIntegrable f (volume.restrict O))
    (hφ : Qe ℝ ∞ φ) (hφc : Qb φ) (i : Fin n) :
    Integrable (fun x => f x * aeK i φ x) (volume.restrict O) :=
  buY hf (aF7 hφ i) (eIl hφc i)
theorem nW3
    {O : Set E} (hO : IsOpen O) {u p q r s : E → ℝ} {i j : Fin n}
    (hp : Sobolev.Weak.aaK i p u O)
    (hq : Sobolev.Weak.aaK j q u O)
    (hr : Sobolev.Weak.aaK j r p O)
    (hs : Sobolev.Weak.aaK i s q O)
    (jl3 : LocallyIntegrable r (volume.restrict O))
    (hsint : LocallyIntegrable s (volume.restrict O)) :
    r =ᵐ[volume.restrict O] s := by
  suffices h : (fun x => r x - s x) =ᵐ[volume.restrict O] 0 by
    filter_upwards [h] with x hx
    exact sub_eq_zero.mp hx
  change ∀ᵐ x ∂volume.restrict O, r x - s x = 0
  rw [ae_restrict_iff' hO.measurableSet]
  apply hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_of_locallyIntegrable_restrict (jl3.sub hsint))
  intro φ hφ hφc hφO
  have hp' := hp (aeK j φ) (aF7 hφ j)
    (eIl hφc j) ((eIm j φ).trans hφO)
  have hq' := hq (aeK i φ) (aF7 hφ i)
    (eIl hφc i) ((eIm i φ).trans hφO)
  have hr' := hr φ hφ hφc hφO
  have hs' := hs φ hφ hφc hφO
  change (∫ x in O, u x * aeK i (aeK j φ) x) =
    -(∫ x in O, p x * aeK j φ x) at hp'
  change (∫ x in O, u x * aeK j (aeK i φ) x) =
    -(∫ x in O, q x * aeK i φ x) at hq'
  rw [fDY hφ i j] at hp'
  change (∫ x in O, p x * aeK j φ x) = -(∫ x in O, r x * φ x) at hr'
  change (∫ x in O, q x * aeK i φ x) = -(∫ x in O, s x * φ x) at hs'
  have heq : (∫ x in O, r x * φ x) = ∫ x in O, s x * φ x := by linarith
  have hzero : ∀ x, x ∉ O → φ x • (r - s) x = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφO h))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
  have hrφ := buY jl3 hφ hφc
  have hsφ := buY hsint hφ hφc
  simp_rw [mul_comm (φ _)]
  rw [integral_sub hrφ hsφ, heq, sub_self]
end Poincare.Analysis.Elliptic.Iteration
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Function Topology
open scoped ENNReal ContDiff BigOperators
namespace Poincare.Analysis.Elliptic
open Sobolev.Weak Sobolev.aOi
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem kLO
    {a v : E → ℝ} (ha : Qr a) (hv : MemLp v 2 volume)
    (hvc : Qb v) : MemLp (fun x => a x * v x) 2 volume := by
  have hlocal := sag (O := univ) ha.continuousOn
    (fun K _ _ => hv.restrict K) hvc (subset_univ _)
  have heq : (tsupport v).indicator (fun x => a x * v x) = fun x => a x * v x := by
    ext x
    by_cases hx : x ∈ tsupport v
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [← heq]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport v).measurableSet).mpr hlocal
theorem enZ
    {O V : Set E} (hVO : V ⊆ O)
    {A a : E → Matrix (Fin n) (Fin n) ℝ} {p q : Fin n → E → ℝ} {f : E → ℝ}
    (ha : EqOn a A V) (hp : ∀ i, EqOn (q i) (p i) V)
    (heq : ∀ φ : E → ℝ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ∀ φ : E → ℝ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ V →
      (∫ x in V, ∑ i, (∑ j, a x i j * q j x) *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in V, f x * φ x := by
  intro φ hφ hφc hφV
  have g3z : ∀ i x, x ∉ V →
      fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
    intro i x hx
    apply image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ φ y (EuclideanSpace.single i 1))
    exact fun h => hx (hφV (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h))
  have crm : ∀ x, x ∉ V → φ x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφV h))
  have z8 := heq φ hφ hφc (hφV.trans hVO)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [g3z _ x (fun hv => hx (hVO hv))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [crm x (fun hv => hx (hVO hv))])] at z8
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [g3z _ x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [crm x hx]), ← z8]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ V
  · simp only [ha hx, hp _ hx, Finset.sum_mul]
  · simp [g3z _ x hx]
theorem ad56 [NeZero n]
    {O : Set E} (hO : IsOpen O) (A : E → Matrix (Fin n) (Fin n) ℝ)
    (u f : E → ℝ) (p : Fin n → E → ℝ)
    (hA : ∀ i j, Qh ℝ ∞ (fun x => A x i j) O)
    (hpos : ∀ x ∈ O, (A x).PosDef)
    (hu : ∀ K, Qj K → K ⊆ O → MemLp u 2 (volume.restrict K))
    (hp : ∀ i K, Qj K → K ⊆ O → MemLp (p i) 2 (volume.restrict K))
    (hf : ∀ K, Qj K → K ⊆ O → MemLp f 2 (volume.restrict K))
    (hpartial : ∀ i φ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ O →
      (∫ x in O, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in O, p i x * φ x))
    (heq : ∀ φ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, A x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x)
    {x : E} (hx : x ∈ O) :
    ∃ (V : Set E) (B : apg n univ)
      (u₀ : E → ℝ) (p₀ : Fin n → E → ℝ),
      IsOpen V ∧ x ∈ V ∧ Qj (closure V) ∧ closure V ⊆ O ∧
      EqOn B.a A V ∧ EqOn u₀ u V ∧ (∀ i, EqOn (p₀ i) (p i) V) ∧
      Qb u₀ ∧ (∀ i, Qb (p₀ i)) ∧
      MemLp u₀ 2 volume ∧ (∀ i, MemLp (p₀ i) 2 volume) ∧
      (∀ i, aaK i (p₀ i) u₀ univ) ∧
      (∀ i, MemLp (fun y => ∑ j, B.a y i j * p₀ j y) 2 volume) ∧
      MemLp f 2 (volume.restrict V) ∧
      (∀ φ : E → ℝ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ V →
        (∫ y in V, ∑ i, (∑ j, B.a y i j * p₀ j y) *
          fderiv ℝ φ y (EuclideanSpace.single i 1)) = ∫ y in V, f y * φ y) := by
  obtain ⟨V, hV, hxV, hVc, hVO, B, hBA, _⟩ :=
    gm9 hO (isCompact_singleton (x := x))
      (singleton_subset_iff.mpr hx) A (fun _ => 0) hA hpos contDiffOn_const
  obtain ⟨χ, hχ, hχc, _, awy, hχO⟩ :=
    apg.bzR hVc hO hVO
  let u₀ : E → ℝ := fun y => χ y * u y
  let p₀ : Fin n → E → ℝ := fun i y => χ y * p i y +
    (fderiv ℝ χ y) (EuclideanSpace.single i 1) * u y
  have heqOn := kLP (u := u) (p := p) hV
    (fun y hy => awy y (subset_closure hy))
  have fD6 (i : Fin n) : Qb (p₀ i) :=
    hχc.mul_right.add (hχc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right
  have hp₀ (i : Fin n) : MemLp (p₀ i) 2 volume :=
    g8X i hu (hp i) hχ hχc hχO
  refine ⟨V, B, u₀, p₀, hV, hxV (mem_singleton x), hVc, hVO, hBA,
    heqOn.1, heqOn.2, hχc.mul_right, fD6,
    enO hu hχ.continuous hχc hχO, hp₀, ?_, ?_, ?_, ?_⟩
  · intro i
    exact g8Y i hu (hp i) (hpartial i) hχ hχc hχO
  · intro i
    exact memLp_finsetSum _ (fun j _ =>
      kLO (B.cYn i j) (hp₀ j) (fD6 j))
  · exact (hf (closure V) hVc hVO).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  · exact enZ (subset_closure.trans hVO) hBA heqOn.2 heq
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal Convolution Pointwise
namespace Poincare
namespace Analysis
namespace Sobolev
namespace Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
theorem sbr
    {f η : E → ℝ} {δ : ℝ}
    (aLB : Function.support η ⊆ Metric.closedBall (0 : E) δ) :
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) ⊆
      Metric.cthickening δ (tsupport f) := by
  classical
  have aebx :
      Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) ⊆
        Function.support f + Function.support η :=
    support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
  have aeby : Function.support f ⊆ tsupport f := subset_tsupport f
  have aebz :
      Function.support f + Function.support η ⊆
        tsupport f + Metric.closedBall (0 : E) δ :=
    Set.add_subset_add aeby aLB
  have aebA :
      tsupport f + Metric.closedBall (0 : E) δ ⊆
        Metric.cthickening δ (tsupport f) := by
    intro x hx
    rcases Set.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    refine Metric.mem_cthickening_of_dist_le (x := a + b) (y := a) (δ := δ)
      (tsupport f) ha ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    rw [dist_eq_norm]
    have heq : a + b - a = b := by abel
    rw [heq]
    exact hb
  have hclosed : IsClosed (Metric.cthickening δ (tsupport f)) :=
    Metric.isClosed_cthickening
  exact closure_minimal (aebx.trans (aebz.trans aebA)) hclosed
omit [NeZero d] in
theorem kNu
    {f : E → ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hε) ⊆
      Metric.cthickening ε (tsupport f) :=
  sbr
    (kB4 hε)
omit [NeZero d] in
theorem aebB
    {u : E → ℝ} (a8w : LocallyIntegrable u volume)
    {ε : ℝ} (hε : 0 < ε) :
    Qe ℝ (⊤ : ℕ∞)
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hε) := by
  have h1 : Qb (azq (d := d) hε) :=
    bOg hε
  exact h1.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) a8w
    (crc hε)
omit [NeZero d] in
theorem aebC
    {u : E → ℝ} (cxI : Qb u)
    {ε : ℝ} (hε : 0 < ε) :
    Qb
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hε) := by
  classical
  have jaw :
      tsupport (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hε) ⊆
        Metric.cthickening ε (tsupport u) :=
    sbr
      (kB4 hε)
  refine HasCompactSupport.intro' (K := Metric.cthickening ε (tsupport u))
    (cxI.isCompact.cthickening (r := ε))
    Metric.isClosed_cthickening
    ?_
  intro x hx
  by_contra h_nonzero
  exact hx (jaw (subset_tsupport _ (Function.mem_support.mpr h_nonzero)))
omit [NeZero d] in
theorem gmA
    {K Ω : Set E} (hK : Qj K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ (δ : ℝ) (η : E → ℝ),
      0 < δ ∧
      Metric.cthickening δ K ⊆ Ω ∧
      Qe ℝ (⊤ : ℕ∞) η ∧
      Qb η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ Metric.cthickening δ K, η x = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have aebD : 0 < δ / 2 := by linarith
  have aebE : δ / 2 < δ := by linarith
  have aebF : Metric.cthickening (δ / 2) K ⊆ Ω := by
    refine subset_trans ?_ hδΩ
    exact Metric.cthickening_mono (by linarith) K
  have h_subset : Metric.cthickening (δ / 2) K ⊆ Metric.thickening δ K :=
    Metric.cthickening_subset_thickening' hδ_pos aebE K
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K)
      (t := Metric.cthickening (δ / 2) K)
      isOpen_thickening Metric.isClosed_cthickening
      h_subset with
    ⟨η, bBH, blX, dLi, e7o⟩
  refine ⟨δ / 2, η, aebD, aebF,
    contMDiff_iff_contDiff.mp bBH, ?_, blX, ?_, ?_⟩
  · refine HasCompactSupport.intro' (K := Metric.cthickening δ K)
      (hK.cthickening (r := δ)) Metric.isClosed_cthickening ?_
    intro x hx
    have hxt : x ∉ tsupport η := by
      intro hxt
      have eF9 : x ∈ closure (Metric.thickening δ K) := by
        rw [tsupport, dLi] at hxt
        exact hxt
      exact hx ((Metric.closure_thickening_subset_cthickening δ K) eF9)
    exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (e7o x).1 hx
  · rw [tsupport, dLi]
    exact (Metric.closure_thickening_subset_cthickening δ K).trans hδΩ
omit [NeZero d] in
theorem aebG
    {K : Set E} {δ : ℝ} (hδ : 0 < δ)
    {η : E → ℝ}
    (gir : ∀ x ∈ Metric.cthickening δ K, η x = 1)
    {x : E} (hx : x ∈ K) (i : Fin d) :
    (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
  have nBV : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < δ / 2)) ?_
    intro y hy
    rw [Metric.mem_ball] at hy
    have nBW : y ∈ Metric.closedBall x (δ / 2) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt hy
    have nBX : y ∈ Metric.cthickening (δ / 2) K :=
      Metric.closedBall_subset_cthickening hx (δ / 2) nBW
    have nBY : y ∈ Metric.cthickening δ K :=
      Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K nBX
    exact gir y nBY
  rw [Filter.EventuallyEq.fderiv_eq nBV]
  simp
omit [NeZero d] in
theorem kB5
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (asU : IsOpen Ω)
    {u : E → ℝ} (hu : Poincare.Analysis.Sobolev.Weak.awB p u Ω)
    (i : Fin d) :
    afg p i u Ω =ᵐ[volume.restrict (Ω \ tsupport u)]
      (fun _ : E => (0 : ℝ)) := by
  classical
  set V : Set E := Ω \ tsupport u with nBT
  have hV_open : IsOpen V := asU.sdiff (isClosed_tsupport _)
  have aebH : u =ᵐ[volume.restrict V] (fun _ : E => (0 : ℝ)) := by
    refine (ae_restrict_iff' hV_open.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    have nBZ : x ∉ tsupport u := hx.2
    exact image_eq_zero_of_notMem_tsupport nBZ
  have sbs : Poincare.Analysis.Sobolev.Weak.awB p u V := by
    refine ⟨?_, ?_⟩
    · refine hu.1.mono_measure ?_
      exact Measure.restrict_mono_set volume (Set.sdiff_subset : V ⊆ Ω)
    · intro j
      obtain ⟨g, hg_memLp, cXG⟩ := hu.2 j
      refine ⟨g, ?_, ?_⟩
      · exact hg_memLp.mono_measure (Measure.restrict_mono_set volume (Set.sdiff_subset : V ⊆ Ω))
      · exact Poincare.Analysis.Sobolev.Weak.aaK.restrict hV_open (Set.sdiff_subset : V ⊆ Ω) cXG
  have aebI : Poincare.Analysis.Sobolev.Weak.aaK i (afg p i u V) u V :=
    aMo sbs i
  have nB0 : Poincare.Analysis.Sobolev.Weak.aaK i (afg p i u Ω) u Ω :=
    aMo hu i
  have aebJ : Poincare.Analysis.Sobolev.Weak.aaK i (afg p i u Ω) u V :=
    Poincare.Analysis.Sobolev.Weak.aaK.restrict hV_open (Set.sdiff_subset : V ⊆ Ω) nB0
  have aebK : afg p i u V
      =ᵐ[volume.restrict V] (fun _ : E => (0 : ℝ)) :=
    sbt (d := d) hp hV_open aebH i
  have aebL : MemLp (afg p i u Ω) p (volume.restrict Ω) :=
    aXW hu i
  have aebM : MemLp (afg p i u Ω) p (volume.restrict V) :=
    aebL.mono_measure (Measure.restrict_mono_set volume (Set.sdiff_subset : V ⊆ Ω))
  have aebN : LocallyIntegrable (afg p i u Ω) (volume.restrict V) :=
    aebM.locallyIntegrable hp
  have aebO : MemLp (afg p i u V) p (volume.restrict V) :=
    aXW sbs i
  have aebP : LocallyIntegrable (afg p i u V) (volume.restrict V) :=
    aebO.locallyIntegrable hp
  have h_unique : afg p i u Ω
      =ᵐ[volume.restrict V] afg p i u V :=
    Poincare.Analysis.Sobolev.Weak.aaK.ae_eq hV_open aebJ aebI
      aebN aebP
  exact h_unique.trans aebK
omit [NeZero d] in
theorem aebQ
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (asU : IsOpen Ω)
    {u : E → ℝ} (bVt : Poincare.Analysis.Sobolev.Weak.awB p u Ω)
    (cxI : Qb u) (bnR : tsupport u ⊆ Ω)
    (i : Fin d) :
    Poincare.Analysis.Sobolev.Weak.aaK i (Ω.indicator (afg p i u Ω)) u
      Set.univ := by
  classical
  intro ψ bsg c6D _hψ_sub
  set g : E → ℝ := afg p i u Ω with hg_def
  obtain ⟨δ, χ, hδ_pos, _hδΩ, dwo, eGg, _hχ_range, dLn,
    nB1⟩ :=
    gmA (d := d)
      cxI.isCompact asU bnR
  let ei : E := EuclideanSpace.single i (1 : ℝ)
  have aebR : Qe ℝ (⊤ : ℕ∞) (fun x => χ x * ψ x) := dwo.mul bsg
  have aebS : Qb (fun x => χ x * ψ x) := c6D.mul_left
  have aebT : tsupport (fun x => χ x * ψ x) ⊆ Ω :=
    (tsupport_smul_subset_left χ ψ).trans nB1
  have nB0 : Poincare.Analysis.Sobolev.Weak.aaK i g u Ω :=
    aMo bVt i
  have aebU :
      ∫ x in Ω, u x * (fderiv ℝ (fun y => χ y * ψ y) x) ei =
        -∫ x in Ω, g x * (χ x * ψ x) :=
    nB0 _ aebR aebS aebT
  have jaz : Differentiable ℝ χ := dwo.differentiable (by simp)
  have nB2 : Differentiable ℝ ψ := bsg.differentiable (by simp)
  have aebV : ∀ x : E,
      (fderiv ℝ (fun y => χ y * ψ y) x) ei =
        χ x * (fderiv ℝ ψ x) ei + ψ x * (fderiv ℝ χ x) ei := by
    intro x
    rw [fderiv_fun_mul jaz.differentiableAt nB2.differentiableAt]
    simp [ei, add_apply, smul_apply, smul_eq_mul]
  have aebW : ∀ x : E, u x * ψ x * (fderiv ℝ χ x) ei = 0 := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have aebX : (fderiv ℝ χ x) ei = 0 :=
        aebG (d := d) hδ_pos dLn hx i
      simp [aebX]
    · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hux]
  have aebY : ∀ x : E, u x * χ x = u x := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hχx : χ x = 1 := dLn x (Metric.self_subset_cthickening (tsupport u) hx)
      rw [hχx, mul_one]
    · have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hux, zero_mul]
  have aebZ : ∀ x : E,
      u x * (fderiv ℝ (fun y => χ y * ψ y) x) ei = u x * (fderiv ℝ ψ x) ei := by
    intro x
    rw [aebV]
    rw [mul_add]
    have : u x * (ψ x * (fderiv ℝ χ x) ei) = u x * ψ x * (fderiv ℝ χ x) ei := by ring
    rw [this, aebW, add_zero]
    have huχx : u x * χ x = u x := aebY x
    have : u x * (χ x * (fderiv ℝ ψ x) ei) = u x * χ x * (fderiv ℝ ψ x) ei := by ring
    rw [this, huχx]
  have jaA :
      ∫ x in Ω, u x * (fderiv ℝ (fun y => χ y * ψ y) x) ei =
        ∫ x in Ω, u x * (fderiv ℝ ψ x) ei :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => aebZ x)
  have aeb1 : ∀ x : E, x ∉ Ω → u x * (fderiv ℝ ψ x) ei = 0 := by
    intro x hx
    have hux : u x = 0 :=
      Poincare.Analysis.Sobolev.Weak.di6 (Ω := Ω) bnR hx
    rw [hux, zero_mul]
  have aeb2 :
      ∫ x in Ω, u x * (fderiv ℝ ψ x) ei = ∫ x : E, u x * (fderiv ℝ ψ x) ei :=
    setIntegral_eq_integral_of_forall_compl_eq_zero aeb1
  have aeb3 : g =ᵐ[volume.restrict (Ω \ tsupport u)] (fun _ : E => (0 : ℝ)) :=
    kB5 (d := d) hp asU bVt i
  have aeb4 : ∀ x ∈ tsupport u, χ x = 1 := fun x hx =>
    dLn x (Metric.self_subset_cthickening (tsupport u) hx)
  have aeb5 : (fun x : E => g x * (χ x * ψ x)) =ᵐ[volume.restrict Ω]
      (fun x : E => g x * ψ x) := by
    have hsub : tsupport u ⊆ Ω := bnR
    have nB3 : Ω = tsupport u ∪ (Ω \ tsupport u) := by
      ext x
      constructor
      · intro hx
        by_cases hxs : x ∈ tsupport u
        · left; exact hxs
        · right; exact ⟨hx, hxs⟩
      · rintro (hx | hx)
        · exact hsub hx
        · exact hx.1
    have aeb6 : (fun x : E => g x * (χ x * ψ x))
        =ᵐ[volume.restrict (tsupport u)] (fun x : E => g x * ψ x) := by
      refine (ae_restrict_iff' (isClosed_tsupport _).measurableSet).mpr ?_
      refine Filter.Eventually.of_forall ?_
      intro x hx
      have hχx : χ x = 1 := aeb4 x hx
      simp [hχx]
    have aeb7 : (fun x : E => g x * (χ x * ψ x))
        =ᵐ[volume.restrict (Ω \ tsupport u)] (fun x : E => g x * ψ x) := by
      filter_upwards [aeb3] with x hx
      rw [hx]; ring
    rw [show volume.restrict Ω = volume.restrict (tsupport u ∪ (Ω \ tsupport u)) by
      rw [← nB3]]
    have hP : ∀ x : E, g x * (χ x * ψ x) = g x * ψ x ∨
        ¬ (g x * (χ x * ψ x) = g x * ψ x) := fun x => Classical.em _
    have := ae_restrict_union_iff (s := tsupport u) (t := Ω \ tsupport u)
      (μ := (volume : Measure E))
      (p := fun x => g x * (χ x * ψ x) = g x * ψ x)
    exact this.mpr ⟨aeb6, aeb7⟩
  have aeb8 :
      ∫ x in Ω, g x * (χ x * ψ x) = ∫ x in Ω, g x * ψ x :=
    integral_congr_ae aeb5
  have aeb9 : ∀ x : E, x ∉ Ω →
      Ω.indicator g x * ψ x = 0 := by
    intro x hx
    rw [Set.indicator_of_notMem hx]
    ring
  have aeca : ∀ x ∈ Ω,
      Ω.indicator g x * ψ x = g x * ψ x := by
    intro x hx
    rw [Set.indicator_of_mem hx]
  have aecb :
      ∫ x in Ω, g x * ψ x = ∫ x : E, Ω.indicator g x * ψ x := by
    have h_ext : ∫ x : E, Ω.indicator g x * ψ x = ∫ x in Ω, Ω.indicator g x * ψ x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        aeb9).symm
    rw [h_ext]
    refine integral_congr_ae ?_
    refine (ae_restrict_iff' asU.measurableSet).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    exact (aeca x hx).symm
  change ∫ x in (Set.univ : Set E), u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) =
    -∫ x in (Set.univ : Set E), Ω.indicator g x * ψ x
  rw [setIntegral_univ, setIntegral_univ]
  calc
    ∫ x : E, u x * (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
        = ∫ x in Ω, u x * (fderiv ℝ ψ x) ei := aeb2.symm
    _ = ∫ x in Ω, u x * (fderiv ℝ (fun y => χ y * ψ y) x) ei := jaA.symm
    _ = -∫ x in Ω, g x * (χ x * ψ x) := aebU
    _ = -∫ x in Ω, g x * ψ x := by rw [aeb8]
    _ = -∫ x : E, Ω.indicator g x * ψ x := by rw [aecb]
omit [NeZero d] in
theorem kB6
    {u g : E → ℝ} {i : Fin d}
    (aaj : Poincare.Analysis.Sobolev.Weak.aaK i g u Set.univ)
    {φ : E → ℝ} (aBv : Qe ℝ (⊤ : ℕ∞) φ)
    (bNZ : Qb φ) (x : E) :
    ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  classical
  let T : Homeomorph E E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let ψ : E → ℝ := φ ∘ T
  have bsg : Qe ℝ (⊤ : ℕ∞) ψ := by
    let h : Qe ℝ (⊤ : ℕ∞) ψ :=
      aBv.comp (contDiff_const.add contDiff_id.neg)
    exact h
  have c6D : Qb ψ := by
    simpa [ψ, T, Function.comp] using bNZ.comp_homeomorph T
  have key := aaj ψ bsg c6D (by simp)
  have hderiv :
      ∀ t,
        (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
          - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
    intro t
    have z8 :=
      (aBv.differentiable
        (show (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 by simp) (x + -t)).hasFDerivAt.comp t
          ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg)
    have heq : ψ = φ ∘ ((fun _ : E => x) + -id) := by
      funext y
      simp [ψ, T]
    rw [← heq] at z8
    rw [z8.fderiv]
    simp
  have hkey :
      ∫ t, g t * ψ t ∂volume =
        ∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
    have aecc :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, g t * ψ t ∂volume := by
      simpa [Measure.restrict_univ] using key
    have aecd :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
      calc
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
          = ∫ t, -(u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [hderiv t]
              ring
        _ = -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
              rw [integral_neg]
    linarith
  calc
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
      = ∫ t, u t * (fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap
              (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g := u) (x := x)
              (μ := volume))
    _ = ∫ t, g t * ψ t ∂volume := hkey.symm
    _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
          simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := φ) (g := g) (x := x) (μ := volume)).symm
omit [NeZero d] in
theorem aece
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (asU : IsOpen Ω)
    {u : E → ℝ} (bVt : Poincare.Analysis.Sobolev.Weak.awB p u Ω)
    (cxI : Qb u) (bnR : tsupport u ⊆ Ω)
    {φ : E → ℝ} (aBv : Qe ℝ (⊤ : ℕ∞) φ) (bNZ : Qb φ)
    (i : Fin d) (x : E) :
    ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        Ω.indicator (afg p i u Ω)) x :=
  kB6
    (aebQ
      (d := d) hp asU bVt cxI bnR i)
    aBv bNZ x
noncomputable def bx3 (p : ℝ≥0∞) (Ω K : Set E) :
    ∀ (j : ℕ), (Fin j → Fin d) → (E → ℝ) → (E → ℝ)
  | 0,     _, u => u
  | j + 1, β, u =>
      bx3 p Ω K j (fun i : Fin j => β i.succ)
        (K.indicator (afg p (β 0) u Ω))
omit [NeZero d] in
@[simp] lemma jaB
    (p : ℝ≥0∞) (Ω K : Set E) (β : Fin 0 → Fin d) (u : E → ℝ) :
    bx3 (d := d) p Ω K 0 β u = u := rfl
omit [NeZero d] in
lemma kB7
    (p : ℝ≥0∞) (Ω K : Set E) (j : ℕ) (β : Fin (j + 1) → Fin d) (u : E → ℝ) :
    bx3 (d := d) p Ω K (j + 1) β u =
      bx3 p Ω K j (fun i : Fin j => β i.succ)
        (K.indicator (afg p (β 0) u Ω)) := rfl
omit [NeZero d] in
private lemma nB4
    {p : ℝ≥0∞} {Ω K : Set E} (hK_closed : IsClosed K)
    (v : E → ℝ) (i : Fin d) :
    tsupport (K.indicator (afg p i v Ω)) ⊆ K := by
  classical
  have aecf :
      Function.support (K.indicator (afg p i v Ω)) ⊆ K := by
    intro x hx
    by_contra hxK
    have h0 : K.indicator (afg p i v Ω) x = 0 :=
      Set.indicator_of_notMem hxK _
    exact hx h0
  exact (closure_minimal aecf hK_closed)
omit [NeZero d] in
theorem nB5
    {p : ℝ≥0∞} {Ω K : Set E} (hK_closed : IsClosed K)
    {u : E → ℝ} (bnR : tsupport u ⊆ K)
    (j : ℕ) (β : Fin j → Fin d) :
    tsupport (bx3 (d := d) p Ω K j β u) ⊆ K := by
  induction j generalizing u with
  | zero =>
      simpa [jaB] using bnR
  | succ j ih =>
      rw [kB7]
      refine ih ?_ (fun i : Fin j => β i.succ)
      exact nB4 (d := d) hK_closed _ _
omit [NeZero d] in
theorem k8C
    {p : ℝ≥0∞} {Ω K : Set E} (hK_compact : Qj K) (hK_closed : IsClosed K)
    {u : E → ℝ} (bnR : tsupport u ⊆ K)
    (j : ℕ) (β : Fin j → Fin d) :
    Qb (bx3 (d := d) p Ω K j β u) :=
  hK_compact.of_isClosed_subset (isClosed_tsupport _)
    (nB5 (d := d) hK_closed bnR j β)
omit [NeZero d] in
private theorem sbu
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K)
    {v : E → ℝ} (e7v : Poincare.Analysis.Sobolev.Weak.awB p v Ω) (elD : tsupport v ⊆ K)
    (i : Fin d) :
    K.indicator (afg p i v Ω)
      =ᵐ[volume.restrict Ω] afg p i v Ω := by
  classical
  have e7w : afg p i v Ω
      =ᵐ[volume.restrict (Ω \ tsupport v)] (fun _ : E => (0 : ℝ)) :=
    kB5 (d := d) hp asU e7v i
  have nB3 : Ω = (Ω ∩ K) ∪ (Ω \ K) := by
    ext x
    constructor
    · intro hx
      by_cases hxK : x ∈ K
      · left; exact ⟨hx, hxK⟩
      · right; exact ⟨hx, hxK⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have nB6 : K.indicator (afg p i v Ω)
      =ᵐ[volume.restrict (Ω ∩ K)] afg p i v Ω := by
    refine (ae_restrict_iff' (asU.measurableSet.inter hK_closed.measurableSet)).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Set.indicator_of_mem hx.2]
  have nB7 : Ja (Ω \ K) :=
    asU.measurableSet.diff hK_closed.measurableSet
  have hsubset : (Ω \ K) ⊆ (Ω \ tsupport v) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxv
    exact hx.2 (elD hxv)
  have aecg : afg p i v Ω
      =ᵐ[volume.restrict (Ω \ K)] (fun _ : E => (0 : ℝ)) := by
    have h := e7w
    rw [Filter.EventuallyEq] at h ⊢
    have h_mono := ae_mono (Measure.restrict_mono_set volume hsubset) h
    exact h_mono
  have aech : K.indicator (afg p i v Ω)
      =ᵐ[volume.restrict (Ω \ K)] afg p i v Ω := by
    have giD : K.indicator (afg p i v Ω)
        =ᵐ[volume.restrict (Ω \ K)] (fun _ : E => (0 : ℝ)) := by
      refine (ae_restrict_iff' nB7).mpr ?_
      refine Filter.Eventually.of_forall ?_
      intro x hx
      rw [Set.indicator_of_notMem hx.2]
    exact giD.trans aecg.symm
  rw [show volume.restrict Ω = volume.restrict ((Ω ∩ K) ∪ (Ω \ K)) by
    rw [← nB3]]
  exact (ae_restrict_union_iff (s := Ω ∩ K) (t := Ω \ K)
    (μ := (volume : Measure E))
    (p := fun x => K.indicator (afg p i v Ω) x =
      afg p i v Ω x)).mpr ⟨nB6, aech⟩
omit [NeZero d] in
theorem sbv
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K) :
    ∀ (j k : ℕ), j ≤ k → ∀ (β : Fin j → Fin d) {u : E → ℝ},
      ac4 (d := d) k p u Ω → tsupport u ⊆ K →
      ac4 (d := d) (k - j) p (bx3 (d := d) p Ω K j β u) Ω ∧
      bx3 (d := d) p Ω K j β u
        =ᵐ[volume.restrict Ω] aNp (d := d) p j β u Ω := by
  intro j
  induction j with
  | zero =>
      intro k _ β u bVt _
      refine ⟨?_, ?_⟩
      · simpa [jaB, Nat.sub_zero] using bVt
      · simp [jaB, dmB]
  | succ j ih =>
      intro k hjk β u bVt bnR
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero => exact absurd hjk (by simp)
        | succ k' => exact ⟨k', rfl⟩
      have hjk' : j ≤ k' := Nat.succ_le_succ_iff.mp hjk
      have nB8 : ac4 (d := d) k' p (afg p (β 0) u Ω) Ω :=
        bVt.bO8 (β 0)
      have kB8 : Poincare.Analysis.Sobolev.Weak.awB p u Ω := bVt.aDZ
      have kB9 : K.indicator (afg p (β 0) u Ω)
          =ᵐ[volume.restrict Ω] afg p (β 0) u Ω :=
        sbu (d := d) hp asU hK_closed kB8 bnR (β 0)
      have aeci :
          ac4 (d := d) k' p (K.indicator (afg p (β 0) u Ω)) Ω :=
        (bu0 (d := d) hp asU kB9).mpr nB8
      have aecj :
          tsupport (K.indicator (afg p (β 0) u Ω)) ⊆ K :=
        nB4 (d := d) hK_closed _ _
      obtain ⟨aeck, nB9⟩ :=
        ih k' hjk' (fun i : Fin j => β i.succ) aeci aecj
      rw [kB7]
      refine ⟨?_, ?_⟩
      · have hsub : (k' + 1) - (j + 1) = k' - j := Nat.succ_sub_succ_eq_sub k' j
        rw [hsub]
        exact aeck
      · have aecl : aNp (d := d) p (j + 1) β u Ω =
            aNp (d := d) p j (fun i : Fin j => β i.succ)
              (afg p (β 0) u Ω) Ω :=
          cQx p j β u Ω
        rw [aecl]
        have giL : aNp (d := d) p j (fun i : Fin j => β i.succ)
              (K.indicator (afg p (β 0) u Ω)) Ω
            =ᵐ[volume.restrict Ω]
            aNp (d := d) p j (fun i : Fin j => β i.succ)
              (afg p (β 0) u Ω) Ω :=
          jaC (d := d) hp asU j _ kB9
        exact nB9.trans giL
omit [NeZero d] in
theorem jvd
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K)
    (j k : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d)
    {u : E → ℝ} (bVt : ac4 (d := d) k p u Ω) (bnR : tsupport u ⊆ K) :
    ac4 (d := d) (k - j) p (bx3 (d := d) p Ω K j β u) Ω :=
  (sbv (d := d) hp asU hK_closed
    j k hjk β bVt bnR).1
omit [NeZero d] in
theorem h7B
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K)
    (j k : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d)
    {u : E → ℝ} (bVt : ac4 (d := d) k p u Ω) (bnR : tsupport u ⊆ K) :
    bx3 (d := d) p Ω K j β u
      =ᵐ[volume.restrict Ω] aNp (d := d) p j β u Ω :=
  (sbv (d := d) hp asU hK_closed
    j k hjk β bVt bnR).2
omit [NeZero d] in
lemma aecm
    (p : ℝ≥0∞) (Ω K : Set E) (i : Fin d) (u : E → ℝ) :
    bx3 (d := d) p Ω K 1 (fun _ : Fin 1 => i) u =
      K.indicator (afg p i u Ω) := by
  rw [kB7]
  simp [jaB]
noncomputable def bHp :
    ∀ (j : ℕ), (Fin j → Fin d) → (E → ℝ) → (E → ℝ)
  | 0,     _, f => f
  | j + 1, β, f =>
      bHp j (fun i : Fin j => β i.succ)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single (β 0) 1))
omit [NeZero d] in
@[simp] lemma kCa (β : Fin 0 → Fin d) (f : E → ℝ) :
    bHp (d := d) 0 β f = f := rfl
omit [NeZero d] in
lemma jaD
    (j : ℕ) (β : Fin (j + 1) → Fin d) (f : E → ℝ) :
    bHp (d := d) (j + 1) β f =
      bHp j (fun i : Fin j => β i.succ)
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single (β 0) 1)) := rfl
omit [NeZero d] in
theorem aecn :
    ∀ (j : ℕ) (β : Fin j → Fin d) {f : E → ℝ},
      Qe ℝ (⊤ : ℕ∞) f →
      Qe ℝ (⊤ : ℕ∞) (bHp (d := d) j β f) := by
  intro j
  induction j with
  | zero =>
      intro β f hf
      simpa [kCa] using hf
  | succ j ih =>
      intro β f hf
      rw [jaD]
      refine ih (fun i : Fin j => β i.succ) ?_
      have hfd : Qe ℝ (⊤ : ℕ∞) (fderiv ℝ f) := by
        exact hf.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
      exact hfd.clm_apply contDiff_const
omit [NeZero d] in
private theorem aeco
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (asU : IsOpen Ω)
    {u : E → ℝ} (bVt : Poincare.Analysis.Sobolev.Weak.awB p u Ω)
    (cxI : Qb u) (bnR : tsupport u ⊆ Ω)
    {η : E → ℝ} (bBH : Qe ℝ (⊤ : ℕ∞) η)
    (beN : Qb η) (i : Fin d) (x : E) :
    (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x)
        (EuclideanSpace.single i 1) =
      (Ω.indicator (afg p i u Ω)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  classical
  have a8w : LocallyIntegrable u volume := by
    have afGP : AEStronglyMeasurable u volume := by
      have h1 : AEStronglyMeasurable u (volume.restrict Ω) :=
        bVt.1.aestronglyMeasurable
      have e7w : ∀ x : E, x ∉ Ω → u x = 0 := fun x hx =>
        Poincare.Analysis.Sobolev.Weak.di6 (Ω := Ω) bnR hx
      have h_ae : u =ᵐ[volume] Ω.indicator u := by
        refine Filter.Eventually.of_forall ?_
        intro x
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, e7w x hx]
      have cxJ : Ja Ω := asU.measurableSet
      have h_ind : AEStronglyMeasurable (Ω.indicator u) volume :=
        (aestronglyMeasurable_indicator_iff (μ := volume) cxJ).mpr h1
      exact h_ind.congr h_ae.symm
    have nCa : MemLp u p volume := by
      rw [show u = Ω.indicator u from ?_]
      · rw [memLp_indicator_iff_restrict asU.measurableSet]
        exact bVt.1
      · funext x
        by_cases hx : x ∈ Ω
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx,
            Poincare.Analysis.Sobolev.Weak.di6 (Ω := Ω) bnR hx]
    exact nCa.locallyIntegrable hp
  have eGb : ContDiff ℝ 1 η := bBH.of_le (by norm_cast)
  have hderiv : HasFDerivAt
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η)
      ((u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E, volume] fderiv ℝ η) x) x :=
    beN.hasFDerivAt_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
      a8w eGb x
  have hpartial :
      (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x)
          (EuclideanSpace.single i 1) =
        (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y => (fderiv ℝ η y) (EuclideanSpace.single i 1))) x := by
    rw [hderiv.fderiv]
    exact convolution_precompR_apply (𝕜 := ℝ) (L := ContinuousLinearMap.lsmul ℝ ℝ)
      a8w (beN.fderiv ℝ) (bBH.continuous_fderiv (by simp)) x
        (EuclideanSpace.single i 1)
  rw [hpartial]
  set dη : E → ℝ := fun y => (fderiv ℝ η y) (EuclideanSpace.single i 1) with afGQ
  have afGR : Qe ℝ (⊤ : ℕ∞) dη :=
    (bBH.fderiv_right (m := (⊤ : ℕ∞))
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
      contDiff_const
  have afGS : Qb dη :=
    beN.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have aecp :
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] dη) x =
        (dη ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
    rw [convolution_lsmul, convolution_lsmul_swap]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [aecp]
  have aecq :
      ((fun y => (fderiv ℝ η y) (EuclideanSpace.single i 1))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          Ω.indicator (afg p i u Ω)) x :=
    aece
      (d := d) hp asU bVt cxI bnR bBH beN i x
  rw [aecq]
  rw [convolution_lsmul, convolution_lsmul_swap]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [smul_eq_mul, smul_eq_mul, mul_comm]
omit [NeZero d] in
private lemma sbw
    {f g η : E → ℝ} (hfg : f =ᵐ[(volume : Measure E)] g) (x : E) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  classical
  rw [convolution_lsmul, convolution_lsmul]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with t ht
  rw [ht]
omit [NeZero d] in
private lemma aecr
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K) (hKΩ : K ⊆ Ω)
    {u : E → ℝ} (bVt : Poincare.Analysis.Sobolev.Weak.awB p u Ω) (bnR : tsupport u ⊆ K)
    (i : Fin d) :
    K.indicator (afg p i u Ω)
      =ᵐ[(volume : Measure E)] Ω.indicator (afg p i u Ω) := by
  classical
  have cxJ : Ja Ω := asU.measurableSet
  have hK_meas : Ja K := hK_closed.measurableSet
  have nB7 : Ja (Ω \ K) := cxJ.diff hK_meas
  have e7w : afg p i u Ω
      =ᵐ[volume.restrict (Ω \ tsupport u)] (fun _ : E => (0 : ℝ)) :=
    kB5 (d := d) hp asU bVt i
  have hsubset : (Ω \ K) ⊆ (Ω \ tsupport u) := fun x hx =>
    ⟨hx.1, fun hxv => hx.2 (bnR hxv)⟩
  have nCb : afg p i u Ω
      =ᵐ[volume.restrict (Ω \ K)] (fun _ : E => (0 : ℝ)) :=
    ae_mono (Measure.restrict_mono_set volume hsubset) e7w
  have nB6 : K.indicator (afg p i u Ω)
      =ᵐ[volume.restrict K] Ω.indicator (afg p i u Ω) := by
    refine (ae_restrict_iff' hK_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hKΩ hx)]
  have aecs : K.indicator (afg p i u Ω)
      =ᵐ[volume.restrict (Ωᶜ)] Ω.indicator (afg p i u Ω) := by
    refine (ae_restrict_iff' cxJ.compl).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    have hxK : x ∉ K := fun hxK => hx (hKΩ hxK)
    rw [Set.indicator_of_notMem hxK, Set.indicator_of_notMem hx]
  have aect : K.indicator (afg p i u Ω)
      =ᵐ[volume.restrict (Ω \ K)] Ω.indicator (afg p i u Ω) := by
    filter_upwards [nCb, (ae_restrict_iff' nB7).mpr
      (Filter.Eventually.of_forall (fun x hx => hx))] with x hx g3G
    have hxK : x ∉ K := g3G.2
    have hxΩ : x ∈ Ω := g3G.1
    rw [Set.indicator_of_notMem hxK, Set.indicator_of_mem hxΩ, hx]
  have aecu : (Set.univ : Set E) = K ∪ (Ω \ K) ∪ Ωᶜ := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, true_iff]
    by_cases hxK : x ∈ K
    · left; left; exact hxK
    · by_cases hxΩ : x ∈ Ω
      · left; right; exact ⟨hxΩ, hxK⟩
      · right; exact hxΩ
  have nCc : (volume : Measure E).restrict Set.univ = volume :=
    Measure.restrict_univ
  rw [show (volume : Measure E) = volume.restrict Set.univ from nCc.symm]
  rw [aecu]
  refine (ae_restrict_union_iff (s := K ∪ (Ω \ K)) (t := Ωᶜ)
    (μ := (volume : Measure E))
    (p := fun x => K.indicator (afg p i u Ω) x =
      Ω.indicator (afg p i u Ω) x)).mpr ⟨?_, aecs⟩
  refine (ae_restrict_union_iff (s := K) (t := Ω \ K)
    (μ := (volume : Measure E))
    (p := fun x => K.indicator (afg p i u Ω) x =
      Ω.indicator (afg p i u Ω) x)).mpr ⟨nB6, aect⟩
omit [NeZero d] in
private theorem aecv
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K) (hKΩ : K ⊆ Ω)
    {u : E → ℝ} (bVt : Poincare.Analysis.Sobolev.Weak.awB p u Ω)
    (cxI : Qb u) (bnR : tsupport u ⊆ K)
    {η : E → ℝ} (bBH : Qe ℝ (⊤ : ℕ∞) η)
    (beN : Qb η) (i : Fin d) (x : E) :
    (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x)
        (EuclideanSpace.single i 1) =
      (K.indicator (afg p i u Ω)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  classical
  have aecw : tsupport u ⊆ Ω := bnR.trans hKΩ
  rw [aeco (d := d)
    hp asU bVt cxI aecw bBH beN i x]
  exact (sbw
    (aecr (d := d) hp asU hK_closed hKΩ
      bVt bnR i) x).symm
omit [NeZero d] in
theorem aecx
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_compact : Qj K) (hK_closed : IsClosed K)
    (hKΩ : K ⊆ Ω)
    {η : E → ℝ} (bBH : Qe ℝ (⊤ : ℕ∞) η)
    (beN : Qb η) :
    ∀ (j k : ℕ), j ≤ k → ∀ (β : Fin j → Fin d) {u : E → ℝ},
      ac4 (d := d) k p u Ω → Qb u → tsupport u ⊆ K →
      ∀ (x : E),
        bHp (d := d) j β
            (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
          (bx3 (d := d) p Ω K j β u
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
  intro j
  induction j with
  | zero =>
      intro k _ β u _ _ _ x
      simp [kCa, jaB]
  | succ j ih =>
      intro k hjk β u bVt nCd bnR x
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero => exact absurd hjk (by simp)
        | succ k' => exact ⟨k', rfl⟩
      have hjk' : j ≤ k' := Nat.succ_le_succ_iff.mp hjk
      set u_K : E → ℝ := K.indicator (afg p (β 0) u Ω) with afGT
      have kB8 : Poincare.Analysis.Sobolev.Weak.awB p u Ω := bVt.aDZ
      have sbx : tsupport u_K ⊆ K :=
        nB4 (d := d) hK_closed _ _
      have aecy : Qb u_K :=
        hK_compact.of_isClosed_subset (isClosed_tsupport _) sbx
      have nB8 : ac4 (d := d) k' p (afg p (β 0) u Ω) Ω :=
        bVt.bO8 (β 0)
      have kB9 : K.indicator (afg p (β 0) u Ω)
          =ᵐ[volume.restrict Ω] afg p (β 0) u Ω :=
        sbu (d := d) hp asU hK_closed kB8 bnR (β 0)
      have aecz : ac4 (d := d) k' p u_K Ω :=
        (bu0 (d := d) hp asU kB9).mpr nB8
      have h_step :
          ∀ y : E, (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y)
              (EuclideanSpace.single (β 0) 1) =
            (u_K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y := by
        intro y
        exact aecv (d := d) hp asU
          hK_closed hKΩ kB8 nCd bnR bBH beN (β 0) y
      have aecA : (fun y => (fderiv ℝ
            (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) y)
              (EuclideanSpace.single (β 0) 1)) =
          (u_K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) := by
        funext y; exact h_step y
      have cFG : bHp (d := d) (j + 1) β
            (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
          bHp (d := d) j (fun i : Fin j => β i.succ)
              (u_K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := by
        rw [jaD, aecA]
      rw [cFG]
      have aecB := ih k' hjk' (fun i : Fin j => β i.succ)
        (u := u_K) aecz aecy sbx x
      rw [aecB]
      rw [kB7]
omit [NeZero d] in
theorem k9U
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → ℝ} (hf : MemLp f p (volume : Measure E)) :
    Filter.Tendsto (fun h : E => eLpNorm (fun x => f (x - h) - f x) p volume)
      (𝓝 0) (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε_pos
  have afGU : 0 < (ε : ℝ≥0∞) / 4 := by
    refine ENNReal.div_pos ?_ (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
    exact hε_pos.ne'
  by_cases hε_top : ε = ∞
  · refine Filter.Eventually.of_forall ?_
    intro h
    rw [hε_top]; exact le_top
  have aecC : 0 < ε.toReal := ENNReal.toReal_pos hε_pos.ne' hε_top
  set εR : ℝ := ε.toReal with afGV
  have sby : ε = ENNReal.ofReal εR := (ENNReal.ofReal_toReal hε_top).symm
  have nCe : 0 < εR / 4 := by linarith
  have afGW : ENNReal.ofReal (εR / 4) ≤ ε := by
    rw [sby]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  obtain ⟨g, jaE, buL, sbz⟩ :=
    hf.exist_eLpNorm_sub_le hp_top hp_one nCe
  set bjh : ℝ≥0∞ := eLpNorm (fun x => ‖fderiv ℝ g x‖) p volume with afGX
  have aecD : bjh < ∞ := by
    have aecE : Qb (fderiv ℝ g) := jaE.fderiv ℝ
    have aecF : Qr (fderiv ℝ g) :=
      buL.continuous_fderiv (by simp)
    have i96 : Qr (fun x => ‖fderiv ℝ g x‖) := aecF.norm
    have aecG : Qb (fun x => ‖fderiv ℝ g x‖) := by
      apply HasCompactSupport.intro aecE.isCompact
      intro x hx
      have : fderiv ℝ g x = 0 := by
        by_contra h
        exact hx (subset_tsupport _ h)
      rw [this]
      simp
    exact (i96.memLp_of_hasCompactSupport
      (μ := (volume : Measure E)) aecG).eLpNorm_lt_top
  have aecH : bjh ≠ ∞ := aecD.ne
  have aecI : Filter.Tendsto (fun h : E =>
      ENNReal.ofReal ‖h‖ * bjh +
        ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4))
      (𝓝 0) (𝓝 (0 * bjh + ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4))) := by
    have nCf : Filter.Tendsto (fun h : E => ENNReal.ofReal ‖h‖)
        (𝓝 0) (𝓝 (ENNReal.ofReal 0)) := by
      have : Qr (fun h : E => ENNReal.ofReal ‖h‖) :=
        ENNReal.continuous_ofReal.comp continuous_norm
      simpa [norm_zero] using this.tendsto 0
    have h1 : Filter.Tendsto (fun h : E => ENNReal.ofReal ‖h‖ * bjh) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 * bjh)) :=
      ENNReal.Tendsto.mul_const nCf (Or.inr aecH)
    simpa [ENNReal.ofReal_zero] using
      ((h1.add tendsto_const_nhds).add tendsto_const_nhds)
  have aecJ : 0 * bjh + ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4)
      < ε := by
    rw [zero_mul, zero_add]
    rw [sby]
    rw [← ENNReal.ofReal_add (le_of_lt nCe) (le_of_lt nCe)]
    rw [ENNReal.ofReal_lt_ofReal_iff aecC]
    linarith
  have nCg :
      ∀ᶠ h : E in 𝓝 0,
        ENNReal.ofReal ‖h‖ * bjh +
          ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4) ≤ ε := by
    have h_lt := aecI.eventually_lt_const aecJ
    exact h_lt.mono fun h hh => le_of_lt hh
  filter_upwards [nCg] with h hh
  set G : E → ℝ := fun x => f (x - h) - f x with ad6G
  set A : E → ℝ := fun x => f (x - h) - g (x - h) with giy
  set B : E → ℝ := fun x => g (x - h) - g x with afGY
  set C : E → ℝ := fun x => g x - f x with hC_def
  have aecK : G = fun x => A x + B x + C x := by
    funext x; simp only [G, A, B, C]; ring
  have giN : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have aecL : AEStronglyMeasurable (fun x => f (x - h)) volume := by
    have hMP : MeasurePreserving (fun x : E => x - h) volume volume := by
      have h_neg : MeasurePreserving (fun x : E => x + (-h)) volume volume :=
        measurePreserving_add_right volume (-h)
      have heq : (fun x : E => x - h) = (fun x : E => x + (-h)) := by
        funext t; rw [sub_eq_add_neg]
      rw [heq]
      exact h_neg
    exact giN.comp_measurePreserving hMP
  have kCb : AEStronglyMeasurable g volume :=
    buL.continuous.aestronglyMeasurable
  have sbA : AEStronglyMeasurable (fun x => g (x - h)) volume := by
    have hMP : MeasurePreserving (fun x : E => x - h) volume volume := by
      have h_neg : MeasurePreserving (fun x : E => x + (-h)) volume volume :=
        measurePreserving_add_right volume (-h)
      have heq : (fun x : E => x - h) = (fun x : E => x + (-h)) := by
        funext t; rw [sub_eq_add_neg]
      rw [heq]
      exact h_neg
    exact kCb.comp_measurePreserving hMP
  have sbB : AEStronglyMeasurable A volume := aecL.sub sbA
  have sbC : AEStronglyMeasurable B volume := sbA.sub kCb
  have aecM : AEStronglyMeasurable C volume := kCb.sub giN
  have aecN : AEStronglyMeasurable (fun x => A x + B x) volume := sbB.add sbC
  have aecO : eLpNorm (fun x => A x + B x + C x) p volume
      ≤ eLpNorm (fun x => A x + B x) p volume + eLpNorm C p volume := by
    have := eLpNorm_add_le (μ := (volume : Measure E)) (p := p) aecN aecM hp_one
    have heq : ((fun x => A x + B x) + (fun x : E => C x)) =
        fun x => A x + B x + C x := by funext x; rfl
    rw [heq] at this
    exact this
  have aecP : eLpNorm (fun x => A x + B x) p volume
      ≤ eLpNorm A p volume + eLpNorm B p volume := by
    have := eLpNorm_add_le (μ := (volume : Measure E)) (p := p) sbB sbC hp_one
    have heq : ((fun x : E => A x) + (fun x => B x)) =
        fun x => A x + B x := by funext x; rfl
    rw [heq] at this
    exact this
  have aecQ : eLpNorm A p volume = eLpNorm (fun x => f x - g x) p volume := by
    have hMP : MeasurePreserving (fun x : E => x - h) volume volume := by
      have h_neg : MeasurePreserving (fun x : E => x + (-h)) volume volume :=
        measurePreserving_add_right volume (-h)
      have heq : (fun x : E => x - h) = (fun x : E => x + (-h)) := by
        funext t; rw [sub_eq_add_neg]
      rw [heq]
      exact h_neg
    have nCh : AEStronglyMeasurable (fun x => f x - g x) volume :=
      giN.sub kCb
    have := eLpNorm_comp_measurePreserving (p := p) (g := fun x => f x - g x) nCh hMP
    have heq : (fun x => f x - g x) ∘ (fun x : E => x - h) = A := by
      funext x; simp [A, Function.comp]
    rw [heq] at this
    exact this
  have aecR : eLpNorm A p volume ≤ ENNReal.ofReal (εR / 4) := by
    rw [aecQ]
    have h_eq : (fun x => f x - g x) = (f - g : E → ℝ) := rfl
    rw [h_eq]
    exact sbz
  have aecS : eLpNorm C p volume ≤ ENNReal.ofReal (εR / 4) := by
    have heq : C = -((f - g : E → ℝ)) := by
      funext x; simp only [C, Pi.neg_apply, Pi.sub_apply]; ring
    rw [heq, eLpNorm_neg]
    exact sbz
  have hB_le : eLpNorm B p volume ≤ ENNReal.ofReal ‖h‖ * bjh := by
    have hBA : B = -(fun x => g x - g (x - h)) := by
      funext x; simp only [B, Pi.neg_apply]; ring
    rw [hBA, eLpNorm_neg]
    exact ji4 (d := d) hp_one hp_top buL h
  rw [aecK]
  refine (aecO.trans ?_).trans hh
  refine (add_le_add aecP aecS).trans ?_
  refine (add_le_add (add_le_add aecR hB_le) (le_refl _)).trans ?_
  rw [show ENNReal.ofReal (εR / 4) + ENNReal.ofReal ‖h‖ * bjh +
        ENNReal.ofReal (εR / 4) =
      ENNReal.ofReal ‖h‖ * bjh +
        ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4) by ring]
omit [NeZero d] in
private lemma sbD
    (f g : E → ℝ) (x : E) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x := by
  rw [convolution_lsmul, convolution_lsmul_swap]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [smul_eq_mul, smul_eq_mul, mul_comm]
omit [NeZero d] in
theorem sbE
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (asU : IsOpen Ω)
    {ψ : E → ℝ} (bsg : Qe ℝ (⊤ : ℕ∞) ψ)
    (sbF : Poincare.Analysis.Sobolev.Weak.awB p ψ Ω) (i : Fin d) :
    afg p i ψ Ω
      =ᵐ[volume.restrict Ω]
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) := by
  have aecT : Poincare.Analysis.Sobolev.Weak.aaK i (afg p i ψ Ω) ψ Ω :=
    aMo sbF i
  have aecU : Poincare.Analysis.Sobolev.Weak.aaK i
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) ψ Ω :=
    Poincare.Analysis.Sobolev.Weak.aaK.of_contDiff asU
      (bsg.of_le (by norm_cast))
  have nCi : LocallyIntegrable (afg p i ψ Ω)
      (volume.restrict Ω) :=
    (aXW sbF i).locallyIntegrable hp
  have nCj : LocallyIntegrable
      (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) (volume.restrict Ω) := by
    have h_cont : Qr (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
      (bsg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact h_cont.locallyIntegrable.mono_measure Measure.restrict_le_self
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq asU aecT aecU
    nCi nCj
omit [NeZero d] in
theorem enY
    {Ω : Set E} (asU : IsOpen Ω)
    {ψ : E → ℝ} (bsg : Qe ℝ (⊤ : ℕ∞) ψ)
    (cXH : Qb ψ) (fA1 : tsupport ψ ⊆ Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ) :
    ac4 (d := d) k p ψ Ω := by
  classical
  induction k generalizing ψ with
  | zero =>
      rw [elE]
      exact (bsg.continuous.memLp_of_hasCompactSupport
        (μ := (volume : Measure E)) cXH).restrict _
  | succ k ih =>
      rw [dwp]
      have kCc : Poincare.Analysis.Sobolev.Weak.awB p ψ Ω := by
        refine ⟨(bsg.continuous.memLp_of_hasCompactSupport
          (μ := (volume : Measure E)) cXH).restrict _, ?_⟩
        intro i
        refine ⟨fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1), ?_, ?_⟩
        · have h_cont : Qr
              (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
            (bsg.continuous_fderiv (by simp)).clm_apply continuous_const
          have h_cpt : Qb
              (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
            cXH.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
          exact (h_cont.memLp_of_hasCompactSupport (μ := (volume : Measure E)) h_cpt).restrict _
        · exact Poincare.Analysis.Sobolev.Weak.aaK.of_contDiff asU
            (bsg.of_le (by norm_cast))
      refine ⟨kCc, ?_⟩
      intro i
      have h_ae := sbE (d := d) hp asU bsg kCc i
      have nCk : Qe ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        (bsg.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have nCl : Qb
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        cXH.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
      have nCm :
          tsupport (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) ⊆ Ω := by
        refine subset_trans ?_ fA1
        exact tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single i 1)
      have aecV := ih nCk nCl nCm
      exact (bu0 (d := d) hp asU h_ae).mpr aecV
omit [NeZero d] in
theorem aecW
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω K : Set E}
    (asU : IsOpen Ω) (hK_closed : IsClosed K) (hKΩ : K ⊆ Ω)
    (j k : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d)
    {u : E → ℝ} (bVt : ac4 (d := d) k p u Ω) (bnR : tsupport u ⊆ K) :
    MemLp (bx3 (d := d) p Ω K j β u) p (volume : Measure E) := by
  classical
  have h_supp : tsupport (bx3 (d := d) p Ω K j β u) ⊆ K :=
    nB5 (d := d) hK_closed bnR j β
  have e7w : ∀ x : E, x ∉ K →
      bx3 (d := d) p Ω K j β u x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun g3G => hx (h_supp g3G))
  have h_eq : bx3 (d := d) p Ω K j β u =
      K.indicator (bx3 (d := d) p Ω K j β u) := by
    funext x
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, e7w x hxK]
  rw [h_eq]
  rw [memLp_indicator_iff_restrict hK_closed.measurableSet]
  have aecX : MemLp (bx3 (d := d) p Ω K j β u) p
      (volume.restrict Ω) :=
    (jvd (d := d) hp asU hK_closed
      j k hjk β bVt bnR).memLp
  refine aecX.mono_measure ?_
  exact Measure.restrict_mono_set volume hKΩ
omit [NeZero d] in
theorem nCn
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {G : E → ℝ} (hG : MemLp G p (volume : Measure E))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ δ₀ →
      eLpNorm (fun x =>
        (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hδ) x - G x)
        p volume ≤ ε := by
  classical
  have nCo : AEStronglyMeasurable G volume := hG.aestronglyMeasurable
  set g : E → ℝ := nCo.mk G with hg_def
  have hg_sm : StronglyMeasurable g := nCo.stronglyMeasurable_mk
  have hg_meas : Measurable g := hg_sm.measurable
  have nCp : G =ᵐ[volume] g := nCo.ae_eq_mk
  have hg_memLp : MemLp g p (volume : Measure E) :=
    (memLp_congr_ae nCp).mp hG
  have di7 : LocallyIntegrable g (volume : Measure E) := hg_memLp.locallyIntegrable hp_one
  have h_trans : Filter.Tendsto (fun h : E => eLpNorm
      (fun x => g (x - h) - g x) p volume) (𝓝 0) (𝓝 0) :=
    k9U (d := d) hp_one hp_top hg_memLp
  rw [ENNReal.tendsto_nhds_zero] at h_trans
  have kCd := h_trans ε hε
  rw [Metric.eventually_nhds_iff_ball] at kCd
  obtain ⟨δ₀, g3H, aecY⟩ := kCd
  refine ⟨δ₀ / 2, by linarith, ?_⟩
  intro δ hδ_pos afGZ
  have hδ_lt : δ < δ₀ := by linarith
  set η : E → ℝ := azq (d := d) hδ_pos with aecZ
  have h_FK := sbG
    (η := η) (u := g) (T := ε) (p := p) hp_one hp_top
    (eIj (d := d) hδ_pos)
    (bOg (d := d) hδ_pos)
    (gmP (d := d) hδ_pos)
    (jvf (d := d) hδ_pos)
    hg_meas di7
    (sbH := by
      refine Filter.Eventually.of_forall ?_
      intro s aec1
      have nCq : s ∈ Function.support η := Function.mem_support.mpr aec1
      have c6E : s ∈ Metric.closedBall (0 : E) δ :=
        kB4 hδ_pos nCq
      have hs_norm : ‖s‖ ≤ δ := by
        rw [Metric.mem_closedBall, dist_zero_right] at c6E
        exact c6E
      have nCr : ‖s‖ < δ₀ := lt_of_le_of_lt hs_norm hδ_lt
      have kCe : s ∈ Metric.ball (0 : E) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact nCr
      exact aecY s kCe)
  have aec2 : (fun x => (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x - G x)
      =ᵐ[(volume : Measure E)]
      (fun x => (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) := by
    have afG0 : ∀ x, (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x :=
      fun x => sbD (d := d) G η x
    have aec3 : ∀ x, (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x :=
      fun x => sbD (d := d) g η x
    have aec4 : ∀ x : E, (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x =
        (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x :=
      fun x => sbw nCp x
    filter_upwards [nCp] with x hx
    rw [aec4 x, aec3 x, hx]
  rw [eLpNorm_congr_ae aec2]
  exact h_FK
omit [NeZero d] in
private theorem aec5
    {j : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    (β : Fin j → Fin d) {u v : E → ℝ}
    (hu : ac4 (d := d) j p u Ω) (hv : ac4 (d := d) j p v Ω) :
    aNp (d := d) p j β (fun x => u x - v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => aNp (d := d) p j β u Ω x -
        aNp (d := d) p j β v Ω x) := by
  classical
  have aec6 : ac4 (d := d) j p (fun x => -v x) Ω :=
    ac4.neg (d := d) hp hΩ hv
  have h_add :=
    sbI (d := d) hp hΩ β hu aec6
  have h_neg : aNp (d := d) p j β (fun x => -v x) Ω
      =ᵐ[volume.restrict Ω]
      (fun x => -aNp (d := d) p j β v Ω x) := by
    have h_smul := sbJ (d := d) hp hΩ β hv (-1 : ℝ)
    have h_eq : (fun x => (-1 : ℝ) * v x) = (fun x => -v x) := by
      funext x; ring
    rw [h_eq] at h_smul
    have h_eq2 : (fun x => (-1 : ℝ) * aNp (d := d) p j β v Ω x) =
        (fun x => -aNp (d := d) p j β v Ω x) := by
      funext x; ring
    rw [h_eq2] at h_smul
    exact h_smul
  have aec7 : (fun x => u x + (-v x)) = (fun x => u x - v x) := by
    funext x; ring
  rw [aec7] at h_add
  refine h_add.trans ?_
  filter_upwards [h_neg] with x hx
  rw [hx]; ring
omit [NeZero d] in
theorem nCs
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (asU : IsOpen Ω) :
    ∀ (j : ℕ) (β : Fin j → Fin d) {ψ : E → ℝ},
      Qe ℝ (⊤ : ℕ∞) ψ → Qb ψ → tsupport ψ ⊆ Ω →
      aNp (d := d) p j β ψ Ω
        =ᵐ[volume.restrict Ω] bHp (d := d) j β ψ := by
  intro j
  induction j with
  | zero =>
      intro β ψ _ _ _
      simp [dmB, kCa]
  | succ j ih =>
      intro β ψ bsg cXH fA1
      rw [cQx, jaD]
      have kCc : Poincare.Analysis.Sobolev.Weak.awB p ψ Ω := by
        have aec8 : ac4 (d := d) 1 p ψ Ω :=
          enY (d := d) asU bsg cXH fA1 hp 1
        rwa [ac4.cOY] at aec8
      have h_ae := sbE (d := d) hp asU bsg kCc (β 0)
      have nCk : Qe ℝ (⊤ : ℕ∞)
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        (bsg.fderiv_right (m := (⊤ : ℕ∞))
          (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).clm_apply
            contDiff_const
      have nCl : Qb
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) :=
        cXH.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)
      have nCm :
          tsupport (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single (β 0) 1)) ⊆ Ω :=
        (tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single (β 0) 1)).trans fA1
      have h_ih := ih (fun i : Fin j => β i.succ)
        nCk nCl nCm
      have giL := jaC (d := d) hp asU j
        (fun i : Fin j => β i.succ) h_ae
      exact giL.trans h_ih
omit [NeZero d] in
theorem ac4.sbK
    {Ω : Set (Qa ℝ (Fin d))} (asU : IsOpen Ω)
    (k : ℕ) (p : ℝ≥0∞) (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {u : Qa ℝ (Fin d) → ℝ} (hu : ac4 k p u Ω)
    (nCt : Qb u) (bnR : tsupport u ⊆ Ω)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Qa ℝ (Fin d) → ℝ,
      Qe ℝ (⊤ : ℕ∞) φ ∧ Qb φ ∧ tsupport φ ⊆ Ω ∧
      avz k p (fun x => u x - φ x) Ω ≤ ENNReal.ofReal ε := by
  classical
  set K : Set E := tsupport u with giO
  have hK_compact : Qj K := nCt
  have hK_closed : IsClosed K := isClosed_tsupport u
  have hKΩ : K ⊆ Ω := bnR
  have nCu : tsupport u ⊆ K := subset_refl _
  obtain ⟨kCf, afG1, aec9⟩ :=
    hK_compact.exists_cthickening_subset_open asU hKΩ
  set N : ℕ := ∑ j ∈ Finset.range (k + 1), (Fintype.card (Fin j → Fin d)) with dK1
  have nCv : 0 < N + 1 := by simp [dK1]
  set elF : ℝ := ε / (N + 1) with aeda
  have aedb : 0 < elF := by
    refine div_pos hε ?_
    exact_mod_cast nCv
  have di8 : ∀ (j : ℕ) (hjk : j ≤ k) (β : Fin j → Fin d),
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ δ₀ →
        eLpNorm (fun x =>
          (bx3 (d := d) p Ω K j β u
              ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hδ) x
            - bx3 (d := d) p Ω K j β u x) p volume
          ≤ ENNReal.ofReal elF := by
    intro j hjk β
    have h_memLp : MemLp (bx3 (d := d) p Ω K j β u) p
        (volume : Measure E) :=
      aecW (d := d) hp_one asU hK_closed hKΩ
        j k hjk β hu nCu
    exact nCn (d := d) hp_one hp_top
      h_memLp (ENNReal.ofReal_pos.mpr aedb)
  let Idx : Type := Σ j : Fin (k + 1), Fin (j.val) → Fin d
  have : Fintype Idx := inferInstance
  let i₀ : Idx := ⟨⟨0, Nat.zero_lt_succ k⟩, fun i => i.elim0⟩
  have huniv : (Finset.univ : Finset Idx).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let jaF : Idx → ℝ := fun i =>
    Classical.choose (di8 i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2)
  have aedc : ∀ i, 0 < jaF i := fun i =>
    (Classical.choose_spec (di8 i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2)).1
  have aedd : ∀ (i : Idx) (δ : ℝ) (hδ : 0 < δ), δ ≤ jaF i →
      eLpNorm (fun x =>
        (bx3 (d := d) p Ω K i.1.val i.2 u
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] azq (d := d) hδ) x
          - bx3 (d := d) p Ω K i.1.val i.2 u x) p volume
        ≤ ENNReal.ofReal elF := fun i δ hδ h_le =>
    (Classical.choose_spec (di8 i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2)).2 δ hδ h_le
  let δ : ℝ := (Finset.univ : Finset Idx).inf' huniv
    (fun i => min (jaF i) (kCf / 2))
  have hδ_pos : 0 < δ := by
    rw [show δ = (Finset.univ : Finset Idx).inf'
      huniv
      (fun i => min (jaF i) (kCf / 2)) from rfl]
    apply (Finset.lt_inf'_iff huniv).2
    intro i _
    exact lt_min (aedc i) (by linarith)
  have aede : ∀ i : Idx, δ ≤ jaF i := by
    intro i
    refine le_trans (Finset.inf'_le _ ?_) (min_le_left _ _)
    exact Finset.mem_univ _
  have aedf : δ ≤ kCf / 2 := by
    have h_some : (⟨⟨0, Nat.zero_lt_succ k⟩, fun i => i.elim0⟩ : Idx) ∈
        (Finset.univ : Finset Idx) := Finset.mem_univ _
    refine le_trans (Finset.inf'_le _ h_some) (min_le_right _ _)
  have aedg : δ < kCf := by
    refine lt_of_le_of_lt aedf ?_
    linarith
  set η : E → ℝ := azq (d := d) hδ_pos with aecZ
  set φ : E → ℝ := u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η with aedh
  have aBv : Qe ℝ (⊤ : ℕ∞) φ := by
    have aedi : LocallyIntegrable u (volume : Measure E) := by
      have nCa : MemLp u p volume := by
        have heq : u = Ω.indicator u := by
          funext x
          by_cases hx : x ∈ Ω
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx,
              Poincare.Analysis.Sobolev.Weak.di6 (Ω := Ω) bnR hx]
        rw [heq, memLp_indicator_iff_restrict asU.measurableSet]
        exact hu.memLp
      exact nCa.locallyIntegrable hp_one
    exact aebB (d := d) aedi hδ_pos
  have bNZ : Qb φ :=
    aebC (d := d) nCt hδ_pos
  have aBu : tsupport φ ⊆ Ω := by
    refine subset_trans ?_ aec9
    have : tsupport φ ⊆ Metric.cthickening δ K :=
      kNu (d := d) hδ_pos
    refine subset_trans this ?_
    exact Metric.cthickening_mono (le_of_lt aedg) K
  have g3I : ac4 (d := d) k p φ Ω :=
    enY (d := d) asU aBv bNZ aBu hp_one k
  refine ⟨φ, aBv, bNZ, aBu, ?_⟩
  have afG2 : ac4 (d := d) k p (fun x => u x - φ x) Ω :=
    ac4.sub (d := d) hp_one asU hu g3I
  unfold avz
  refine (Finset.sum_le_sum (g := fun j =>
    ∑ _β : Fin j → Fin d, (ENNReal.ofReal elF : ℝ≥0∞))
    (fun j hj => ?_)).trans ?_
  · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.sum_le_sum (fun β _ => ?_)
    have aedj : eLpNorm (aNp (d := d) p j β
        (fun x => u x - φ x) Ω) p (volume.restrict Ω) ≤ ENNReal.ofReal elF := by
      have fA2 : ac4 (d := d) j p u Ω := ac4.le_of_le hjk hu
      have aedk : ac4 (d := d) j p φ Ω := ac4.le_of_le hjk g3I
      have aedl := aec5 (d := d) hp_one asU β fA2 aedk
      have aedm := h7B (d := d) hp_one asU
        hK_closed j k hjk β hu nCu
      have aedn := nCs (d := d)
        hp_one asU j β aBv bNZ aBu
      have jaq :
          ∀ x : E,
            bHp (d := d) j β φ x =
              (bx3 (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x := fun x =>
        aecx
          (d := d) hp_one asU hK_compact hK_closed hKΩ
          (crc (d := d) hδ_pos)
          (bOg (d := d) hδ_pos)
          j k hjk β hu nCt nCu x
      have fA3 : aNp (d := d) p j β
            (fun x => u x - φ x) Ω
          =ᵐ[volume.restrict Ω]
          (fun x => bx3 (d := d) p Ω K j β u x -
              (bx3 (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x) := by
        refine aedl.trans ?_
        filter_upwards [aedm, aedn] with x hG hC
        rw [hG, hC, jaq]
      rw [eLpNorm_congr_ae fA3]
      refine le_trans (eLpNorm_mono_measure (μ := volume) _ Measure.restrict_le_self) ?_
      have h_neg :
          (fun x => bx3 (d := d) p Ω K j β u x -
              (bx3 (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x) =
            -(fun x => (bx3 (d := d) p Ω K j β u
                ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x -
              bx3 (d := d) p Ω K j β u x) := by
        funext x
        simp only [Pi.neg_apply]
        ring
      rw [h_neg, eLpNorm_neg]
      have nCw := aedd ⟨⟨j, Nat.lt_succ_of_le hjk⟩, β⟩ δ hδ_pos
        (aede ⟨⟨j, Nat.lt_succ_of_le hjk⟩, β⟩)
      exact nCw
    exact aedj
  · have aedo : ∑ j ∈ Finset.range (k + 1), ∑ _β : Fin j → Fin d,
        (ENNReal.ofReal elF : ℝ≥0∞) = (N : ℝ≥0∞) * ENNReal.ofReal elF := by
      have h_inner : ∀ j ∈ Finset.range (k + 1),
          (∑ _β : Fin j → Fin d, (ENNReal.ofReal elF : ℝ≥0∞)) =
            (Fintype.card (Fin j → Fin d) : ℝ≥0∞) * ENNReal.ofReal elF := by
        intro j _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h_inner]
      rw [← Finset.sum_mul]
      congr 1
      rw [dK1]
      push_cast
      rfl
    rw [aedo]
    have aedp : (N : ℝ≥0∞) * ENNReal.ofReal elF =
        ENNReal.ofReal (N * elF) := by
      rw [show (N : ℝ≥0∞) = ENNReal.ofReal N from
        (ENNReal.ofReal_natCast N).symm]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    rw [aedp]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [aeda]
    have aedq : (N : ℝ) * (ε / ((N : ℝ) + 1)) = (N : ℝ) * ε / ((N : ℝ) + 1) := by
      ring
    rw [aedq]
    have aedr : (0 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast nCv
    rw [div_le_iff₀ aedr]
    nlinarith [hε.le, Nat.cast_nonneg N (α := ℝ)]
end Euclidean
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal
namespace Poincare
namespace Analysis
namespace Sobolev
namespace dM4
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem sSv
    {d : ℕ} [NeZero d] {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : Qa ℝ (Fin d)} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : Qa ℝ (Fin d) → ℝ}, Qe ℝ (⊤ : ℕ∞) u →
        ∀ {x y : Qa ℝ (Fin d)},
          x ∈ Metric.ball x₀ (R / 2) → y ∈ Metric.ball x₀ (R / 2) →
            ‖u x - u y‖ ≤ C * (dist x y) ^ (1 - (d : ℝ) / p) *
              (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
                (volume.restrict (Metric.ball x₀ R))).toReal := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have dLo : (1 : ℝ) ≤ d :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 < p := lt_of_le_of_lt dLo hp
  have g3L : 0 < 1 - (d : ℝ) / p := by
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  have e7y : 0 ≤ bEq d p := scj hp
  set C : ℝ := (2 : ℝ) * (2 : ℝ) ^ (1 - (d : ℝ) / p) * bEq d p with hC_def
  have cxH : 0 ≤ C := by
    rw [hC_def]
    have afHk : 0 ≤ (2 : ℝ) ^ (1 - (d : ℝ) / p) :=
      Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨C, cxH, ?_⟩
  intro u hu x y hx hy
  set N : ℝ := (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with dK1
  have elz : 0 ≤ N := ENNReal.toReal_nonneg
  by_cases h_small : dist x y < R / 2
  · by_cases h_zero : dist x y = 0
    · have aefL : x = y := dist_eq_zero.mp h_zero
      rw [aefL, sub_self, norm_zero]
      have aefM : (dist y y) ^ (1 - (d : ℝ) / p) = 0 := by
        rw [dist_self]
        exact Real.zero_rpow g3L.ne'
      rw [aefM, mul_zero, zero_mul]
    · have sck : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h_zero)
      set m : Qa ℝ (Fin d) := (1 / 2 : ℝ) • (x + y) with nCR
      have aefN : m - x₀ = (1 / 2 : ℝ) • (x - x₀) + (1 / 2 : ℝ) • (y - x₀) := by
        rw [nCR]
        rw [smul_add]
        have aefO : x₀ = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀ := by
          rw [← add_smul]
          rw [show (1 : ℝ)/2 + 1/2 = 1 from by norm_num, one_smul]
        nth_rewrite 1 [aefO]
        rw [smul_sub, smul_sub]
        abel
      have aefP : dist m x₀ < R / 2 := by
        have hxR2 : dist x x₀ < R / 2 := by rw [Metric.mem_ball] at hx; exact hx
        have hyR2 : dist y x₀ < R / 2 := by rw [Metric.mem_ball] at hy; exact hy
        have h_mid : dist m x₀ ≤
            (1 / 2 : ℝ) * dist x x₀ + (1 / 2 : ℝ) * dist y x₀ := by
          rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, aefN]
          have hsum : ‖(1 / 2 : ℝ) • (x - x₀) + (1 / 2 : ℝ) • (y - x₀)‖ ≤
              ‖(1 / 2 : ℝ) • (x - x₀)‖ + ‖(1 / 2 : ℝ) • (y - x₀)‖ := norm_add_le _ _
          rw [norm_smul, norm_smul] at hsum
          rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsum
          exact hsum
        have h_bound : (1 / 2 : ℝ) * dist x x₀ + (1 / 2 : ℝ) * dist y x₀ < R / 2 := by
          have afHl : (1 / 2 : ℝ) * dist x x₀ < (1 / 2 : ℝ) * (R / 2) :=
            mul_lt_mul_of_pos_left hxR2 (by norm_num : (0 : ℝ) < 1 / 2)
          have afHm : (1 / 2 : ℝ) * dist y x₀ < (1 / 2 : ℝ) * (R / 2) :=
            mul_lt_mul_of_pos_left hyR2 (by norm_num : (0 : ℝ) < 1 / 2)
          linarith
        linarith
      have aefS : Metric.ball m (dist x y) ⊆ Metric.ball x₀ R := by
        intro z hz
        rw [Metric.mem_ball] at hz ⊢
        calc dist z x₀ ≤ dist z m + dist m x₀ := dist_triangle z m x₀
          _ < dist x y + R / 2 := add_lt_add hz aefP
          _ < R / 2 + R / 2 := by linarith
          _ = R := by ring
      have aefT : x - m = (1 / 2 : ℝ) • (x - y) := by
        rw [nCR, smul_add]
        have aefU : x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x := by
          rw [← add_smul]
          rw [show (1 : ℝ)/2 + 1/2 = 1 from by norm_num, one_smul]
        rw [smul_sub]
        nth_rewrite 1 [aefU]
        abel
      have aefV : y - m = (1 / 2 : ℝ) • (y - x) := by
        rw [nCR, smul_add]
        have aefW : y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y := by
          rw [← add_smul]
          rw [show (1 : ℝ)/2 + 1/2 = 1 from by norm_num, one_smul]
        rw [smul_sub]
        nth_rewrite 1 [aefW]
        abel
      have aefX : dist x m = dist x y / 2 := by
        rw [dist_eq_norm, aefT, norm_smul]
        rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        rw [← dist_eq_norm]; ring
      have aefY : dist y m = dist x y / 2 := by
        rw [dist_eq_norm, aefV, norm_smul]
        rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        rw [show y - x = -(x - y) from by abel, norm_neg]
        rw [← dist_eq_norm]; ring
      have g3G : x ∈ Metric.ball m (dist x y) := by
        rw [Metric.mem_ball, aefX]; linarith
      have aefZ : y ∈ Metric.ball m (dist x y) := by
        rw [Metric.mem_ball, aefY]; linarith
      have jaJ := jaP (d := d) hp sck hu g3G
      have elK := jaP (d := d) hp sck hu aefZ
      set jaQ : ℝ := (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball m (dist x y)))).toReal with aef0
      have aef1 : jaQ ≤ N := by
        rw [aef0, dK1]
        exact aef2 hR hu aefS
      set bZl : ℝ := ⨍ z in Metric.ball m (dist x y), u z ∂volume with scl
      have aef3 : ‖u x - bZl‖ ≤
          bEq d p * dist x y ^ (1 - (d : ℝ) / p) * jaQ := jaJ
      have aef4 : ‖u y - bZl‖ ≤
          bEq d p * dist x y ^ (1 - (d : ℝ) / p) * jaQ := elK
      have h_triangle : ‖u x - u y‖ ≤ ‖u x - bZl‖ + ‖u y - bZl‖ := by
        calc ‖u x - u y‖ = ‖(u x - bZl) - (u y - bZl)‖ := by ring_nf
          _ ≤ ‖u x - bZl‖ + ‖u y - bZl‖ := norm_sub_le _ _
      have scn : 0 ≤ dist x y ^ (1 - (d : ℝ) / p) :=
        Real.rpow_nonneg dist_nonneg _
      have bpN : ‖u x - u y‖ ≤
          2 * (bEq d p * dist x y ^ (1 - (d : ℝ) / p) * jaQ) := by
        linarith
      have bVs : 2 * (bEq d p * dist x y ^ (1 - (d : ℝ) / p) * jaQ) ≤
          2 * (bEq d p * dist x y ^ (1 - (d : ℝ) / p) * N) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        apply mul_le_mul_of_nonneg_left aef1
        exact mul_nonneg e7y scn
      have i92 : 2 * (bEq d p * dist x y ^ (1 - (d : ℝ) / p) * N) ≤
          C * dist x y ^ (1 - (d : ℝ) / p) * N := by
        rw [hC_def]
        have aef5 : (2 : ℝ) * (bEq d p * dist x y ^ (1 - (d : ℝ) / p) * N) =
            2 * bEq d p * dist x y ^ (1 - (d : ℝ) / p) * N := by ring
        rw [aef5]
        have h_2_le : (2 : ℝ) * bEq d p ≤
            (2 : ℝ) * (2 : ℝ) ^ (1 - (d : ℝ) / p) * bEq d p := by
          have aef6 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - (d : ℝ) / p) :=
            Real.one_le_rpow (by norm_num) g3L.le
          have : (2 : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ (1 - (d : ℝ) / p) := by
            calc (2 : ℝ) = 2 * 1 := by ring
              _ ≤ 2 * (2 : ℝ) ^ (1 - (d : ℝ) / p) :=
                  mul_le_mul_of_nonneg_left aef6 (by norm_num)
          exact mul_le_mul_of_nonneg_right this e7y
        have jaR :
            (2 : ℝ) * bEq d p * dist x y ^ (1 - (d : ℝ) / p) * N ≤
              (2 : ℝ) * (2 : ℝ) ^ (1 - (d : ℝ) / p) * bEq d p *
                dist x y ^ (1 - (d : ℝ) / p) * N := by
          have h_inner :
              (2 : ℝ) * bEq d p *
                (dist x y ^ (1 - (d : ℝ) / p) * N) ≤
              (2 : ℝ) * (2 : ℝ) ^ (1 - (d : ℝ) / p) * bEq d p *
                (dist x y ^ (1 - (d : ℝ) / p) * N) :=
            mul_le_mul_of_nonneg_right h_2_le (mul_nonneg scn elz)
          linarith
        exact jaR
      linarith
  · have afHn : R / 2 ≤ dist x y := not_lt.mp h_small
    have hx_R : x ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball] at hx ⊢; linarith
    have hy_R : y ∈ Metric.ball x₀ R := by
      rw [Metric.mem_ball] at hy ⊢; linarith
    have jaJ := jaP (d := d) hp hR hu hx_R
    have elK := jaP (d := d) hp hR hu hy_R
    set bZl : ℝ := ⨍ z in Metric.ball x₀ R, u z ∂volume with scl
    have aef3 : ‖u x - bZl‖ ≤
        bEq d p * R ^ (1 - (d : ℝ) / p) * N := jaJ
    have aef4 : ‖u y - bZl‖ ≤
        bEq d p * R ^ (1 - (d : ℝ) / p) * N := elK
    have h_triangle : ‖u x - u y‖ ≤ ‖u x - bZl‖ + ‖u y - bZl‖ := by
      calc ‖u x - u y‖ = ‖(u x - bZl) - (u y - bZl)‖ := by ring_nf
        _ ≤ ‖u x - bZl‖ + ‖u y - bZl‖ := norm_sub_le _ _
    have afHo : 0 ≤ R ^ (1 - (d : ℝ) / p) := Real.rpow_nonneg hR.le _
    have bpN : ‖u x - u y‖ ≤
        2 * (bEq d p * R ^ (1 - (d : ℝ) / p) * N) := by linarith
    have aef8 : R ≤ 2 * dist x y := by linarith
    have aef9 : R ^ (1 - (d : ℝ) / p) ≤
        (2 : ℝ) ^ (1 - (d : ℝ) / p) * dist x y ^ (1 - (d : ℝ) / p) := by
      have afHp : 0 ≤ 2 * dist x y := by linarith
      have sco : R ^ (1 - (d : ℝ) / p) ≤ (2 * dist x y) ^ (1 - (d : ℝ) / p) :=
        Real.rpow_le_rpow hR.le aef8 g3L.le
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg] at sco
      exact sco
    have bVs : 2 * (bEq d p * R ^ (1 - (d : ℝ) / p) * N) ≤
        2 * (bEq d p *
          ((2 : ℝ) ^ (1 - (d : ℝ) / p) * dist x y ^ (1 - (d : ℝ) / p)) * N) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left aef9 e7y
      · exact elz
    have kCp : 2 * (bEq d p *
        ((2 : ℝ) ^ (1 - (d : ℝ) / p) * dist x y ^ (1 - (d : ℝ) / p)) * N) =
        C * dist x y ^ (1 - (d : ℝ) / p) * N := by
      rw [hC_def]; ring
    linarith
theorem aedT
    {d : ℕ} [NeZero d] {p : ℝ} (hp : (d : ℝ) < p)
    {x₀ : Qa ℝ (Fin d)} {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : Qa ℝ (Fin d) → ℝ}, Qe ℝ (⊤ : ℕ∞) u →
        ∀ x ∈ Metric.ball x₀ (R / 2), ‖u x‖ ≤ C *
          ((eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ R))).toReal +
           (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
             (volume.restrict (Metric.ball x₀ R))).toReal) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have dLo : (1 : ℝ) ≤ d :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hp_one : 1 < p := lt_of_le_of_lt dLo hp
  have g3L : 0 < 1 - (d : ℝ) / p := by
    rw [sub_pos, div_lt_one hp_pos]; exact hp
  have e7y : 0 ≤ bEq d p := scj hp
  have hvol_pos : 0 < (volume (Metric.ball x₀ R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  set A : ℝ := bEq d p * R ^ (1 - (d : ℝ) / p) with giy
  set cRL : ℝ := ((volume (Metric.ball x₀ R)).toReal) ^ (-(1 / p)) with aega
  have aegb : 0 ≤ A := by
    rw [giy]
    exact mul_nonneg e7y (Real.rpow_nonneg hR.le _)
  have aegc : 0 ≤ cRL := by
    rw [aega]
    exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  set C : ℝ := A + cRL with hC_def
  have cxH : 0 ≤ C := by rw [hC_def]; linarith
  refine ⟨C, cxH, ?_⟩
  intro u hu x hx
  set eGh : ℝ := (eLpNorm (fun z => ‖fderiv ℝ u z‖) (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with afHq
  set N_u : ℝ := (eLpNorm u (ENNReal.ofReal p)
    (volume.restrict (Metric.ball x₀ R))).toReal with afHr
  have aegd : 0 ≤ eGh := ENNReal.toReal_nonneg
  have aege : 0 ≤ N_u := ENNReal.toReal_nonneg
  have hx_R : x ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball] at hx ⊢; linarith
  set bZl : ℝ := ⨍ z in Metric.ball x₀ R, u z ∂volume with scl
  have giE := jaP (d := d) hp hR hu hx_R
  have afHs : ‖u x - bZl‖ ≤ A * eGh := by
    change ‖u x - ⨍ z in Metric.ball x₀ R, u z ∂volume‖ ≤
        bEq d p * R ^ (1 - (d : ℝ) / p) * eGh
    exact giE
  have aegf := aegg (x₀ := x₀) hp_one hR hu
  have afHt : ‖bZl‖ ≤ cRL * N_u := by
    change ‖⨍ z in Metric.ball x₀ R, u z ∂volume‖ ≤ cRL * N_u
    rw [show cRL * N_u = N_u * cRL from by ring]
    exact aegf
  have h_split : ‖u x‖ ≤ ‖u x - bZl‖ + ‖bZl‖ := by
    calc ‖u x‖ = ‖(u x - bZl) + bZl‖ := by ring_nf
      _ ≤ ‖u x - bZl‖ + ‖bZl‖ := norm_add_le _ _
  have fA3 : ‖u x‖ ≤ A * eGh + cRL * N_u := by linarith
  have jaR :
      A * eGh + cRL * N_u ≤ C * (N_u + eGh) := by
    rw [hC_def]
    have h_expand : (A + cRL) * (N_u + eGh) =
        A * N_u + A * eGh + cRL * N_u + cRL * eGh := by ring
    rw [h_expand]
    have afHu : 0 ≤ A * N_u := mul_nonneg aegb aege
    have afHv : 0 ≤ cRL * eGh := mul_nonneg aegc aegd
    linarith
  linarith
end dM4
end Sobolev
end Analysis
end Poincare
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal
namespace Poincare.ODE.aOT
variable {E : Type*} [Qi E] [Qo ℝ E] [Qs E]
section aeKm
variable {f : ℝ → E → E} {Φ : E × ℝ → E}
omit [Qs E] in
lemma aeKn
    {k : ℕ∞} {U : Set (E × ℝ)} (e7U : Qh ℝ k Φ U) :
    Qh ℝ k (fun q : E × ℝ => ((q.2, Φ q) : ℝ × E)) U := by
  refine ContDiffOn.prodMk ?_ e7U
  exact contDiff_snd.contDiffOn
omit [Qs E] in
theorem aeKo
    {k : ℕ∞} {U : Set (E × ℝ)}
    (emc : Qh ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    (e7U : Qh ℝ k Φ U) :
    Qh ℝ k (fun q : E × ℝ => f q.2 (Φ q)) U := by
  set g : E × ℝ → ℝ × E := fun q => (q.2, Φ q) with hg_def
  have hg : Qh ℝ k g U := aeKn e7U
  have hmaps : MapsTo g U (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  have hcomp : Qh ℝ k (uncurry f ∘ g) U := emc.comp hg hmaps
  exact hcomp.congr (by intro q hq; rfl)
omit [Qs E] in
theorem aeKp
    {k : ℕ∞} {U : Set (E × ℝ)}
    (emc : Qh ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    (e7U : Qh ℝ k Φ U) :
    Qh ℝ k (fun q : E × ℝ =>
      (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q))) U := by
  set h : E × ℝ → E := fun q => f q.2 (Φ q) with aeem
  have hh : Qh ℝ k h U := aeKo emc e7U
  set S : E →L[ℝ] (ℝ →L[ℝ] E) :=
    ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ) with g3C
  have ev8 : (fun v : E => (ContinuousLinearMap.id ℝ ℝ).smulRight v) = fun v => S v := by
    funext v
    simp [S, ContinuousLinearMap.smulRightL]
  have heq : (fun q : E × ℝ => (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q)))
      = S ∘ h := by
    funext q
    change (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q))
      = S (f q.2 (Φ q))
    simp [S, ContinuousLinearMap.smulRightL]
  rw [heq]
  exact ContDiffOn.continuousLinearMap_comp S hh
end aeKm
section jcq
end jcq
section InductiveStep
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
def emd (f : ℝ → E → E) (Φ : E × ℝ → E) : E × ℝ → (ℝ →L[ℝ] E) :=
  fun q => (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q))
omit [Qs E] in
@[simp]
lemma afKT (f : ℝ → E → E) (Φ : E × ℝ → E) (q : E × ℝ) :
    emd f Φ q = (ContinuousLinearMap.id ℝ ℝ).smulRight (f q.2 (Φ q)) := rfl
omit [Qs E] in
theorem aeKq
    {k : ℕ∞} {U : Set (E × ℝ)}
    (emc : Qh ℝ k (uncurry f) (Set.univ : Set (ℝ × E)))
    (e7U : Qh ℝ k Φ U) :
    Qh ℝ k (emd f Φ) U :=
  aeKp emc e7U
omit [Qs E] in
theorem aeKr
    {U : Set (E × ℝ)} (blW : IsOpen U) {j : ℕ∞}
    (jcx : DifferentiableOn ℝ Φ U)
    (h_fderiv : Qh ℝ j (fderiv ℝ Φ) U) :
    Qh ℝ (j + 1) Φ U := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen blW]
  refine ⟨jcx, ?_, h_fderiv⟩
  intro h
  exact absurd h (by exact_mod_cast WithTop.coe_ne_top)
omit [Qs E] in
theorem aeKs
    {U : Set (E × ℝ)} (blW : IsOpen U) {k : ℕ∞}
    {Lsp : E × ℝ → (E →L[ℝ] E)}
    (jcx : DifferentiableOn ℝ Φ U)
    (nIw : Qh ℝ k Lsp U)
    (nIx : Qh ℝ k (emd f Φ) U)
    (jaK : ∀ q ∈ U, fderiv ℝ Φ q = (Lsp q).coprod (emd f Φ q)) :
    Qh ℝ (k + 1) Φ U := by
  set kD3 : ((E →L[ℝ] E) × (ℝ →L[ℝ] E)) →L[ℝ] ((E × ℝ) →L[ℝ] E) :=
    (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := E) (F := ℝ) (G := E) ℝ
      : ((E →L[ℝ] E) × (ℝ →L[ℝ] E)) ≃L[ℝ] ((E × ℝ) →L[ℝ] E)).toContinuousLinearMap
    with afKU
  have aeKt :
      ∀ (a : E →L[ℝ] E) (b : ℝ →L[ℝ] E), kD3 (a, b) = a.coprod b := by
    intro a b
    change (ContinuousLinearMap.coprodEquivL ℝ (a, b) : (E × ℝ) →L[ℝ] E) = a.coprod b
    rfl
  have aeKu : Qh ℝ k (fun q : E × ℝ => (Lsp q, emd f Φ q)) U :=
    nIw.prodMk nIx
  have nIv : Qh ℝ k
      (fun q : E × ℝ => kD3 (Lsp q, emd f Φ q)) U :=
    aeKu.continuousLinearMap_comp kD3
  have heq : ∀ q ∈ U, fderiv ℝ Φ q = kD3 (Lsp q, emd f Φ q) := by
    intro q hq
    rw [aeKt]
    exact jaK q hq
  have aeKv : Qh ℝ k (fderiv ℝ Φ) U := nIv.congr heq
  exact aeKr blW jcx aeKv
end InductiveStep
section aeKw
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
theorem aeJR
    (hΦ : bZm f t₀ x₀ r tmin tmax Φ)
    {bsh aH6 T M : ℝ} (hT : 0 < T) (d14 : T < aH6) (el9 : aH6 < bsh)
    (hM : 0 ≤ M) (cqy : M * aH6 < 1)
    (hsub : Icc (t₀ - bsh) (t₀ + bsh) ⊆ Icc tmin tmax)
    {cxN bEr ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (c6N : (ρ : ℝ) < (bEr : ℝ)) (djb : (bEr : ℝ) < (cxN : ℝ))
    (djc : (bEr : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (d15 : (cxN : ℝ) ≤ (r : ℝ))
    (aEJ : ∀ x ∈ closedBall x₀ (cxN : ℝ), ∀ τ ∈ Icc (t₀ - bsh) (t₀ + bsh),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {k : ℕ∞}
    (kD0 : Qh ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E)))
    (e7U : Qh ℝ k Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    {Lsp : E × ℝ → (E →L[ℝ] E)}
    (nIw : Qh ℝ k Lsp ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)))
    (aeKx : ∀ q ∈ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)),
      fderiv ℝ Φ q = (Lsp q).coprod (emd f Φ q)) :
    Qh ℝ (k + 1) Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  set U : Set (E × ℝ) := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  have blW : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have aeKy : (1 : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
    have aeKz : (1 : ℕ∞) ≤ k + 1 := by
      calc (1 : ℕ∞) = 0 + 1 := by simp
        _ ≤ k + 1 := by gcongr; exact bot_le
    exact_mod_cast aeKz
  have bl0 : Qh ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h := kD0.of_le aeKy
    simpa using h
  have nIr : Qh ℝ 1 Φ U :=
    sh9 hΦ bl0 hT d14 el9 hM cqy hsub hr'
      c6N djb djc d15 aEJ
  have jcx : DifferentiableOn ℝ Φ U :=
    nIr.differentiableOn (by decide)
  have emc : Qh ℝ k (uncurry f) (Set.univ : Set (ℝ × E)) := by
    have h_le : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by
      have jaM : (k : ℕ∞) ≤ k + 1 := le_self_add
      exact_mod_cast jaM
    exact kD0.of_le h_le
  have nIx : Qh ℝ k (emd f Φ) U :=
    aeKq emc e7U
  exact aeKs blW jcx nIw nIx aeKx
end aeKw
section aeKA
end aeKA
end Poincare.ODE.aOT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Filter MeasureTheory Set
open scoped ContDiff Topology NNReal
namespace Poincare.acI.Interior
variable {V F : Type*}
  [Qi V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Qn V] [Qv V] [Nontrivial V]
  [Qi F] [Qo ℝ F] [Qs F]
omit [Qs F] in
theorem fFt {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (hc : Qb f) (t : ℝ) (x : V) :
    Qr (fun s => Kernel.aGC (t - s) (a1r f hf.continuous hc s) x) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact Kernel.hkZ
    (continuous_const.sub continuous_id).continuousAt
    (goF hf hc).continuousAt x
omit [Nontrivial V] [Qs F] in
theorem goD {t : ℝ} (ht : 0 < t)
    (f : ℝ → Qy V F) (x : V) :
    Kernel.bu9 t f x = ∫ s in (0 : ℝ)..t, Kernel.aGC (t - s) (f s) x := by
  unfold Kernel.bu9
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst
  intro hs
  rw [uIoc_of_le ht.le] at hs
  exact Kernel.ghW (sub_pos.mpr (lt_of_le_of_ne hs.2 hst)) (f s) x
omit [Qs F] in
theorem fFu {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (hc : Qb f) {t : ℝ} (ht : 0 < t) (x : V) :
    HasFDerivAt (Kernel.bu9 t (a1r f hf.continuous hc))
      (Kernel.bu9 t (a1r (ajI f)
        (a5i hf).continuous (bEQ hc)) x)
      x := by
  let u := a1r f hf.continuous hc
  let du := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  obtain ⟨K, hK⟩ := (bEQ hc).exists_bound_of_continuous
    (a5i hf).continuous
  have hdu (s : ℝ) : ‖du s‖ ≤ max 0 K := by
    apply (BoundedContinuousFunction.norm_le (le_max_left 0 K)).mpr
    intro y
    exact (hK (y, s)).trans (le_max_right 0 K)
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => Kernel.aGC (t - s) (u s) y)
    (F' := fun y s => Kernel.aGC (t - s) (du s) y)
    (bound := fun _ => max 0 K) (s := (univ : Set V)) (μ := volume)
    univ_mem
    (Eventually.of_forall fun y =>
      (fFt hf hc t y).aestronglyMeasurable)
    ((fFt hf hc t x).intervalIntegrable 0 t)
    (fFt (a5i hf)
      (bEQ hc) t x).aestronglyMeasurable
    (Eventually.of_forall fun s _ y _ => (Kernel.nyF (t - s) (du s) y).trans
      (hdu s))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ y _ => Kernel.nyG (t - s) (u s) (du s)
      (fun z => dkG (hf.differentiable (by simp)) z s) y)
  simpa only [← goD ht, u, du] using h
omit [Qs F] in
theorem adVb {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (hc : Qb f) {t : ℝ} (ht : 0 < t) (x : V) :
    fderiv ℝ (fun y => fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) y) x =
      Kernel.bu9 t (a1r (ajI (ajI f))
        (a5i (a5i hf)).continuous
        (bEQ (bEQ hc))) x := by
  simp only [(fFu hf hc ht _).fderiv]
  exact (fFu (a5i hf)
    (bEQ hc) ht x).fderiv
omit [Qs F] in
theorem kPw {t : ℝ} (ht : 0 < t)
    (u : Qy V F) (du : Qy V (V →L[ℝ] F))
    (hu : ∀ x, HasFDerivAt (u : V → F) (du x) x) (x : V) :
    Kernel.fAD t u x = Kernel.aGC t du x := by
  have heq : Kernel.eln t u = fun y => Kernel.aGC t u y :=
    funext fun y => Kernel.ghW ht u y
  have h := Kernel.adVc ht u x
  rw [heq] at h
  exact h.unique (Kernel.nyG t u du hu x)
omit [Qs F] in
theorem n0V {t : ℝ} (ht : 0 < t)
    (u : Qy V F) (du : Qy V (V →L[ℝ] F))
    (ddu : Qy V (V →L[ℝ] V →L[ℝ] F))
    (hu : ∀ x, HasFDerivAt (u : V → F) (du x) x)
    (hdu : ∀ x, HasFDerivAt (du : V → V →L[ℝ] F) (ddu x) x) (x : V) :
    Kernel.kAH t u x = Kernel.aGC t ddu x := by
  have heq : Kernel.fAD t u = fun y => Kernel.aGC t du y :=
    funext fun y => kPw ht u du hu y
  have h := Kernel.r6D ht u x
  rw [heq] at h
  exact h.unique (Kernel.nyG t du ddu hdu x)
omit [Qs F] in
theorem n0X {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (hc : Qb f) {t : ℝ} (ht : 0 < t)
    (x v w : V) :
    fderiv ℝ (fun y => fderiv ℝ (Kernel.bu9 t (a1r f hf.continuous hc)) y)
      x v w = Kernel.eJw t w v (fun s y => f (y, s)) x := by
  let u := a1r f hf.continuous hc
  let du := a1r (ajI f) (a5i hf).continuous
    (bEQ hc)
  let ddu := a1r (ajI (ajI f))
    (a5i (a5i hf)).continuous
    (bEQ (bEQ hc))
  have hcont : Qr (fun s => Kernel.aGC (t - s) (ddu s) x) :=
    fFt
      (a5i (a5i hf))
      (bEQ (bEQ hc)) t x
  have hint := hcont.intervalIntegrable (μ := volume) 0 t
  rw [adVb hf hc ht, goD ht]
  change (∫ s in (0 : ℝ)..t, Kernel.aGC (t - s) (ddu s) x) v w = _
  rw [ContinuousLinearMap.intervalIntegral_apply hint v]
  rw [ContinuousLinearMap.intervalIntegral_apply
    ((hcont.clm_apply continuous_const).intervalIntegrable 0 t) w]
  unfold Kernel.eJw
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with s hst
  intro hs
  rw [uIoc_of_le ht.le] at hs
  have hpos := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
  rw [← n0V hpos (u s) (du s) (ddu s)
    (fun y => dkG (hf.differentiable (by simp)) y s)
    (fun y => dkG
      ((a5i hf).differentiable (by simp)) y s) x,
    Kernel.n0W hpos]
  rfl
theorem adU4 {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (hc : Qb f)
    (hzero : ∀ y, f (y, 0) = 0) {t K Q δ : ℝ} (ht : 0 < t)
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hδ : 0 < δ)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (x v w : V)
    (hsource : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y,
      ‖c8e f (y, s)‖ ≤ K * ‖y - x‖ ^ (α : ℝ) + Q)
    (aIB : ∀ s ∈ Ioo (0 : ℝ) t, t - δ < s → ∀ y,
      ‖c8e f (y, s)‖ ≤ K * ‖y - x‖ ^ (α : ℝ)) :
    ‖fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x v w‖ ≤
      (‖v‖ * ‖w‖ * K * Kernel.dLe (V := V) α) *
        ((2 / (α : ℝ)) * t ^ ((α : ℝ) / 2)) +
      (‖v‖ * ‖w‖ * Q * δ⁻¹ * Kernel.bEP V) * t := by
  have hrep : (fun z => f (z, t)) = Kernel.bu9 t
      (a1r (c8e f) (goG hf).continuous
        (goH hc)) := by
    funext z
    exact (n09 hf hc hzero ht z).symm
  rw [hrep, n0X (goG hf)
    (goH hc) ht, Kernel.adVd t w v]
  unfold Kernel.eJw Kernel.bK9
  apply Kernel.adVe hα0 hα1 hK hQ hδ ht
  · intro s hs y
    simpa only [sub_sub_cancel_left, norm_neg] using hsource s hs (x - y)
  · intro s hs o8 y
    simpa only [sub_sub_cancel_left, norm_neg] using aIB s hs o8 (x - y)
end Poincare.acI.Interior
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open scoped ContDiff RealInnerProductSpace
namespace Poincare.acI.Interior
variable {V F : Type*} [Qi V] [Qo ℝ V]
  [Qi F] [Qo ℝ F]
def e7e (L : V ≃L[ℝ] V) (f : V × ℝ → F) (p : V × ℝ) : F :=
  f (L p.1, p.2)
theorem i87 (L : V ≃L[ℝ] V) {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) : Qe ℝ ∞ (e7e L f) :=
  hf.comp (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).contDiff
omit [Qo ℝ F] in
theorem adUU (L : V ≃L[ℝ] V) {f : V × ℝ → F}
    (hf : Qb f) : Qb (e7e L f) :=
  hf.comp_isClosedEmbedding
    (L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toHomeomorph.isClosedEmbedding
theorem adUV (L : V ≃L[ℝ] V) {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (p : V × ℝ) :
    azY (e7e L f) p = azY f (L p.1, p.2) := by
  exact (c8d ((i87 L hf).differentiable (by simp))
    p.1 p.2).unique (c8d (hf.differentiable (by simp)) (L p.1) p.2)
theorem adUW (L : V ≃L[ℝ] V) {f : V × ℝ → F}
    (hf : Qe ℝ ∞ f) (p : V × ℝ) :
    ajI (e7e L f) p =
      Kernel.fAA L (ajI f (L p.1, p.2)) := by
  have h := (dkG (hf.differentiable (by simp)) (L p.1) p.2).comp
    p.1 L.hasFDerivAt
  exact (dkG
    ((i87 L hf).differentiable (by simp)) p.1 p.2).unique h
theorem r6v (L : V ≃L[ℝ] V)
    {f : V × ℝ → F} (hf : Qe ℝ ∞ f) (p : V × ℝ) :
    ajI (ajI (e7e L f)) p =
      Kernel.i88 L (ajI (ajI f) (L p.1, p.2)) := by
  have o9 := (dkG
    ((a5i hf).differentiable (by simp)) (L p.1) p.2).comp
    p.1 L.hasFDerivAt
  have h := (Kernel.fAA (F := F) L).hasFDerivAt.comp p.1 o9
  have heq : (fun y => ajI (e7e L f) (y, p.2)) =
      (fun y => Kernel.fAA L (ajI f (L y, p.2))) := by
    funext y
    exact adUW L hf (y, p.2)
  have z8 := dkG
    ((a5i (i87 L hf)).differentiable (by simp))
    p.1 p.2
  rw [heq] at z8
  exact z8.unique h
section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem adUX (A : Matrix ι ι ℝ) (hA : A.PosDef)
    {f : Qa ℝ ι × ℝ → F} (hf : Qe ℝ ∞ f)
    (p : Qa ℝ ι × ℝ) :
    Kernel.cGD (ajI (ajI
      (e7e (Kernel.bHo A hA) f)) p) =
      Kernel.a0t A (ajI (ajI f)
        (Kernel.bHo A hA p.1, p.2)) := by
  rw [r6v _ hf,
    Kernel.n1D (EuclideanSpace.basisFun ι ℝ)]
  simpa only [Kernel.r6w, Kernel.kAG] using
    Kernel.adUY A hA
      (ajI (ajI f) (Kernel.bHo A hA p.1, p.2))
theorem r6x (A : Matrix ι ι ℝ) (hA : A.PosDef)
    {f : Qa ℝ ι × ℝ → F} (hf : Qe ℝ ∞ f)
    (p : Qa ℝ ι × ℝ) :
    c8e (e7e (Kernel.bHo A hA) f) p =
      azY f (Kernel.bHo A hA p.1, p.2) -
        Kernel.a0t A (ajI (ajI f)
          (Kernel.bHo A hA p.1, p.2)) := by
  rw [c8e, adUV _ hf, adUX A hA hf]
end Matrix
end Poincare.acI.Interior
end
end
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
universe u
namespace PoincareMT.aUD
open fjf
variable {n : ℕ} {M : Type u} [Qc M] [Qn M] [Qv M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ad1d (e : Qz M E) (φ : C(M, ℝ))
    {S : Set M} (hS : Ja S) :
    bEp e φ S =
      ∫⁻ z in e '' (S ∩ e.source), ENNReal.ofReal (φ (e.symm z)) := by
  rw [bEp, Measure.map_apply_of_aemeasurable (kBd e φ) hS,
    eFW, withDensity_apply',
    Measure.restrict_restrict' e.open_target.measurableSet]
  have hset : e.symm ⁻¹' S ∩ e.target = e '' (S ∩ e.source) := by
    ext z
    constructor
    · rintro ⟨hzS, hzt⟩
      exact ⟨e.symm z, ⟨hzS, e.map_target hzt⟩, e.right_inv hzt⟩
    · rintro ⟨x, ⟨hxS, hxs⟩, rfl⟩
      refine ⟨?_, e.map_source hxs⟩
      change e.symm (e x) ∈ S
      rwa [e.left_inv hxs]
  rw [hset]
variable [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem ad1e (p q : M) {φ : M → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) {B : Set E} (hB : Ja B) :
    ((volume.restrict (chartAt E p).target).withDensity
      (fun z => ENNReal.ofReal (dLg p q φ z))) B =
      ∫⁻ z in B ∩ (b8x p q).source,
        ENNReal.ofReal (φ ((chartAt E p).symm z)) *
          ENNReal.ofReal (eFV p q z) := by
  have heq : (fun z => ENNReal.ofReal (dLg p q φ z)) =
      (b8x p q).source.indicator (fun z =>
        ENNReal.ofReal (φ ((chartAt E p).symm z)) *
          ENNReal.ofReal (eFV p q z)) := by
    funext z
    by_cases hz : z ∈ (b8x p q).source
    · rw [i9z p q φ hz, indicator_of_mem hz,
        ENNReal.ofReal_mul (hφ _)]
    · rw [nzN p q φ hz, ENNReal.ofReal_zero, indicator_of_notMem hz]
  rw [withDensity_apply _ hB, heq, Measure.restrict_restrict hB,
    lintegral_indicator (b8x p q).open_source.measurableSet,
    Measure.restrict_restrict (b8x p q).open_source.measurableSet]
  have hset : (b8x p q).source ∩ (B ∩ (chartAt E p).target) =
      B ∩ (b8x p q).source := by
    ext z
    constructor
    · rintro ⟨hzU, hzB, _⟩
      exact ⟨hzB, hzU⟩
    · rintro ⟨hzB, hzU⟩
      exact ⟨hzU, hzB, hzU.1⟩
  rw [hset]
theorem ad1f (p q : M) (φ : C(M, ℝ))
    (hφ : ∀ x, 0 ≤ φ x) :
    ((bEp (chartAt E q) φ).restrict (chartAt E p).source).map
      (cuu (chartAt E p)) =
      (volume.restrict (chartAt E p).target).withDensity
        (fun z => ENNReal.ofReal (dLg p q φ z)) := by
  let e : Qz M E := chartAt E p
  let f : Qz M E := chartAt E q
  let T : Qz E E := b8x p q
  apply Measure.ext
  intro B hB
  have hpre : Ja (cuu e ⁻¹' B) := hB.preimage (dSP e)
  rw [Measure.map_apply (dSP e) hB, Measure.restrict_apply hpre,
    ad1d f φ (hpre.inter e.open_source.measurableSet),
    ad1e p q hφ hB]
  have himage : f '' ((cuu e ⁻¹' B ∩ e.source) ∩ f.source) =
      T '' (B ∩ T.source) := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hxB, hxe⟩, hxf⟩, rfl⟩
      refine ⟨e x, ⟨?_, e.map_source hxe, ?_⟩, ?_⟩
      · change cuu e x ∈ B at hxB
        rwa [fRZ e hxe] at hxB
      · change e.symm (e x) ∈ f.source
        rwa [e.left_inv hxe]
      · change f (e.symm (e x)) = f x
        rw [e.left_inv hxe]
    · rintro ⟨z, ⟨hzB, hzt, hzq⟩, rfl⟩
      refine ⟨e.symm z, ⟨⟨?_, e.map_target hzt⟩, hzq⟩, rfl⟩
      change cuu e (e.symm z) ∈ B
      rwa [fRZ e (e.map_target hzt), e.right_inv hzt]
  rw [himage]
  have hBT : Ja (B ∩ T.source) := hB.inter T.open_source.measurableSet
  have hderiv (z : E) (hz : z ∈ B ∩ T.source) :
      HasFDerivWithinAt T (fderiv ℝ T z) (B ∩ T.source) z :=
    (((kBc p q).contDiffAt (T.open_source.mem_nhds hz.2)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBT hderiv
    (T.injOn.mono inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hBT] with z hz
  change ENNReal.ofReal (eFV p q z) *
      ENNReal.ofReal (φ (f.symm (f (e.symm z)))) =
    ENNReal.ofReal (φ (e.symm z)) * ENNReal.ofReal (eFV p q z)
  have hzq : e.symm z ∈ f.source := hz.2.2
  have wL : f.symm (f (e.symm z)) = e.symm z := f.left_inv hzq
  rw [wL, mul_comm]
namespace a6P
variable (d : a6P (n := n) (M := M))
theorem ad0O (p : M) :
    (d.measure.restrict (chartAt E p).source).map (cuu (chartAt E p)) =
      (volume.restrict (chartAt E p).target).withDensity
        (fun z => ENNReal.ofReal (d.bBG p z)) := by
  classical
  let e : Qz M E := chartAt E p
  apply Measure.ext
  intro B hB
  have hpre : Ja (cuu e ⁻¹' B) := hB.preimage (dSP e)
  rw [Measure.map_apply (dSP e) hB, Measure.restrict_apply hpre,
    measure, Measure.sum_apply _ (hpre.inter e.open_source.measurableSet), tsum_fintype]
  have hi (i : d.centers) :
      bEp (d.chart i) (d.weight i) (cuu e ⁻¹' B ∩ e.source) =
        ((volume.restrict e.target).withDensity
          (fun z => ENNReal.ofReal (dLg p i.val (d.weight i) z))) B := by
    have h := congrArg (fun μ : Measure E => μ B)
      (ad1f p i.val (d.weight i) (d.weight_nonneg i))
    change (Measure.map (cuu e)
      ((bEp (d.chart i) (d.weight i)).restrict e.source)) B = _ at h
    rw [Measure.map_apply (dSP e) hB,
      Measure.restrict_apply hpre] at h
    exact h
  simp_rw [hi, withDensity_apply _ hB]
  have hsum : (fun z => ENNReal.ofReal (d.bBG p z)) =
      (fun z => ∑ i : d.centers, ENNReal.ofReal (dLg p i.val (d.weight i) z)) := by
    funext z
    exact ENNReal.ofReal_sum_of_nonneg
      (fun i _ => nzO p i.val (d.weight_nonneg i) z)
  rw [hsum]
  symm
  apply lintegral_finsetSum'
  intro i _
  exact ((r8G p i.val (d.b1L i)
    (d.cR6 i)).continuousOn.aemeasurable e.open_target.measurableSet).ennreal_ofReal.restrict
end a6P
end PoincareMT.aUD
end
end
section
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace PoincareMT
def aTq (lambda c : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lambda * t) *
    (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)
@[simp] theorem nzx (lambda c : ℝ) (f : ℝ → ℝ) :
    aTq lambda c f 0 = c := by
  simp [aTq]
private theorem adZz (lambda t : ℝ) :
    Qu (fun s : ℝ => Real.exp (-lambda * s))
      (-lambda * Real.exp (-lambda * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-lambda)).exp
  apply h.congr_deriv
  simp only [id_eq, mul_one]
  ring
theorem r79
    {lambda c T t : ℝ} {f : ℝ → ℝ}
    (hf : Qp f (Icc (0 : ℝ) T)) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (aTq lambda c f)
      (f t - lambda * aTq lambda c f t) (Icc (0 : ℝ) T) t := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hsrc := he.continuousOn.mul hf
  have hi := ilg (x₀ := c) hsrc ht
  have hp := (adZz lambda t).hasDerivWithinAt.mul hi
  change HasDerivWithinAt (aTq lambda c f) _ (Icc (0 : ℝ) T) t at hp
  apply hp.congr_deriv
  have hcancel : Real.exp (-lambda * t) * Real.exp (lambda * t) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  dsimp [aTq, dC0]
  calc
    -lambda * Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s) +
        Real.exp (-lambda * t) * (Real.exp (lambda * t) * f t) =
      -lambda * (Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)) +
        (Real.exp (-lambda * t) * Real.exp (lambda * t)) * f t := by ring
    _ = f t - lambda * (Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)) := by
      rw [hcancel]
      ring
theorem adZA
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : Qp f (Icc (0 : ℝ) T)) :
    Qp (aTq lambda c f) (Icc (0 : ℝ) T) := by
  intro t ht
  exact (r79 hf ht).continuousWithinAt
theorem adZB
    {lambda c T t : ℝ} {f : ℝ → ℝ}
    (hf : Qp f (Icc (0 : ℝ) T)) (ht : t ∈ Ioo (0 : ℝ) T) :
    Qu (aTq lambda c f)
      (f t - lambda * aTq lambda c f t) t := by
  exact (r79 hf ⟨ht.1.le, ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
theorem adZC
    {lambda c T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : Qp f (Icc (0 : ℝ) T)) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * aTq lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * aTq lambda c f t) ^ 2) +
        lambda * aTq lambda c f T ^ 2 =
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 := by
  let u := aTq lambda c f
  have hu : Qp u (Icc (0 : ℝ) T) := adZA hf
  have hdu : Qp (fun t => f t - lambda * u t) (Icc (0 : ℝ) T) :=
    hf.sub (continuousOn_const.mul hu)
  have hD : IntervalIntegrable (fun t => (f t - lambda * u t) ^ 2) volume 0 T :=
    (hdu.pow 2).intervalIntegrable_of_Icc hT
  have hA : IntervalIntegrable (fun t => (lambda * u t) ^ 2) volume 0 T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable_of_Icc hT
  have hR : Qp (fun t => 2 * lambda * u t * (f t - lambda * u t))
      (Icc (0 : ℝ) T) := (continuousOn_const.mul hu).mul hdu
  have fxY : IntervalIntegrable
      (fun t => 2 * lambda * u t * (f t - lambda * u t)) volume 0 T :=
    hR.intervalIntegrable_of_Icc hT
  have cyx : ∀ t ∈ Ioo (0 : ℝ) T,
      Qu (fun s => lambda * u s ^ 2)
        (2 * lambda * u t * (f t - lambda * u t)) t := by
    intro t ht
    have hd := adZB (lambda := lambda) (c := c) hf ht
    have hq := (hd.pow 2).const_mul lambda
    change Qu (fun s => lambda * u s ^ 2) _ t at hq
    apply hq.congr_deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have d4X := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (continuousOn_const.mul (hu.pow 2)) cyx fxY
  have hsplit : (∫ t in (0 : ℝ)..T, f t ^ 2) =
      (∫ t in (0 : ℝ)..T, (f t - lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, 2 * lambda * u t * (f t - lambda * u t)) := by
    rw [← intervalIntegral.integral_add hD hA,
      ← intervalIntegral.integral_add (hD.add hA) fxY]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [d4X] at hsplit
  simp only [Pi.mul_apply, Pi.pow_apply] at hsplit
  have hzero : u 0 = c := nzx lambda c f
  rw [hzero] at hsplit
  change (∫ t in (0 : ℝ)..T, (f t - lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lambda * u t) ^ 2) + lambda * u T ^ 2 = _
  linarith
theorem tHY
    {lambda c T : ℝ} {f : ℝ → ℝ} (aaY : 0 ≤ lambda) (hT : 0 ≤ T)
    (hf : Qp f (Icc (0 : ℝ) T)) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * aTq lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * aTq lambda c f t) ^ 2) ≤
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 := by
  have h := adZC (lambda := lambda) (c := c) hT hf
  have hn : 0 ≤ lambda * aTq lambda c f T ^ 2 :=
    mul_nonneg aaY (sq_nonneg _)
  linarith
end PoincareMT
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
noncomputable section
universe u v
namespace PoincareMT.aw8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem d9U (V : akQ (n := n) (M := M))
    {ψ f : M → ℝ} {x : M}
    (hψ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ψ x)
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    ae1 V (fun y => ψ y * f y) x =
      ψ x * ae1 V f x + f x * ae1 V ψ x := by
  have h := congrArg (fun L : Qf (𝓡 n) x →L[ℝ] ℝ => L (V x))
    (mvfderiv_fun_mul hψ hf)
  exact h
theorem adZi (V : akQ (n := n) (M := M))
    {ψ f : M → ℝ} {x : M}
    (hψ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ψ x)
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (dOb : |ψ x| ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (bfd : |ae1 V ψ x| ≤ B) :
    ae1 V (fun y => ψ y * f y) x ^ 2 ≤
      2 * ae1 V f x ^ 2 + 2 * B ^ 2 * f x ^ 2 := by
  rw [d9U V hψ hf]
  have hψsq : ψ x ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg (ψ x)) zero_le_one).mpr dOb
  have d22 : ae1 V ψ x ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (ae1 V ψ x)) hB).mpr bfd
  have afFG := mul_le_mul_of_nonneg_right hψsq (sq_nonneg (ae1 V f x))
  have ojN := mul_le_mul_of_nonneg_right d22 (sq_nonneg (f x))
  nlinarith [sq_nonneg (ψ x * ae1 V f x - f x * ae1 V ψ x)]
variable {iota : Type v} [Fintype iota]
theorem adZk (F : iota → akQ (n := n) (M := M))
    {ψ f : M → ℝ} {x : M}
    (hψ : Qt (𝓡 n) 𝓘(ℝ, ℝ) ψ x)
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (dOb : |ψ x| ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (bfd : ∀ i, |ae1 (F i) ψ x| ≤ B) :
    (∑ i, ae1 (F i) (fun y => ψ y * f y) x ^ 2) ≤
      2 * (∑ i, ae1 (F i) f x ^ 2) +
        2 * (Fintype.card iota : ℝ) * B ^ 2 * f x ^ 2 := by
  classical
  calc
    _ ≤ ∑ i, (2 * ae1 (F i) f x ^ 2 + 2 * B ^ 2 * f x ^ 2) :=
      Finset.sum_le_sum (fun i _ => adZi (F i) hψ hf dOb hB
        (bfd i))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
theorem adZl [CompactSpace M]
    (F : iota → akQ (n := n) (M := M))
    {ψ : M → ℝ} (hψ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i : iota) (x : M), |ae1 (F i) ψ x| ≤ B := by
  classical
  have hex (i : iota) : ∃ b : ℝ, ∀ x : M, |ae1 (F i) ψ x| ≤ b := by
    obtain ⟨b, hb⟩ := isCompact_univ.bddAbove_image
      (bPK hψ (F i)).continuous.abs.continuousOn
    exact ⟨b, fun x => hb ⟨x, Set.mem_univ x, rfl⟩⟩
  choose b hb using hex
  let B : ℝ := ∑ i, max (b i) 0
  refine ⟨B, Finset.sum_nonneg (fun i _ => le_max_right (b i) 0), ?_⟩
  intro i x
  exact (hb i x).trans ((le_max_left (b i) 0).trans
    (Finset.single_le_sum (fun j _ => le_max_right (b j) 0) (Finset.mem_univ i)))
def fRK (V W : akQ (n := n) (M := M)) :
    akQ (n := n) (M := M) := by
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  letI : Qg (𝓡 n) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) hmin
  letI : IsManifold (𝓡 n) (∞ + 1) M := by simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  exact ⟨VectorField.mlieBracket (𝓡 n) V W, fun x =>
    (V.contMDiff x).mlieBracket_vectorField (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
      (W.contMDiff x) (by simp [minSmoothness_of_isRCLikeNormedField])⟩
private theorem kA3 (p : M)
    (V : akQ (n := n) (M := M)) {f : M → ℝ}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {z : Qa ℝ (Fin n)}
    (hz : z ∈ (chartAt (Qa ℝ (Fin n)) p).target) :
    ae1 V f ((chartAt (Qa ℝ (Fin n)) p).symm z) =
      fderiv ℝ (f ∘ (chartAt (Qa ℝ (Fin n)) p).symm) z
        (af5 p V z) := by
  let e := chartAt (Qa ℝ (Fin n)) p
  have he := mdifferentiable_chart (I := 𝓡 n) p
  have hinv := he.symm_comp_deriv (e.map_target hz)
  rw [e.right_inv hz] at hinv
  have dlI : mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm z
      (af5 p V z) = V (e.symm z) := by
    exact congrArg (fun L : Qf (𝓡 n) (e.symm z) →L[ℝ]
      Qf (𝓡 n) (e.symm z) => L (V (e.symm z))) hinv
  have hchain := mfderiv_comp_apply z
    ((hf (e.symm z)).mdifferentiableAt (by simp))
    (he.mdifferentiableAt_symm hz) (af5 p V z)
  rw [mfderiv_eq_fderiv] at hchain
  exact (hchain.trans (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm z)) dlI)).symm
theorem adZm (p : M)
    (V W : akQ (n := n) (M := M))
    {z : Qa ℝ (Fin n)}
    (hz : z ∈ (chartAt (Qa ℝ (Fin n)) p).target) :
    af5 p (fRK V W) z =
      VectorField.lieBracket ℝ (af5 p V) (af5 p W) z := by
  let E := Qa ℝ (Fin n)
  let e := chartAt E p
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  letI : Qg (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) hmin
  have hi : Je 𝓘(ℝ, E) (𝓡 n) ∞ e.symm z :=
    (contMDiffOn_chart_symm (I := 𝓡 n) (x := p) z hz).contMDiffAt
      (e.open_target.mem_nhds hz)
  have hpb (Z : (x : M) → Qf (𝓡 n) x) {w : E}
      (hw : w ∈ e.target) :
      VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) e.symm Z w =
        mfderiv (𝓡 n) 𝓘(ℝ, E) e (e.symm w) (Z (e.symm w)) := by
    let A := (mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv hw
    change A.toContinuousLinearMap.inverse (Z (e.symm w)) = _
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  have hVeq : VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) e.symm V =ᶠ[𝓝 z]
      af5 p V := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact hpb V hw
  have aTi : VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) e.symm W =ᶠ[𝓝 z]
      af5 p W := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact hpb W hw
  have hnat := VectorField.mpullback_mlieBracket
    ((V.contMDiff (e.symm z)).mdifferentiableAt (by simp))
    ((W.contMDiff (e.symm z)).mdifferentiableAt (by simp)) hi hmin
  change mfderiv (𝓡 n) 𝓘(ℝ, E) e (e.symm z)
    (VectorField.mlieBracket (𝓡 n) V W (e.symm z)) = _
  calc
    _ = VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) e.symm
        (VectorField.mlieBracket (𝓡 n) V W) z :=
      (hpb (VectorField.mlieBracket (𝓡 n) V W) hz).symm
    _ = VectorField.mlieBracket 𝓘(ℝ, E)
        (VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) e.symm V)
        (VectorField.mpullback 𝓘(ℝ, E) (𝓡 n) e.symm W) z := hnat
    _ = VectorField.mlieBracket 𝓘(ℝ, E) (af5 p V) (af5 p W) z :=
      hVeq.mlieBracket_vectorField_eq aTi
    _ = _ := by
      rw [← VectorField.mlieBracketWithin_univ,
        VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
theorem vYm (V W : akQ (n := n) (M := M))
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ae1 (fRK V W) f x =
      ae1 V (ae1 W f) x -
        ae1 W (ae1 V f) x := by
  let E := Qa ℝ (Fin n)
  let e := chartAt E x
  let z := e x
  have hx : x ∈ e.source := mem_chart_source E x
  have hz : z ∈ e.target := e.map_source hx
  have wL : e.symm z = x := e.left_inv hx
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have hfc := (euL x hf).contDiffAt (e.open_target.mem_nhds hz)
  have hVc := ((i9p x V).contDiffAt
    (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hWc := ((i9p x W).contDiffAt
    (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have heq (Z : akQ (n := n) (M := M)) :
      (ae1 Z f ∘ e.symm) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ (f ∘ e.symm) w (af5 x Z w)) := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact kA3 x Z hf hw
  have hVW := kA3 x V (f := ae1 W f)
    (bPK hf W) hz
  change ae1 V (ae1 W f) (e.symm z) = _ at hVW
  rw [wL] at hVW
  have hWV := kA3 x W (f := ae1 V f)
    (bPK hf V) hz
  change ae1 W (ae1 V f) (e.symm z) = _ at hWV
  rw [wL] at hWV
  calc
    _ = fderiv ℝ (f ∘ e.symm) z (af5 x (fRK V W) z) := by
      have h := kA3 x (fRK V W) hf hz
      change ae1 (fRK V W) f (e.symm z) = _ at h
      rw [wL] at h
      exact h
    _ = fderiv ℝ (f ∘ e.symm) z
        (VectorField.lieBracket ℝ (af5 x V) (af5 x W) z) := by
      rw [adZm x V W hz]
    _ = fderiv ℝ (fun w => fderiv ℝ (f ∘ e.symm) w (af5 x W w)) z
          (af5 x V z) -
        fderiv ℝ (fun w => fderiv ℝ (f ∘ e.symm) w (af5 x V w)) z
          (af5 x W z) :=
      VectorField.fderiv_apply_lieBracket hfc hmin hWc hVc
    _ = _ := by
      rw [← (heq W).fderiv_eq, ← (heq V).fderiv_eq]
      exact congrArg₂ (fun a b : ℝ => a - b) hVW.symm hWV.symm
private theorem adZn (V : akQ (n := n) (M := M))
    {f q : M → ℝ} {x : M}
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hq : Qt (𝓡 n) 𝓘(ℝ, ℝ) q x) :
    ae1 V (fun y => f y + q y) x =
      ae1 V f x + ae1 V q x := by
  exact congrArg (fun L : Qf (𝓡 n) x →L[ℝ] ℝ => L (V x)) (mfderiv_add hf hq)
theorem vZ8 (V : akQ (n := n) (M := M))
    (f : M → ℝ) (x : M) :
    ae1 V (fun y => -f y) x = -ae1 V f x := by
  change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (-f) x (V x) = _
  rw [mfderiv_neg]
  rfl
theorem jIF (V : akQ (n := n) (M := M))
    {f q : M → ℝ} {x : M}
    (hf : Qt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hq : Qt (𝓡 n) 𝓘(ℝ, ℝ) q x) :
    ae1 V (fun y => f y - q y) x =
      ae1 V f x - ae1 V q x := by
  exact congrArg (fun L : Qf (𝓡 n) x →L[ℝ] ℝ => L (V x)) (mfderiv_sub hf hq)
def aiC (F : iota → akQ (n := n) (M := M)) :
    List iota → (M → ℝ) → M → ℝ
  | [], f => f
  | i :: w, f => ae1 (F i) (aiC F w f)
@[simp] theorem fRL (F : iota → akQ (n := n) (M := M))
    (f : M → ℝ) : aiC F [] f = f := rfl
@[simp] theorem doR (F : iota → akQ (n := n) (M := M))
    (i : iota) (w : List iota) (f : M → ℝ) :
    aiC F (i :: w) f = ae1 (F i) (aiC F w f) := rfl
theorem cbt (F : iota → akQ (n := n) (M := M))
    (w : List iota) {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (aiC F w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact bPK ih (F i)
theorem o8j {aXm : Type*} (s : Finset aXm)
    (V : akQ (n := n) (M := M)) (f : aXm → M → ℝ)
    (hf : ∀ j ∈ s, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) (x : M) :
    ae1 V (fun y => ∑ j ∈ s, f j y) x =
      ∑ j ∈ s, ae1 V (f j) x := by
  classical
  have hsum : ∀ t : Finset aXm,
      (∀ j ∈ t, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f j)) →
      HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => ∑ j ∈ t, f j y) x
        (∑ j ∈ t, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f j) x) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty] using
        (hasMFDerivAt_const (I := 𝓡 n) (c := (0 : ℝ)) x)
    | @insert j t hj ih =>
      intro ht
      have hdj := ((ht j (Finset.mem_insert_self j t)).mdifferentiable (by simp) x).hasMFDerivAt
      have hdt := ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
      have hfun : (fun y => ∑ k ∈ insert j t, f k y) =
          f j + (fun y => ∑ k ∈ t, f k y) := by
        funext y
        simp only [Finset.sum_insert hj, Pi.add_apply]
      rw [hfun, Finset.sum_insert hj]
      exact hdj.add hdt
  have hderiv := hsum s hf
  unfold ae1
  rw [hderiv.mfderiv]
  simp only [ContinuousLinearMap.sum_apply]
  rfl
structure baP where
  coefficient : M → ℝ
  smooth : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ coefficient
  word : List iota
def aUE (F : iota → akQ (n := n) (M := M))
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) : ℝ :=
  (terms.map (fun t => t.coefficient x * aiC F t.word f x)).sum
@[simp] theorem o7R (F : iota → akQ (n := n) (M := M))
    (f : M → ℝ) (x : M) : aUE F [] f x = 0 := rfl
@[simp] theorem o7S (F : iota → akQ (n := n) (M := M))
    (t : baP (n := n) (M := M) (iota := iota))
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (t :: terms) f x =
      t.coefficient x * aiC F t.word f x + aUE F terms f x := rfl
theorem ilN (F : iota → akQ (n := n) (M := M))
    (a b : List (baP (n := n) (M := M) (iota := iota)))
    (f : M → ℝ) (x : M) :
    aUE F (a ++ b) f x = aUE F a f x + aUE F b f x := by
  simp only [aUE, List.map_append, List.sum_append]
theorem o7X (F : iota → akQ (n := n) (M := M))
    (terms : List (baP (n := n) (M := M) (iota := iota)))
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (aUE F terms f) := by
  induction terms with
  | nil => exact contMDiff_const
  | cons t terms ih =>
    exact (t.smooth.mul (cbt F t.word hf)).add ih
def cR8 (F : iota → akQ (n := n) (M := M))
    (j : iota) (terms : List (baP (n := n) (M := M) (iota := iota))) :
    List (baP (n := n) (M := M) (iota := iota)) :=
  terms.flatMap (fun t =>
    [⟨ae1 (F j) t.coefficient, bPK t.smooth (F j), t.word⟩,
      ⟨t.coefficient, t.smooth, j :: t.word⟩])
theorem jIH (F : iota → akQ (n := n) (M := M))
    (j : iota) (terms : List (baP (n := n) (M := M) (iota := iota)))
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    aUE F (cR8 F j terms) f x =
      ae1 (F j) (aUE F terms f) x := by
  induction terms with
  | nil =>
    change 0 = ae1 (F j) (fun _ : M => (0 : ℝ)) x
    simp only [ae1, mfderiv_const, ContinuousLinearMap.zero_apply]
  | cons t terms ih =>
    have ht : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun y => t.coefficient y * aiC F t.word f y) :=
      t.smooth.mul (cbt F t.word hf)
    have hs := o7X F terms hf
    simp only [cR8, List.flatMap_cons, ilN,
      o7S, o7R]
    change _ = ae1 (F j)
      (fun y => t.coefficient y * aiC F t.word f y + aUE F terms f y) x
    rw [adZn (F j) (ht.mdifferentiable (by simp) x)
      (hs.mdifferentiable (by simp) x),
      d9U (F j) (t.smooth.mdifferentiable (by simp) x)
        ((cbt F t.word hf).mdifferentiable (by simp) x)]
    change _ + aUE F (cR8 F j terms) f x = _
    rw [ih]
    simp only [doR]
    ring
theorem jIG (F : iota → akQ (n := n) (M := M))
    (j : iota) (terms : List (baP (n := n) (M := M) (iota := iota)))
    {k : ℕ} (h : ∀ t ∈ terms, t.word.length ≤ k) :
    ∀ t ∈ cR8 F j terms, t.word.length ≤ k + 1 := by
  intro t ht
  obtain ⟨q, hq, ht⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact (h q hq).trans (Nat.le_add_right _ _)
  · simpa only [List.length_cons] using Nat.add_le_add_right (h q hq) 1
end PoincareMT.aw8
end
end
section
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
noncomputable section
universe u v w
namespace PoincareMT.aw8
section Coordinates
variable {X : Type u} [Qn X] {alpha : Type v} [Fintype alpha]
def bs1 (μ : Measure X) (i : alpha) :
    Lp (Qa ℝ alpha) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : alpha => ℝ) i).compLpL 2 μ
theorem d9M (μ : Measure X) (i : alpha)
    (f : Lp (Qa ℝ alpha) 2 μ) :
    bs1 μ i f =ᵐ[μ] fun x => f x i :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : alpha => ℝ) i).coeFn_compLpL f
end Coordinates
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [CompactSpace M] [Qn M] [Qv M]
  {iota : Type v} [Fintype iota] {kappa : Type w} [Finite kappa]
  (F : iota → akQ (n := n) (M := M))
  (p : kappa → M) (φ : kappa → C(M, ℝ)) (μ : Measure M) [IsFiniteMeasure μ]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem ad1l
    (hμ : μ = Measure.sum (fun i : kappa =>
      aUD.bEp (chartAt ModelE (p i)) (φ i)))
    (h : ℕ → alv (n := n) (M := M))
    (w : Lp (bZk iota) 2 μ)
    (hval : Tendsto (fun j => bjl F μ (h j)) atTop (𝓝 0))
    (hderiv : Tendsto (fun j => b8y F μ (h j))
      atTop (𝓝 w)) : w = 0 := by
  have apV (ijk : iota × iota × iota) : bs1 μ ijk w = 0 := by
    let f : ℕ → M → ℝ := fun j x => h j x (F ijk.2.1 x) (F ijk.2.2 x)
    let P : Lp (Coefficients iota) 2 μ →L[ℝ] Lp ℝ 2 μ :=
      bs1 μ (ijk.2.1, ijk.2.2)
    let Q : Lp (bZk iota) 2 μ →L[ℝ] Lp ℝ 2 μ :=
      bs1 μ ijk
    have hP (j : ℕ) : P (bjl F μ (h j)) =ᵐ[μ] f j := by
      filter_upwards [d9M μ (ijk.2.1, ijk.2.2)
        (bjl F μ (h j)), dSS F μ (h j)] with x hx hp
      change P (bjl F μ (h j)) x = _
      rw [hx, hp]
      rfl
    have hQ (j : ℕ) : Q (b8y F μ (h j)) =ᵐ[μ]
        ae1 (F ijk.1) (f j) := by
      filter_upwards [d9M μ ijk (b8y F μ (h j)),
        fAK F μ (h j)] with x hx hd
      change Q (b8y F μ (h j)) x = _
      rw [hx, hd]
      rfl
    have hfLp (j : ℕ) : MemLp (f j) 2 μ :=
      MemLp.ae_eq (hP j) (Lp.memLp (P (bjl F μ (h j))))
    have bRA (j : ℕ) : MemLp (ae1 (F ijk.1) (f j)) 2 μ :=
      MemLp.ae_eq (hQ j) (Lp.memLp (Q (b8y F μ (h j))))
    have aQg (j : ℕ) : P (bjl F μ (h j)) = (hfLp j).toLp (f j) := by
      apply Lp.ext
      exact (hP j).trans (hfLp j).coeFn_toLp.symm
    have aoW (j : ℕ) : Q (b8y F μ (h j)) =
        (bRA j).toLp (ae1 (F ijk.1) (f j)) := by
      apply Lp.ext
      exact (hQ j).trans (bRA j).coeFn_toLp.symm
    have b5s : Tendsto (fun j => (hfLp j).toLp (f j)) atTop (𝓝 0) := by
      have hlim := ((P.continuous.tendsto 0).comp hval).congr' (Eventually.of_forall aQg)
      simpa only [map_zero] using hlim
    have i9s : Tendsto (fun j =>
        (bRA j).toLp (ae1 (F ijk.1) (f j))) atTop (𝓝 (Q w)) :=
      ((Q.continuous.tendsto w).comp hderiv).congr' (Eventually.of_forall aoW)
    subst μ
    exact adZa p φ (F ijk.1) f
      (fun j => cmL (h j) (F ijk.2.1) (F ijk.2.2))
      hfLp bRA (Q w) b5s i9s
  have ad1m (ijk : iota × iota × iota) : (fun x => w x ijk) =ᵐ[μ] 0 := by
    have hcoe := d9M μ ijk w
    rw [apV] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [ae_all_iff.mpr ad1m] with x hx
  ext ijk
  exact hx ijk
theorem ad1n
    (hμ : μ = Measure.sum (fun i : kappa =>
      aUD.bEp (chartAt ModelE (p i)) (φ i)))
    (x : bsf F μ) : b8z F μ x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have cEr : (x : b8A F μ) ∈
        closure (Set.range (cqq F μ)) := x.property
    obtain ⟨s, hs, btU⟩ := mem_closure_iff_seq_limit.mp cEr
    choose h hh using hs
    have jRi : Tendsto (fun j => cqq F μ (h j)) atTop
        (𝓝 (x : b8A F μ)) :=
      btU.congr' (Eventually.of_forall (fun j => (hh j).symm))
    let P : b8A F μ →L[ℝ] Lp (Coefficients iota) 2 μ :=
      (bjm F μ).subtypeL.comp
        (WithLp.fstL 2 ℝ (bjm F μ) (Lp (bZk iota) 2 μ))
    let Q : b8A F μ →L[ℝ] Lp (bZk iota) 2 μ :=
      WithLp.sndL 2 ℝ (bjm F μ) (Lp (bZk iota) 2 μ)
    have hPx : P (x : b8A F μ) = 0 :=
      congrArg (fun y : bjm F μ => (y : Lp (Coefficients iota) 2 μ)) hx
    have hval : Tendsto (fun j => bjl F μ (h j)) atTop (𝓝 0) := by
      have hlim := (P.continuous.tendsto (x : b8A F μ)).comp jRi
      rw [hPx] at hlim
      exact hlim
    have hderiv : Tendsto (fun j => b8y F μ (h j)) atTop
        (𝓝 (Q (x : b8A F μ))) :=
      (Q.continuous.tendsto (x : b8A F μ)).comp jRi
    have hQx := ad1l F p φ μ hμ h
      (Q (x : b8A F μ)) hval hderiv
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext hx hQx
  · rintro rfl
    exact map_zero _
theorem ad1o
    (hμ : μ = Measure.sum (fun i : kappa =>
      aUD.bEp (chartAt ModelE (p i)) (φ i))) :
    Function.Injective (b8z F μ) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply (ad1n F p φ μ hμ (x - y)).mp
  rw [map_sub, hxy, sub_self]
end PoincareMT.aw8
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ} {U : Set (l9 n)}
theorem ad3M
    {f g : l9 n → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hf : Integrable (fun x => f x ^ 2))
    (hg : Integrable (fun x => g x ^ 2))
    (hfg : Integrable (fun x => f x * g x)) :
    |∫ x, f x * g x| ≤
      δ * (∫ x, g x ^ 2) + (1 / (4 * δ)) * (∫ x, f x ^ 2) := by
  have hsum : Integrable (fun x =>
      δ * g x ^ 2 + (1 / (4 * δ)) * f x ^ 2) :=
    (hg.const_mul δ).add (hf.const_mul (1 / (4 * δ)))
  have hpoint : ∀ x, |f x * g x| ≤
      δ * g x ^ 2 + (1 / (4 * δ)) * f x ^ 2 := by
    intro x
    have hsq : 0 ≤ (2 * δ * |g x| - |f x|) ^ 2 := sq_nonneg _
    have hδ' : 0 < 4 * δ := by positivity
    have hinv : (4 * δ) * (1 / (4 * δ)) = 1 := by
      field_simp
    have hbase : |f x| * |g x| ≤
        δ * |g x| ^ 2 + (1 / (4 * δ)) * |f x| ^ 2 := by
      nlinarith
    simpa only [abs_mul, sq_abs] using hbase
  have hmono := integral_mono_ae hfg.norm hsum
    (Filter.Eventually.of_forall hpoint)
  calc
    |∫ x, f x * g x| ≤ ∫ x, |f x * g x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (f := fun x => f x * g x))
    _ ≤ ∫ x, (δ * g x ^ 2 + (1 / (4 * δ)) * f x ^ 2) := hmono
    _ = δ * (∫ x, g x ^ 2) + (1 / (4 * δ)) * (∫ x, f x ^ 2) := by
      rw [integral_add (hg.const_mul δ) (hf.const_mul (1 / (4 * δ))),
        integral_const_mul, integral_const_mul]
theorem ad3n
    {f g : l9 n → ℝ}
    (hf : Integrable (fun x => f x ^ 2))
    (hg : Integrable (fun x => g x ^ 2))
    (hfg : Integrable (fun x => (f x + g x) ^ 2)) :
    (∫ x, (f x + g x) ^ 2) ≤
      2 * (∫ x, f x ^ 2) + 2 * (∫ x, g x ^ 2) := by
  have hsum : Integrable (fun x => 2 * f x ^ 2 + 2 * g x ^ 2) :=
    (hf.const_mul 2).add (hg.const_mul 2)
  have hpoint : ∀ x, (f x + g x) ^ 2 ≤ 2 * f x ^ 2 + 2 * g x ^ 2 := by
    intro x
    nlinarith [sq_nonneg (f x - g x)]
  have hmono := integral_mono_ae hfg hsum
    (Filter.Eventually.of_forall hpoint)
  calc
    (∫ x, (f x + g x) ^ 2) ≤ ∫ x, (2 * f x ^ 2 + 2 * g x ^ 2) := hmono
    _ = 2 * (∫ x, f x ^ 2) + 2 * (∫ x, g x ^ 2) := by
      rw [integral_add (hf.const_mul 2) (hg.const_mul 2),
        integral_const_mul, integral_const_mul]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Poincare.Analysis.acI.aq7.Interior
open Canonical
theorem ad4r
    {n : ℕ} {U : Set (l9 n)} (hU : IsOpen U)
    {C : Coefficients n} (hC : C.bv3 U)
    {u f : l9 n → ℝ}
    (hu : LocallyIntegrableOn u U volume) (hf : LocallyIntegrableOn f U volume)
    {g : Fin n → l9 n → ℝ} {H : Fin n → Fin n → l9 n → ℝ}
    (hg : ∀ i, LocallyIntegrableOn (g i) U volume)
    (hH : ∀ i j, LocallyIntegrableOn (H i j) U volume)
    (ayH : ∀ φ : l9 n → ℝ, Qe ℝ ∞ φ → Qb φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y)
    (g3x : ∀ i (φ : l9 n → ℝ), Qe ℝ ∞ φ → Qb φ →
      tsupport φ ⊆ U →
      (∫ y in U, φ y * g i y) = -(∫ y in U, wW i φ y * u y))
    (nAu : ∀ i j (φ : l9 n → ℝ), Qe ℝ ∞ φ → Qb φ →
      tsupport φ ⊆ U →
      (∫ y in U, φ y * H i j y) = -(∫ y in U, wW i φ y * g j y))
    {φ : l9 n → ℝ} (hφ : Qe ℝ ∞ φ)
    (hφc : Qb φ) (hφU : tsupport φ ⊆ U) :
    (∫ y in U, φ y * (f y + (∑ i, ∑ j, C.principal i j y * H i j y) -
      (∑ i, C.drift i y * g i y) - C.zeroth y * u y)) =
      -(∫ y in U, ait φ y * u y) := by
  let T := fun y => f y + (∑ i, ∑ j, C.principal i j y * H i j y) -
    (∑ i, C.drift i y * g i y) - C.zeroth y * u y
  change (∫ y in U, φ y * T y) = _
  have smooth {a : l9 n → ℝ} (ha : Qh ℝ ∞ a U)
      (hs : tsupport a ⊆ U) : Qe ℝ ∞ a := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport a
    · exact (ha y (hs hy)).contDiffAt (hU.mem_nhds (hs hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
  have cNx {a ψ : l9 n → ℝ} (hal : LocallyIntegrableOn a U volume)
      (hψ : Qe ℝ ∞ ψ) (hψc : Qb ψ) (hψU : tsupport ψ ⊆ U) :
      Integrable (fun y => a y * ψ y) (volume.restrict U) := by
    have hi : Integrable (fun y => a y * ψ y) := by
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_right a ψ).trans (subset_tsupport ψ))).mp
      exact (hal.integrableOn_compact_subset hψU hψc).mul_continuousOn
        hψ.continuous.continuousOn hψc
    exact hi.integrableOn
  let A := fun i j y => C.principal i j y * φ y
  let B := fun i y => C.drift i y * φ y
  let Z := fun y => C.zeroth y * φ y
  have hAc (i j) : Qb (A i j) := hφc.mul_left
  have hAU (i j) : tsupport (A i j) ⊆ U := tsupport_mul_subset_right.trans hφU
  have hA (i j) : Qe ℝ ∞ (A i j) :=
    smooth ((hC.1 i j).mul hφ.contDiffOn) (hAU i j)
  have hDA (i j) : Qe ℝ ∞ (wW i (A i j)) :=
    ((hA i j).fderiv_right (by simp)).clm_apply contDiff_const
  have kMp (i j) : Qb (wW i (A i j)) := (hAc i j).fderiv_apply ℝ _
  have hDAU (i j) : tsupport (wW i (A i j)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (ajA i)).trans (hAU i j)
  have hBc (i) : Qb (B i) := hφc.mul_left
  have hBU (i) : tsupport (B i) ⊆ U := tsupport_mul_subset_right.trans hφU
  have hB (i) : Qe ℝ ∞ (B i) := smooth ((hC.2.1 i).mul hφ.contDiffOn) (hBU i)
  have hZc : Qb Z := hφc.mul_left
  have hZU : tsupport Z ⊆ U := tsupport_mul_subset_right.trans hφU
  have hZ : Qe ℝ ∞ Z := smooth (hC.2.2.mul hφ.contDiffOn) hZU
  have hDt : Qe ℝ ∞ (ait φ) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDtc : Qb (ait φ) := hφc.fderiv_apply ℝ (0, 1)
  have hDtU : tsupport (ait φ) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans hφU
  have iT := cNx hu hDt hDtc hDtU
  have iA (i j) := cNx (hg j) (hDA i j) (kMp i j) (hDAU i j)
  have iH (i j) := cNx (hH i j) (hA i j) (hAc i j) (hAU i j)
  have iB (i) := cNx (hg i) (hB i) (hBc i) (hBU i)
  have iZ := cNx hu hZ hZc hZU
  have iF := cNx hf hφ hφc hφU
  have iAs := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => iA i j))
  have iHs := integrable_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => iH i j))
  have iBs := integrable_finsetSum Finset.univ (fun i _ => iB i)
  have hHp (i j) : (∫ y in U, g j y * wW i (A i j) y) =
      -(∫ y in U, H i j y * A i j y) := by
    have hh : (∫ y in U, H i j y * A i j y) =
        -(∫ y in U, g j y * wW i (A i j) y) := by
      simpa only [mul_comm] using nAu i j (A i j) (hA i j) (hAc i j) (hAU i j)
    linarith only [hh]
  have hsrc : (∫ y, φ y * f y) = ∫ y in U, f y * φ y := by
    symm
    calc
      _ = ∫ y, f y * φ y := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφU h)), mul_zero])
      _ = _ := by apply integral_congr_ae; filter_upwards [] with y; exact mul_comm _ _
  have he := ((r9P hU hC hu hg
    g3x hφ hφc hφU).trans (ayH φ hφ hφc hφU)).trans hsrc
  change (∫ y in U, -u y * ait φ y + (∑ i, ∑ j, g j y * wW i (A i j) y) +
    (∑ i, g i y * B i y) + u y * Z y) = ∫ y in U, f y * φ y at he
  have he1 := integral_add ((iT.neg.add iAs).add iBs) iZ
  have he2 := integral_add (iT.neg.add iAs) iBs
  have he3 := integral_add iT.neg iAs
  simp only [Pi.add_apply, Pi.neg_apply] at he1 he2 he3
  simp only [neg_mul] at he
  rw [he1, he2, he3, integral_neg,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => iA i j)),
    integral_finsetSum _ (fun i _ => iB i)] at he
  simp_rw [integral_finsetSum _ (fun j _ => iA _ j), hHp, Finset.sum_neg_distrib] at he
  have hTp : (∫ y in U, φ y * T y) = (∫ y in U, f y * φ y) +
      (∑ i, ∑ j, ∫ y in U, H i j y * A i j y) -
      (∑ i, ∫ y in U, g i y * B i y) - ∫ y in U, u y * Z y := by
    calc
      _ = ∫ y in U, f y * φ y + (∑ i, ∑ j, H i j y * A i j y) -
          (∑ i, g i y * B i y) - u y * Z y := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [T, A, B, Z, mul_add, mul_sub, Finset.mul_sum,
          mul_left_comm, mul_comm]
      _ = _ := by
        have h1 := integral_sub ((iF.add iHs).sub iBs) iZ
        have h2 := integral_sub (iF.add iHs) iBs
        have h3 := integral_add iF iHs
        simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
        rw [h1, h2, h3,
          integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => iH i j)),
          integral_finsetSum _ (fun i _ => iB i)]
        simp_rw [integral_finsetSum _ (fun j _ => iH _ j)]
  have ad4Q : (∫ y in U, ait φ y * u y) = ∫ y in U, u y * ait φ y := by
    apply integral_congr_ae
    filter_upwards [] with y
    exact mul_comm _ _
  rw [hTp, ad4Q]
  linarith only [he]
end Poincare.Analysis.acI.aq7.Interior
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
open Poincare.Analysis.acI.aq7.Interior
theorem ad4n
    {n : ℕ} {U V : Set (l9 n)} (hU : IsOpen U) (hV : IsOpen V)
    {C : Coefficients n} (hC : C.bv3 U)
    {u f : l9 n → ℝ} (hu : LocallyIntegrableOn u U volume)
    (_hf : LocallyIntegrableOn f U volume)
    (ayH : ∀ φ : l9 n → ℝ, Qe ℝ ∞ φ → Qb φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y)
    {g : Fin n → l9 n → ℝ}
    (hg : ∀ i, LocallyIntegrableOn (g i) U volume)
    (aaj : ∀ i (ψ : l9 n → ℝ), Qe ℝ ∞ ψ →
      Qb ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * g i y) = -(∫ y in U, wW i ψ y * u y))
    {η : l9 n → ℝ} (hη : Qe ℝ ∞ η) (hηc : Qb η)
    (hs : ∀ x ∈ V, tsupport (a44 η x) ⊆ U)
    {z : l9 n} (hz : z ∈ V) :
    C.operator (asz η u) z =
      -(∑ i : Fin n, ∑ j : Fin n, (C.principal i j z * asz (wW i η) (g j) z -
        asz (wW i η) (fun y => C.principal i j y * g j y) z +
        asz η (fun y => wW i (C.principal i j) y * g j y) z)) +
      (∑ i : Fin n, (C.drift i z * asz η (g i) z -
        asz η (fun y => C.drift i y * g i y) z)) +
      C.zeroth z * asz η u z -
        asz η (fun y => C.zeroth y * u y) z + asz η f z := by
  have hsz := hs z hz
  have hds (v : l9 n) :
      tsupport (a44 (fun y => fderiv ℝ η y v) z) ⊆ U := by
    apply Subset.trans _ hsz
    change tsupport ((fun y => fderiv ℝ η y v) ∘ Homeomorph.subLeft z) ⊆
      tsupport (η ∘ Homeomorph.subLeft z)
    rw [tsupport_comp_eq_preimage, tsupport_comp_eq_preimage]
    exact preimage_mono (tsupport_fderiv_apply_subset ℝ v)
  have dsm (v : l9 n) : Qe ℝ ∞ (fun y => fderiv ℝ η y v) :=
    (hη.fderiv_right (by simp)).clm_apply contDiff_const
  have i9V {f κ : l9 n → ℝ} (hf : LocallyIntegrableOn f U volume)
      (hk : Qe ℝ ∞ κ) (hkc : Qb κ)
      (hks : tsupport (a44 κ z) ⊆ U) :
      Integrable (fun y => κ (z-y) * f y) (volume.restrict U) := by
    have hc : Qb (a44 κ z) :=
      hkc.comp_homeomorph (Homeomorph.subLeft z)
    have hi : Integrable (fun y => a44 κ z y * f y) := by
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_left _ _).trans (subset_tsupport _))).mp
      exact (hf.integrableOn_compact_subset hks hc).continuousOn_mul
        (hk.continuous.comp (continuous_const.sub continuous_id)).continuousOn hc
    exact hi.integrableOn
  have nAm {f κ : l9 n → ℝ}
      (hks : tsupport (a44 κ z) ⊆ U) :
      (∫ y in U, κ (z-y) * f y) = asz κ f z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact mul_eq_zero_of_left
      (image_eq_zero_of_notMem_tsupport (f := a44 κ z)
        (fun h => hy (hks h))) _
  have hci (i j) : LocallyIntegrableOn
      (fun y => C.principal i j y * g j y) U volume :=
    (hg j).continuousOn_mul (hC.1 i j).continuousOn hU.isLocallyClosed
  have hcd (i j) : LocallyIntegrableOn
      (fun y => wW i (C.principal i j) y * g j y) U volume := by
    have hreg : Qh ℝ ∞ (wW i (C.principal i j)) U :=
      ((hC.1 i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    exact (hg j).continuousOn_mul hreg.continuousOn hU.isLocallyClosed
  have hbi (i) : LocallyIntegrableOn (fun y => C.drift i y * g i y) U volume :=
    (hg i).continuousOn_mul (hC.2.1 i).continuousOn hU.isLocallyClosed
  have hzi : LocallyIntegrableOn (fun y => C.zeroth y * u y) U volume :=
    hu.continuousOn_mul hC.2.2.continuousOn hU.isLocallyClosed
  let T := a44 η z
  have hT : Qe ℝ ∞ T := hη.comp (contDiff_const.sub contDiff_id)
  have hTc : Qb T := hηc.comp_homeomorph (Homeomorph.subLeft z)
  have r9O (y v : l9 n) : fderiv ℝ T y v = -fderiv ℝ η (z-y) v := by
    have hd := (hη.differentiable (by simp) (z-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const z y).sub (hasFDerivAt_id y))
    change HasFDerivAt T _ y at hd
    rw [hd.fderiv]
    simp
  have hp (i j : Fin n) {y : l9 n} (hy : y ∈ U) :
      wW i (fun x => C.principal i j x * T x) y =
        wW i (C.principal i j) y * η (z-y) -
          C.principal i j y * wW i η (z-y) := by
    have hc := ((hC.1 i j y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    dsimp only [wW]
    rw [fderiv_fun_mul hc (hT.differentiable (by simp) y)]
    simp only [_root_.add_apply, _root_.smul_apply,
      smul_eq_mul, r9O]
    dsimp only [T, a44]
    ring
  have he := (r9P hU hC hu hg aaj hT hTc hsz).trans
    (ayH T hT hTc hsz)
  change _ = asz η f z at he
  have he' : (∫ y in U, ait η (z-y) * u y +
      (∑ i, ∑ j, (η (z-y) * (wW i (C.principal i j) y * g j y) -
        wW i η (z-y) * (C.principal i j y * g j y))) +
      (∑ i, η (z-y) * (C.drift i y * g i y)) +
      η (z-y) * (C.zeroth y * u y)) = asz η f z := by
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    have ht : ait T y = -ait η (z-y) := r9O y (0, 1)
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply congrArg₂ (· + ·)
        · rw [ht]
          ring
        · apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hp i j hy]
          ring
      · apply Finset.sum_congr rfl
        intro i _
        dsimp only [T, a44]
        ring
    · dsimp only [T, a44]
      ring
  have it : Integrable (fun y => ait η (z-y) * u y) (volume.restrict U) :=
    i9V hu (dsm (0, 1)) (hηc.fderiv_apply ℝ (0, 1)) (hds (0, 1))
  have ia (i j) := i9V (hcd i j) hη hηc hsz
  have ib (i j) : Integrable
      (fun y => wW i η (z-y) * (C.principal i j y * g j y)) (volume.restrict U) :=
    i9V (hci i j) (dsm (ajA i))
      (hηc.fderiv_apply ℝ _) (hds (ajA i))
  have ic (i) := i9V (hbi i) hη hηc hsz
  have iz := i9V hzi hη hηc hsz
  have cjS {ι : Type} [Fintype ι] (f : ι → l9 n → ℝ)
      (hf : ∀ i, Integrable (f i) (volume.restrict U)) :
      Integrable (fun y => ∑ i, f i y) (volume.restrict U) :=
    integrable_finsetSum _ (fun i _ => hf i)
  have iab (i j) : Integrable (fun y =>
      η (z-y) * (wW i (C.principal i j) y * g j y) -
        wW i η (z-y) * (C.principal i j y * g j y)) (volume.restrict U) :=
    (ia i j).sub (ib i j)
  have nAp := cjS (ι := Fin n) _ (fun i => cjS (ι := Fin n) _ (iab i))
  have ics := cjS (ι := Fin n) _ ic
  have hlin : asz (ait η) u z +
      (∑ i, ∑ j, (asz η
        (fun y => wW i (C.principal i j) y * g j y) z -
        asz (wW i η) (fun y => C.principal i j y * g j y) z)) +
      (∑ i, asz η (fun y => C.drift i y * g i y) z) +
      asz η (fun y => C.zeroth y * u y) z = asz η f z := by
    have h1 := integral_add ((it.add nAp).add ics) iz
    have h2 := integral_add (it.add nAp) ics
    have h3 := integral_add it nAp
    simp only [Pi.add_apply] at h1 h2 h3
    rw [h1, h2, h3, integral_finsetSum _ (fun i _ => cjS _ (iab i)),
      integral_finsetSum _ (fun i _ => ic i)] at he'
    simp_rw [integral_finsetSum _ (fun j _ => iab _ j),
      integral_sub (ia _ _) (ib _ _)] at he'
    have et : (∫ y in U, ait η (z-y) * u y) =
        asz (ait η) u z :=
      nAm (κ := ait η) (hds (0, 1))
    have es (i : Fin n) (f : l9 n → ℝ) :
        (∫ y in U, wW i η (z-y) * f y) =
          asz (wW i η) f z :=
      nAm (κ := wW i η) (hds (ajA i))
    simpa only [nAm hsz, et, es] using he'
  have fO (j : Fin n) {x : l9 n} (hx : x ∈ V) :
      wW j (asz η u) x = asz η (g j) x :=
    i9T hU hu (hg j) (aaj j) hη hηc (hs x hx)
  have kJ (i j : Fin n) :
      wW i (wW j (asz η u)) z =
        asz (wW i η) (g j) z := by
    have hh : wW j (asz η u) =ᶠ[𝓝 z]
        asz η (g j) := by
      filter_upwards [hV.mem_nhds hz] with x hx
      exact fO j hx
    change fderiv ℝ _ z (ajA i) = _
    rw [hh.fderiv_eq]
    exact nAq hU (hg j) hη hηc hsz
  have ht : ait (asz η u) z = asz (ait η) u z :=
    nAq hU hu hη hηc hsz
  simp only [Coefficients.operator, ht, kJ, fO _ hz,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at hlin ⊢
  linarith
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open Poincare.Analysis.Convolution
open scoped Topology ContDiff Convolution NNReal
noncomputable section
set_option maxHeartbeats 800000
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
local instance : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
def aBP (u ρ : l9 n → ℝ) (r : ℝ) (z : l9 n) : ℝ :=
  asz (aqB ρ r) u z
def nz6 (C : Coefficients n) (u ρ : l9 n → ℝ)
    (r : ℝ) (z : l9 n) : ℝ :=
  asz (aqB ρ r)
    (fun y => ((∑ i, wW i
      (fun w => C.drift i w + ∑ j, wW j (C.principal j i) w) y) -
      C.zeroth y) * u y) z
def nz7 (C : Coefficients n) (u ρ : l9 n → ℝ)
    (r : ℝ) (i : Fin n) (z : l9 n) : ℝ :=
  -(∑ j, (C.principal i j z * wW j
      (aBP u ρ r) z -
    asz (fun y => wW j (aqB ρ r) y)
      (fun w => C.principal i j w * u w) z +
    asz (aqB ρ r)
      (fun w => wW j (C.principal i j) w * u w) z)) -
    asz (aqB ρ r)
      (fun w => (C.drift i w + ∑ j, wW j (C.principal j i) w) * u w) z
private theorem ad27
    {ρ : l9 n → ℝ} (hρ : Qe ℝ 1 ρ)
    (hρc : Qb ρ) {r : ℝ} (hr : 0 < r) :
    (∫ y, |aqB ρ r y|) = ∫ y, |ρ y| := by
  have habs : (fun y => |aqB ρ r y|) =
      aqB (fun y => |ρ y|) r := by
    funext y
    simp only [aqB, abs_mul, abs_inv, abs_pow, abs_of_pos hr]
  rw [habs, fAN volume _ hr]
private theorem nz8
    {ρ u : l9 n → ℝ} (hρ : Qe ℝ 1 ρ)
    (hρc : Qb ρ) (hu : Qr u) {M : ℝ}
    (hM : ∀ y, |u y| ≤ M) {r : ℝ} (hr : 0 < r) (z : l9 n) :
    |asz (aqB ρ r) u z| ≤
      M * ∫ y, |ρ y| := by
  have hκ : Qr (aqB ρ r) :=
    (contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))).continuous
  have hκc : Qb (aqB ρ r) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
  rw [gij]
  simpa only [ad27 hρ hρc hr] using
    (r9q volume hκ hκc hu hM z)
theorem ad28
    {C : Coefficients n} {u ρ : l9 n → ℝ}
    (aCM : ∀ i j, Qe ℝ ∞ (C.principal i j))
    (cFD : ∀ i j, Qb (C.principal i j))
    (bFa : ∀ i, Qe ℝ ∞ (C.drift i))
    (c6z : ∀ i, Qb (C.drift i))
    (d1H : Qe ℝ ∞ C.zeroth)
    (c6A : Qb C.zeroth)
    (hu : Qr u) (huc : Qb u)
    (hρ : Qe ℝ 1 ρ) (hρc : Qb ρ) :
    ∃ B : ℝ, 0 < B ∧
      (∀ r > 0, ∀ z, |aBP u ρ r z| ≤ B) ∧
      (∀ r > 0, ∀ z, |nz6 C u ρ r z| ≤ B) ∧
      (∀ r > 0, ∀ (i : Fin n) (z : l9 n),
        |nz7 C u ρ r i z| ≤ B) := by
  obtain ⟨Mu, hMu⟩ := huc.exists_bound_of_continuous hu
  have i9L : ∀ y, |u y| ≤ Mu := fun y => by
    simpa only [Real.norm_eq_abs] using hMu y
  have i9M : 0 ≤ Mu := le_trans (abs_nonneg (u (0, 0))) (i9L (0, 0))
  let d : Fin n → l9 n → ℝ := fun i y =>
    C.drift i y + ∑ j, wW j (C.principal j i) y
  let H : l9 n → ℝ := fun y =>
    (∑ i, wW i (d i) y) - C.zeroth y
  have hd : ∀ i, Qe ℝ ∞ (d i) := by
    intro i
    exact (bFa i).add (ContDiff.sum (fun j _ =>
      aVa (aCM j i) j))
  have hdc : ∀ i, Qb (d i) := by
    intro i
    change Qb (fun y => C.drift i y +
      ∑ j, wW j (C.principal j i) y)
    apply (c6z i).add
    change Qb (fun y => ∑ j, wW j
      (C.principal j i) y)
    rw [show (fun y => ∑ j, wW j (C.principal j i) y) =
      ∑ j, wW j (C.principal j i) by
        funext y; simp only [Finset.sum_apply]]
    exact HasCompactSupport.finset_sum (fun j _ =>
      elr j (cFD j i))
  have hH : Qe ℝ ∞ H := by
    exact (ContDiff.sum (fun i _ => aVa (hd i) i)).sub d1H
  have hHc : Qb H := by
    change Qb (fun y =>
      (∑ i, wW i (d i) y) - C.zeroth y)
    apply HasCompactSupport.sub
    · change Qb (fun y => ∑ i, wW i (d i) y)
      rw [show (fun y => ∑ i, wW i (d i) y) =
        ∑ i, wW i (d i) by
          funext y; simp only [Finset.sum_apply]]
      exact HasCompactSupport.finset_sum (fun i _ =>
        elr i (hdc i))
    · exact c6A
  obtain ⟨MH, hMH⟩ := hHc.exists_bound_of_continuous hH.continuous
  have r9r : ∀ y, |H y| ≤ MH := fun y => by
    simpa only [Real.norm_eq_abs] using hMH y
  have hMH0 : 0 ≤ MH := le_trans (abs_nonneg (H (0, 0))) (r9r (0, 0))
  let A : Fin n → Fin n → ℝ := fun i j =>
    Classical.choose ((cFD i j).exists_bound_of_continuous
      (aCM i j).continuous)
  have hA : ∀ i j y, |C.principal i j y| ≤ A i j := by
    intro i j y
    exact (Classical.choose_spec ((cFD i j).exists_bound_of_continuous
      (aCM i j).continuous)) y
  let D : Fin n → ℝ := fun i =>
    Classical.choose ((hdc i).exists_bound_of_continuous (hd i).continuous)
  have hD : ∀ i y, |d i y| ≤ D i := by
    intro i y
    exact (Classical.choose_spec ((hdc i).exists_bound_of_continuous
      (hd i).continuous)) y
  have hD0 : ∀ i, 0 ≤ D i := fun i =>
    le_trans (abs_nonneg (d i (0, 0))) (hD i (0, 0))
  have r9s : ∀ i j, ∃ K : ℝ≥0, LipschitzWith K (C.principal i j) := by
    intro i j
    exact ContDiff.lipschitzWith_of_hasCompactSupport
      (cFD i j) (aCM i j) (by simp)
  let L : Fin n → Fin n → ℝ≥0 := fun i j => Classical.choose (r9s i j)
  have hL : ∀ i j, LipschitzWith (L i j) (C.principal i j) := by
    intro i j
    exact Classical.choose_spec (r9s i j)
  let I : ℝ := ∫ y : l9 n, |ρ y|
  let Mi : Fin n → ℝ := fun i => |D i| * |Mu| * I
  let S : ℝ := ∑ i, (∑ j, ((L i j : ℝ) * |Mu| *
      ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
        ‖ajA j‖ * I)) + Mi i)
  let B : ℝ := 1 + |Mu| + |Mu| * I + |MH| * |Mu| * I + 2 * S
  have hnonneg : 0 ≤ S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro i hi
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro j hj
      positivity
    · dsimp [Mi]
      positivity
  refine ⟨B, by dsimp [B]; positivity, ?_, ?_, ?_⟩
  · intro r hr z
    have h := nz8 hρ hρc hu i9L hr z
    dsimp [aBP]
    have hm : 0 ≤ ∫ y : l9 n, |ρ y| :=
      integral_nonneg (fun y : l9 n => abs_nonneg (ρ y))
    have afGb : |Mu| = Mu := abs_of_nonneg i9M
    have hB0 : 0 ≤ B - Mu * ∫ y, |ρ y| := by
      rw [show (∫ y : l9 n, |ρ y|) = I by rfl]
      change 0 ≤ (1 + |Mu| + |Mu| * I + |MH| * |Mu| * I + 2 * S) - Mu * I
      rw [abs_of_nonneg i9M]
      have hI : 0 ≤ I := by dsimp [I]; positivity
      have hprod : 0 ≤ |MH| * Mu * I := by positivity
      have nz9 : 0 ≤ Mu * I := by positivity
      have hbase : 0 ≤ 1 + Mu := by positivity
      nlinarith [hnonneg, hI, hprod, nz9, hbase]
    exact h.trans (le_of_sub_nonneg hB0)
  · intro r hr z
    have hHU : Qr (fun y => H y * u y) := hH.continuous.mul hu
    have h := nz8 hρ hρc hHU
      (M := |MH| * |Mu|) (fun y => by
        simpa only [Pi.mul_apply, abs_mul, abs_of_nonneg hMH0, abs_of_nonneg i9M] using
          mul_le_mul (r9r y) (i9L y) (abs_nonneg _) (by positivity)) hr z
    dsimp [nz6]
    have hB0 : 0 ≤ B - (|MH| * |Mu|) * ∫ y, |ρ y| := by
      rw [show (∫ y : l9 n, |ρ y|) = I by rfl]
      have hm : 0 ≤ ∫ y : l9 n, |ρ y| :=
        integral_nonneg (fun y : l9 n => abs_nonneg (ρ y))
      change 0 ≤ (1 + |Mu| + |Mu| * I + |MH| * |Mu| * I + 2 * S) - (|MH| * |Mu|) * I
      have hI : 0 ≤ I := by dsimp [I]; positivity
      have hprod : 0 ≤ |MH| * |Mu| * I := by positivity
      have nz9 : 0 ≤ |Mu| * I := by positivity
      have hbase : 0 ≤ 1 + |Mu| := by positivity
      nlinarith [hnonneg, hI, hprod, nz9, hbase]
    exact h.trans (le_of_sub_nonneg hB0)
  · intro r hr i z
    have hκ : Qe ℝ 1 (aqB ρ r) :=
      contDiff_const.mul (hρ.comp (contDiff_id.const_smul r⁻¹))
    have hκc : Qb (aqB ρ r) :=
      (hρc.comp_homeomorph
        (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))).mul_left
    have hcomm (j : Fin n) :
        |C.principal i j z * wW j (aBP u ρ r) z -
          asz (fun y => wW j (aqB ρ r) y)
            (fun w => C.principal i j w * u w) z +
          asz (aqB ρ r)
            (fun w => wW j (C.principal i j) w * u w) z| ≤
          (L i j : ℝ) * |Mu| *
            ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
              ‖ajA j‖ * ∫ y, |ρ y|) := by
      have cfr : Qe ℝ 1 (C.principal i j) := by
        exact (aCM i j).of_le (by simp)
      have hh := ad3b volume
        (hL i j) cfr
          hu i9L hρ hρc hr
        (ajA j) z
      have hconv : aBP u ρ r =
          aqB ρ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
        exact gij _ _
      rw [hconv]
      rw [show wW j
          (aqB ρ r ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z =
          ((fun y => fderiv ℝ (aqB ρ r) y
            (ajA j)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z by
          exact nAa volume hu hκ hκc z
            (ajA j)]
      rw [gij, gij]
      rw [nAa volume hu hκ hκc] at hh
      simpa only [wW, abs_of_nonneg i9M] using hh
    have ad3c : Qr (fun y => d i y * u y) := (hd i).continuous.mul hu
    have hdi := nz8 hρ hρc ad3c
      (M := |D i| * |Mu|) (fun y => by
        simpa only [abs_mul, abs_of_nonneg (hD0 i), abs_of_nonneg i9M] using
          mul_le_mul (hD i y) (i9L y) (abs_nonneg _) (hD0 i)) hr z
    dsimp [nz7]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => hcomm j)
    have hrow :
        (∑ j, ((L i j : ℝ) * |Mu| *
          ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
            ‖ajA j‖ * I)) + Mi i) ≤ S := by
      dsimp [S]
      let R : Fin n → ℝ := fun k =>
        (∑ j, ((L k j : ℝ) * |Mu| *
          ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
            ‖ajA j‖ * I)) + Mi k)
      have hR : R i ≤ ∑ k, R k := by
        change R i ≤ ∑ k, R k
        exact Finset.single_le_sum (fun k hk => by
          dsimp [R]
          positivity) (Finset.mem_univ i)
      simpa [R] using hR
    have ad3d :
        |∑ j, (C.principal i j z * wW j
          (aBP u ρ r) z - asz
          (fun y => wW j (aqB ρ r) y)
          (fun w => C.principal i j w * u w) z + asz
          (aqB ρ r) (fun w => wW j (C.principal i j) w * u w) z)| ≤ S := by
      calc
        |∑ j, (C.principal i j z * wW j
            (aBP u ρ r) z - asz
            (fun y => wW j (aqB ρ r) y)
            (fun w => C.principal i j w * u w) z + asz
            (aqB ρ r) (fun w => wW j (C.principal i j) w * u w) z)| ≤
            ∑ j, |C.principal i j z * wW j
              (aBP u ρ r) z - asz
              (fun y => wW j (aqB ρ r) y)
              (fun w => C.principal i j w * u w) z + asz
              (aqB ρ r) (fun w => wW j (C.principal i j) w * u w) z| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ((L i j : ℝ) * |Mu| *
            ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
              ‖ajA j‖ * I)) := hs
        _ ≤ (∑ j, ((L i j : ℝ) * |Mu| *
            ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
              ‖ajA j‖ * I)) + Mi i) :=
          le_add_of_nonneg_right (by positivity)
        _ ≤ S := hrow
    have dAk :
        |asz (aqB ρ r)
          (fun w => d i w * u w) z| ≤ Mi i := by
      simpa [Mi, I] using hdi
    calc
      |-(∑ j, (C.principal i j z * wW j
          (aBP u ρ r) z - asz
          (fun y => wW j (aqB ρ r) y)
          (fun w => C.principal i j w * u w) z + asz
          (aqB ρ r) (fun w => wW j (C.principal i j) w * u w) z)) +
          -asz (aqB ρ r)
          (fun w => d i w * u w) z| ≤
          |-(∑ j, (C.principal i j z * wW j
            (aBP u ρ r) z - asz
            (fun y => wW j (aqB ρ r) y)
            (fun w => C.principal i j w * u w) z + asz
            (aqB ρ r) (fun w => wW j (C.principal i j) w * u w) z))| +
            |-asz (aqB ρ r)
              (fun w => d i w * u w) z| := abs_add_le _ _
      _ = |∑ j, (C.principal i j z * wW j
            (aBP u ρ r) z - asz
            (fun y => wW j (aqB ρ r) y)
            (fun w => C.principal i j w * u w) z + asz
            (aqB ρ r) (fun w => wW j (C.principal i j) w * u w) z)| +
            |asz (aqB ρ r)
              (fun w => d i w * u w) z| := by rw [abs_neg, abs_neg]
      _ ≤ S + Mi i := add_le_add ad3d dAk
      _ ≤ B := by
        dsimp [B]
        have hMi : 0 ≤ Mi i := by dsimp [Mi]; positivity
        have hbase : 0 ≤ 1 + |Mu| + |Mu| * I + |MH| * |Mu| * I := by positivity
        have hMiS : Mi i ≤ S := by
          have ad3f : 0 ≤ ∑ j, ((L i j : ℝ) * |Mu| *
              ((∫ y, ‖y‖ * |fderiv ℝ ρ y (ajA j)|) +
                ‖ajA j‖ * I)) := by positivity
          exact le_trans (le_add_of_nonneg_left ad3f) hrow
        nlinarith [hnonneg, hMiS]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff ENNReal
namespace Poincare.Analysis.Sobolev.b9A
open Weak Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem jbF {W O : Set E} (hW : IsOpen W) {v : E → ℝ}
    (hv : ∀ x, x ∉ W → v x = 0) :
    (∫ x in W ∩ O, v x) = ∫ x in O, v x := by
  rw [← Measure.restrict_restrict hW.measurableSet]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hv
private theorem jbG {W O : Set E} (hW : IsOpen W)
    {u χ : E → ℝ} (hu : MemLp u 2 (volume.restrict (W ∩ O)))
    (hχ : Qr χ) (hc : Qb χ) (hs : tsupport χ ⊆ W) :
    MemLp (fun x => χ x * u x) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hχ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hm : MemLp (fun x => χ x * u x) 2 (volume.restrict (W ∩ O)) := by
    apply hu.of_le_mul (c := C) (hχ.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ⟨x, rfl⟩) (norm_nonneg _)
  have hext : MemLp (W.indicator (fun x => χ x * u x)) 2 (volume.restrict O) :=
    (memLp_indicator_iff_restrict hW.measurableSet).mpr
    (show MemLp (fun x => χ x * u x) 2 ((volume.restrict O).restrict W) by
      simpa only [Measure.restrict_restrict hW.measurableSet] using hm)
  have heq : W.indicator (fun x => χ x * u x) = fun x => χ x * u x := by
    funext x
    by_cases hx : x ∈ W
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))]
  rwa [heq] at hext
theorem nFT
    {W O : Set E} (hW : IsOpen W)
    {u g χ : E → ℝ} (i : Fin d)
    (hu : MemLp u 2 (volume.restrict (W ∩ O)))
    (hg : MemLp g 2 (volume.restrict (W ∩ O)))
    (hw : aaK i g u (W ∩ O))
    (hχ : Qe ℝ ∞ χ) (hc : Qb χ) (hs : tsupport χ ⊆ W) :
    aaK i
      (fun x => χ x * g x + fderiv ℝ χ x (EuclideanSpace.single i 1) * u x)
      (fun x => χ x * u x) O := by
  intro φ hφ hφc hφs
  let Dχ (x : E) := fderiv ℝ χ x (EuclideanSpace.single i 1)
  let Dφ (x : E) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hDχ : Continuous Dχ := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφ : Continuous Dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have bsI (x : E) (hx : x ∉ W) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
  have nFU (x : E) (hx : x ∉ W) : Dχ x = 0 := by
    dsimp only [Dχ]
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hs ht))]
    simp
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict O
  have fBh : MemLp Dφ 2 (volume.restrict O) :=
    (hDφ.memLp_of_hasCompactSupport (hφc.fderiv_apply ℝ _)).restrict O
  have hχu := jbG hW hu hχ.continuous hc hs
  have hχg := jbG hW hg hχ.continuous hc hs
  have sfR := jbG hW hu hDχ (hc.fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have af3 := hw (fun x => χ x * φ x) (hχ.mul hφ) hc.mul_right
    (fun x hx => ⟨hs (tsupport_mul_subset_left hx), hφs (tsupport_mul_subset_right hx)⟩)
  have hleft : (∫ x in W ∩ O, u x *
      fderiv ℝ (fun y => χ y * φ y) x (EuclideanSpace.single i 1)) =
      ∫ x in W ∩ O, χ x * u x * Dφ x + Dχ x * u x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      dsimp only [Dχ, Dφ]
      ring
  have hright : (∫ x in W ∩ O, g x * (χ x * φ x)) =
      ∫ x in W ∩ O, χ x * g x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  rw [hleft, hright] at af3
  have aexd : (∫ x in W ∩ O, χ x * u x * Dφ x + Dχ x * u x * φ x) =
      ∫ x in O, χ x * u x * Dφ x + Dχ x * u x * φ x :=
    jbF hW (fun x hx => by rw [bsI x hx, nFU x hx]; ring)
  have aexe : (∫ x in W ∩ O, χ x * g x * φ x) =
      ∫ x in O, χ x * g x * φ x :=
    jbF hW (fun x hx => by rw [bsI x hx]; ring)
  rw [aexd, aexe] at af3
  have mlz := integral_add (hχu.integrable_mul fBh) (sfR.integrable_mul bgL)
  have mlA := integral_add (hχg.integrable_mul bgL) (sfR.integrable_mul bgL)
  simp only [Pi.mul_apply] at mlz mlA
  rw [mlz] at af3
  change (∫ x in O, χ x * u x * Dφ x) =
    -(∫ x in O, (χ x * g x + Dχ x * u x) * φ x)
  simp_rw [add_mul]
  rw [mlA]
  linarith
theorem cfe
    (k : ℕ) {O W : Set E} (hO : IsOpen O) (hW : IsOpen W)
    {u χ : E → ℝ} (hu : ac4 k 2 u (W ∩ O))
    (hχ : Qe ℝ ∞ χ) (hc : Qb χ) (hs : tsupport χ ⊆ W) :
    ac4 k 2 (fun x => χ x * u x) O := by
  induction k generalizing u χ with
  | zero => exact jbG hW hu hχ.continuous hc hs
  | succ k ih =>
    apply i90 hO (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (g := fun i x => χ x * afg 2 i u (W ∩ O) x +
        fderiv ℝ χ x (EuclideanSpace.single i 1) * u x)
      (jbG hW hu.memLp hχ.continuous hc hs)
    · intro i
      have hDχ : Qe ℝ ∞ (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1)) :=
        (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact ac4.add (by norm_num) hO
        (ih (hu.bO8 i) hχ hc hs)
        (ih hu.le_succ hDχ (hc.fderiv_apply ℝ _)
          ((tsupport_fderiv_apply_subset ℝ _).trans hs))
    · intro i
      exact nFT hW i hu.memLp
        (aXW hu.aDZ i)
        (aMo hu.aDZ i) hχ hc hs
theorem hE8
    (k : ℕ) {O : Set E} (hO : IsOpen O) (hOc : Qj (closure O))
    {u a : E → ℝ} (hu : ac4 k 2 u O) (ha : Qe ℝ ∞ a) :
    ac4 k 2 (fun x => a x * u x) O := by
  obtain ⟨χ, hχ, hc, _, hone, _⟩ :=
    aOi.apg.bzR hOc isOpen_univ (subset_univ _)
  have hm := cfe k hO isOpen_univ
    (by simpa only [univ_inter] using hu) (hχ.mul ha) hc.mul_right (subset_univ _)
  apply (bu0 (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO _).mp hm
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp only [hone x (subset_closure hx), one_mul]
end Poincare.Analysis.Sobolev.b9A
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace Poincare.Analysis.Sobolev.dN9
open Weak Poincare.Analysis.Sobolev.Euclidean aOi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem kC4 {φ : E → ℝ} (hφ : Qe ℝ ∞ φ)
    (i j : Fin d) (x : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
  have hd := (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _),
    fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simpa using (hφ.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
private theorem ern {O : Set E} {u pi pj q : E → ℝ}
    (i j : Fin d) (hi : aaK i pi u O)
    (hj : aaK j pj u O) (hq : aaK j q pi O) :
    aaK i q pj O := by
  intro φ hφ hc hs
  let Di : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  let Dj : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single j 1)
  have hDi : Qe ℝ ∞ Di :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDj : Qe ℝ ∞ Dj :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1 := hj Di hDi (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have h2 := hi Dj hDj (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have heq : (∫ x in O, u x * fderiv ℝ Di x (EuclideanSpace.single j 1)) =
      ∫ x in O, u x * fderiv ℝ Dj x (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (u x * ·) (kC4 hφ i j x)
  have h3 := hq φ hφ hc hs
  change (∫ x in O, pj x * Di x) = -(∫ x in O, q x * φ x)
  linarith
private theorem cqt {O : Set E} (hO : IsOpen O)
    (hOc : Qj (closure O)) {a v : E → ℝ} (ha : Qr a)
    (hv : MemLp v 2 (volume.restrict O)) :
    MemLp (fun x => a x * v x) 2 (volume.restrict O) := by
  obtain ⟨C, hC⟩ := hOc.exists_bound_of_continuousOn ha.continuousOn
  apply hv.of_le_mul (c := C) (ha.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
private theorem sfn {ι : Type*} (s : Finset ι) {O : Set E}
    {v q : ι → E → ℝ} (i : Fin d)
    (hv : ∀ j ∈ s, MemLp (v j) 2 (volume.restrict O))
    (hq : ∀ j ∈ s, MemLp (q j) 2 (volume.restrict O))
    (hw : ∀ j ∈ s, aaK i (q j) (v j) O) :
    aaK i (fun x => ∑ j ∈ s, q j x) (fun x => ∑ j ∈ s, v j x) O := by
  intro φ hφ hc hs
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
  have cOC : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict O) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).restrict O
  simp_rw [Finset.sum_mul]
  have sfo := integral_finsetSum s (fun j hj => (hv j hj).integrable_mul cOC)
  have eYe := integral_finsetSum s (fun j hj => (hq j hj).integrable_mul bgL)
  simp only [Pi.mul_apply] at sfo eYe
  rw [sfo, eYe, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj => hw j hj φ hφ hc hs
private theorem gmG {O : Set E} {v w q r : E → ℝ} (i : Fin d)
    (hv : MemLp v 2 (volume.restrict O)) (hw : MemLp w 2 (volume.restrict O))
    (hq : MemLp q 2 (volume.restrict O)) (hr : MemLp r 2 (volume.restrict O))
    (hvq : aaK i q v O) (hwr : aaK i r w O) :
    aaK i (fun x => q x - r x) (fun x => v x - w x) O := by
  intro φ hφ hc hs
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
  have cOC : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict O) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).restrict O
  simp_rw [sub_mul]
  have enG := integral_sub (hv.integrable_mul cOC) (hw.integrable_mul cOC)
  have kvz := integral_sub (hq.integrable_mul bgL) (hr.integrable_mul bgL)
  simp only [Pi.mul_apply] at enG kvz
  rw [enG, kvz, hvq φ hφ hc hs, hwr φ hφ hc hs]
  ring
private theorem aev8 [NeZero d]
    (B : apg d univ) {O : Set E} (hO : IsOpen O)
    (hOc : Qj (closure O)) {p : Fin d → E → ℝ}
    (hp : ∀ j, MemLp (p j) 2 (volume.restrict O)) (k i : Fin d)
    (hw : ∀ j, ∃ q, MemLp q 2 (volume.restrict O) ∧ aaK k q (p j) O) :
    ∃ q, MemLp q 2 (volume.restrict O) ∧
      aaK k q (fun x => ∑ j, B.a x i j * p j x) O := by
  choose q hq hwq using hw
  let r (j : Fin d) (x : E) := B.a x i j * q j x +
    fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single k 1) * p j x
  have hr (j : Fin d) : MemLp (r j) 2 (volume.restrict O) :=
    (cqt hO hOc (B.cYn i j) (hq j)).add
      (cqt hO hOc
        (((B.bxB i j).continuous_fderiv (by simp)).clm_apply continuous_const) (hp j))
  refine ⟨fun x => ∑ j, r j x, memLp_finsetSum _ (fun j _ => hr j), ?_⟩
  apply sfn Finset.univ k
    (fun j _ => cqt hO hOc (B.cYn i j) (hp j))
    (fun j _ => hr j)
  intro j _
  exact (hwq j).bVZ hO (B.bxB i j)
    ((hp j).locallyIntegrable (by norm_num)) ((hq j).locallyIntegrable (by norm_num))
private theorem aev9 [NeZero d] {O : Set E}
    {F : Fin d → E → ℝ} {f : E → ℝ}
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O))
    (ht : ∀ i : Fin d, i ≠ 0 →
      ∃ r, MemLp r 2 (volume.restrict O) ∧ aaK i r (F i) O)
    (heq : ∀ φ : E → ℝ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        ∫ x in O, f x * φ x) :
    ∃ r, MemLp r 2 (volume.restrict O) ∧ aaK 0 r (F 0) O := by
  classical
  have hex (i : Fin d) : ∃ r, MemLp r 2 (volume.restrict O) ∧
      (i ≠ 0 → aaK i r (F i) O) := by
    by_cases hi : i = 0
    · exact ⟨0, MemLp.zero, fun h => (h hi).elim⟩
    · obtain ⟨r, hr, hw⟩ := ht i hi
      exact ⟨r, hr, fun _ => hw⟩
  choose r hr hwr using hex
  let s : Finset (Fin d) := Finset.univ.erase 0
  let R : E → ℝ := fun x => -f x - ∑ i ∈ s, r i x
  have sfp : MemLp (fun x => ∑ i ∈ s, r i x) 2 (volume.restrict O) :=
    memLp_finsetSum _ (fun i _ => hr i)
  refine ⟨R, hf.neg.sub sfp, ?_⟩
  intro φ hφ hc hs
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict O
  have cOC (i : Fin d) : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict O) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)).restrict O
  have hmain := heq φ hφ hc hs
  have jj1 := integral_finsetSum Finset.univ (fun i _ => (hF i).integrable_mul (cOC i))
  simp only [Pi.mul_apply] at jj1
  rw [jj1, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin d))] at hmain
  have aks : (∑ i ∈ s, ∫ x in O, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∑ i ∈ s, ∫ x in O, r i x * φ x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact hwr i (Finset.ne_of_mem_erase hi) φ hφ hc hs
  change (∑ i ∈ s, ∫ x in O, F i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
    (∫ x in O, F 0 x * fderiv ℝ φ x (EuclideanSpace.single 0 1)) = _ at hmain
  rw [aks] at hmain
  have hR : (∫ x in O, R x * φ x) = -(∫ x in O, f x * φ x) -
      ∑ i ∈ s, ∫ x in O, r i x * φ x := by
    have hsub := integral_sub (hf.neg.integrable_mul bgL) (sfp.integrable_mul bgL)
    have hsum := integral_finsetSum s (fun i _ => (hr i).integrable_mul bgL)
    simp only [Pi.mul_apply, Pi.neg_apply] at hsub hsum
    dsimp only [R]
    simp_rw [sub_mul]
    rw [hsub]
    simp_rw [neg_mul, Finset.sum_mul]
    rw [integral_neg, hsum]
  rw [hR]
  linarith
private theorem sfq [NeZero d]
    (B : apg d univ) (x : E) : 0 < B.a x 0 0 := by
  have h := B.coercive x (mem_univ x) (EuclideanSpace.single 0 1)
  have hbound : B.lam ≤ B.a x 0 0 := by
    simpa [bEH, Matrix.mulVec, dotProduct, EuclideanSpace.inner_single_left] using h
  exact B.cOD.trans_le hbound
theorem hE5 [NeZero d]
    (B : apg d univ) {O : Set E} (hO : IsOpen O)
    (hOc : Qj (closure O)) {u f : E → ℝ} {p : Fin d → E → ℝ}
    (hu : MemLp u 2 (volume.restrict O)) (hf : MemLp f 2 (volume.restrict O))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (p i) u O)
    (aks : ∀ k : Fin d, k ≠ 0 → ∀ i : Fin d,
      ∃ q : E → ℝ, MemLp q 2 (volume.restrict O) ∧ aaK k q (p i) O)
    (heq : ∀ φ : E → ℝ, Qe ℝ ∞ φ → Qb φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, B.a x i j * p j x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ac4 2 2 u O := by
  classical
  have abZ (i : Fin d) (hi : i ≠ 0) : awB 2 (p i) O := by
    refine ⟨hp i, fun k => ?_⟩
    by_cases hk : k = 0
    · subst k
      obtain ⟨q, hq, hwq⟩ := aks i hi 0
      exact ⟨q, hq, ern 0 i (hw 0) (hw i) hwq⟩
    · exact aks k hk i
  let F (i : Fin d) (x : E) := ∑ j, B.a x i j * p j x
  have hF (i : Fin d) : MemLp (F i) 2 (volume.restrict O) :=
    memLp_finsetSum _ (fun j _ => cqt hO hOc (B.cYn i j) (hp j))
  obtain ⟨r0, hr0, hw0⟩ := aev9 hF hf
    (fun i hi => aev8 B hO hOc hp i i (aks i hi))
    (fun φ hφ hc hs => by simpa only [F, Finset.sum_mul] using heq φ hφ hc hs)
  have hex (j : Fin d) : ∃ q, MemLp q 2 (volume.restrict O) ∧
      (j ≠ 0 → aaK 0 q (p j) O) := by
    by_cases hj : j = 0
    · exact ⟨0, MemLp.zero, fun h => (h hj).elim⟩
    · obtain ⟨q, hq, hwq⟩ := (abZ j hj).2 0
      exact ⟨q, hq, fun _ => hwq⟩
  choose q hq hwq using hex
  let s : Finset (Fin d) := Finset.univ.erase 0
  let T : E → ℝ := fun x => ∑ j ∈ s, B.a x 0 j * p j x
  let r (j : Fin d) (x : E) := B.a x 0 j * q j x +
    fderiv ℝ (fun y => B.a y 0 j) x (EuclideanSpace.single 0 1) * p j x
  let rT : E → ℝ := fun x => ∑ j ∈ s, r j x
  have hT : MemLp T 2 (volume.restrict O) :=
    memLp_finsetSum _ (fun j _ => cqt hO hOc (B.cYn 0 j) (hp j))
  have hr (j : Fin d) : MemLp (r j) 2 (volume.restrict O) :=
    (cqt hO hOc (B.cYn 0 j) (hq j)).add
      (cqt hO hOc
        (((B.bxB 0 j).continuous_fderiv (by simp)).clm_apply continuous_const) (hp j))
  have hrT : MemLp rT 2 (volume.restrict O) := memLp_finsetSum _ (fun j _ => hr j)
  have hwT : aaK 0 rT T O := by
    apply sfn s 0
      (fun j _ => cqt hO hOc (B.cYn 0 j) (hp j)) (fun j _ => hr j)
    intro j hj
    exact (hwq j (Finset.ne_of_mem_erase hj)).bVZ hO (B.bxB 0 j)
      ((hp j).locallyIntegrable (by norm_num)) ((hq j).locallyIntegrable (by norm_num))
  have aqO := gmG 0 (hF 0) hT hr0 hrT hw0 hwT
  have hFT : (fun x => F 0 x - T x) = fun x => B.a x 0 0 * p 0 x := by
    funext x
    dsimp only [F, T, s]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin d))]
    ring
  rw [hFT] at aqO
  let a : E → ℝ := fun x => (B.a x 0 0)⁻¹
  have ha : Qe ℝ ∞ a := (B.bxB 0 0).inv (fun x => (sfq B x).ne')
  have hval : MemLp (fun x => B.a x 0 0 * p 0 x) 2 (volume.restrict O) :=
    cqt hO hOc (B.cYn 0 0) (hp 0)
  have hdiff : MemLp (fun x => r0 x - rT x) 2 (volume.restrict O) := hr0.sub hrT
  let q0 : E → ℝ := fun x => a x * (r0 x - rT x) +
    fderiv ℝ a x (EuclideanSpace.single 0 1) * (B.a x 0 0 * p 0 x)
  have hq0 : MemLp q0 2 (volume.restrict O) :=
    (cqt hO hOc ha.continuous hdiff).add
      (cqt hO hOc ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) hval)
  have hwq0 : aaK 0 q0 (p 0) O := by
    have hv := aqO.bVZ hO ha
      (hval.locallyIntegrable (by norm_num)) (hdiff.locallyIntegrable (by norm_num))
    have aewb : (fun x => a x * (B.a x 0 0 * p 0 x)) = p 0 := by
      funext x
      dsimp only [a]
      rw [← mul_assoc, inv_mul_cancel₀ (sfq B x).ne', one_mul]
    rw [aewb] at hv
    exact hv
  apply i90 hO (by norm_num : (1 : ℝ≥0∞) ≤ 2) hu (g := p)
  · intro i
    apply ac4.cOY.mpr
    by_cases hi : i = 0
    · subst i
      refine ⟨hp 0, fun k => ?_⟩
      by_cases hk : k = 0
      · subst k
        exact ⟨q0, hq0, hwq0⟩
      · exact aks k hk 0
    · exact abZ i hi
  · exact hw
end Poincare.Analysis.Sobolev.dN9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak dM7
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def acT (d : ℕ) [NeZero d] : Set (Qa ℝ (Fin d)) :=
  {x | 0 < x 0}
theorem ayw : IsOpen (acT d) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) 0)
theorem aewt (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    MeasurePreserving (fun x : E => x + h • EuclideanSpace.single k 1)
      (volume.restrict (acT d)) (volume.restrict (acT d)) := by
  have hpre : (fun x : E => x + h • EuclideanSpace.single k 1) ⁻¹' acT d =
      acT d := by
    ext x
    simp [acT, PiLp.add_apply, PiLp.smul_apply, hk.symm]
  have hm := (measurePreserving_add_right (volume : Measure E)
    (h • EuclideanSpace.single k 1)).restrict_preimage ayw.measurableSet
  rw [hpre] at hm
  exact hm
omit [NeZero d] in
private theorem jWK {u : E → ℝ} (hu : Qe ℝ (⊤ : ℕ∞) u)
    (k : Fin d) (h : ℝ) (x : E) :
    fderiv ℝ (translate k h u) x = fderiv ℝ u (x + h • EuclideanSpace.single k 1) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (h • EuclideanSpace.single k (1 : ℝ))
  have hf := ((hu.differentiable (by simp) _).hasFDerivAt.comp x ht).fderiv
  simp only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] at hf
  convert! hf using 1
omit [NeZero d] in
private theorem aewu {O : Set E} (hO : IsOpen O)
    {u : E → ℝ} {g : Fin d → E → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict O))
    (φ : ℕ → E → ℝ) (hφ : ∀ j, Qe ℝ (⊤ : ℕ∞) (φ j))
    (hc : ∀ j, Qb (φ j)) (hs : ∀ j, tsupport (φ j) ⊆ O)
    (hv : Tendsto (fun j => eLpNorm (fun x => φ j x - u x) 2 (volume.restrict O))
      atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun j => eLpNorm
      (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - g i x)
        2 (volume.restrict O)) atTop (𝓝 0)) : aLR 2 u O := by
  have hw (i : Fin d) : aaK i (g i) u O := by
    apply aaK.nD3 hO (p := 2) (by norm_num)
      (by simpa using hu) (by simpa using hg i)
      (ψ := φ) (gψ := fun j x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1))
    · intro j
      exact aaK.of_contDiff hO ((hφ j).of_le (by norm_cast))
    · intro j
      convert! (((hφ j).continuous.memLp_of_hasCompactSupport (hc j)).restrict O).sub hu using 1
      norm_num
    · simpa using hv
    · intro j
      have hc' := (hc j).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))
      have hd' : Qr (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1)) :=
        ((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const
      convert! ((hd'.memLp_of_hasCompactSupport hc').restrict O).sub (hg i) using 1
      norm_num
    · simpa using hd i
  let w : aLN 2 u O :=
    { memLp := hu
      ak8 := fun x => WithLp.toLp 2 (fun i => g i x)
      aJC := hg
      aWg := hw }
  exact ⟨w.aDZ, w, φ, hφ, hc, hs, hv, hd⟩
theorem aewv {u : E → ℝ} (hu : aLR 2 u (acT d))
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    aLR 2 (translate k h u) (acT d) := by
  rcases hu with ⟨_, w, φ, hφ, hc, hs, hv, hd⟩
  let τ : E ≃ₜ E := Homeomorph.addRight (h • EuclideanSpace.single k 1)
  have hmp := aewt k hk h
  have hm (j : ℕ) : MemLp (φ j) 2 (volume.restrict (acT d)) :=
    ((hφ j).continuous.memLp_of_hasCompactSupport (hc j)).restrict _
  apply aewu ayw
    (w.memLp.comp_measurePreserving hmp)
    (fun i => (w.aJC i).comp_measurePreserving hmp)
    (fun j => translate k h (φ j))
  · intro j
    exact (hφ j).comp (contDiff_id.add contDiff_const)
  · intro j
    exact (hc j).comp_homeomorph τ
  · intro j x hx
    have aJB : τ x ∈ tsupport (φ j) :=
      (tsupport_comp_subset_preimage (φ j) τ.continuous) hx
    have hpos := hs j aJB
    simpa [acT, τ, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hk, hk.symm] using hpos
  · have heq (j : ℕ) :
        eLpNorm (fun x => translate k h (φ j) x - translate k h u x) 2
          (volume.restrict (acT d)) =
        eLpNorm (fun x => φ j x - u x) 2 (volume.restrict (acT d)) := by
      have ha : AEStronglyMeasurable (fun x => φ j x - u x)
          (volume.restrict (acT d)) := by
        convert! ((hm j).sub w.memLp).aestronglyMeasurable using 1
      simpa only [translate, Function.comp_def] using
        eLpNorm_comp_measurePreserving (p := 2) ha hmp
    convert! hv using 1
    exact funext heq
  · intro i
    have heq (j : ℕ) : eLpNorm
        (fun x => fderiv ℝ (translate k h (φ j)) x (EuclideanSpace.single i 1) -
          w.ak8 (x + h • EuclideanSpace.single k 1) i) 2
          (volume.restrict (acT d)) =
        eLpNorm (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - w.ak8 x i)
          2 (volume.restrict (acT d)) := by
      simp only [jWK (hφ j)]
      have ha : AEStronglyMeasurable
          (fun x => fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - w.ak8 x i)
          (volume.restrict (acT d)) :=
        ((((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).sub
          (w.aJC i).aestronglyMeasurable
      simpa only [Function.comp_def] using eLpNorm_comp_measurePreserving (p := 2) ha hmp
    convert! hd i using 1
    exact funext heq
theorem kC6 {u : E → ℝ} (hu : aLR 2 u (acT d))
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    aLR 2 (oI k h u) (acT d) := by
  have hm := ((aewv hu k hk h).sub hu).smul h⁻¹
  by_cases hh : h = 0
  · convert! hm using 1
    funext x
    simp [hh, oI]
  · convert hm using 1
    funext x
    rw [a3Y k hh]
    simp only [translate]
    ring
omit [NeZero d] in
private theorem sfA {F : Type*} [Qi F]
    {a : E → F} (ha : Qr a) (hc : Qb a) :
    ∃ C ≥ 0, ∀ x, ‖a x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩
private theorem nFM {X : Type*} [Qn X]
    {μ : Measure X} {a : X → ℝ} {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C)
    {v : ℕ → X → ℝ} (hv : Tendsto (fun j => eLpNorm (v j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => a x * v j x) 2 μ) atTop (𝓝 0) := by
  have hb (j : ℕ) : eLpNorm (fun x => a x * v j x) 2 μ ≤
      ENNReal.ofReal C * eLpNorm (v j) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    exact Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => bot_le) hb
  simpa using ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)
omit [NeZero d] in
theorem fGP {O : Set E} (hO : IsOpen O) {u η : E → ℝ}
    (hu : aLR 2 u O) (hη : Qe ℝ (⊤ : ℕ∞) η) (hc : Qb η) :
    aLR 2 (fun x => η x * u x) O := by
  rcases hu with ⟨_, w, φ, hφ, hφc, hφs, hv, hd⟩
  obtain ⟨C₀, hC₀, hCη⟩ := sfA hη.continuous hc
  obtain ⟨C₁, hC₁, sfB⟩ := sfA
    (hη.continuous_fderiv (by simp)) (hc.fderiv ℝ)
  let w' := w.dmD (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO hη hC₀ hC₁
    (by simpa only [Real.norm_eq_abs] using hCη) sfB
  refine ⟨w'.aDZ, w', fun j x => η x * φ j x, fun j => hη.mul (hφ j),
    fun j => (hφc j).mul_left, fun j => (tsupport_mul_subset_right).trans (hφs j), ?_, ?_⟩
  · have hlim := nFM hCη hv
    convert hlim using 1
    ext j
    congr 1
    funext x
    ring
  · intro i
    let a : E → ℝ := fun x => fderiv ℝ η x (EuclideanSpace.single i 1)
    have hCa (x : E) : ‖a x‖ ≤ C₁ := by
      have hop : ‖a x‖ ≤ ‖fderiv ℝ η x‖ := by
        simpa [a] using (fderiv ℝ η x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      exact hop.trans (sfB x)
    have ha : Continuous a := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
    have nFG := nFM hCη (hd i)
    have ipp := nFM hCa hv
    have hb (j : ℕ) : eLpNorm
        (fun x => fderiv ℝ (fun y => η y * φ j y) x (EuclideanSpace.single i 1) -
          w'.ak8 x i) 2 (volume.restrict O) ≤
        eLpNorm (fun x => η x *
          (fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - w.ak8 x i)) 2 (volume.restrict O) +
        eLpNorm (fun x => a x * (φ j x - u x)) 2 (volume.restrict O) := by
      have heq : (fun x => fderiv ℝ (fun y => η y * φ j y) x (EuclideanSpace.single i 1) -
          w'.ak8 x i) = fun x =>
          η x * (fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - w.ak8 x i) +
            a x * (φ j x - u x) := by
        funext x
        have hmul : fderiv ℝ (fun y => η y * φ j y) x =
            η x • fderiv ℝ (φ j) x + φ j x • fderiv ℝ η x := by
          convert! fderiv_mul (hη.differentiable (by simp) x)
            ((hφ j).differentiable (by simp) x) using 1
        rw [hmul]
        simp [w', aLN.dmD, a]
        ring
      rw [heq]
      apply eLpNorm_add_le _ _ (by norm_num)
      · exact hη.continuous.aestronglyMeasurable.mul
          ((((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
            (w.aJC i).aestronglyMeasurable)
      · exact ha.aestronglyMeasurable.mul
          ((hφ j).continuous.aestronglyMeasurable.sub w.memLp.aestronglyMeasurable)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ => bot_le) hb
    simpa using nFG.add ipp
theorem aewi {u η : E → ℝ}
    (hu : aLR 2 u (acT d))
    (hη : Qe ℝ (⊤ : ℕ∞) η) (hc : Qb η)
    (k : Fin d) (hk : k ≠ 0) (h : ℝ) :
    aLR 2 (bsE k h η u) (acT d) := by
  apply kC6 (k := k) (hk := hk) (h := -h)
  apply fGP ayw (kC6 hu k hk h) (hη.pow 2)
  simpa only [pow_two, Pi.mul_def] using hc.mul_right (f' := η)
end Poincare.Analysis.Sobolev.aPG
end
end
section
noncomputable section
open Set Filter Topology
namespace Poincare.Alexandrov
private theorem sA5
    {f : ℝ → ℝ} {a : ℝ} (hf : Qu f a 0) (ha : 0 < a) (h0 : f 0 = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have hslope := hf.tendsto_slope_zero_right.eventually_const_lt ha
  filter_upwards [hslope, self_mem_nhdsWithin] with t ht htpos
  have hmul : 0 < t⁻¹ * f t := by simpa only [zero_add, h0, sub_zero, smul_eq_mul] using ht
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp hmul
theorem bsn.nPl
    {X : Type*} [MetricSpace X] (hX : bsn X)
    {p y q : X} (hpy : p ≠ y) (hqy : q ≠ y)
    (γ : ℝ → X) (hγ0 : γ 0 = y) (hγ1 : γ 1 = q)
    (c7q : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist y q)
    {c : ℝ} (hc : 0 ≤ c)
    (hangle : c < -Real.cos (aLG (dist y p) (dist y q) (dist p q))) :
    ∀ s : ℝ, 0 < s → ∃ z : X,
      dist y z < s ∧ c * dist y z < dist p z - dist p y := by
  let a := dist p y
  let ell := dist y q
  let d := dist p q
  have ha : 0 < a := dist_pos.mpr hpy
  have hell : 0 < ell := dist_pos.mpr hqy.symm
  have sA6 : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have nPy : 0 < Real.sinh ell := Real.sinh_pos_iff.mpr hell
  have hden : 0 < Real.sinh a * Real.sinh ell := mul_pos sA6 nPy
  rw [dist_comm y p] at hangle
  change c < -Real.cos (aLG a ell d) at hangle
  have adp : |a - ell| ≤ d := by
    simpa only [a, ell, d, dist_comm q y] using abs_dist_sub_le p q y
  rw [g7m ha hell dist_nonneg adp (dist_triangle p y q),
    ← neg_div, lt_div_iff₀ hden] at hangle
  have jfE : 0 < ell * (Real.cosh d - Real.cosh a * Real.cosh ell -
      c * Real.sinh a * Real.sinh ell) := by
    apply mul_pos hell
    nlinarith only [hangle]
  let F : ℝ → ℝ := fun t =>
    Real.cosh a * Real.sinh ((1 - t) * ell) + Real.cosh d * Real.sinh (t * ell) -
      Real.cosh (a + c * t * ell) * Real.sinh ell
  have hF0 : F 0 = 0 := by simp [F]
  have bxg : Qu F
      (ell * (Real.cosh d - Real.cosh a * Real.cosh ell -
        c * Real.sinh a * Real.sinh ell)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const ell).sinh.const_mul
      (Real.cosh a)
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const ell).sinh.const_mul (Real.cosh d)
    have h3 := ((((hasDerivAt_id (0 : ℝ)).const_mul c).mul_const ell).const_add a).cosh.mul_const
      (Real.sinh ell)
    convert! (h1.add h2).sub h3 using 1
    simp only [id_eq, sub_zero, one_mul, neg_one_mul, zero_mul, mul_zero, Real.cosh_zero,
      mul_one, add_zero]
    ring
  have bxp := sA5 bxg jfE hF0
  intro s hs
  have cQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min 1 (s / ell) :=
    (eventually_lt_nhds (lt_min zero_lt_one (div_pos hs hell))).filter_mono
      nhdsWithin_le_nhds
  have mo : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htF, ht0, e9c⟩ :=
    (bxp.and (mo.and cQ)).exists
  have ht1 : t < 1 := lt_of_lt_of_le e9c (min_le_left _ _)
  have hts : t * ell < s :=
    (lt_div_iff₀ hell).mp (lt_of_lt_of_le e9c (min_le_right _ _))
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hyz : dist y (γ t) = t * ell := by
    have h := c7q 0 ⟨le_rfl, zero_le_one⟩ t htI
    simpa only [hγ0, zero_sub, abs_neg, abs_of_pos ht0] using h
  have hzq : dist (γ t) q = (1 - t) * ell := by
    have h := c7q t htI 1 ⟨zero_le_one, le_rfl⟩
    simpa only [hγ1, abs_of_neg (sub_neg.mpr ht1), neg_sub] using h
  have sA7 : 0 < dist y (γ t) := by rw [hyz]; positivity
  have sA8 : 0 < dist (γ t) q := by rw [hzq]; positivity
  have aAb : dist y q = dist y (γ t) + dist (γ t) q := by
    rw [hyz, hzq]
    change ell = t * ell + (1 - t) * ell
    ring
  have ahd := hX.nPx (p := p) sA7 sA8 aAb
  rw [hyz, hzq] at ahd
  have sA9 : Real.cosh (a + c * t * ell) < Real.cosh (dist p (γ t)) := by
    apply (mul_lt_mul_iff_left₀ nPy).mp
    dsimp [F] at htF
    nlinarith only [htF, ahd]
  have dMo : a + c * t * ell < dist p (γ t) := by
    have h := Real.cosh_lt_cosh.mp sA9
    simpa only [abs_of_nonneg (show 0 ≤ a + c * t * ell by positivity),
      abs_of_nonneg dist_nonneg] using h
  refine ⟨γ t, ?_, ?_⟩
  · rw [hyz]
    exact hts
  · rw [hyz]
    dsimp [a] at dMo
    linarith
end Poincare.Alexandrov
end
end
section
namespace Poincare.Alexandrov
theorem bsn.nPw
    {X : Type*} [MetricSpace X] (hX : bsn X)
    {p q r z : X} (hpz : 0 < dist p z) (hpr : 0 < dist p r)
    (aAb : dist p q = dist p z + dist z q) :
    aLG (dist p q) (dist p r) (dist q r) ≤
      aLG (dist p z) (dist p r) (dist z r) := by
  by_cases hzq : z = q
  · subst z
    exact le_rfl
  have htail : 0 < dist z q := dist_pos.mpr hzq
  have hpq : 0 < dist p q := by rw [aAb]; positivity
  have ahd := hX.nPx (p := r) hpz htail aAb
  simp only [dist_comm r p, dist_comm r q, dist_comm r z] at ahd
  have aro :
      Real.cosh (dist p z) * Real.sinh (dist p q) -
        Real.cosh (dist p q) * Real.sinh (dist p z) = Real.sinh (dist z q) := by
    rw [aAb, Real.cosh_add, Real.sinh_add]
    linear_combination (Real.sinh (dist z q)) *
      (Real.cosh_sq_sub_sinh_sq (dist p z))
  have abK := congrArg (fun a : ℝ => a * Real.cosh (dist p r)) aro
  unfold aLG
  apply Real.arccos_le_arccos
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  apply (div_le_div_iff_of_pos_right (Real.sinh_pos_iff.mpr hpr)).mpr
  apply (div_le_div_iff₀ (Real.sinh_pos_iff.mpr hpz)
    (Real.sinh_pos_iff.mpr hpq)).mpr
  nlinarith only [ahd, abK]
theorem bsn.sz1
    {X : Type*} [MetricSpace X] (hX : bsn X)
    {p q r z w : X} (hpz : 0 < dist p z) (hpw : 0 < dist p w)
    (hz : dist p q = dist p z + dist z q)
    (hw : dist p r = dist p w + dist w r) :
    aLG (dist p q) (dist p r) (dist q r) ≤
      aLG (dist p z) (dist p w) (dist z w) := by
  have hpr : 0 < dist p r := by
    rw [hw]
    exact add_pos_of_pos_of_nonneg hpw dist_nonneg
  have fO := hX.nPw hpz hpr hz
  have kJ := hX.nPw hpw hpz hw
  rw [jfy (dist p r), jfy (dist p w),
    dist_comm r z, dist_comm w z] at kJ
  exact fO.trans kJ
end Poincare.Alexandrov
end
section
noncomputable section
namespace Poincare.Alexandrov
theorem bdk.sAd
    {X : Type*} [MetricSpace X] {α : ℝ} {N : ℕ}
    (h : bdk X α N)
    (hα : 0 < α) (jfz : α < Real.pi / 2) (p : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : X, 0 < dist p y → dist p y < r →
      ∃ q : X, q ≠ y ∧ Real.pi - 2 * α <
        aLG (dist y p) (dist y q) (dist p q) := by
  classical
  obtain ⟨s, _, hp, hcover⟩ := h.sAf hα.le p
  have hqpos (q : s) : 0 < dist p q :=
    dist_pos.mpr (fun heq => hp (heq.symm ▸ q.property))
  have hlocal (q : s) := sAg (hqpos q) hα jfz
  choose ε hε sAh using hlocal
  let ρ : s → ℝ := fun q => min (ε q) (dist p q / 2)
  have hρ (q : s) : 0 < ρ q := lt_min (hε q) (half_pos (hqpos q))
  by_cases hs : s.Nonempty
  · let : Nonempty s := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    let r := Finset.univ.inf' Finset.univ_nonempty ρ
    have hr : 0 < r := by simpa only [r, Finset.lt_inf'_iff] using (fun q _ => hρ q)
    refine ⟨r, hr, ?_⟩
    intro y hpy hyr
    obtain ⟨q, hqs, hangle⟩ := hcover y (dist_pos.mp hpy).symm
    let q' : s := ⟨q, hqs⟩
    have hle : r ≤ ρ q' := Finset.inf'_le _ (Finset.mem_univ q')
    have hye : dist p y < ε q' := hyr.trans_le (hle.trans (min_le_left _ _))
    have hyq : dist p y < dist p q / 2 := hyr.trans_le (hle.trans (min_le_right _ _))
    have hqy : q ≠ y := by
      intro heq
      subst q
      linarith
    refine ⟨q, hqy, ?_⟩
    have nW : |dist p y - dist p q| ≤ dist y q := by
      simpa only [dist_comm y p, dist_comm q p] using abs_dist_sub_le y q p
    have apz : dist y q ≤ dist p y + dist p q := by
      simpa only [dist_comm y p] using dist_triangle y p q
    simpa only [dist_comm y p] using
      sAh q' (dist p y) (dist y q) hpy hye nW apz hangle
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hpy _
    obtain ⟨q, hq, _⟩ := hcover y (dist_pos.mp hpy).symm
    exact (hs ⟨q, hq⟩).elim
end Poincare.Alexandrov
end
end
section
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type*} [Fintype ι]
theorem kHf
    (g : RiemannianMetric n M) (f : ι → M → ℝ) (x : M)
    (w : ι → Qf (𝓡 n) x)
    {δ : ℝ} (hδ : 0 ≤ δ) (aqE : δ < 1 / 2)
    (cQ : (Fintype.card ι : ℝ) * δ < (1 - 2 * δ) ^ 2)
    (hh : ∀ i, g.cV x (w i) ≤ 1)
    (atY : ∀ i, g.inner x (g.gradient (f i) x) (w i) ≤ -1 + 2 * δ)
    (mD : ∀ i j, i ≠ j →
      |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ) :
    LinearIndependent ℝ (fun i => g.gradient (f i) x) ∧
      Function.Surjective (fun v : Qf (𝓡 n) x => fun i =>
        mvfderiv (𝓡 n) (f i) x v) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hv := Poincare.apI.sxf
    (fun i => g.gradient (f i) x) w
    hδ aqE cQ hh atY mD
  refine ⟨hv, ?_⟩
  have hs := Poincare.apI.sxg hv
  convert hs using 1
  funext v i
  exact (g.aha (f i) x v).symm
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open scoped InnerProductSpace BigOperators
namespace Poincare.apI
variable {E ι : Type*} [Qi E] [InnerProductSpace ℝ E] [Fintype ι]
theorem gk8
    (u : E) (w : ι → E) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : ‖u‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    let β := a / ((Fintype.card ι : ℝ) + 1)
    ‖(1 - a) • u + β • ∑ i, w i‖ ≤ 1 ∧
      ‖(1 - a) • u + β • ∑ i, w i - u‖ ≤ 2 * a := by
  classical
  let N := (Fintype.card ι : ℝ)
  let β := a / (N + 1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have e8T : β * (N + 1) = a := by dsimp only [β]; field_simp
  have hβN : β * N ≤ a := by nlinarith only [e8T, hβ]
  have hsum : ‖∑ i, w i‖ ≤ N := by
    calc
      _ ≤ ∑ i, ‖w i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw i
      _ = N := by simp [N]
  have fO : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hU := norm_add_le ((1 - a) • u) (β • ∑ i, w i)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg fO, abs_of_nonneg hβ] at hU
  have glc := mul_le_mul_of_nonneg_left hu fO
  have aeWz := mul_le_mul_of_nonneg_left hsum hβ
  refine ⟨by change ‖(1 - a) • u + β • ∑ i, w i‖ ≤ 1; linarith, ?_⟩
  change ‖(1 - a) • u + β • ∑ i, w i - u‖ ≤ 2 * a
  have heq : (1 - a) • u + β • ∑ i, w i - u =
      -(a • u) + β • ∑ i, w i := by module
  rw [heq]
  have hdiff := norm_add_le (-(a • u)) (β • ∑ i, w i)
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hβ] at hdiff
  have aeWA := mul_le_mul_of_nonneg_left hu ha
  linarith
theorem nNV
    (u : E) (v w : ι → E) {ε a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (atY : ∀ i, ⟪v i, w i⟫_ℝ ≤ -1 + 2 * ε)
    (mD : ∀ i j, i ≠ j → ⟪w i, v j⟫_ℝ ≤ ε)
    (hu : ∀ i, ⟪u, v i⟫_ℝ ≤ ε) (i : ι) :
    ⟪(1 - a) • u + (a / ((Fintype.card ι : ℝ) + 1)) • ∑ j, w j,
      v i⟫_ℝ ≤ ε - a / ((Fintype.card ι : ℝ) + 1) := by
  classical
  let N := (Fintype.card ι : ℝ)
  let β := a / (N + 1)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have e8T : β * (N + 1) = a := by dsimp only [β]; field_simp
  have hsum : (∑ j, ⟪w j, v i⟫_ℝ) ≤ -1 + (N + 1) * ε := by
    have hpoint (j : ι) :
        ⟪w j, v i⟫_ℝ ≤ ε + if j = i then -1 + ε else 0 := by
      by_cases hji : j = i
      · subst j
        rw [if_pos rfl, real_inner_comm]
        linarith [atY i]
      · rw [if_neg hji, add_zero]
        exact mD j i hji
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    dsimp only [N]
    linarith
  change ⟪(1 - a) • u + β • ∑ j, w j, v i⟫_ℝ ≤ ε - β
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
  calc
    _ ≤ (1 - a) * ε + β * (-1 + (N + 1) * ε) :=
      add_le_add (mul_le_mul_of_nonneg_left (hu i) (sub_nonneg.mpr ha1))
        (mul_le_mul_of_nonneg_left hsum hβ)
    _ = ε - β := by nlinarith only [congrArg (fun a : ℝ => a * ε) e8T]
theorem fCS
    (u U v : E) {ε η : ℝ} (hv : ‖v‖ ≤ 1)
    (aJy : ‖U - u‖ ≤ η) (hinner : |⟪u, v⟫_ℝ| ≤ ε) :
    |⟪U, v⟫_ℝ| ≤ ε + η := by
  have heq : ⟪U, v⟫_ℝ = ⟪u, v⟫_ℝ + ⟪U - u, v⟫_ℝ := by
    rw [inner_sub_left]
    ring
  have hCS := (abs_real_inner_le_norm (U - u) v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg (U - u)))
  rw [mul_one] at hCS
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hinner (hCS.trans aJy))
theorem nN0
    (u z U Z : E) {ε η : ℝ} (hu : ‖u‖ ≤ 1) (hZ : ‖Z‖ ≤ 1)
    (sv6 : ‖U - u‖ ≤ η) (sv7 : ‖Z - z‖ ≤ η)
    (atY : ⟪u, z⟫_ℝ ≤ -1 + 2 * ε) :
    ⟪U, Z⟫_ℝ ≤ -1 + 2 * ε + 2 * η := by
  have heq : ⟪U, Z⟫_ℝ =
      ⟪u, z⟫_ℝ + ⟪U - u, Z⟫_ℝ + ⟪u, Z - z⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  have hU := (le_abs_self ⟪U - u, Z⟫_ℝ).trans
    ((abs_real_inner_le_norm (U - u) Z).trans
      (mul_le_mul_of_nonneg_left hZ (norm_nonneg (U - u))))
  have hW := (le_abs_self ⟪u, Z - z⟫_ℝ).trans
    ((abs_real_inner_le_norm u (Z - z)).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg (Z - z))))
  rw [heq]
  nlinarith only [atY, hU, hW, sv6, sv7]
end Poincare.apI
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {ι : Type*} [Fintype ι]
private theorem nN2
    (D : aO g) (c : ℝ) (f : M → ℝ) (x : M) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  simp only [D.aha, bsq, map_smul, smul_apply, smul_eq_mul]
private theorem sv8
    (D : aO g) (f : ι → M → ℝ)
    (hf : ∀ i, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i)) (x : M) :
    D.gradient (fun y => ∑ i, f i y) x = ∑ i, D.gradient (f i) x := by
  apply (g.akx x).injective
  ext v
  simp only [D.aha, map_sum, sum_apply]
  exact Poincare.fCn _ f x v
    (fun i _ => (hf i x).mdifferentiableAt (by simp))
omit [Fintype ι] in
private theorem sv9
    (D : aO g) (f : ι → M → ℝ)
    (hf : ∀ i, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (s : Finset ι) (x : M) (v w : Qf (𝓡 n) x) :
    D.k8 (fun y => ∑ i ∈ s, f i y) x v w =
      ∑ i ∈ s, D.k8 (f i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [k8, axg, mvfderiv_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [D.g6V (hf i) (ContMDiff.sum fun j _ => hf j), ih]
theorem gk7
    (D : aO g) (u : M → ℝ) (w : ι → M → ℝ)
    (hu : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hw : ∀ i, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) (a : ℝ) :
    let β := a / ((Fintype.card ι : ℝ) + 1)
    let F := fun y => (1 - a) * u y + β * ∑ i, w i y
    Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x, D.gradient F x =
        (1 - a) • D.gradient u x + β • ∑ i, D.gradient (w i) x) ∧
      ∀ x (v z : Qf (𝓡 n) x),
        D.k8 F x v z =
          (1 - a) * D.k8 u x v z + β * ∑ i, D.k8 (w i) x v z := by
  dsimp only
  have hs : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i, w i y) :=
    ContMDiff.sum fun i _ => hw i
  have hu' : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (1 - a) * u y) :=
    contMDiff_const.mul hu
  have hs' : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (a / ((Fintype.card ι : ℝ) + 1)) * ∑ i, w i y) :=
    contMDiff_const.mul hs
  refine ⟨hu'.add hs', ?_, ?_⟩
  · intro x
    rw [D.e8U ((hu' x).mdifferentiableAt (by simp))
      ((hs' x).mdifferentiableAt (by simp)), nN2,
      nN2, sv8 D w hw]
  · intro x v z
    rw [D.g6V hu' hs', D.ceg, D.ceg,
      sv9 D w hw]
theorem nNZ
    {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {ι : Type*} [Fintype ι]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (f h : ι → M → ℝ) (u v : M → ℝ)
    (hf : ∀ i, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (hu : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    {S : Set M} {ε a H : ℝ} (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hH : 0 ≤ H)
    (aby : ((Fintype.card ι : ℝ) + 1) * ε < a)
    (hunit : ∀ x ∈ S,
      g.cV x (D.gradient u x) ≤ 1 ∧
      g.cV x (D.gradient v x) ≤ 1 ∧
      ∀ i, g.cV x (D.gradient (f i) x) ≤ 1 ∧
        g.cV x (D.gradient (h i) x) ≤ 1)
    (hpair : ∀ x ∈ S,
      g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + 2 * ε ∧
      ∀ i, g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * ε)
    (cF5 : ∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε)
    (d2L : ∀ x ∈ S, ∀ i,
      |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (h i) x)| ≤ ε)
    (agQ : ∀ x ∈ S, ∀ w : Qf (𝓡 n) x,
      D.k8 u x w w ≤ H * g.inner x w w ∧
      D.k8 v x w w ≤ H * g.inner x w w ∧
      ∀ i, D.k8 (f i) x w w ≤ H * g.inner x w w ∧
        D.k8 (h i) x w w ≤ H * g.inner x w w) :
    let β := a / ((Fintype.card ι : ℝ) + 1)
    let F := fun x => (1 - a) * u x + β * ∑ i, h i x
    let G := fun x => (1 - a) * v x + β * ∑ i, f i x
    Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧
      Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ G ∧
      ∀ x ∈ S,
        (1 - 2 * ε - 4 * a ≤ g.cV x (D.gradient F x) ∧
          g.cV x (D.gradient F x) ≤ 1) ∧
        (1 - 2 * ε - 4 * a ≤ g.cV x (D.gradient G x) ∧
          g.cV x (D.gradient G x) ≤ 1) ∧
        g.inner x (D.gradient F x) (D.gradient G x) ≤ -1 + 2 * ε + 4 * a ∧
        (∀ i,
          |g.inner x (D.gradient F x) (D.gradient (f i) x)| ≤ ε + 2 * a ∧
          |g.inner x (D.gradient F x) (D.gradient (h i) x)| ≤ ε + 2 * a ∧
          |g.inner x (D.gradient G x) (D.gradient (f i) x)| ≤ ε + 2 * a ∧
          |g.inner x (D.gradient G x) (D.gradient (h i) x)| ≤ ε + 2 * a ∧
          g.inner x (D.gradient F x) (D.gradient (f i) x) ≤ ε - β ∧
          g.inner x (D.gradient F x) (D.gradient (f i) x) < 0) ∧
        ∀ w : Qf (𝓡 n) x,
          D.k8 F x w w ≤ H * g.inner x w w ∧
          D.k8 G x w w ≤ H * g.inner x w w := by
  classical
  let β := a / ((Fintype.card ι : ℝ) + 1)
  let F := fun x => (1 - a) * u x + β * ∑ i, h i x
  let G := fun x => (1 - a) * v x + β * ∑ i, f i x
  obtain ⟨hF, g6T, swa⟩ := gk7 D u h hu hh a
  obtain ⟨hG, dMb, jeY⟩ := gk7 D v f hv hf a
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hapos : 0 < a := (mul_nonneg hden.le hε).trans_lt aby
  have hβ : 0 ≤ β := (div_pos hapos hden).le
  have e8T : β * ((Fintype.card ι : ℝ) + 1) = a := by
    dsimp only [β]
    field_simp
  have swb : (1 - a) + β * (Fintype.card ι : ℝ) ≤ 1 := by
    nlinarith only [e8T, hβ]
  have hneg : ε - β < 0 := by
    apply sub_neg.mpr
    apply (lt_div_iff₀ hden).mpr
    simpa only [mul_comm] using aby
  refine ⟨hF, hG, ?_⟩
  intro x hx
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨hux, hvx, hfx⟩ := hunit x hx
  obtain ⟨huv, hfh⟩ := hpair x hx
  have bEy : ‖D.gradient F x‖ ≤ 1 ∧
      ‖D.gradient F x - D.gradient u x‖ ≤ 2 * a := by
    rw [g6T x]
    exact Poincare.apI.gk8 _ _ ha ha1 hux
      (fun i => (hfx i).2)
  have buS : ‖D.gradient G x‖ ≤ 1 ∧
      ‖D.gradient G x - D.gradient v x‖ ≤ 2 * a := by
    rw [dMb x]
    exact Poincare.apI.gk8 _ _ ha ha1 hvx
      (fun i => (hfx i).1)
  have hFG : ⟪D.gradient F x, D.gradient G x⟫_ℝ ≤ -1 + 2 * ε + 4 * a := by
    have h := Poincare.apI.nN0
      (D.gradient u x) (D.gradient v x) (D.gradient F x) (D.gradient G x)
      hux buS.1 bEy.2 buS.2 huv
    linarith only [h]
  have swc : 1 - 2 * ε - 4 * a ≤ ‖D.gradient F x‖ := by
    have h := Poincare.apI.e8S
      (D.gradient F x) (D.gradient G x) buS.1
      (show ⟪D.gradient F x, D.gradient G x⟫_ℝ ≤ -1 + 2 * (ε + 2 * a) by linarith)
    linarith only [h]
  have swd : 1 - 2 * ε - 4 * a ≤ ‖D.gradient G x‖ := by
    have h := Poincare.apI.e8S
      (D.gradient G x) (D.gradient F x) bEy.1
      (show ⟪D.gradient G x, D.gradient F x⟫_ℝ ≤ -1 + 2 * (ε + 2 * a) by
        rw [real_inner_comm]; linarith only [hFG])
    linarith only [h]
  refine ⟨⟨swc, bEy.1⟩, ⟨swd, buS.1⟩, hFG, ?_, ?_⟩
  · intro i
    obtain ⟨huf, huh, hvf, hvh⟩ := d2L x hx i
    have aJw : ⟪D.gradient F x, D.gradient (f i) x⟫_ℝ ≤ ε - β := by
      rw [g6T x]
      exact Poincare.apI.nNV
        (D.gradient u x) (fun j => D.gradient (f j) x) (fun j => D.gradient (h j) x)
        ha ha1 hfh (fun j k hjk => (abs_le.mp (cF5 x hx j k hjk)).2)
        (fun j => (abs_le.mp (d2L x hx j).1).2) i
    exact ⟨Poincare.apI.fCS
        (D.gradient u x) (D.gradient F x) (D.gradient (f i) x) (hfx i).1 bEy.2 huf,
      Poincare.apI.fCS
        (D.gradient u x) (D.gradient F x) (D.gradient (h i) x) (hfx i).2 bEy.2 huh,
      Poincare.apI.fCS
        (D.gradient v x) (D.gradient G x) (D.gradient (f i) x) (hfx i).1 buS.2 hvf,
      Poincare.apI.fCS
        (D.gradient v x) (D.gradient G x) (D.gradient (h i) x) (hfx i).2 buS.2 hvh,
      aJw, aJw.trans_lt hneg⟩
  · intro w
    have hnonneg : 0 ≤ H * g.inner x w w :=
      mul_nonneg hH (show 0 ≤ ⟪w, w⟫_ℝ from real_inner_self_nonneg)
    have cyf (A : ℝ) (B : ι → ℝ)
        (hA : A ≤ H * g.inner x w w) (hB : ∀ i, B i ≤ H * g.inner x w w) :
        (1 - a) * A + β * ∑ i, B i ≤ H * g.inner x w w := by
      have hsum : (∑ i, B i) ≤ (Fintype.card ι : ℝ) * (H * g.inner x w w) := by
        simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB i))
      calc
        _ ≤ (1 - a) * (H * g.inner x w w) +
            β * ((Fintype.card ι : ℝ) * (H * g.inner x w w)) :=
          add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ha1))
            (mul_le_mul_of_nonneg_left hsum hβ)
        _ = ((1 - a) + β * (Fintype.card ι : ℝ)) * (H * g.inner x w w) := by ring
        _ ≤ 1 * (H * g.inner x w w) := mul_le_mul_of_nonneg_right swb hnonneg
        _ = _ := one_mul _
    obtain ⟨huH, hvH, nN3⟩ := agQ x hx w
    constructor
    · rw [swa]
      exact cyf _ _ huH (fun i => (nN3 i).2)
    · rw [jeY]
      exact cyf _ _ hvH (fun i => (nN3 i).1)
end PoincareMT.aO
end
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean bgM
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin n)
local instance : Qi (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qo ℝ (Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qi (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qo ℝ (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qi
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qo ℝ
    (Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def h8F
    (B : Target → Target →L[ℝ] Target →L[ℝ] ℝ)
    (u : Plane → Target) (V : Fin 2 → Plane → Target)
    (W : Fin 2 → Fin 2 → Plane → Target)
    (T : Fin 2 → Fin 2 → Fin 2 → Plane → Target) (a b : Fin 2) : Plane → ℝ :=
  fun z => ∑ i, (fderiv ℝ (fderiv ℝ B) (u z) (V b z) (V a z) (V i z) (V i z) +
    fderiv ℝ B (u z) (W b a z) (V i z) (V i z) +
    fderiv ℝ B (u z) (V a z) (W b i z) (V i z) +
    fderiv ℝ B (u z) (V a z) (V i z) (W b i z) +
    fderiv ℝ B (u z) (V b z) (W a i z) (V i z) +
    B (u z) (T b a i z) (V i z) + B (u z) (W a i z) (W b i z) +
    fderiv ℝ B (u z) (V b z) (V i z) (W a i z) +
    B (u z) (W b i z) (W a i z) + B (u z) (V i z) (T b a i z))
private theorem oCv
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u v w : Plane → Target} {z : Plane}
    (hB : Qk ℝ B (u z)) (hu : Qk ℝ u z)
    (hv : Qk ℝ v z) (hw : Qk ℝ w z) (b : Plane) :
    fderiv ℝ (fun p => B (u p) (v p) (w p)) z b =
      fderiv ℝ B (u z) (fderiv ℝ u z b) (v z) (w z) +
      B (u z) (fderiv ℝ v z b) (w z) + B (u z) (v z) (fderiv ℝ w z b) := by
  have h := ((hB.hasFDerivAt.comp z hu.hasFDerivAt).clm_apply
    hv.hasFDerivAt).clm_apply hw.hasFDerivAt
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring
private theorem uzi
    {C : Target → Target →L[ℝ] Target →L[ℝ] Target →L[ℝ] ℝ}
    {u v w t : Plane → Target} {z : Plane}
    (hC : Qk ℝ C (u z)) (hu : Qk ℝ u z)
    (hv : Qk ℝ v z) (hw : Qk ℝ w z)
    (ht : Qk ℝ t z) (b : Plane) :
    fderiv ℝ (fun p => C (u p) (v p) (w p) (t p)) z b =
      fderiv ℝ C (u z) (fderiv ℝ u z b) (v z) (w z) (t z) +
      C (u z) (fderiv ℝ v z b) (w z) (t z) +
      C (u z) (v z) (fderiv ℝ w z b) (t z) +
      C (u z) (v z) (w z) (fderiv ℝ t z b) := by
  have h := (((hC.hasFDerivAt.comp z hu.hasFDerivAt).clm_apply
    hv.hasFDerivAt).clm_apply hw.hasFDerivAt).clm_apply ht.hasFDerivAt
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring
theorem uzj
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u : Plane → Target} {V : Fin 2 → Plane → Target}
    {W : Fin 2 → Fin 2 → Plane → Target}
    {T : Fin 2 → Fin 2 → Fin 2 → Plane → Target} {z : Plane} (a b : Fin 2)
    (hB : Qk ℝ B (u z)) (hDB : Qk ℝ (fderiv ℝ B) (u z))
    (hu : Qk ℝ u z) (hV : ∀ i, Qk ℝ (V i) z)
    (hW : ∀ i, Qk ℝ (W a i) z)
    (hdu : fderiv ℝ u z (EuclideanSpace.single b 1) = V b z)
    (hdV : ∀ i, fderiv ℝ (V i) z (EuclideanSpace.single b 1) = W b i z)
    (hdW : ∀ i, fderiv ℝ (W a i) z (EuclideanSpace.single b 1) = T b a i z) :
    fderiv ℝ (dAy B u V W a) z (EuclideanSpace.single b 1) =
      h8F B u V W T a b z := by
  have h0 (i : Fin 2) : Qk ℝ
      (fun p => fderiv ℝ B (u p) (V a p) (V i p) (V i p)) z :=
    (((hDB.comp z hu).clm_apply (hV a)).clm_apply (hV i)).clm_apply (hV i)
  have h1 (i : Fin 2) : Qk ℝ
      (fun p => B (u p) (W a i p) (V i p)) z :=
    ((hB.comp z hu).clm_apply (hW i)).clm_apply (hV i)
  have h2 (i : Fin 2) : Qk ℝ
      (fun p => B (u p) (V i p) (W a i p)) z :=
    ((hB.comp z hu).clm_apply (hV i)).clm_apply (hW i)
  have h01 (i : Fin 2) : Qk ℝ (fun p =>
      fderiv ℝ B (u p) (V a p) (V i p) (V i p) + B (u p) (W a i p) (V i p)) z :=
    (h0 i).add (h1 i)
  have hd (i : Fin 2) : Qk ℝ (fun p =>
      fderiv ℝ B (u p) (V a p) (V i p) (V i p) +
        B (u p) (W a i p) (V i p) + B (u p) (V i p) (W a i p)) z :=
    (h01 i).add (h2 i)
  change fderiv ℝ (fun p : Plane => ∑ i : Fin 2,
    (fderiv ℝ B (u p) (V a p) (V i p) (V i p) +
      B (u p) (W a i p) (V i p) + B (u p) (V i p) (W a i p))) z
        (EuclideanSpace.single b 1) = _
  rw [fderiv_fun_sum (fun i _ => hd i)]
  simp only [sum_apply, h8F]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_add (h01 i) (h2 i), fderiv_fun_add (h0 i) (h1 i)]
  simp only [add_apply]
  rw [uzi hDB hu (hV a) (hV i) (hV i),
    oCv hB hu (hW i) (hV i),
    oCv hB hu (hV i) (hW i), hdu, hdV a, hdV i, hdW i]
  ring
private theorem bSJ
    {E F : Type*} [Qi E] [Qo ℝ E]
    [Qi F] [Qo ℝ F]
    {mu : Measure Plane} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {A : Plane → E →L[ℝ] F} {v : Plane → E}
    (hA : MemLp A q mu) (hv : MemLp v p mu) : MemLp (fun z => A z (v z)) r mu :=
  (ContinuousLinearMap.apply ℝ F («E» := E)).memLp_of_bilin r hv hA
private theorem uzk
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u : Plane → Target} {V : Fin 2 → Plane → Target}
    {W : Fin 2 → Fin 2 → Plane → Target}
    {T : Fin 2 → Fin 2 → Fin 2 → Plane → Target} {mu : Measure Plane}
    [IsFiniteMeasure mu]
    (hB : MemLp (fun z => B (u z)) ⊤ mu)
    (hDB : MemLp (fun z => fderiv ℝ B (u z)) ⊤ mu)
    (uzl : MemLp (fun z => fderiv ℝ (fderiv ℝ B) (u z)) ⊤ mu)
    (hV : ∀ i, MemLp (V i) ⊤ mu) (hW : ∀ a i, MemLp (W a i) 4 mu)
    (hT : ∀ b a i, MemLp (T b a i) 2 mu) (a b : Fin 2) :
    MemLp (h8F B u V W T a b) 2 mu := by
  let : ENNReal.HolderTriple 4 4 2 := ENNReal.HolderTriple.of_toReal
    ⟨by norm_num, by norm_num, by norm_num⟩
  have hW2 (j i : Fin 2) : MemLp (W j i) 2 mu :=
    (hW j i).mono_exponent (by norm_num)
  apply memLp_finsetSum
  intro i _
  have h0 : MemLp (fun z =>
      fderiv ℝ (fderiv ℝ B) (u z) (V b z) (V a z) (V i z) (V i z)) ⊤ mu :=
    bSJ (r := ⊤) (bSJ (r := ⊤) (bSJ (r := ⊤)
      (bSJ (r := ⊤) uzl (hV b)) (hV a)) (hV i)) (hV i)
  have h1 : MemLp (fun z => fderiv ℝ B (u z) (W b a z) (V i z) (V i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := 2)
      (bSJ (r := 2) hDB (hW2 b a)) (hV i)) (hV i)
  have h2 : MemLp (fun z => fderiv ℝ B (u z) (V a z) (W b i z) (V i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := 2)
      (bSJ (r := ⊤) hDB (hV a)) (hW2 b i)) (hV i)
  have h3 : MemLp (fun z => fderiv ℝ B (u z) (V a z) (V i z) (W b i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := ⊤)
      (bSJ (r := ⊤) hDB (hV a)) (hV i)) (hW2 b i)
  have h4 : MemLp (fun z => fderiv ℝ B (u z) (V b z) (W a i z) (V i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := 2)
      (bSJ (r := ⊤) hDB (hV b)) (hW2 a i)) (hV i)
  have h5 : MemLp (fun z => B (u z) (T b a i z) (V i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := 2) hB (hT b a i)) (hV i)
  have h6 : MemLp (fun z => B (u z) (W a i z) (W b i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := 4) hB (hW a i)) (hW b i)
  have h7 : MemLp (fun z => fderiv ℝ B (u z) (V b z) (V i z) (W a i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := ⊤)
      (bSJ (r := ⊤) hDB (hV b)) (hV i)) (hW2 a i)
  have h8 : MemLp (fun z => B (u z) (W b i z) (W a i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := 4) hB (hW b i)) (hW a i)
  have h9 : MemLp (fun z => B (u z) (V i z) (T b a i z)) 2 mu :=
    bSJ (r := 2) (bSJ (r := ⊤) hB (hV i)) (hT b a i)
  exact (((((((((h0.mono_exponent le_top).add h1).add h2).add h3).add h4).add h5
    ).add h6).add h7).add h8).add h9
private theorem uzm
    {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℝ}
    (hf : Qh ℝ 1 f U) (a : Fin 2)
    (hg : ∀ z ∈ U, fderiv ℝ f z (EuclideanSpace.single a 1) = g z) :
    aaK a g f U := by
  intro phi hp hc hs
  have h := enI hU hf hp hc hs (EuclideanSpace.single a 1)
  have heq : (∫ z in U, phi z * fderiv ℝ f z (EuclideanSpace.single a 1)) =
      ∫ z in U, g z * phi z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rw [hg z hz, mul_comm]
  simp only [smul_eq_mul] at h
  rw [heq] at h
  simp only [mul_comm (fderiv ℝ phi _ _)] at h
  linarith
theorem uzn
    {U : Set Plane} {O : Set Target} (hU : IsOpen U)
    (hfinite : volume U < ⊤) (hO : IsOpen O)
    {B : Target → Target →L[ℝ] Target →L[ℝ] ℝ}
    {u : Plane → Target} {V : Fin 2 → Plane → Target}
    {W : Fin 2 → Fin 2 → Plane → Target}
    {T : Fin 2 → Fin 2 → Fin 2 → Plane → Target}
    (hB : Qh ℝ 2 B O) (hu : Qh ℝ 1 u U)
    (hV : ∀ i, Qh ℝ 1 (V i) U)
    (hW : ∀ a i, Qh ℝ 1 (W a i) U) (huO : MapsTo u U O)
    (hdu : ∀ a z, z ∈ U → fderiv ℝ u z (EuclideanSpace.single a 1) = V a z)
    (hdV : ∀ a i z, z ∈ U →
      fderiv ℝ (V i) z (EuclideanSpace.single a 1) = W a i z)
    (hdW : ∀ b a i z, z ∈ U →
      fderiv ℝ (W a i) z (EuclideanSpace.single b 1) = T b a i z)
    {C0 C1 C2 A : ℝ} (hBb : ∀ z ∈ U, ‖B (u z)‖ ≤ C0)
    (d6I : ∀ z ∈ U, ‖fderiv ℝ B (u z)‖ ≤ C1)
    (h8C : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ B) (u z)‖ ≤ C2)
    (hVb : ∀ i z, z ∈ U → ‖V i z‖ ≤ A)
    (dkp : ∀ a i, MemLp (W a i) 4 (volume.restrict U))
    (uzo : ∀ b a i, MemLp (T b a i) 2 (volume.restrict U)) :
    ac4 2 2 (cz6 B u V) U := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hB1 : ContDiffOn ℝ 1 B O := hB.of_le (by norm_num)
  have hDB : ContDiffOn ℝ 1 (fderiv ℝ B) O := hB.fderiv_of_isOpen hO (by norm_num)
  have hW2 (a i : Fin 2) : MemLp (W a i) 2 (volume.restrict U) :=
    (dkp a i).mono_exponent (by norm_num)
  obtain ⟨hF, hFp⟩ := oCw hU hfinite hO hB1 hu hV huO
    hdu hdV hBb d6I hVb hW2
  have hBc := hB1.continuousOn.comp hu.continuousOn huO
  have gu9 := hDB.continuousOn.comp hu.continuousOn huO
  have uzp := (hDB.continuousOn_fderiv_of_isOpen hO le_rfl).comp hu.continuousOn huO
  have hBM : MemLp (fun z => B (u z)) ⊤ (volume.restrict U) :=
    memLp_top_of_bound (hBc.aestronglyMeasurable hU.measurableSet) C0 (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact hBb z hz)
  have lbe : MemLp (fun z => fderiv ℝ B (u z)) ⊤ (volume.restrict U) :=
    memLp_top_of_bound (gu9.aestronglyMeasurable hU.measurableSet) C1 (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact d6I z hz)
  have uzq : MemLp (fun z => fderiv ℝ (fderiv ℝ B) (u z)) ⊤ (volume.restrict U) :=
    memLp_top_of_bound (uzp.aestronglyMeasurable hU.measurableSet) C2 (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact h8C z hz)
  have hVM (i : Fin 2) : MemLp (V i) ⊤ (volume.restrict U) :=
    memLp_top_of_bound ((hV i).continuousOn.aestronglyMeasurable hU.measurableSet) A (by
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      exact hVb i z hz)
  have uzr (a b : Fin 2) := uzk hBM lbe uzq hVM dkp uzo a b
  have hFs (a : Fin 2) : Qh ℝ 1 (dAy B u V W a) U :=
    ContDiffOn.sum (fun i _ =>
      (((((hDB.comp hu huO).clm_apply (hV a)).clm_apply (hV i)).clm_apply (hV i)).add
        (((hB1.comp hu huO).clm_apply (hW a i)).clm_apply (hV i))).add
          (((hB1.comp hu huO).clm_apply (hV i)).clm_apply (hW a i)))
  have hw (a b : Fin 2) : aaK b
      (h8F B u V W T a b) (dAy B u V W a) U := by
    apply uzm hU (hFs a) b
    intro z hz
    exact uzj a b
      ((hB1.contDiffAt (hO.mem_nhds (huO hz))).differentiableAt one_ne_zero)
      ((hDB.contDiffAt (hO.mem_nhds (huO hz))).differentiableAt one_ne_zero)
      ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun i => ((hV i).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (fun i => ((hW a i).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero)
      (hdu b z hz) (fun i => hdV b i z hz) (fun i => hdW b a i z hz)
  refine ⟨hF.aDZ, fun a => ?_⟩
  have hp : afg 2 a (cz6 B u V) U
      =ᵐ[volume.restrict U] dAy B u V W a :=
    aaK.ae_eq hU
      (aMo hF.aDZ a) (hFp a).2
      ((aXW hF.aDZ a).locallyIntegrable (by norm_num))
      ((hFp a).1.locallyIntegrable (by norm_num))
  apply (bu0 (by norm_num) hU hp).mpr
  apply ac4.cOY.mpr
  exact ⟨(hFp a).1, fun b => ⟨h8F B u V W T a b, uzr a b, hw a b⟩⟩
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology
namespace PoincareMT.amO
variable {E : Type*} [Qi E] [Qo ℂ E]
theorem tVj {h : ℂ → E} {δ : ℝ}
    (hδ : 0 < δ) (hh : Integrable h) (z : ℂ) :
    ‖c9C δ h z‖ ≤
      Real.pi⁻¹ * δ⁻¹ * ∫ w : ℂ, ‖h w‖ := by
  have hm : AEStronglyMeasurable
      (fun w => bxY δ (z - w) • h w) volume :=
    (((gsV hδ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).smul hh.1
  have hb (w : ℂ) : ‖bxY δ (z - w) • h w‖ ≤ δ⁻¹ * ‖h w‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h4X hδ _)
      (norm_nonneg _)
  have hi := (hh.norm.const_mul δ⁻¹).mono' hm (ae_of_all _ hb)
  have hle : ‖∫ w : ℂ, bxY δ (z - w) • h w‖ ≤
      δ⁻¹ * ∫ w : ℂ, ‖h w‖ := by
    calc
      _ ≤ ∫ w : ℂ, ‖bxY δ (z - w) • h w‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ w : ℂ, δ⁻¹ * ‖h w‖ :=
        integral_mono_ae hi.norm (hh.norm.const_mul _) (ae_of_all _ hb)
      _ = _ := integral_const_mul _ _
  rw [c9C, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)
theorem tVk
    {f : ℕ → ℂ → E} {g : ℂ → E} {R B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hg : AEStronglyMeasurable g volume)
    (hfs : ∀ n, Function.support (f n) ⊆ closedBall (0 : ℂ) R)
    (hgs : Function.support g ⊆ closedBall (0 : ℂ) R)
    (hfb : ∀ n z, ‖f n z‖ ≤ B) (hgb : ∀ z, ‖g z‖ ≤ B)
    (hl1 : Tendsto (fun n => ∫ z : ℂ, ‖f n z - g z‖) atTop (𝓝 0)) :
    TendstoUniformly (fun n => av2 (f n)) (av2 g) atTop := by
  have hs (n : ℕ) : Function.support (f n - g) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    by_contra hzR
    have hf0 : f n z = 0 := Function.notMem_support.mp (fun h => hzR (hfs n h))
    have hg0 : g z = 0 := Function.notMem_support.mp (fun h => hzR (hgs h))
    exact hz (by simp only [Pi.sub_apply, hf0, hg0, sub_self])
  have hb (n : ℕ) (z : ℂ) : ‖(f n - g) z‖ ≤ 2 * B := by
    exact (norm_sub_le _ _).trans ((add_le_add (hfb n z) (hgb z)).trans_eq (by ring))
  have hi (n : ℕ) : Integrable (f n - g) :=
    (gsU (hf n) (hfs n) (hfb n)).sub
      (gsU hg hgs hgb)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (half_pos hε) (8 * B)
  have hlim : Tendsto (fun n => Real.pi⁻¹ * δ⁻¹ * ∫ z : ℂ, ‖f n z - g z‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hl1.const_mul (Real.pi⁻¹ * δ⁻¹)
  filter_upwards [hlim.eventually (Iio_mem_nhds (half_pos hε))] with n hn z
  have hnorm : ‖av2 (f n - g) z‖ ≤
      8 * δ * B + Real.pi⁻¹ * δ⁻¹ * ∫ w : ℂ, ‖f n w - g w‖ := by
    calc
      _ ≤ ‖av2 (f n - g) z - c9C δ (f n - g) z‖ +
          ‖c9C δ (f n - g) z‖ := norm_le_norm_sub_add _ _
      _ ≤ 4 * δ * (2 * B) + Real.pi⁻¹ * δ⁻¹ * ∫ w : ℂ, ‖(f n - g) w‖ :=
        add_le_add (om9 hδ (by positivity)
          ((hf n).sub hg) (hs n) (hb n) z)
          (tVj hδ (hi n) z)
      _ = _ := by simp only [Pi.sub_apply]; ring
  rw [tVl (hf n) hg (hfs n) hgs (hfb n) hgb z] at hnorm
  rw [dist_comm, dist_eq_norm]
  exact hnorm.trans_lt (by nlinarith only [cQ, hn])
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology
namespace PoincareMT.amO
variable {E : Type*} [Qi E] [Qo ℂ E]
theorem tVr {h : ℂ → E} {R B : ℝ}
    (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ w, ‖h w‖ ≤ B) :
    Tendsto (av2 h) (cocompact ℂ) (𝓝 0) := by
  let : (cocompact ℂ).IsCountablyGenerated := by
    rw [← (cobounded_eq_cocompact (α := ℂ)), ← (comap_norm_atTop (E := ℂ))]
    infer_instance
  have hi := gsU hh hs hb
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have hp (w : ℂ) : Tendsto (fun z : ℂ => (z - w)⁻¹ • h w)
      (cocompact ℂ) (𝓝 0) := by
    have ht : Tendsto (fun z : ℂ => z - w) (cocompact ℂ) (cocompact ℂ) := by
      simpa only [sub_eq_add_neg, Homeomorph.coe_addRight] using
        (show Tendsto (Homeomorph.addRight (-w)) (cocompact ℂ) (cocompact ℂ) from
          le_of_eq (Homeomorph.addRight (-w)).map_cocompact)
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa only [cobounded_eq_cocompact] using
        (tendsto_inv₀_cobounded (α := ℂ))
    simpa only [zero_smul, Function.comp_apply] using (hinv.comp ht).smul_const (h w)
  have hbound : ∀ᶠ z in cocompact ℂ, ∀ᵐ w ∂volume,
      ‖(z - w)⁻¹ • h w‖ ≤ ‖h w‖ := by
    filter_upwards [hnorm.eventually (eventually_ge_atTop (R + 1))] with z hz
    filter_upwards with w
    by_cases hw : w ∈ closedBall (0 : ℂ) R
    · have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
      have hzw : 1 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
      rw [norm_smul, norm_inv]
      have hk : ‖z - w‖⁻¹ ≤ 1 := by
        simpa only [one_div, inv_one] using
          one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hzw
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (norm_nonneg (h w))
    · have hzero : h w = 0 := Function.notMem_support.mp (fun hw' => hw (hs hw'))
      simp only [hzero, smul_zero, norm_zero, le_refl]
  have hint : Tendsto (fun z => ∫ w : ℂ, (z - w)⁻¹ • h w)
      (cocompact ℂ) (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun w => ‖h w‖)
      (Eventually.of_forall fun z =>
        (ep6 hh hs hb z).aestronglyMeasurable)
      hbound hi.norm (ae_of_all _ hp)
  change Tendsto (fun z => (Real.pi : ℂ)⁻¹ • ∫ w : ℂ, (z - w)⁻¹ • h w)
    (cocompact ℂ) (𝓝 0)
  simpa only [smul_zero] using hint.const_smul (Real.pi : ℂ)⁻¹
end PoincareMT.amO
end
section
open Set Metric
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {E : Type*} [Qi E] [Qo ℂ E] [Qs E]
theorem tVd {h : ℂ → E} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : Qe ℝ 1 h)
    (hsupport : tsupport h ⊆ closedBall (0 : ℂ) R)
    (hbound : ∀ w ∈ closedBall (0 : ℂ) R, ‖fderiv ℝ h w‖ ≤ B) (z : ℂ) :
    ‖fderiv ℝ (av2 h) z‖ ≤ 8 * R * B := by
  have hs : Qb h :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hsupport
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [om8 hh hs]
  have tVg : Function.support (fun w => fderiv ℝ h w v) ⊆
      closedBall (0 : ℂ) R :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ v).trans hsupport)
  have ckJ (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) R) :
      ‖fderiv ℝ h w v‖ ≤ B * ‖v‖ :=
    ((fderiv ℝ h w).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbound w hw) (norm_nonneg v))
  exact (om4 hR (mul_nonneg hB (norm_nonneg v))
    ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    tVg ckJ z).trans_eq (by ring)
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.amO
variable {E : Type*} [Qi E]
theorem k2G {h : ℂ → E} {R B : ℝ}
    (hh : AEStronglyMeasurable h volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖h z‖ ≤ B) (p : ℝ≥0∞) : MemLp h p volume := by
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  have hk : MemLp h p (volume.restrict (closedBall (0 : ℂ) R)) :=
    MemLp.of_bound hh.restrict B (ae_of_all _ hb)
  have heq : (closedBall (0 : ℂ) R).indicator h = h :=
    indicator_eq_self.mpr hs
  rw [← heq]
  exact (memLp_indicator_iff_restrict measurableSet_closedBall).mpr hk
theorem omN
    {f : ℕ → ℂ → E} {g : ℂ → E} {R B : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) volume)
    (hg : AEStronglyMeasurable g volume)
    (hfs : ∀ n, Function.support (f n) ⊆ closedBall (0 : ℂ) R)
    (hgs : Function.support g ⊆ closedBall (0 : ℂ) R)
    (hfb : ∀ n z, ‖f n z‖ ≤ B) (hgb : ∀ z, ‖g z‖ ≤ B)
    (hconv : ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (p : ℕ) (hp : p ≠ 0) :
    Tendsto (fun n => ∫ z : ℂ, ‖f n z - g z‖ ^ p) atTop (𝓝 0) := by
  let bound : ℂ → ℝ := (closedBall (0 : ℂ) R).indicator (fun _ => (2 * B) ^ p)
  have hi : Integrable bound := by
    apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact integrableOn_const (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  have hdom (n : ℕ) : ∀ᵐ z ∂volume, ‖‖f n z - g z‖ ^ p‖ ≤ bound z := by
    filter_upwards with z
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · dsimp only [bound]
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), indicator_of_mem hz]
      have hnorm : ‖f n z - g z‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans ((add_le_add (hfb n z) (hgb z)).trans_eq (by ring))
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm p
    · have hf0 : f n z = 0 := Function.notMem_support.mp (fun h => hz (hfs n h))
      have hg0 : g z = 0 := Function.notMem_support.mp (fun h => hz (hgs h))
      simp only [bound, indicator_of_notMem hz, hf0, hg0, sub_self,
        norm_zero, zero_pow hp, le_refl]
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => ‖f n z - g z‖ ^ p) atTop (𝓝 0) := by
    filter_upwards [hconv] with z hz
    simpa only [sub_self, norm_zero, zero_pow hp] using
      (hz.sub (tendsto_const_nhds (x := g z))).norm.pow p
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := fun n z => ‖f n z - g z‖ ^ p) (f := fun _ => (0 : ℝ)) bound
    (fun n => ((hf n).sub hg).norm.pow p) hi hdom hlim
variable [InnerProductSpace ℝ E]
theorem tUJ
    {f : ℕ → ℂ → E} {g : ℂ → E} {R B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (hfs : ∀ n, Function.support (f n) ⊆ closedBall (0 : ℂ) R)
    (hgs : Function.support g ⊆ closedBall (0 : ℂ) R)
    (hfb : ∀ n z, ‖f n z‖ ≤ B) (hgb : ∀ z, ‖g z‖ ≤ B)
    (hconv : ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hint := omN (fun n => (hf n).1) hg.1
    hfs hgs hfb hgb hconv 2 (by norm_num)
  have heq (n : ℕ) : ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 =
      ∫ z : ℂ, ‖f n z - g z‖ ^ 2 := by
    rw [Lp.dzQ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g),
      (hf n).coeFn_toLp, hg.coeFn_toLp] with z hz hfn hgn
    rw [hz, Pi.sub_apply, hfn, hgn]
  have hsq : Tendsto (fun n => ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq] using hint
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
end PoincareMT.amO
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
universe u v
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M] {N : ℕ}
  {α : Type v}
noncomputable def axJ (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (q : α → M)
    (d : Fin 2 → α → Qa ℝ (Fin N)) (z : α) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, aTv g e (q z) (d i z) (d i z)
theorem h5w (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (p : M) (v : Qa ℝ (Fin N)) :
    0 ≤ aTv g e p v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (on7 g e p hv).le
theorem fJl (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) {c C : ℝ}
    (hb : ∀ p (v : Qa ℝ (Fin N)),
      c * ‖v‖ ^ 2 ≤ aTv g e p v v ∧
        aTv g e p v v ≤ C * ‖v‖ ^ 2)
    (q : α → M) (d : Fin 2 → α → Qa ℝ (Fin N)) (z : α) :
    (c / 2) * ∑ i, ‖d i z‖ ^ 2 ≤ axJ g e q d z ∧
      axJ g e q d z ≤ (C / 2) * ∑ i, ‖d i z‖ ^ 2 := by
  have hl := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (hb (q z) (d i z)).1)
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (hb (q z) (d i z)).2)
  simp only [← Finset.mul_sum] at hl hu
  constructor
  · unfold axJ
    nlinarith only [hl]
  · unfold axJ
    nlinarith only [hu]
variable [Qn α]
theorem gs1 (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (he : Qm (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qj (univ : Set M))
    {μ : Measure α} {q : α → M} {d : Fin 2 → α → Qa ℝ (Fin N)}
    (hq : AEStronglyMeasurable (fun z => e (q z)) μ) (hd : ∀ i, MemLp (d i) 2 μ) :
    Integrable (axJ g e q d) μ := by
  let : TopologicalSpace.PseudoMetrizableSpace M := hemb.toIsInducing.pseudoMetrizableSpace
  have hq' : AEStronglyMeasurable q μ := hemb.aestronglyMeasurable_comp_iff.mp hq
  have hH := (jsP g e he hinj).continuous
  have hpair : Qr (fun z : M × Qa ℝ (Fin N) =>
      aTv g e z.1 z.2 z.2) :=
    ((hH.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨c, C, _, _, hb⟩ := eqk g e he hinj compact
  have hterm (i : Fin 2) :
      Integrable (fun z => aTv g e (q z) (d i z) (d i z)) μ := by
    have hi := (memLp_two_iff_integrable_sq_norm (hd i).1).mp (hd i)
    apply (hi.const_mul C).mono'
      (hpair.comp_aestronglyMeasurable (hq'.prodMk (hd i).1))
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h5w g e (q z) (d i z))]
      exact (hb (q z) (d i z)).2)
  exact (integrable_finsetSum Finset.univ (fun i _ => hterm i)).const_mul (1 / 2 : ℝ)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
variable {t₀ t₁ : ℝ}
variable {F : bY n M (Set.Icc t₀ t₁)}
noncomputable def c9 : ℝ := 2 * Real.pi
noncomputable def oc (F : bY n M (Set.Icc t₀ t₁))
    (curve : ℝ → ℝ → M) (t x : ℝ) : ℝ :=
  (F.metric t).cV (curve x t)
    (jV (n := n) (fun y ↦ curve y t) x)
noncomputable def afv (F : bY n M (Set.Icc t₀ t₁))
    (curve : ℝ → ℝ → M) (t x : ℝ) : Qf (𝓡 n) (curve x t) :=
  (oc F curve t x)⁻¹ •
    jV (n := n) (fun y ↦ curve y t) x
namespace okS
end okS
open okS
end PoincareMT
end
section
set_option maxSynthPendingDepth 3
open AddCircle Set
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tMZ :
    ∃ B : dl0 (L := L) →L[ℂ]
        dl0 (L := L) →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      (∀ u v, aAw (L := L) 0 0 (by omega) (B u v) =
        aAw (L := L) 0 0 (by omega) u *
          aAw (L := L) 0 0 (by omega) v) ∧
      ‖B‖ ≤ 4 * ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
        csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ := by
  classical
  let H := lp (fun _ : ℤ => ℂ) 2
  let S := dl0 (L := L)
  let D := aAw (L := L) 0 0 (by omega)
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  have hD : Function.Injective D := c9e
  have hu (u : S) : ∃ g : C(AddCircle L, ℂ), ∀ x : ℝ,
      Qu (fun y : ℝ => D u (y : AddCircle L)) (g (x : AddCircle L)) x := u.property
  choose g hg using hu
  have hE (u : S) : bxS (D u) (g u) (hg u) = (u : H) :=
    hD (dO2 (D u) (g u) (hg u))
  have hprod (u v : S) : ∃ w : H, D w = D u * D v ∧
      ‖w‖ ≤ 2 * (‖D u‖ * ‖(v : H)‖ + ‖D v‖ * ‖(u : H)‖) := by
    obtain ⟨hfg, hbound⟩ := tMm (D u) (g u) (D v) (g v)
      (hg u) (hg v)
    refine ⟨bxS (D u * D v) (g u * D v + D u * g v) hfg,
      dO2 _ _ hfg, ?_⟩
    simpa only [hE] using hbound
  choose W hW hw9 using hprod
  let B₀ : S →ₗ[ℂ] S →ₗ[ℂ] H := LinearMap.mk₂ ℂ W
    (by
      intro u v w
      apply hD
      rw [hW, map_add, hW, hW]
      change D ((u : H) + (v : H)) * D w = _
      rw [map_add, add_mul])
    (by
      intro c u v
      apply hD
      rw [hW, map_smul, hW]
      change D (c • (u : H)) * D v = _
      rw [map_smul, smul_mul_assoc])
    (by
      intro u v w
      apply hD
      rw [hW, map_add, hW, hW]
      change D u * D ((v : H) + (w : H)) = _
      rw [map_add, mul_add])
    (by
      intro c u v
      apply hD
      rw [hW, map_smul, hW]
      change D u * D (c • (v : H)) = _
      rw [map_smul, mul_smul_comm])
  have hB (u v : S) : ‖B₀ u v‖ ≤ (4 * d) * ‖u‖ * ‖v‖ := by
    have hDu : ‖D u‖ ≤ d * ‖(u : H)‖ := hYl 0 0 (by omega) u
    have hDv : ‖D v‖ ≤ d * ‖(v : H)‖ := hYl 0 0 (by omega) v
    calc
      ‖B₀ u v‖ ≤ 2 * (‖D u‖ * ‖(v : H)‖ + ‖D v‖ * ‖(u : H)‖) := hw9 u v
      _ ≤ 2 * ((d * ‖(u : H)‖) * ‖(v : H)‖ + (d * ‖(v : H)‖) * ‖(u : H)‖) := by
        gcongr
      _ = (4 * d) * ‖u‖ * ‖v‖ := by change _ = (4 * d) * ‖(u : H)‖ * ‖(v : H)‖; ring
  refine ⟨B₀.mkContinuous₂ (4 * d) hB, ?_, ?_⟩
  · exact hW
  · exact B₀.mkContinuous₂_norm_le (by positivity) hB
theorem tIi :
    ∃ B : lp (fun _ : ℤ => ℂ) 2 →L[ℂ]
        lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      (∀ u v, aAw (L := L) 0 0 (by omega) (B u v) =
        aAw (L := L) 0 0 (by omega) u *
          aAw (L := L) 0 0 (by omega) v) ∧
      ‖B‖ ≤ 4 * ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
        csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ := by
  obtain ⟨tM0, lP, hnorm⟩ := tMZ (L := L)
  obtain ⟨B, hext, bHU⟩ := tLA
    (dl0 (L := L)) (dl0 (L := L))
    gsb gsb tM0
  refine ⟨B, ?_, bHU.trans hnorm⟩
  let D := aAw (L := L) 0 0 (by omega)
  have hd : DenseRange (dl0 (L := L)).subtypeL :=
    gsb.denseRange_val
  intro u v
  refine hd.induction_on₂ (p := fun a b => D (B a b) = D a * D b) ?_ ?_ u v
  · exact isClosed_eq (D.continuous.comp B.continuous₂)
      ((D.continuous.comp continuous_fst).mul (D.continuous.comp continuous_snd))
  · intro a b
    change D (B (a : lp (fun _ : ℤ => ℂ) 2) (b : lp (fun _ : ℤ => ℂ) 2)) = _
    rw [hext]
    exact lP a b
end PoincareMT.u9
end
section
open AddCircle
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
noncomputable def cP2 (ι : Type*) [Fintype ι] :
    (ι → lp (fun _ : ℤ => ℂ) 2) →L[ℂ] C(AddCircle L, ι → ℂ) := by
  let D := aAw (L := L) 0 0 (by omega)
  let A : (ι → lp (fun _ : ℤ => ℂ) 2) →ₗ[ℂ] C(AddCircle L, ι → ℂ) :=
    { toFun := fun u => ⟨fun x i => D (u i) x,
        continuous_pi (fun i => (D (u i)).continuous)⟩
      map_add' := by
        intro u v
        ext x i
        exact congrArg (fun f : C(AddCircle L, ℂ) => f x) (D.map_add (u i) (v i))
      map_smul' := by
        intro c u
        ext x i
        exact congrArg (fun f : C(AddCircle L, ℂ) => f x) (D.map_smul c (u i)) }
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  apply A.mkContinuous d
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  change ‖D (u i) x‖ ≤ d * ‖u‖
  exact ((D (u i)).norm_coe_le_norm x).trans
    ((hYl 0 0 (by omega) (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)))
theorem kYG {ι : Type*} [Fintype ι]
    (u : ι → lp (fun _ : ℤ => ℂ) 2) :
    ‖cP2 (L := L) ι u‖ ≤
      ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
        csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  change ‖aAw (L := L) 0 0 (by omega) (u i) x‖ ≤ _
  exact ((aAw (L := L) 0 0 (by omega) (u i)).norm_coe_le_norm x).trans
    ((hYl 0 0 (by omega) (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)))
end PoincareMT.u9
end
section
open Set
namespace Poincare.acI
theorem ojh
    {F V : ℝ → ℝ → ℝ} {p K a b : ℝ} (hp : 0 < p) (hab : a < b)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hmax : ∀ x t, t ∈ Ioo a b → 0 < F x t →
      IsLocalMax (fun y => F y t) x → V x t ≤ K * F x t)
    (oC : ∀ x, F x a ≤ 0) :
    ∀ x t, t ∈ Icc a b → F x t ≤ 0 := by
  have hcont : Qp
      (Function.uncurry (fun (q : Icc (0 : ℝ) p) t => F q t))
      (univ ×ˢ Icc a b) :=
    hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn (fun z hz => ⟨mem_univ z.1, hz.2⟩)
  have hcompact := tLS hab hcont
    (fun q t ht => hderiv q t ht)
    (fun q t ht hpos hq => hmax q t ht hpos <| by
      apply Filter.Eventually.of_forall
      intro x
      obtain ⟨y, hy, hxy⟩ := (hper t ⟨ht.1.le, ht.2.le⟩).exists_mem_Ico₀ hp x
      change F x t ≤ F q t
      rw [hxy]
      exact hq ⟨y, Ico_subset_Icc_self hy⟩)
    (fun q => oC q)
  intro x t ht
  obtain ⟨y, hy, hxy⟩ := (hper t ht).exists_mem_Ico₀ hp x
  rw [hxy]
  exact hcompact ⟨y, Ico_subset_Icc_self hy⟩ t ht
theorem k0q
    {F V A B C : ℝ → ℝ → ℝ} {p K a b : ℝ} (hp : 0 < p) (hab : a < b)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → 0 ≤ A x t)
    (hC : ∀ x t, t ∈ Ioo a b → C x t ≤ K)
    (aXY : ∀ x t, t ∈ Ioo a b →
      V x t ≤ A x t * deriv (deriv (fun y => F y t)) x +
        B x t * deriv (fun y => F y t) x + C x t * F x t)
    (oC : ∀ x, F x a ≤ 0) :
    ∀ x t, t ∈ Icc a b → F x t ≤ 0 := by
  refine ojh (K := K)
    hp hab hF hper hderiv ?_ oC
  intro x t ht hpos hmax
  have sO : Qr (fun y => F y t) := continuousOn_univ.mp <|
    hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y _ => ⟨mem_univ y, ht.1.le, ht.2.le⟩)
  have fO := hmax.deriv_eq_zero
  have kJ := PoincareMT.aO.jgN
    hmax sO.continuousAt
  have ae0r := mul_nonpos_of_nonneg_of_nonpos (hA x t ht) kJ
  have aQ9 := mul_le_mul_of_nonneg_right (hC x t ht) hpos.le
  have h := aXY x t ht
  rw [fO, mul_zero, add_zero] at h
  linarith
theorem tMB
    {F V A B : ℝ → ℝ → ℝ} {H H' D : ℝ → ℝ} {p K a b : ℝ}
    (hp : 0 < p) (hab : a < b)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → 0 ≤ A x t)
    (aXY : ∀ x t, t ∈ Ioo a b →
      V x t ≤ A x t * deriv (deriv (fun y => F y t)) x +
        B x t * deriv (fun y => F y t) x + K * F x t + D t)
    (hH : Qp H (Icc a b))
    (dzu : ∀ t ∈ Ioo a b, Qu H (H' t) t)
    (avZ : ∀ t ∈ Ioo a b, K * H t + D t ≤ H' t)
    (oC : ∀ x, F x a ≤ H a) :
    ∀ x t, t ∈ Icc a b → F x t ≤ H t := by
  have hcont : Qp (Function.uncurry (fun x t => F x t - H t))
      (univ ×ˢ Icc a b) :=
    hF.sub (hH.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  have hzero := k0q
    (F := fun x t => F x t - H t) (V := fun x t => V x t - H' t)
    (A := A) (B := B) (C := fun _ _ => K) (K := K) hp hab hcont
    (fun t ht x => by simp only [(hper t ht) x])
    (fun x t ht => (hderiv x t ht).sub (dzu t ht))
    hA (fun _ _ _ => le_rfl)
    (fun x t ht => by
      simp only [deriv_sub_const_fun, deriv_sub_const]
      linarith [aXY x t ht, avZ t ht])
    (fun x => sub_nonpos.mpr (oC x))
  intro x t ht
  exact sub_nonpos.mp (hzero x t ht)
theorem tMC
    {F V A B : ℝ → ℝ → ℝ} {p K d R a b : ℝ}
    (hp : 0 < p) (hab : a < b) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → 0 ≤ A x t)
    (aXY : ∀ x t, t ∈ Ioo a b →
      V x t ≤ A x t * deriv (deriv (fun y => F y t)) x +
        B x t * deriv (fun y => F y t) x + K * F x t + d)
    (oC : ∀ x, F x a ≤ R) :
    ∀ x t, t ∈ Icc a b →
      F x t ≤ (R + d * (t - a)) * Real.exp (K * (t - a)) := by
  apply tMB
    (D := fun _ => d)
    (H' := fun t => d * Real.exp (K * (t - a)) +
      K * ((R + d * (t - a)) * Real.exp (K * (t - a))))
    hp hab hF hper hderiv hA aXY
  · exact (by fun_prop : Continuous
      (fun t => (R + d * (t - a)) * Real.exp (K * (t - a)))).continuousOn
  · intro t _
    have hlin : Qu (fun s => R + d * (s - a)) d t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const a).const_mul d).const_add R
    have hexp : Qu (fun s => Real.exp (K * (s - a)))
        (Real.exp (K * (t - a)) * K) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const a).const_mul K).exp
    simpa only [Pi.mul_def, mul_assoc, mul_comm, mul_left_comm] using hlin.mul hexp
  · intro t ht
    have h := Real.one_le_exp_iff.mpr (mul_nonneg hK (sub_nonneg.mpr ht.1.le))
    nlinarith
  · simpa using oC
theorem tMD
    {F V A B C : ℝ → ℝ → ℝ} {p K L m a b : ℝ}
    (hp : 0 < p) (hab : a < b) (hm : 0 ≤ m)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → 0 ≤ A x t)
    (d5H : ∀ x t, t ∈ Ioo a b → -K ≤ C x t)
    (k0x : ∀ x t, t ∈ Ioo a b → C x t ≤ L)
    (aXY : ∀ x t, t ∈ Ioo a b →
      A x t * deriv (deriv (fun y => F y t)) x +
        B x t * deriv (fun y => F y t) x + C x t * F x t ≤ V x t)
    (oC : ∀ x, m ≤ F x a) :
    ∀ x t, t ∈ Icc a b → m * Real.exp (-K * (t - a)) ≤ F x t := by
  let H : ℝ → ℝ := fun t => m * Real.exp (-K * (t - a))
  have hH : Continuous H := by dsimp [H]; fun_prop
  have bRP : ∀ t, 0 ≤ H t := fun t => mul_nonneg hm (Real.exp_pos _).le
  have dzu : ∀ t, Qu H (-K * H t) t := by
    intro t
    simpa only [H, id_eq, mul_one, mul_assoc, mul_comm, mul_left_comm] using
      ((((hasDerivAt_id t).sub_const a).const_mul (-K)).exp.const_mul m)
  have hcont : Qp (Function.uncurry (fun x t => H t - F x t))
      (univ ×ˢ Icc a b) :=
    (hH.comp continuous_snd).continuousOn.sub hF
  have hzero := k0q
    (F := fun x t => H t - F x t) (V := fun x t => -K * H t - V x t)
    (A := A) (B := B) (C := C) (K := L) hp hab hcont
    (fun t ht x => by simp only [(hper t ht) x])
    (fun x t ht => (dzu t).sub (hderiv x t ht)) hA k0x
    (fun x t ht => by
      have fO : deriv (fun y => H t - F y t) = -deriv (fun y => F y t) := by
        ext y
        exact deriv_const_sub (H t)
      rw [fO, deriv.neg]
      simp only [Pi.neg_apply]
      have aQ9 := mul_le_mul_of_nonneg_right (d5H x t ht) (bRP t)
      nlinarith [aXY x t ht])
    (fun x => by simpa only [H, sub_self, mul_zero, Real.exp_zero, mul_one,
      sub_nonpos] using oC x)
  intro x t ht
  exact sub_nonpos.mp (hzero x t ht)
theorem h1H
    {f w : ℝ → ℝ} {x : ℝ} (hw : Qk ℝ w x)
    (hf' : Qk ℝ (deriv f) x) :
    w x * deriv (fun y => w y * deriv f y) x =
      w x ^ 2 * deriv (deriv f) x + (w x * deriv w x) * deriv f x := by
  change w x * deriv (w * deriv f) x = _
  rw [deriv_mul hw hf']
  ring
theorem tME
    {f w : ℝ → ℝ} {x : ℝ} (hmax : IsLocalMax f x)
    (hf : ContinuousAt f x) (hw : Qk ℝ w x)
    (hf' : Qk ℝ (deriv f) x) :
    w x * deriv (fun y => w y * deriv f y) x ≤ 0 := by
  change w x * deriv (w * deriv f) x ≤ 0
  rw [deriv_mul hw hf', hmax.deriv_eq_zero, mul_zero, zero_add, ← mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) <|
    PoincareMT.aO.jgN hmax hf
theorem jqY
    {F V w B : ℝ → ℝ → ℝ} {p K d R a b : ℝ}
    (hp : 0 < p) (hab : a < b) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hw : ∀ x t, t ∈ Ioo a b → Qk ℝ (fun y => w y t) x)
    (oD : ∀ x t, t ∈ Ioo a b → Qk ℝ (deriv (fun y => F y t)) x)
    (aXY : ∀ x t, t ∈ Ioo a b →
      V x t ≤ w x t * deriv (fun y => w y t * deriv (fun z => F z t) y) x +
        B x t * (w x t * deriv (fun y => F y t) x) + K * F x t + d)
    (oC : ∀ x, F x a ≤ R) :
    ∀ x t, t ∈ Icc a b →
      F x t ≤ (R + d * (t - a)) * Real.exp (K * (t - a)) := by
  refine tMC
    (A := fun x t => w x t ^ 2)
    (B := fun x t => w x t * deriv (fun y => w y t) x + B x t * w x t)
    hp hab hK hd hF hper hderiv (fun x t _ => sq_nonneg (w x t)) ?_ oC
  intro x t ht
  have h := aXY x t ht
  rw [h1H (hw x t ht) (oD x t ht)] at h
  nlinarith
theorem tMF
    {F V w B C : ℝ → ℝ → ℝ} {p K L m a b : ℝ}
    (hp : 0 < p) (hab : a < b) (hm : 0 ≤ m)
    (hF : Qp (Function.uncurry F) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => F x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qu (F x) (V x t) t)
    (hw : ∀ x t, t ∈ Ioo a b → Qk ℝ (fun y => w y t) x)
    (oD : ∀ x t, t ∈ Ioo a b → Qk ℝ (deriv (fun y => F y t)) x)
    (d5H : ∀ x t, t ∈ Ioo a b → -K ≤ C x t)
    (k0x : ∀ x t, t ∈ Ioo a b → C x t ≤ L)
    (aXY : ∀ x t, t ∈ Ioo a b →
      w x t * deriv (fun y => w y t * deriv (fun z => F z t) y) x +
        B x t * (w x t * deriv (fun y => F y t) x) + C x t * F x t ≤ V x t)
    (oC : ∀ x, m ≤ F x a) :
    ∀ x t, t ∈ Icc a b → m * Real.exp (-K * (t - a)) ≤ F x t := by
  refine tMD
    (A := fun x t => w x t ^ 2)
    (B := fun x t => w x t * deriv (fun y => w y t) x + B x t * w x t)
    hp hab hm hF hper hderiv (fun x t _ => sq_nonneg (w x t))
    d5H k0x ?_ oC
  intro x t ht
  have h := aXY x t ht
  rw [h1H (hw x t ht) (oD x t ht)] at h
  nlinarith
end Poincare.acI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
private theorem sqm
    {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (A : E →ₗ[ℝ] (Fin k → ℝ)) (B : E →ₗ[ℝ] ℝ) (hA : Surjective A)
    (hB : ∃ w, A w = 0 ∧ B w ≠ 0) :
    Surjective (fun v => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (B v) (A v)) := by
  intro z
  obtain ⟨v, hv⟩ := hA (fun i => z i.succ)
  obtain ⟨w, hw, hBw⟩ := hB
  refine ⟨v + ((z 0 - B v) / B w) • w, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  · simp [hv, hw]
variable {E : Type*} [Qi E] [Qo ℝ E]
  {M : Type*} [Qc M] [Qd E M]
  {k : ℕ} {f : M → Fin k → ℝ} {φ : M → ℝ}
  (hf : Qm 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f)
  (hφ : Qm 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ)
include hf hφ in
theorem sqn (x : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
    (sqo : ∃ w : Qf 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x w = 0 ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x w ≠ 0) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)) x) := by
  have h := sqm
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x).toLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x).toLinearMap hreg sqo
  have hcons (i : Fin (k + 1)) :
      Qm 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hφ
    · simpa only [Fin.cons_succ] using contMDiff_pi_space.mp hf j
  convert! h using 1
  funext w i
  rw [Poincare.Geometry.Manifold.dwU
    (fun i y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y) i) hcons]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have he := (Poincare.Geometry.Manifold.dwU
        (fun i y => f y i) (contMDiff_pi_space.mp hf) x w j).symm
    change mvfderiv 𝓘(ℝ, E) (fun y => f y j) x w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x) w j at he
    exact he
include hφ in
theorem sqp
    {m : ℕ} [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
    [Qg 𝓘(ℝ, E) ∞ M]
    (U : Opens M)
    (hreg : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (x : afj f U c) :
    let := ajb (m := m) hf U hreg c
    mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x ≠ 0 →
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)) (abe f U c x)) := by
  let := ajb (m := m) hf U hreg c
  dsimp only
  intro emD
  apply sqn hf hφ (abe f U c x)
    (hreg _ (x : U).2)
  have hw : ∃ w : Qf (𝓡 m) x,
      mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x w ≠ 0 := by
    by_contra! h
    apply emD
    ext w
    exact h w
  obtain ⟨w, hw⟩ := hw
  refine ⟨mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) x w, ?_, ?_⟩
  · have hr := kGg (m := m) hf U hreg c x
    have hm : mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) x w ∈
        (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) x).range := ⟨w, rfl⟩
    rw [hr] at hm
    exact hm
  · rwa [mfderiv_comp x ((hφ _).mdifferentiableAt (by simp))
      ((aF1 hf U hreg c x).mdifferentiableAt (by simp))] at hw
end Poincare.Geometry.Manifold.aEk
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
def jeh {M : Type*} [Qc M] {k : ℕ}
    (f : M → Fin k → ℝ) (φ : M → ℝ) (U : Opens M)
    (c : Fin k → ℝ) (t : ℝ) :
    akZ (φ ∘ abe f U c) ⊤ t ≃
      afj (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)) U
        (Fin.cons t c) where
  toFun x := ⟨(x.val.val : U), by
    funext i
    exact Fin.cases x.property (fun j => congrFun x.val.val.property j) i⟩
  invFun x := ⟨⟨⟨x.val, by
    funext i
    exact congrFun x.property i.succ⟩, trivial⟩, congrFun x.property 0⟩
  left_inv x := rfl
  right_inv x := rfl
@[simp] theorem aeWp
    {M : Type*} [Qc M] {k : ℕ}
    (f : M → Fin k → ℝ) (φ : M → ℝ) (U : Opens M)
    (c : Fin k → ℝ) (t : ℝ)
    (x : akZ (φ ∘ abe f U c) ⊤ t) :
    abe (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)) U
      (Fin.cons t c) (jeh f φ U c t x) =
        abe f U c (aai (φ ∘ abe f U c) ⊤ t x) := rfl
end Poincare.Geometry.Manifold.aEk
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
variable {m k : ℕ} {E : Type*} [Qi E] [Qo ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
  {M : Type*} [Qc M] [Qd E M] [Qg 𝓘(ℝ, E) ∞ M]
  {E' : Type*} [Qi E'] [Qo ℝ E']
  {H' : Type*} [Qc H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [Qc N] [Qd H' N]
  {f : M → Fin k → ℝ}
  (hf : Qm 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f) (c : Fin k → ℝ)
  (hreg : ∀ x : M, f x = c → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
theorem sqh (F : N → (f ⁻¹' {c} : Set M)) (x : N) :
    let := d2s (m := m) hf c hreg
    Je J (𝓡 m) ∞ F x ↔
      Je J 𝓘(ℝ, E) ∞ (fun y => (F y : M)) x := by
  let := d2s (m := m) hf c hreg
  constructor
  · intro hF
    exact (g6f hf c hreg (F x)).comp x hF
  · intro hF
    rw [contMDiffAt_iff_target]
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hF.continuousAt, ?_⟩
    have hc := (kGe (m := m) hf (F x) (hreg (F x) (F x).2)).contMDiffAt
      ((c65 (m := m) hf (F x) (hreg (F x) (F x).2)).open_source.mem_nhds
        (kGf hf (F x) (hreg (F x) (F x).2)))
    have r8 := contDiff_snd.contDiffAt.contMDiffAt.comp x (hc.comp x hF)
    convert! r8 using 1
theorem dwY (U : Opens M)
    (c61 : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
    (F : N → afj f U c) (x : N) :
    let := ajb (m := m) hf U c61 c
    Je J (𝓡 m) ∞ F x ↔
      Je J 𝓘(ℝ, E) ∞ (abe f U c ∘ F) x := by
  let := ajb (m := m) hf U c61 c
  have h := sqh (m := m) (J := J)
    (hf.comp contMDiff_subtype_val) c
    (fun y _ => fCs hf U c61 y) F x
  exact h.trans (ContMDiffAt.subtypeVal_comp_iff U (fun y => (F y : U)) x).symm
theorem nMj (U : Opens M)
    (c61 : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
    (F : N → afj f U c) {V : Set N} (hV : IsOpen V) :
    let := ajb (m := m) hf U c61 c
    Ql J (𝓡 m) ∞ F V ↔
      Ql J 𝓘(ℝ, E) ∞ (abe f U c ∘ F) V := by
  let := ajb (m := m) hf U c61 c
  constructor
  · intro hF x hx
    exact ((dwY hf c U c61 F x).mp
      ((hF x hx).contMDiffAt (hV.mem_nhds hx))).contMDiffWithinAt
  · intro hF x hx
    exact ((dwY hf c U c61 F x).mpr
      ((hF x hx).contMDiffAt (hV.mem_nhds hx))).contMDiffWithinAt
end Poincare.Geometry.Manifold.aEk
end
section
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold
private theorem spg
    {M : Type*} [Qc M] [T2Space M]
    [SecondCountableTopology M] [Jf M] [LocallyConnectedSpace M]
    [PreconnectedSpace M] (base : M) {C : Set M} (hC : Qj C) :
    ∃ L : Set M, Qj L ∧ IsConnected L ∧ C ⊆ L := by
  obtain ⟨U, ho, hc, hk, ake, hcover, _⟩ :=
    Poincare.jd0 base
  have hmono : Monotone U := monotone_nat_of_le_succ ake
  obtain ⟨j, hj⟩ := hC.elim_directed_cover U ho (by rw [hcover]; exact subset_univ C)
    hmono.directed_le
  exact ⟨closure (U j), hk j, (hc j).closure, hj.trans subset_closure⟩
theorem spi
    {n : ℕ} {M : Type*} [Qc M] [T2Space M]
    [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qg (𝓡 (n + 1)) ∞ M]
    [PreconnectedSpace M] [NoncompactSpace M]
    {C : Set M} (hC : Qj C) :
    ∃ Ω : Set M, Nonempty (auB (n + 1) Ω) ∧ C ⊆ Ω := by
  have : Nonempty M := by
    by_contra h
    let : IsEmpty M := not_nonempty_iff.mp h
    exact NoncompactSpace.noncompact_univ (X := M) isCompact_univ
  let : Jf M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin (n + 1))) M
  obtain ⟨L, hL, hconn, hCL⟩ :=
    spg (Classical.arbitrary M) hC
  obtain ⟨K, CS, hK, hLK, cj2, hemb⟩ :=
    spj (n := n)
      (E := EuclideanSpace ℝ (Fin (n + 1))) (by simp) hL
  let := CS
  let := cj2
  obtain ⟨V, VS, _, hV, hcV, hLV, hmV, heV⟩ :=
    spk hK hemb hconn hLK
  let := VS
  let := hmV
  exact ⟨interior V, jdY hV hcV heV, hCL.trans hLV⟩
theorem spm
    {n : ℕ} {M : Type*} [Qc M] [T2Space M]
    [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qg (𝓡 (n + 1)) ∞ M]
    [PreconnectedSpace M] [NoncompactSpace M] :
    ∃ Ω : ℕ → Set M,
      (∀ j, Nonempty (auB (n + 1) (Ω j))) ∧
      (∀ j, closure (Ω j) ⊆ Ω (j + 1)) ∧
      (⋃ j, Ω j) = univ := by
  classical
  let : Jf M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  let K := CompactExhaustion.choice M
  choose F hF hCF using fun C : {C : Set M // IsCompact C} =>
    spi (n := n) C.property
  let V : ℕ → {Ω : Set M // Nonempty (auB (n + 1) Ω)} :=
    Nat.rec ⟨F ⟨K 0, K.isCompact 0⟩, hF _⟩ fun j prev =>
      let C : {C : Set M // Qj C} :=
        ⟨closure prev.val ∪ K (j + 1),
          prev.property.some.isCompact_closure.union (K.isCompact _)⟩
      ⟨F C, hF C⟩
  refine ⟨fun j => (V j).val, fun j => (V j).property, ?_, ?_⟩
  · intro j x hx
    exact hCF ⟨closure (V j).val ∪ K (j + 1),
      (V j).property.some.isCompact_closure.union (K.isCompact _)⟩ (Or.inl hx)
  · apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j, hj⟩ := K.exists_mem x
    refine ⟨j, ?_⟩
    cases j with
    | zero => exact hCF _ hj
    | succ j => exact hCF _ (Or.inr hj)
end Poincare.Manifold
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT.d5
attribute [local instance] topologicalSpace chartedSpace abd
theorem yCE {n : ℕ} (C : d5 n) :
    ∃ b : ℕ → ℝ, ∃ d : ∀ i, c3t C 0 (b i),
      univ ×ˢ Ioi (0 : ℝ) ⊆ ⋃ i, (d i).domain := by
  classical
  let X := C.carrier × Ioi (0 : ℝ)
  have hd (x : X) : ∃ d : c3t C 0 (x.2.val + 1),
      (x.1, x.2.val) ∈ d.domain :=
    C.yCv ⟨x.2.property, by linarith⟩
  choose d hd using hd
  let U (x : X) : Set X := (fun y : X => (y.1, y.2.val)) ⁻¹' (d x).domain
  have hU (x : X) : U x ∈ 𝓝 x :=
    ((d x).aHN.preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).mem_nhds (hd x)
  obtain ⟨A, hA, hcover⟩ := TopologicalSpace.countable_cover_nhds hU
  obtain ⟨p, _⟩ := C.connected.nonempty
  let x₀ : X := (p, ⟨1, by norm_num⟩)
  have bz7 : A.Nonempty := by
    have hx : x₀ ∈ ⋃ x ∈ A, U x := hcover.symm ▸ mem_univ x₀
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp hx
    exact ⟨x, hx⟩
  obtain ⟨s, hs⟩ := hA.exists_eq_range bz7
  refine ⟨fun i => (s i).2.val + 1, fun i => d (s i), ?_⟩
  intro y hy
  let x : X := (y.1, ⟨y.2, hy.2⟩)
  have hx : x ∈ ⋃ z ∈ A, U z := hcover.symm ▸ mem_univ x
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
  rw [hs] at hz
  obtain ⟨i, rfl⟩ := hz
  exact mem_iUnion.mpr ⟨i, hxz⟩
theorem yCG
    {n : ℕ} (C : d5 n) (b : ℕ → ℝ)
    (d : ∀ i, c3t C 0 (b i))
    (hcover : univ ×ˢ Ioi (0 : ℝ) ⊆ ⋃ i, (d i).domain)
    (F : ℕ → C.carrier × ℝ → ℝ)
    (f : ∀ i, (d i).bhL → ℝ) (hf : ∀ i, Qr (f i))
    (hlim : ∀ i, TendstoUniformly
      (fun k (z : (d i).bhL) => F k ((d i).param z.val)) (f i) atTop) :
    ∃ l : C.carrier × ℝ → ℝ, Qp l (univ ×ˢ Ioi (0 : ℝ)) ∧
      TendstoLocallyUniformlyOn F l atTop (univ ×ˢ Ioi (0 : ℝ)) := by
  let l : C.carrier × ℝ → ℝ := fun z => atTop.limUnder (fun k => F k z)
  have heq (i : ℕ) (z : (d i).bhL) : l ((d i).param z.val) = f i z :=
    ((hlim i).tendsto_at z).limUnder_eq
  have hdomain (i : ℕ) (z : (d i).domain) : l z.val = f i ((d i).toCoordinates z) := by
    rw [← heq, (d i).p4Q]
  have hcont (i : ℕ) : Qp l (d i).domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq' : (d i).domain.domRestrict l = f i ∘ (d i).toCoordinates := by
      funext z
      exact hdomain i z
    rw [heq']
    exact (hf i).comp (d i).yCu
  have huni (i : ℕ) : Qq F l atTop (d i).domain := by
    intro u hu
    filter_upwards [hlim i u hu] with k hk z hz
    have h := hk ((d i).toCoordinates ⟨z, hz⟩)
    rw [(d i).p4Q, ← hdomain] at h
    exact h
  refine ⟨l, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    exact ((hcont i z hi).continuousAt ((d i).aHN.mem_nhds hi)).continuousWithinAt
  · intro u hu z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    exact ⟨(d i).domain, mem_nhdsWithin_of_mem_nhds ((d i).aHN.mem_nhds hi), huni i u hu⟩
end PoincareMT.d5
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qn M] [Qv M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qw M]
theorem yyt
    (F : bY n M (Iic 0)) (κ : ℝ)
    (hclosed : ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ q ∈ (F.metric t).ball p r,
        |(F.connection s).iQ q| ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤
        m7 (F.metric t) ((F.metric t).ball p r)) :
    aBl F κ := by
  intro r₀ _ t ht p r hr _ kq
  have cQ (ρ : ℝ) (hρ : ρ ∈ Ioo 0 r) :
      ENNReal.ofReal (κ * ρ ^ n) ≤
        m7 (F.metric t) ((F.metric t).ball p r) := by
    have hsq : ρ ^ 2 < r ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hball : (F.metric t).ball p ρ ⊆ (F.metric t).ball p r := by
      intro q hq
      exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hρ.2.le)
    apply (hclosed t ht p ρ hρ.1 ?_).trans (measure_mono hball)
    intro s hs q hq
    have htime : s ∈ Ioc (t - r ^ 2) t := ⟨by linarith [hs.1], hs.2⟩
    apply (kq s htime q (hball hq)).trans
    gcongr <;> linarith [hρ.1, hρ.2]
  have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal (κ * ρ ^ n)) (𝓝[<] r)
      (𝓝 (ENNReal.ofReal (κ * r ^ n))) :=
    ENNReal.tendsto_ofReal
      ((continuous_const.mul (continuous_id.pow n)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
  apply le_of_tendsto hlim
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[<] r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hpos] with ρ hlt hpos'
  exact cQ ρ ⟨hpos', hlt⟩
end PoincareMT
end
section
namespace PoincareMT
structure p23 where
  ewx : ℝ
  lPo : 0 < ewx
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Pointwise Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {F G : bY n M (Iic 0)} {a : ℝ} (ha : 0 < a)
  (d7 : ∀ t x (v w : Qf (𝓡 n) x),
    (G.metric t).inner x v w = a⁻¹ * (F.metric (a * t)).inner x v w)
  (hscalar : ∀ t x, (G.connection t).aF x =
    a * (F.connection (a * t)).aF x)
omit [Qg (𝓡 n) ∞ M] in
private theorem yzO {γ : ℝ → M} {s : ℝ}
    (hγ : Qt 𝓘(ℝ, ℝ) (𝓡 n) γ (a * s)) :
    jV (n := n) (fun r => γ (a * r)) s =
      a • jV (n := n) γ (a * s) := by
  have hd : Qu (fun r : ℝ => a * r) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a * r) s 1 = a := by
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (mfderiv_eq_fderiv (f := fun r : ℝ => a * r) (x := s))).trans
      ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hd.hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ a))
  have hchain := mfderiv_comp_apply s (f := fun r : ℝ => a * r) (g := γ)
    hγ hd.differentiableAt.mdifferentiableAt (1 : Qf 𝓘(ℝ, ℝ) s)
  have anc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => a * r) s 1 =
      a • (1 : TangentSpace 𝓘(ℝ, ℝ) s) := by rw [hlin]; simp
  rw [anc, map_smul] at hchain
  change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ fun r : ℝ => a * r) s) 1 = _
  simpa only [jV, Function.comp_apply] using hchain
include ha d7 hscalar in
private theorem p3H {γ : ℝ → M} {s : ℝ}
    (hγ : Qt 𝓘(ℝ, ℝ) (𝓡 n) γ (a * s)) :
    aBX G 0 (fun r => γ (a * r)) s =
      Real.sqrt a * aBX F 0 γ (a * s) := by
  rw [aBX, yzO hγ, hscalar, d7]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [aBX, Real.sqrt_mul ha.le]
  rw [show a * (0 - s) = 0 - a * s by ring]
  have yT := Real.sq_sqrt ha.le
  field_simp
  rw [yT]
  ring
namespace adA
include ha d7 hscalar in
def cmV {b : ℝ} (hb : 0 < b) (p : adA F 0 0 (a * b)) :
    adA G 0 0 b where
  curve := fun s => p.curve (a * s)
  nonnegative := le_rfl
  ordered := hb
  bhj := by simp
  agF := fun s hs => by change 0 - s ≤ 0; linarith [hs.1]
  continuous := p.continuous.comp (continuous_const.mul continuous_id).continuousOn
    (fun s hs => ⟨mul_nonneg ha.le hs.1, mul_le_mul_of_nonneg_left hs.2 ha.le⟩)
  regular := p.regular.comp
    (contMDiff_const.mul contMDiff_id).contMDiffOn
    (fun s hs => ⟨mul_pos ha hs.1, mul_lt_mul_of_pos_left hs.2 ha⟩)
  a1G := by
    have h := (p.a1G.comp_mul_left (c := a)).const_mul (Real.sqrt a)
    simp only [zero_div, mul_div_cancel_left₀ b ha.ne'] at h
    apply h.congr_uIoo
    intro s hs
    rw [uIoo_of_le hb.le] at hs
    have hs' : a * s ∈ Ioo (0 : ℝ) (a * b) :=
      ⟨mul_pos ha hs.1, mul_lt_mul_of_pos_left hs.2 ha⟩
    exact (p3H ha d7 hscalar
      ((p.regular.contMDiffAt (isOpen_Ioo.mem_nhds hs')).mdifferentiableAt one_ne_zero)).symm
theorem yzP {b : ℝ} (hb : 0 < b)
    (p : adA F 0 0 (a * b)) :
    ag4 G 0 0 b (p.cmV ha d7 hscalar hb).curve =
      ag4 F 0 0 (a * b) p.curve / Real.sqrt a := by
  change (∫ s in 0..b, aBX G 0 (fun r => p.curve (a * r)) s) = _
  have heq : (∫ s in 0..b, aBX G 0 (fun r => p.curve (a * r)) s) =
      ∫ s in 0..b, Real.sqrt a * aBX F 0 p.curve (a * s) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb.le
    intro s hs
    have hs' : a * s ∈ Ioo (0 : ℝ) (a * b) :=
      ⟨mul_pos ha hs.1, mul_lt_mul_of_pos_left hs.2 ha⟩
    exact p3H ha d7 hscalar
      ((p.regular.contMDiffAt (isOpen_Ioo.mem_nhds hs')).mdifferentiableAt one_ne_zero)
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ ha.ne', mul_zero]
  change Real.sqrt a * (a⁻¹ * ag4 F 0 0 (a * b) p.curve) = _
  have yT := Real.sq_sqrt ha.le
  have hpos := Real.sqrt_pos.mpr ha
  field_simp
  rw [yT]
end adA
include ha d7 hscalar in
private theorem p3I {b L : ℝ} (hb : 0 < b) {x y : M}
    (hL : ∃ p : adA F 0 0 (a * b), p.curve 0 = x ∧
      p.curve (a * b) = y ∧ L = ag4 F 0 0 (a * b) p.curve) :
    ∃ p : adA G 0 0 b, p.curve 0 = x ∧ p.curve b = y ∧
      L / Real.sqrt a = ag4 G 0 0 b p.curve := by
  obtain ⟨p, hp0, hpb, rfl⟩ := hL
  refine ⟨p.cmV ha d7 hscalar hb, ?_, hpb, ?_⟩
  · simpa [adA.cmV] using hp0
  · exact (p.yzP ha d7 hscalar hb).symm
include ha d7 hscalar in
theorem yzQ {b : ℝ} (hb : 0 < b) (x y : M) :
    aat G 0 x y b = aat F 0 x y (a * b) := by
  have yzR : ∀ t x (v w : Qf (𝓡 n) x),
      (F.metric t).inner x v w = (a⁻¹)⁻¹ * (G.metric (a⁻¹ * t)).inner x v w := by
    intro t x v w
    rw [d7, inv_inv, mul_inv_cancel_left₀ ha.ne']
    field_simp
  have yzS : ∀ t x, (F.connection t).aF x =
      a⁻¹ * (G.connection (a⁻¹ * t)).aF x := by
    intro t x
    rw [hscalar, mul_inv_cancel_left₀ ha.ne', inv_mul_cancel_left₀ ha.ne']
  let S : Set ℝ := {L | ∃ p : adA F 0 0 (a * b),
    p.curve 0 = x ∧ p.curve (a * b) = y ∧ L = ag4 F 0 0 (a * b) p.curve}
  let T : Set ℝ := {L | ∃ p : adA G 0 0 b,
    p.curve 0 = x ∧ p.curve b = y ∧ L = ag4 G 0 0 b p.curve}
  have hset : T = (Real.sqrt a)⁻¹ • S := by
    ext L
    constructor
    · intro hL
      have hL' : ∃ p : adA G 0 0 (a⁻¹ * (a * b)), p.curve 0 = x ∧
          p.curve (a⁻¹ * (a * b)) = y ∧
          L = ag4 G 0 0 (a⁻¹ * (a * b)) p.curve := by
        rw [inv_mul_cancel_left₀ ha.ne']
        exact hL
      have hinv := p3I (inv_pos.mpr ha) yzR yzS
        (mul_pos ha hb) hL'
      refine ⟨L / Real.sqrt a⁻¹, hinv, ?_⟩
      simp only [Real.sqrt_inv, div_inv_eq_mul, smul_eq_mul]
      field_simp
    · rintro ⟨L, hL, rfl⟩
      simpa only [T, Set.mem_ofPred_eq, smul_eq_mul, div_eq_mul_inv, mul_comm] using
        p3I ha d7 hscalar hb hL
  rw [aat, dif_pos hb, aat, dif_pos (mul_pos ha hb)]
  change sInf T / (2 * Real.sqrt b) = sInf S / (2 * Real.sqrt (a * b))
  rw [hset, Real.sInf_smul_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a)),
    smul_eq_mul, Real.sqrt_mul ha.le]
  ring
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal BigOperators
universe u
namespace PoincareMT.oz
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qn M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
theorem p3D (K : oz n M)
    (aDO : (K.flow.connection 0).adt) : 2 ≤ n := by
  by_contra hn
  obtain ⟨x, hx⟩ := K.a6N 0 le_rfl
  apply hx
  have hdim : Module.finrank ℝ (Qf (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  have xO (i j k l : Fin (Module.finrank ℝ (Qf (𝓡 n) x))) :
      (K.flow.connection 0).jW x
        ((K.flow.metric 0).orthonormalBasis x i)
        ((K.flow.metric 0).orthonormalBasis x j)
        ((K.flow.metric 0).orthonormalBasis x k)
        ((K.flow.metric 0).orthonormalBasis x l) = 0 := by
    have hkl : k = l := by
      apply Fin.ext
      have hk := k.isLt
      have hl := l.isLt
      omega
    subst l
    have hs := (aDO.2.2.2.1 x
      ((K.flow.metric 0).orthonormalBasis x i)
      ((K.flow.metric 0).orthonormalBasis x j)
      ((K.flow.metric 0).orthonormalBasis x k)
      ((K.flow.metric 0).orthonormalBasis x k)).1
    linarith
  simp [aO.iQ, xO]
theorem yzG (K : oz n M)
    (t : ℝ) (ht : t ≤ 0) (p : M) (r : ℝ) (hr : 0 < r)
    (hbound : ∀ s ∈ Icc (t - r ^ 2) t, ∀ q ∈ (K.flow.metric t).ball p r,
      (K.flow.connection s).iQ q ≤ r⁻¹ ^ 2) :
    ENNReal.ofReal (K.kappa * r ^ n) ≤
      (K.flow.metric t).e6 ((K.flow.metric t).ball p r) := by
  rw [← auP]
  apply K.asd r hr t ht p r hr le_rfl
  intro s hs q hq
  rw [abs_of_nonneg (show 0 ≤ (K.flow.connection s).iQ q from
    Real.sqrt_nonneg _)]
  exact hbound s ⟨hs.1.le, hs.2⟩ q hq
end PoincareMT.oz
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qn M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
structure aFS (K : oz n M)
    (p : M) (b : ℝ) where
  scale : ℝ
  baS : scale = (K.flow.connection b).aF p
  iO : 0 < scale
  target : oz n M
  dTi : target.kappa = K.kappa
  ahN : ∀ s : ℝ, ∀ x : M, ∀ v w : Qf (𝓡 n) x,
    (target.flow.metric s).inner x v w =
      scale * (K.flow.metric (b + s / scale)).inner x v w
  scalar_eq : ∀ s : ℝ, s ≤ 0 → ∀ x : M,
    (target.flow.connection s).aF x =
      (K.flow.connection (b + s / scale)).aF x / scale
  bEU : ∀ s : ℝ, s ≤ 0 → ∀ x : M,
    (target.flow.connection s).iQ x =
      (K.flow.connection (b + s / scale)).iQ x / scale
  bk0 :
    (target.flow.connection 0).aF p = 1
structure mbX (K : oz n M) where
  ahx : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
    0 < (K.flow.connection t).aF x
  yx6 : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
    (K.flow.connection t).iQ x ≤
      (K.flow.connection t).aF x
  yx7 : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
    (K.flow.connection t).aF x ≤
      (n : ℝ) * (K.flow.connection t).iQ x
  e4_nonnegative : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
    ∀ v : Qf (𝓡 n) x,
    0 ≤ (K.flow.connection t).e4 x v v
  e4_upper_bound : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
    ∀ v : Qf (𝓡 n) x,
    (K.flow.connection t).e4 x v v ≤
      (K.flow.connection t).aF x *
        (K.flow.metric t).inner x v v
  eWz : ∀ t : ℝ, t ≤ 0 → ∀ x : M,
    ∃ dR : ℝ,
      HasDerivWithinAt
        (fun s ↦ (K.flow.connection s).aF x) dR
        (Set.Iic 0) t ∧ 0 ≤ dR
  cS9 : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M,
    (K.flow.connection s).aF x ≤
      (K.flow.connection t).aF x
  gKR : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M,
    ∀ v : Qf (𝓡 n) x,
    (K.flow.metric t).inner x v v ≤ (K.flow.metric s).inner x v v
  fph : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x y : M,
    (K.flow.metric t).edist x y ≤ (K.flow.metric s).edist x y
  dp9 : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ x : M, ∀ r : ℝ,
    RiemannianMetric.ball (K.flow.metric s) x r ⊆
      RiemannianMetric.ball (K.flow.metric t) x r
  bmQ : ∀ t b : ℝ, t ≤ b → b ≤ 0 → ∀ x : M,
    (K.flow.connection t).iQ x ≤
      (K.flow.connection b).aF x
  yya : ∀ (b : ℝ), b ≤ 0 → ∀ (A : Set M) (C : ℝ),
    (∀ x ∈ A, (K.flow.connection b).aF x ≤ C) →
    ∀ t, t ≤ b → ∀ x ∈ A,
      (K.flow.connection t).iQ x ≤ C
  pvG : ∀ b : ℝ, b ≤ 0 → ∃ C : ℝ, 0 < C ∧
    ∀ t, t ≤ b → ∀ x : M,
      |(K.flow.connection t).iQ x| ≤ C
  normalization : ∀ (p : M) (b : ℝ), b ≤ 0 →
    aFS K p b
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qn M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
abbrev gFM := {r : ℝ // 0 < r}
noncomputable def cS7 (g : RiemannianMetric n M) (p : M)
    (r : gFM) : ℝ≥0∞ :=
  m7 g (g.ball p r.1) / ENNReal.ofReal r.1 ^ n
noncomputable def aEt (g : RiemannianMetric n M) (p : M) : ℝ≥0∞ :=
  sInf (Set.range (cS7 g p))
def p5w (g : RiemannianMetric n M) (p : M) : Prop :=
  Filter.Tendsto (cS7 g p) Filter.atTop
    (𝓝 (aEt g p))
def p5x (g : RiemannianMetric n M) : Prop :=
  ∀ p q : M, aEt g p = aEt g q
def flB (g : RiemannianMetric n M) (p : M) : Prop :=
  Antitone (cS7 g p)
def cSt {M3 : Type u} [Qc M3]
    [Qd (Qa ℝ (Fin 3)) M3]
    [Qg (𝓡 3) ∞ M3] {g : RiemannianMetric 3 M3}
    (D : aO g) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : M3, ∀ u v : Qf (𝓡 3) x,
    D.jW x u v u v = c *
      (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)
def aWx {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M] [Qn M] [Qv M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
    (K : oz 3 M) : Prop :=
  ∀ t : ℝ, t ≤ 0 → cSt (K.flow.connection t)
def gED {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qg (𝓡 n) ∞ M] [Qn M] [Qv M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [Qw M]
    (K : oz n M) : Prop :=
  ∀ t : ℝ, t ≤ 0 → ∀ p : M, aEt (K.flow.metric t) p = 0
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem jgH (g : RiemannianMetric n M)
    (F : aW → M) (z : aW) :
    Matrix.det (xZ g F z) ≠ 0 ↔
      LinearIndependent ℝ (fun i : Fin 2 =>
        mfderiv (𝓡 2) (𝓡 n) F z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)
    (v := fun i : Fin 2 =>
      mfderiv (𝓡 2) (𝓡 n) F z (EuclideanSpace.basisFun (Fin 2) ℝ i))
theorem yxd (g h : RiemannianMetric n M)
    (F : aW → M) (z : aW) :
    Matrix.det (xZ g F z) = 0 ↔ Matrix.det (xZ h F z) = 0 := by
  exact not_iff_not.mp
    ((jgH g F z).trans (jgH h F z).symm)
theorem yxe (g h : RiemannianMetric n M)
    (F : aW → M) (z : aW) (hz : Matrix.det (xZ g F z) = 0) :
    abV h F z = 0 := by
  simp only [abV, (yxd g h F z).mp hz,
    max_self, Real.sqrt_zero]
theorem p2N {g : RiemannianMetric n M}
    (D : aO g) (f : aZ → M) (z : aW)
    (hz : Matrix.det (xZ g (f ∘ aeJ) z) = 0) :
    bKW D f z = 0 := by
  simp only [bKW, hz, if_true]
theorem yxf {J : Set ℝ}
    (F : bY n M J) (f : aZ → M) (z : aW) (t : ℝ)
    (hz : Matrix.det (xZ (F.metric t) (f ∘ aeJ) z) = 0) :
    HasDerivWithinAt (fun s => a3S (F.metric s) f z)
      (-bKW (F.connection t) f z) J t := by
  rw [p2N (F.connection t) f z hz, neg_zero]
  have hzero : (fun s => a3S (F.metric s) f z) = fun _ => (0 : ℝ) := by
    funext s
    exact yxe (F.metric t) (F.metric s)
      (f ∘ aeJ) z hz
  rw [hzero]
  exact hasDerivWithinAt_const _ _ _
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
structure bep {n : ℕ} {M : ℕ → Type u}
    [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (p : ∀ k, M k) (A : ℝ) where
  f9 : d5.{0} n
  adP : f9.metric
  base : f9.carrier
  subsequence : ℕ → ℕ
  ahP : Jd subsequence
  exhaustion : ℕ → Set f9.carrier
  ae9 : letI := f9.topologicalSpace
    ∀ j, IsOpen (exhaustion j)
  bhm : letI := f9.topologicalSpace
    ∀ j, IsConnected (exhaustion j)
  a1H : ∀ j, base ∈ exhaustion j
  aWt : letI := f9.topologicalSpace
    ∀ j, Qj (closure (exhaustion j))
  bkG : letI := f9.topologicalSpace
    ∀ j, closure (exhaustion j) ⊆ exhaustion (j + 1)
  aR6 : (⋃ j, exhaustion j) = univ
  embedding : ∀ j, f9.carrier → M (subsequence j)
  bCJ : letI := f9.topologicalSpace
    ∀ j, Topology.IsOpenEmbedding (fun x : exhaustion j => embedding j x)
  aRj : letI := f9.topologicalSpace
    letI := f9.chartedSpace
    ∀ j, Jc (𝓡 n) (𝓡 n) ∞ (embedding j) (exhaustion j)
  ay7 : ∀ j, embedding j base = p (subsequence j)
  cRq : letI := f9.topologicalSpace
    letI := f9.chartedSpace
    letI := f9.isManifold
    ∀ q m K, Qj K → K ⊆ (extChartAt (𝓡 n) q).target →
      Qq
        (fun j => iteratedFDeriv ℝ m ((g (subsequence j)).c7
          (embedding j ∘ (extChartAt (𝓡 n) q).symm)))
        (iteratedFDeriv ℝ m (adP.c7
          (extChartAt (𝓡 n) q).symm)) atTop K
  mfn : letI := f9.topologicalSpace
    ∀ B : ℝ, B < A → ∃ l : ℕ, ∀ᶠ j in atTop, ∀ q ∈ frontier (exhaustion l),
      ENNReal.ofReal B ≤ (g (subsequence j)).edist (p (subsequence j)) (embedding j q)
noncomputable def bep.reindex
    {n : ℕ} {M : ℕ → Type u} [∀ k : ℕ, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
    {φ : ℕ → ℕ} (hφ : Jd φ)
    (G : bep (fun k => g (φ k)) (fun k => p (φ k)) A) :
    bep g p A where
  f9 := G.f9
  adP := G.adP
  base := G.base
  subsequence := φ ∘ G.subsequence
  ahP := hφ.comp G.ahP
  exhaustion := G.exhaustion
  ae9 := G.ae9
  bhm := G.bhm
  a1H := G.a1H
  aWt := G.aWt
  bkG := G.bkG
  aR6 := G.aR6
  embedding := G.embedding
  bCJ := G.bCJ
  aRj := G.aRj
  ay7 := G.ay7
  cRq := G.cRq
  mfn := G.mfn
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30
def cTX : Prop :=
  ∀ {n : ℕ} {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J : Set ℝ} (aeN : ℕ → bY n M J)
    (g : ℝ → RiemannianMetric n M),
    UniqueDiffOn ℝ J → RiemannianMetric.ahF g J →
    (∀ (x : M) (r : ℕ) (K : Set (ℝ × Qa ℝ (Fin n))),
      Qj K → K ⊆ J ×ˢ (extChartAt (𝓡 n) x).target → Qq
        (fun k => iteratedFDerivWithin ℝ r
          (fun p : ℝ × Qa ℝ (Fin n) =>
            ((aeN k).metric p.1).c7 (extChartAt (𝓡 n) x).symm p.2)
          (J ×ˢ (extChartAt (𝓡 n) x).target))
        (iteratedFDerivWithin ℝ r
          (fun p : ℝ × Qa ℝ (Fin n) =>
            (g p.1).c7 (extChartAt (𝓡 n) x).symm p.2)
          (J ×ˢ (extChartAt (𝓡 n) x).target)) atTop K) →
      ∃ F : bY n M J, F.metric = g
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe uI uM
namespace PoincareMT.M30
def deh : Prop :=
  ∀ {n : ℕ} {α : Type uI} {M : α → Type uM}
    [∀ w, Qc (M w)]
    [∀ w, Qd (Qa ℝ (Fin n)) (M w)]
    [∀ w, Qg (𝓡 n) ∞ (M w)]
    (l : Filter α) (J : α → Set ℝ) (F : ∀ w, bY n (M w) (J w))
    (U : α → Set (Qa ℝ (Fin n)))
    (e : ∀ w, Qa ℝ (Fin n) → M w)
    (T S : α → Set (ℝ × Qa ℝ (Fin n))),
    (∀ w, UniqueDiffOn ℝ (J w)) →
    (∀ w, IsOpen (U w)) →
    (∀ w, Ql (𝓡 n) (𝓡 n) ∞ (e w) (U w)) →
    (∀ w y, y ∈ U w → (mfderiv (𝓡 n) (𝓡 n) (e w) y).IsInvertible) →
    (∀ w, T w ⊆ interior (J w) ×ˢ U w) →
    (∀ w, S w ⊆ (J w ×ˢ U w) ∩ closure (T w)) →
    (∀ q, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ T w, ∀ j ≤ q,
      ‖iteratedFDeriv ℝ j ((F w).metric z.1 |>.c7 (e w)) z.2‖ ≤ B) →
    ∀ {a : ℝ}, 0 < a →
    (∀ᶠ w in l, ∀ z ∈ T w, ∀ v,
      a * ‖v‖ ^ 2 ≤ ((F w).metric z.1).c7 (e w) z.2 v v) →
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w in l, ∀ z ∈ S w,
      ‖iteratedFDerivWithin ℝ m
        (fun z => ((F w).metric z.1).c7 (e w) z.2)
        (J w ×ˢ U w) z‖ ≤ B
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M30
theorem yR1
    {n : ℕ} {S : Type u} {N : Type v}
    [Qc S] [Qc N]
    [Qd (Qa ℝ (Fin n)) S]
    [Qd (Qa ℝ (Fin (n + 1))) N]
    [Qg (𝓡 n) ∞ S] [Qg (𝓡 (n + 1)) ∞ N]
    [T3Space S] [CompactSpace S]
    (g : RiemannianMetric (n + 1) N) (dQ : ℝ → N → N) (j : S → N)
    (aaV : ∀ t : ℝ, Qm (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (dQ t))
    (hact : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (d7 : ∀ (t : ℝ) (x : N) (a b : Qf (𝓡 (n + 1)) x),
      g.inner (dQ t x) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (dQ t) x a)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (dQ t) x b) = g.inner x a b) :
    letI := RiemannianMetric.aAN (n := n) (M := S)
    letI := RiemannianMetric.aKB (n := n) (M := S)
    let Xi : S × ℝ → N := fun z => dQ z.2 (j z.1)
    ∀ hXi : IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Xi,
      mC (g.atF Xi hXi) := by
  let : Qd (Qa ℝ (Fin n) × ℝ) (S × ℝ) :=
    prodChartedSpace (Qa ℝ (Fin n)) S ℝ ℝ
  let := RiemannianMetric.aAN (n := n) (M := S)
  let := RiemannianMetric.aKB (n := n) (M := S)
  dsimp only
  intro hXi
  let Xi : S × ℝ → N := fun z => dQ z.2 (j z.1)
  let G := g.atF Xi hXi
  let e : (S × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ (S × ℝ) := by
    refine { toEquiv := Equiv.refl _
             contMDiff_toFun := ?_
             contMDiff_invFun := ?_ }
    · change Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (id : S × ℝ → _)
      rw [← modelWithCornersSelf_prod]
      exact Poincare.Manifold.jd1 (M := S × ℝ)
        (RiemannianMetric.alu n)
    · change Qm (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (id : S × ℝ → _)
      rw [← modelWithCornersSelf_prod]
      exact Poincare.Manifold.jd2 (M := S × ℝ)
        (RiemannianMetric.alu n)
  have hf : Qm (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (Prod.snd : S × ℝ → ℝ) := by
    have hs : Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : S × ℝ → ℝ) := contMDiff_snd
    exact hs.comp e.symm.contMDiff
  let Psi (t : ℝ) (z : S × ℝ) : S × ℝ := (z.1, z.2 + t)
  have aMq (t : ℝ) : Qm (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Psi t) := by
    have hs : Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : S × ℝ => (z.1, z.2 + t)) :=
      contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
    exact e.contMDiff.comp (hs.comp e.symm.contMDiff)
  have hequiv (t : ℝ) : Xi ∘ Psi t = dQ t ∘ Xi := by
    funext z
    change dQ (z.2 + t) (j z.1) = dQ t (dQ z.2 (j z.1))
    rw [add_comm z.2 t, hact]
  have hinner (t : ℝ) (z : S × ℝ) (a b : Qf (𝓡 (n + 1)) z) :
      G.inner (Psi t z) (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Psi t) z a)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Psi t) z b) = G.inner z a b := by
    have hderiv :
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Xi (Psi t z)).comp
            (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Psi t) z) =
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (dQ t) (Xi z)).comp
            (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Xi z) := by
      rw [← mfderiv_comp z (hXi.contMDiff.mdifferentiable (by simp) (Psi t z))
        ((aMq t).mdifferentiable (by simp) z), hequiv t,
        mfderiv_comp z ((aaV t).mdifferentiable (by simp) (Xi z))
          (hXi.contMDiff.mdifferentiable (by simp) z)]
    have ha := congrArg (fun L => L a) hderiv
    have hb := congrArg (fun L => L b) hderiv
    have hpoint : Xi (Psi t z) = dQ t (Xi z) := congrFun (hequiv t) z
    dsimp only [ContinuousLinearMap.comp_apply] at ha hb
    dsimp only [G]
    rw [RiemannianMetric.eod,
      RiemannianMetric.eod, ha, hb, hpoint]
    exact d7 t (Xi z) _ _
  apply yRJ G hf
    isProperMap_snd_of_compactSpace
    (isCompact_univ.prod (show IsCompact ({0} : Set ℝ) from isCompact_singleton))
    (fun t => (aMq t).mdifferentiable (by simp)) hinner (fun _ _ => rfl)
  intro z
  refine ⟨-z.2, ?_⟩
  simp [Psi]
end PoincareMT.M30
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators intervalIntegral
universe u
namespace PoincareMT
noncomputable def uO.aPX
    (F : uO) (p : F.point) : ℝ :=
  (F.connection p.1).iQ p.2
def acV (T : ℝ≥0∞) : Set ℝ :=
  {t | t ≤ 0 ∧ ENNReal.ofReal (-t) < T}
structure akC (J : Set ℝ) where
  carrier : d5.{u} 3
  connectedSpace : @ConnectedSpace carrier.carrier carrier.topologicalSpace
  base : carrier.carrier
  flow : @bY 3 carrier.carrier carrier.topologicalSpace carrier.chartedSpace
    carrier.isManifold J
  zero_mem : 0 ∈ J
  bC9 :
    letI : Qc carrier.carrier := carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin 3)) carrier.carrier := carrier.chartedSpace
    letI : Qg (𝓡 3) ∞ carrier.carrier := carrier.isManifold
    (flow.connection 0).aF base = 1
  complete :
    letI : Qc carrier.carrier := carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin 3)) carrier.carrier := carrier.chartedSpace
    letI : Qg (𝓡 3) ∞ carrier.carrier := carrier.isManifold
    ∀ t ∈ J, carrier.aio (flow.metric t)
  au2 :
    letI : Qc carrier.carrier := carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin 3)) carrier.carrier := carrier.chartedSpace
    letI : Qg (𝓡 3) ∞ carrier.carrier := carrier.isManifold
    ∀ t ∈ J, ∀ x : carrier.carrier,
      aO.aaO (flow.connection t) x
  c2X :
    letI : Qc carrier.carrier := carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin 3)) carrier.carrier := carrier.chartedSpace
    letI : Qg (𝓡 3) ∞ carrier.carrier := carrier.isManifold
    ∀ I : Set ℝ, Qj I → I ⊆ J → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ I, ∀ x : carrier.carrier,
        |(flow.connection t).iQ x| ≤ B
def aXr {J : Set ℝ} (L : akC J)
    (q : L.carrier.carrier) : Set (ℝ × Qa ℝ (Fin 3)) :=
  letI : Qc L.carrier.carrier := L.carrier.topologicalSpace
  letI : Qd (Qa ℝ (Fin 3)) L.carrier.carrier :=
    L.carrier.chartedSpace
  J ×ˢ (extChartAt (𝓡 3) q).target
def cCy {J : Set ℝ} (L : akC J) (κ : ℝ) : Prop :=
  let C := L.carrier
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qn C.carrier := C.measurableSpace
  letI : Qv C.carrier := C.borelSpace
  letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
  letI : Qg (𝓡 3) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  ∀ t ∈ J, ∀ p : C.carrier, ∀ r : ℝ, 0 < r →
    Set.Ioc (t - r ^ 2) t ⊆ J →
    (∀ s ∈ Set.Ioc (t - r ^ 2) t, ∀ q ∈ (L.flow.metric t).ball p r,
      |(L.flow.connection s).iQ q| ≤ r⁻¹ ^ 2) →
    ENNReal.ofReal (κ * r ^ 3) ≤
      m7 (L.flow.metric t) ((L.flow.metric t).ball p r)
def akC.rS {J : Set ℝ} (L : akC.{u} J) :
    l5.{u} where
  carrier := L.carrier.carrier
  topologicalSpace := L.carrier.topologicalSpace
  measurableSpace := L.carrier.measurableSpace
  borelSpace := L.carrier.borelSpace
  chartedSpace := L.carrier.chartedSpace
  isManifold := L.carrier.isManifold
  t2Space := L.carrier.t2Space
  t3Space := L.carrier.t3Space
  abd := L.carrier.abd
def chx (F : uO.{u})
    (p : F.point) (κ r₀ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ r₀ →
    Set.Ioc (p.1 - r ^ 2) p.1 ⊆ F.interval →
    ∀ e : abI F (F.slice p.1) p.1 1
      (Set.Ioc (-r ^ 2) 0) ((F.metric p.1).ball p.2 r),
    (∀ h₀, ∀ x ∈ (F.metric p.1).ball p.2 r,
      e.aaF 0 h₀ x = (⟨p.1, x⟩ : F.point)) →
    (∀ s hs, ∀ x ∈ (F.metric p.1).ball p.2 r,
      |F.aPX (e.aaF s hs x)| ≤ r⁻¹ ^ 2) →
    ENNReal.ofReal (κ * r ^ 3) ≤
      m7 (F.metric p.1) ((F.metric p.1).ball p.2 r)
def bT0 (S : aew) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
    Qj (closure (S.aj2 k A))
structure aJN (S : aew.{u})
    (k : ℕ) (A T B η : ℝ) where
  embedding : abI (S.flow k) ((S.flow k).slice (S.base k).1)
    (S.base k).1 (S.scale k) (Set.Icc (-T) 0) (S.aj2 k A)
  aL2 : ∀ h₀, ∀ x ∈ S.aj2 k A,
    embedding.aaF 0 h₀ x = (⟨(S.base k).1, x⟩ : (S.flow k).point)
  apC : ∀ s hs, ∀ x ∈ S.aj2 k A,
    |(S.flow k).aPX (embedding.aaF s hs x)| ≤ B * S.scale k
  bA1 : ∀ s hs, ∀ x ∈ S.aj2 k A,
    let p := embedding.aaF s hs x
    ((S.flow k).connection p.1).agn p.2 ≤ η * S.scale k
structure eWV (S : aew.{u})
    (κ r₀ : ℝ) where
  aqS : 0 < κ
  radius_pos : 0 < r₀
  bXL : bT0 S
  ccl : ℝ
  ccl_pos : 0 < ccl
  apC : ℝ
  mfe : 0 ≤ apC
  cylinders : ∀ A : ℝ, 0 < A → ∀ η : ℝ, 0 < η →
    ∀ᶠ k : ℕ in Filter.atTop,
      Nonempty (aJN S k A ccl apC η)
  asd_at_zero : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
    ∀ x ∈ S.aj2 k A,
      chx (S.flow k) ⟨(S.base k).1, x⟩ κ r₀
structure ix4 {J : Set ℝ} (L : akC.{u} J) where
  space : ℕ → Set L.rS.carrier
  ak0 : ∀ k, IsOpen (space k)
  l2f : ∀ k, IsConnected (space k)
  fYF : ∀ k, Qj (closure (space k))
  avu : Monotone space
  bDj : ⋃ k, space k = Set.univ
  aKG : ∀ k, L.base ∈ space k
  time : ℕ → ℝ
  af7 : ∀ k, 0 < time k
  p7y : Monotone time
  afN : ∀ k, Set.Icc (-time k) 0 ⊆ J
  bJr : ∀ I : Set ℝ, Qj I → I ⊆ J →
    ∀ᶠ k : ℕ in Filter.atTop, I ⊆ Set.Icc (-time k) 0
noncomputable def azQ {J : Set ℝ}
    {L : akC.{u} J} {F : uO.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set L.rS.carrier}
    (e : abI F L.rS origin scale I U)
    (q : L.rS.carrier) (a b : Fin 3)
    (p : ℝ × Qa ℝ (Fin 3)) : ℝ :=
  letI : Decidable (p.1 ∈ I) := Classical.propDecidable _
  if ht : p.1 ∈ I then
    let c := extChartAt (𝓡 3) q
    let D := mfderiv (𝓡 3) (𝓡 3) c.symm p.2
    e.abL p.1 ht (c.symm p.2)
      (D (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (D (EuclideanSpace.basisFun (Fin 3) ℝ b))
  else 0
structure ab9 (S : aew.{u})
    (J : Set ℝ) where
  limit : akC.{u} J
  subsequence : ℕ → ℕ
  ahP : Jd subsequence
  exhaustion : ix4 limit
  embedding : ∀ k,
    abI (S.flow (subsequence k)) limit.rS
      (S.base (subsequence k)).1 (S.scale (subsequence k))
      (Set.Icc (-exhaustion.time k) 0) (exhaustion.space k)
  ay7 : ∀ k h₀,
    (embedding k).aaF 0 h₀ limit.base = S.base (subsequence k)
  ebA : ∀ A : ℝ, 0 < A → ∀ᶠ k : ℕ in Filter.atTop,
    ∀ x ∈ S.aj2 (subsequence k) A, ∃ y ∈ exhaustion.space k,
      ∃ h₀, (embedding k).aaF 0 h₀ y =
        (⟨(S.base (subsequence k)).1, x⟩ : (S.flow (subsequence k)).point)
  aWC :
    let C := limit.rS
    letI : Qc limit.carrier.carrier := limit.carrier.topologicalSpace
    letI : Qd (Qa ℝ (Fin 3)) limit.carrier.carrier :=
      limit.carrier.chartedSpace
    letI : Qg (𝓡 3) ∞ limit.carrier.carrier := limit.carrier.isManifold
    ∀ q : C.carrier, ∀ j r : ℕ,
      ∀ K : Set (ℝ × Qa ℝ (Fin 3)), Qj K →
      K ⊆ {p | p ∈ aXr limit q ∧
        (extChartAt (𝓡 3) q).symm p.2 ∈ exhaustion.space j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        K ⊆ Set.Icc (-exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
        ∀ a b : Fin 3, ∀ p ∈ K,
          ‖iteratedFDerivWithin ℝ r
              (azQ (embedding k) q a b)
              (Set.Icc (-exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target) p -
            iteratedFDerivWithin ℝ r
              (d5.ahT limit.carrier q
                (fun t x v w ↦ (limit.flow.metric t).inner x v w) a b)
              (aXr limit q) p‖ < ε
structure bPZ
    (L : akC (acV ⊤)) (κ : ℝ) where
  solution :
    let C := L.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qn C.carrier := C.measurableSpace
    letI : Qv C.carrier := C.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qw C.carrier := L.connectedSpace
    oz 3 C.carrier
  dct :
    let C := L.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qn C.carrier := C.measurableSpace
    letI : Qv C.carrier := C.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qw C.carrier := L.connectedSpace
    solution.kappa = κ
  ahN :
    let C := L.carrier
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qn C.carrier := C.measurableSpace
    letI : Qv C.carrier := C.borelSpace
    letI : Qd (Qa ℝ (Fin 3)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 3) ∞ C.carrier := C.isManifold
    letI : T2Space C.carrier := C.t2Space
    letI : T3Space C.carrier := C.t3Space
    letI : SecondCountableTopology C.carrier := C.abd
    letI : Qw C.carrier := L.connectedSpace
    ∀ t : ℝ, t ≤ 0 → solution.flow.metric t = L.flow.metric t
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.aFB.Positive
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  (g : RiemannianMetric 3 M) {U V : Set M} {x y z : M}
theorem paZ (hUV : U ⊆ V) :
    adk g V x y ≤ adk g U x y := by
  apply sInf_le_sInf
  rintro L ⟨γ, hγ, h0, h1, hU, hL⟩
  exact ⟨γ, hγ, h0, h1, hU.trans hUV, hL⟩
theorem lCY {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : Ql 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (h0 : γ a = x) (h1 : γ b = y) (hU : MapsTo γ (Icc a b) U) :
    adk g U x y ≤ g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η := fun t : ℝ => a + t * (b - a)
  have hη0 : η 0 = a := by simp [η]
  have hη1 : η 1 = b := by simp [η]
  have hmap : MapsTo η (Icc 0 1) (Icc a b) := by
    intro t ht
    dsimp [η]
    constructor <;> nlinarith [ht.1, ht.2]
  apply g.gCI
    (hγ.comp (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η from by
      rw [contMDiff_iff_contDiff]; dsimp [η]; fun_prop).contMDiffOn hmap)
    (by simpa only [Function.comp_apply, hη0] using h0)
    (by simpa only [Function.comp_apply, hη1] using h1)
    (image_subset_iff.mpr (hU.comp hmap))
  change Manifold.pathELength (𝓡 3) (γ ∘ η) 0 1 ≤ Manifold.pathELength (𝓡 3) γ a b
  apply le_of_eq
  simpa only [hη0, hη1] using Manifold.pathELength_comp_of_monotoneOn
    zero_le_one (show MonotoneOn η (Icc 0 1) by intro s _ t _ hst; dsimp [η]; gcongr)
    (by dsimp [η]; fun_prop) (by simpa only [hη0, hη1] using hγ.mdifferentiableOn one_ne_zero)
theorem pbu {r : ℝ≥0∞}
    (hr : adk g U x y < r) {a b : ℝ} (hab : a < b) :
    ∃ γ : ℝ → M, γ a = x ∧ γ b = y ∧
      Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 γ ∧ g.pathELength γ a b < r ∧
      γ =ᶠ[𝓝 a] (fun _ => x) ∧ γ =ᶠ[𝓝 b] (fun _ => y) ∧ ∀ t, γ t ∈ U := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨L, ⟨γ, hγ, hγ0, hγ1, hγU, rfl⟩, hL⟩ := sInf_lt_iff.mp hr
  obtain ⟨a', haa', ha'b⟩ := exists_between hab
  obtain ⟨b', ha'b', hb'b⟩ := exists_between ha'b
  let η := fun t : ℝ => Real.smoothTransition ((b' - a')⁻¹ * (t - a'))
  have hη (t : ℝ) : η t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hleft (t : ℝ) (ht : t < a') : η t = 0 := by
    simp only [η, Real.smoothTransition.zero_iff_nonpos]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact inv_nonneg.mpr (sub_nonneg.mpr ha'b'.le)
    · linarith
  have hright (t : ℝ) (ht : b' < t) : η t = 1 := by
    simp only [η, Real.smoothTransition.eq_one_iff_one_le, inv_mul_eq_div]
    rw [one_le_div₀] <;> linarith
  refine ⟨γ ∘ η, by simp [hleft a haa', hγ0], by simp [hright b hb'b, hγ1],
    ?_, ?_, ?_, ?_, fun t => hγU ⟨η t, hη t, rfl⟩⟩
  · rw [← contMDiffOn_univ]
    exact hγ.comp (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η from by
      rw [contMDiff_iff_contDiff]; dsimp [η]; fun_prop).contMDiffOn (fun t _ => hη t)
  · have hmono : MonotoneOn η (Icc a b) := by
      apply Monotone.monotoneOn
      apply Real.smoothTransition.monotone.comp
      intro s t hst
      dsimp only
      gcongr
    have hdiff : DifferentiableOn ℝ η (Icc a b) := by
      dsimp [η]
      apply (ContDiff.contDiffOn _).differentiableOn one_ne_zero
      fun_prop
    have heq : g.pathELength (γ ∘ η) a b = g.pathELength γ (η a) (η b) :=
      Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 3) (γ := γ) (f := η)
      hab.le hmono hdiff (by
        simpa only [hleft a haa', hright b hb'b] using hγ.mdifferentiableOn one_ne_zero)
    have heq' : g.pathELength (γ ∘ η) a b = g.pathELength γ 0 1 := by
      simpa only [hleft a haa', hright b hb'b] using heq
    exact heq'.trans_lt hL
  · filter_upwards [Iio_mem_nhds haa'] with t ht
    simp [hleft t ht, hγ0]
  · filter_upwards [Ioi_mem_nhds hb'b] with t ht
    simp [hright t ht, hγ1]
theorem jKg :
    adk g U x z ≤ adk g U x y + adk g U y z := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  classical
  apply le_of_forall_gt
  intro r hr
  obtain ⟨u, hu, v, hv, huv⟩ := ENNReal.exists_add_lt_of_add_lt hr
  obtain ⟨γ₁, hγ₁0, _, hγ₁, hL₁, _, v8A, hU₁⟩ :=
    pbu g hu zero_lt_one
  obtain ⟨γ₂, _, hγ₂2, hγ₂, hL₂, v8B, _, hU₂⟩ :=
    pbu g hv one_lt_two
  let γ := piecewise (Iic 1) γ₁ γ₂
  have hγ : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 γ :=
    ContMDiff.piecewise_Iic hγ₁ hγ₂ (v8A.trans v8B.symm)
  have hbound := lCY g (U := U) (x := x) (y := z)
    zero_lt_two hγ.contMDiffOn
    (by simp [γ, hγ₁0]) (by simp [γ, hγ₂2])
    (show MapsTo γ (Icc 0 2) U by
      intro t _
      by_cases ht : t ≤ 1
      · simpa [γ, ht] using hU₁ t
      · simpa [γ, ht] using hU₂ t)
  apply hbound.trans_lt (lt_trans ?_ huv)
  change Manifold.pathELength (𝓡 3) γ 0 2 < u + v
  rw [← Manifold.pathELength_add zero_le_one one_le_two]
  have hlen₁ : Manifold.pathELength (𝓡 3) γ 0 1 = g.pathELength γ₁ 0 1 := by
    apply Manifold.pathELength_congr
    intro t ht
    simp [γ, ht.2]
  have hlen₂ : Manifold.pathELength (𝓡 3) γ 1 2 = g.pathELength γ₂ 1 2 := by
    apply Manifold.pathELength_congr_Ioo
    intro t ht
    simp [γ, ht.1]
  rw [hlen₁, hlen₂]
  exact ENNReal.add_lt_add hL₁ hL₂
theorem pa0 : adk g U x y = adk g U y x := by
  suffices h : ∀ x y, adk g U y x ≤ adk g U x y from
    le_antisymm (h y x) (h x y)
  intro x y
  apply le_sInf
  rintro L ⟨γ, hγ, hγ0, hγ1, hγU, rfl⟩
  let η := fun t : ℝ => 1 - t
  have hmap : MapsTo η (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨by dsimp [η]; linarith [ht.2], by dsimp [η]; linarith [ht.1]⟩
  have hη : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  apply g.gCI (hγ.comp hη.contMDiffOn hmap)
    (by simpa [η] using hγ1) (by simpa [η] using hγ0)
    (image_subset_iff.mpr (fun t ht => hγU ⟨η t, hmap ht, rfl⟩))
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hanti : AntitoneOn η (Icc 0 1) := fun _ _ _ _ h => sub_le_sub_left h 1
  have heq : g.pathELength (γ ∘ η) 0 1 = g.pathELength γ (η 1) (η 0) :=
    Manifold.pathELength_comp_of_antitoneOn zero_le_one hanti
      (by dsimp [η]; fun_prop) (by simpa [η] using hγ.mdifferentiableOn one_ne_zero)
  exact (by simpa [η] using heq : g.pathELength (γ ∘ η) 0 1 = g.pathELength γ 0 1).le
end PoincareMT.aFB.Positive
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.d9
theorem wkz
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (U : Set M)
    {x : ℝ → M} {f : ℝ → ℝ} {L r ε C : ℝ}
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (ahG : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → ENNReal.ofReal (b - a) ≤
        adk g U (x a) (x b))
    (dcA : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → adk g U (x a) (x b) ≤
        ENNReal.ofReal (r * Real.sqrt (1 + ε) *
          (|f b - f a| + C))) :
    ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → b - a ≤ r * Real.sqrt (1 + ε) * (|f b - f a| + C) := by
  intro a ha b hb hab
  have hright : 0 ≤ r * Real.sqrt (1 + ε) * (|f b - f a| + C) := by
    positivity
  have hle := (ahG a ha b hb hab).trans (dcA a ha b hb hab)
  exact (ENNReal.ofReal_le_ofReal_iff hright).mp hle
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem d9.aXh (N : d9 g) {a b : ℝ}
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) (hab : a < b) :
    IsConnected (N.region a b) := by
  let : Qw aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  have hsub : (univ : Set aZ) ×ˢ Ioo a b ⊆
      univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    exact ⟨hq, ha.trans_lt ht.1, ht.2.trans_le hb⟩
  have heq : N.cO '' (univ ×ˢ Ioo a b) = N.region a b := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, t⟩, ht, rfl⟩
      let z : axX N.epsilon := (q, ⟨t, (hsub ht).2⟩)
      have hz : (N.coordinate z : M) = N.cO (q, t) := N.cO_eq z
      have hi := N.dD_left z
      rw [hz] at hi
      exact ⟨hz ▸ (N.coordinate z).property, by simpa [hi] using ht.2⟩
    · intro x hx
      refine ⟨N.dD x, ⟨mem_univ _, hx.2⟩, ?_⟩
      have hi := congrArg Subtype.val (N.dD_right x hx.1)
      rwa [N.cO_eq] at hi
  rw [← heq]
  exact (isConnected_univ.prod (isConnected_Ioo hab)).image _
    (N.acz.continuousOn.mono hsub)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
section whJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem fkp :
    range (fun y : aZ => (N.coordinate
      (y, ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩) : M)) = N.lK := by
  rw [N.amF]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y, 0), ⟨mem_univ _, rfl⟩,
      (N.cO_eq (y, ⟨0, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
        inv_pos.mpr N.epsilon_pos⟩)).symm⟩
  · rintro ⟨⟨y, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    exact ⟨y, N.cO_eq _⟩
private theorem pfC (P : ℝ → Prop) (x : M) :
    x ∈ (fun z : axX N.epsilon => (N.coordinate z : M)) ''
      {z | P (z.2 : ℝ)} ↔ x ∈ N.carrier ∧ P (N.dD x).2 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(N.coordinate z).property, ?_⟩
    simpa only [N.dD_left, mem_ofPred_eq] using hz
  · rintro ⟨hx, hP⟩
    refine ⟨((N.dD x).1,
      ⟨(N.dD x).2, (N.aa3 x hx).2⟩), hP, ?_⟩
    exact congrArg Subtype.val (N.dD_right x hx)
theorem gDr :
    (fun z : axX N.epsilon => (N.coordinate z : M)) ''
      {z | (z.2 : ℝ) < 0} = N.region (-N.epsilon⁻¹) 0 := by
  ext x
  rw [pfC N (fun t => t < 0) x]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨hx, (N.aa3 x hx).2.1, hn⟩
  · intro hx
    exact ⟨hx.1, hx.2.2⟩
theorem gDs :
    (fun z : axX N.epsilon => (N.coordinate z : M)) ''
      {z | 0 < (z.2 : ℝ)} = N.region 0 N.epsilon⁻¹ := by
  ext x
  rw [pfC N (fun t => 0 < t) x]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, hp, (N.aa3 x hx).2.2⟩
  · intro hx
    exact ⟨hx.1, hx.2.1⟩
end whJ
theorem sDo
    {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qg (𝓡 3) ∞ M] [Qn M] [Qv M]
    [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    (h : M ≃ₜ Qa ℝ (Fin 3)) :
    ∃ A B : Set M,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = N.lKᶜ ∧
      frontier A = N.lK ∧ frontier B = N.lK ∧
      N.region (-N.epsilon⁻¹) 0 ⊆ A ∧ N.region 0 N.epsilon⁻¹ ⊆ B ∧
      ((Bornology.IsBounded (h '' A) ∧ ¬Bornology.IsBounded (h '' B)) ∨
        (Bornology.IsBounded (h '' B) ∧ ¬Bornology.IsBounded (h '' A))) := by
  let : SimplyConnectedSpace M := h.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 3)) M
  let : Qw aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have hsep := Poincare.Topology.fkq
    (inv_pos.mpr N.epsilon_pos) N.rO N.coordinate
  dsimp only at hsep
  rw [N.fkp, N.gDr,
    N.gDs] at hsep
  obtain ⟨A, B, hA, hB, hAc, hBc, hdisj, hcover, hfA, hfB, hneg, hpos⟩ := hsep
  refine ⟨A, B, hA, hB, hAc, hBc, hdisj, hcover, hfA, hfB, hneg, hpos, ?_⟩
  apply Poincare.Topology.ioj
    (N.ctY.image h.continuous) (h.isOpenMap _ hA) (h.isOpenMap _ hB)
    (Set.disjoint_image_of_injective h.injective hdisj)
  rw [← image_union, hcover, h.image_compl]
theorem nQC
    {M : Type*} [Qc M] (h : M ≃ₜ Qa ℝ (Fin 3))
    {A : Set M} (hA : Bornology.IsBounded (h '' A)) : Qj (closure A) := by
  have hc := hA.isCompact_closure.image h.symm.continuous
  rwa [← h.image_closure, h.image_symm, h.preimage_image] at hc
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qn M] [Qv M]
  [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
private instance : Qw aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
theorem e9t : IsConnected N.lK := by
  rw [N.amF]
  apply (isConnected_univ.prod (isConnected_singleton : IsConnected ({0} : Set ℝ))).image
  apply N.acz.continuousOn.mono
  rintro ⟨q, s⟩ ⟨_, hs⟩
  have hs0 : s = 0 := hs
  subst s
  exact ⟨Set.mem_univ _, neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos),
    inv_pos.mpr N.epsilon_pos⟩
theorem aNT : IsConnected N.carrier := by
  have heq : N.cO ''
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) = N.carrier := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, t⟩, ht, rfl⟩
      have h := (N.coordinate (q, ⟨t, ht.2⟩)).property
      rwa [N.cO_eq] at h
    · intro x hx
      refine ⟨N.dD x, N.aa3 x hx, ?_⟩
      have h := congrArg Subtype.val (N.dD_right x hx)
      rwa [N.cO_eq] at h
  rw [← heq]
  apply (isConnected_univ.prod
    (isConnected_Ioo (show -N.epsilon⁻¹ < N.epsilon⁻¹ by
      have h := inv_pos.mpr N.epsilon_pos
      linarith))).image
  exact N.acz.continuousOn
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
noncomputable def bX6 {n : ℕ} (L C : d5 n)
    (g : C.metric) (f : L.carrier → C.carrier) (x : L.carrier)
    (v w : L.tangent x) : ℝ :=
  letI := L.topologicalSpace
  letI := L.chartedSpace
  letI := L.isManifold
  letI := C.topologicalSpace
  letI := C.chartedSpace
  letI := C.isManifold
  g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
structure al3 {n : ℕ}
    (C : ℕ → d5.{0} n) (g : ∀ k, ℝ → (C k).metric)
    (p : ∀ k, (C k).carrier) (T : ℝ) where
  f9 : d5.{0} n
  m4 : @bY n f9.carrier f9.topologicalSpace
    f9.chartedSpace f9.isManifold (Iio T)
  base : f9.carrier
  subsequence : ℕ → ℕ
  ahP : Jd subsequence
  exhaustion : ℕ → Set f9.carrier
  ae9 : ∀ j, letI := f9.topologicalSpace
    IsOpen (exhaustion j)
  bhm : ∀ j, letI := f9.topologicalSpace
    IsConnected (exhaustion j)
  aWt : ∀ j, letI := f9.topologicalSpace
    Qj (closure (exhaustion j))
  aM9 : ∀ j, exhaustion j ⊆ exhaustion (j + 1)
  aR6 : ⋃ j, exhaustion j = univ
  embedding : ∀ k, f9.carrier → (C (subsequence k)).carrier
  bCJ : ∀ k, letI := f9.topologicalSpace
    letI := (C (subsequence k)).topologicalSpace
    Topology.IsOpenEmbedding (fun x : exhaustion k => embedding k x)
  aRj : ∀ k, letI := f9.topologicalSpace
    letI := f9.chartedSpace
    letI := (C (subsequence k)).topologicalSpace
    letI := (C (subsequence k)).chartedSpace
    Jc (𝓡 n) (𝓡 n) ∞ (embedding k) (exhaustion k)
  a1H : ∀ j, base ∈ exhaustion j
  ay7 : ∀ k, embedding k base = p (subsequence k)
  b12 : letI := f9.topologicalSpace
    letI := f9.chartedSpace
    letI := f9.isManifold
    ∀ j K I, Qj K → K ⊆ exhaustion j → Qj I → I ⊆ Iio T →
      ∀ ε > 0, ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ t ∈ I, ∀ x ∈ K,
        ∀ v w : f9.tangent x,
          f9.bJH (m4.metric t) x v ≤ 1 →
          f9.bJH (m4.metric t) x w ≤ 1 →
          |bX6 f9 (C (subsequence k))
              (g (subsequence k) t) (embedding k) x v w -
            f9.aGK (m4.metric t) x v w| < ε
  aWC : letI := f9.topologicalSpace
    letI := f9.chartedSpace
    letI := f9.isManifold
    ∀ q : f9.carrier, ∀ j r : ℕ,
      ∀ K : Set (ℝ × Qa ℝ (Fin n)), Qj K →
      K ⊆ {z | z.1 ∈ Iio T ∧ z.2 ∈ (extChartAt (𝓡 n) q).target ∧
        (extChartAt (𝓡 n) q).symm z.2 ∈ exhaustion j} →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
        ∀ a b : Fin n, ∀ z ∈ K,
          ‖bUm r
              (d5.ahT f9 q
                (fun t x v w => bX6 f9 (C (subsequence k))
                  (g (subsequence k) t) (embedding k) x v w) a b) K z -
            bUm r
              (d5.ahT f9 q
                (fun t x v w => f9.aGK
                  (m4.metric t) x v w) a b) K z‖ < ε
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [T3Space M] [T2Space N]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
theorem dcr
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qz M N) (p : M) {R r C : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hCr : C * r < R)
    (hcompact : Qj (closure (g.ball p R)))
    (hsource : closure (g.ball p R) ⊆ e.source)
    (hinv : ∀ y ∈ e.target, Je (𝓡 n) (𝓡 n) 1 e.symm y)
    (hbound : ∀ y ∈ e '' closure (g.ball p R), ∀ v : Qf (𝓡 n) y,
      g.cV (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) ≤
        C * h.cV y v) :
    h.ball (e p) r ⊆ e '' g.ball p (C * r) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  have hp : p ∈ g.ball p R := by
    change g.edist p p < ENNReal.ofReal R
    simpa [edist, Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr hR
  have hps : p ∈ e.source := hsource (subset_closure hp)
  let V := g.ball p R
  let W := e '' V
  have hVo : IsOpen V := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hWo : IsOpen W := e.isOpen_image_of_subset_source hVo
    (subset_closure.trans hsource)
  have hclosed : IsClosed (e '' closure V) :=
    (hcompact.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
  have hclosure : closure W ⊆ e '' closure V :=
    closure_minimal (image_mono subset_closure) hclosed
  have himage : e '' closure V ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsource hx)
  intro y hy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hy zero_lt_one
  have uj {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
      (hmap : MapsTo γ (Icc 0 c) (e '' closure V)) :
      g.edist p (e.symm (γ c)) ≤ ENNReal.ofReal C * h.pathELength γ 0 1 := by
    have hreg : Ql (𝓘(ℝ, ℝ)) (𝓡 n) 1 (e.symm ∘ γ) (Icc 0 c) := by
      intro u hu
      exact ((hinv (γ u) (himage (hmap hu))).comp u
        hγ.contMDiffAt).contMDiffWithinAt
    have hdist : g.edist p (e.symm (γ c)) ≤ g.pathELength (e.symm ∘ γ) 0 c :=
      Manifold.riemannianEDist_le_pathELength hreg
        (by simpa only [Function.comp_apply, hγ0] using e.left_inv hps) rfl hc.1
    apply hdist.trans
    apply (h.gIz g hC.le hγ
      (fun u hu => hinv (γ u) (himage (hmap hu)))
      (fun u hu => hbound (γ u) (hmap hu))).trans
    exact mul_le_mul' le_rfl (show h.pathELength γ 0 c ≤ h.pathELength γ 0 1 from
      Manifold.pathELength_mono le_rfl hc.2)
  have tO : ENNReal.ofReal C * h.pathELength γ 0 1 < ENNReal.ofReal (C * r) := by
    rw [ENNReal.ofReal_mul hC.le]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
      ENNReal.ofReal_ne_top hlen
  have g5X : MapsTo γ (Icc (0 : ℝ) 1) W := by
    by_contra hnot
    have j6 : γ 1 ∉ W ∨ ∃ c ∈ Icc (0 : ℝ) 1, γ c ∉ W := by
      right
      simpa only [MapsTo, not_forall, exists_prop] using hnot
    obtain ⟨b, hb, hγb⟩ : ∃ b ∈ Icc (0 : ℝ) 1, γ b ∉ W := by
      rcases j6 with h | h
      · exact ⟨1, by norm_num, h⟩
      · exact h
    have hbpos : 0 < b := lt_of_le_of_ne hb.1 (by
      intro heq
      subst b
      exact hγb (by rw [hγ0]; exact mem_image_of_mem e hp))
    let η : ℝ → N := fun u => γ (b * u)
    obtain ⟨c, hc, cW, hmap⟩ := PoincareMT.zoH
      (γ := η) (hγ.continuous.comp (continuous_const.mul continuous_id)) hWo
      (by change γ (b * 0) ∈ e '' g.ball p R
          simpa only [mul_zero, hγ0] using mem_image_of_mem e hp)
      (by simpa [η] using hγb)
    have hbc : b * c ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hb.1 hc.1.le, (mul_le_of_le_one_right hb.1 hc.2).trans hb.2⟩
    have hmap' : MapsTo γ (Icc 0 (b * c)) (e '' closure V) := by
      intro u hu
      have huc : u / b ∈ Icc (0 : ℝ) c :=
        ⟨div_nonneg hu.1 hb.1, (div_le_iff₀ hbpos).mpr (by simpa [mul_comm] using hu.2)⟩
      have hh := hclosure (hmap huc)
      simpa [η, mul_div_cancel₀ _ hbpos.ne'] using hh
    have lU : e.symm (γ (b * c)) ∈ V :=
      (uj hbc hmap').trans_lt (tO.trans_le (ENNReal.ofReal_le_ofReal hCr.le))
    have hw : η c ∈ W := by
      exact ⟨e.symm (γ (b * c)), lU,
        e.right_inv (himage (hmap' ⟨hbc.1, le_rfl⟩))⟩
    rw [frontier, hWo.interior_eq] at cW
    exact cW.2 hw
  have hmap : MapsTo γ (Icc (0 : ℝ) 1) (e '' closure V) :=
    fun u hu => image_mono subset_closure (g5X hu)
  refine ⟨e.symm y, ?_, e.right_inv (himage (by
    simpa only [hγ1] using hmap (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)))⟩
  have hd := (uj (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) hmap).trans_lt tO
  change g.edist p (e.symm y) < ENNReal.ofReal (C * r)
  simpa only [hγ1] using hd
omit [T3Space M] [T2Space N] in
theorem evj
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qz M N) (p : M) {r C : ℝ}
    (hC : 0 < C) (hsource : g.ball p r ⊆ e.source)
    (he : ∀ x ∈ e.source, Je (𝓡 n) (𝓡 n) 1 e x)
    (hbound : ∀ x ∈ g.ball p r, ∀ v : Qf (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * g.cV x v) :
    e '' g.ball p r ⊆ h.ball (e p) (C * r) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hx zero_lt_one
  have hmap : MapsTo γ (Icc (0 : ℝ) 1) (g.ball p r) := by
    intro u hu
    exact ((Manifold.riemannianEDist_le_pathELength
      (hγ.contMDiffOn.mono (Icc_subset_Icc_right hu.2)) hγ0 rfl hu.1).trans
        (Manifold.pathELength_mono le_rfl hu.2)).trans_lt hlen
  have hreg : Ql (𝓘(ℝ, ℝ)) (𝓡 n) 1 (e ∘ γ) (Icc 0 1) := by
    intro u hu
    exact ((he (γ u) (hsource (hmap hu))).comp u hγ.contMDiffAt).contMDiffWithinAt
  have hd : h.edist (e p) (e x) ≤ h.pathELength (e ∘ γ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength hreg
      (by simp only [Function.comp_apply, hγ0])
      (by simp only [Function.comp_apply, hγ1]) zero_le_one
  apply (hd.trans (g.gIz h hC.le hγ
    (fun u hu => he (γ u) (hsource (hmap hu)))
    (fun u hu => hbound (γ u) (hmap hu)))).trans_lt
  rw [ENNReal.ofReal_mul hC.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
    ENNReal.ofReal_ne_top hlen
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {C D : d5 n}
  {F : anZ n T' T C} {G : anZ n T' T D}
  {U : Set C.carrier}
theorem zmV
    (e : aNa F G (Ioo T' T ×ˢ U)) (t : ℝ) (x : C.carrier) :
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s ↦ (e.toFun (s, x)).2) t 1 = 0 := by
  simpa only [F.dpn, G.dpn,
    map_zero, add_zero] using e.mnp t x
theorem f0N
    (e : aNa F G (Ioo T' T ×ˢ U))
    {s t : ℝ} (hs : s ∈ Ioo T' T) (ht : t ∈ Ioo T' T)
    {x : C.carrier} (hx : x ∈ U) :
    (e.toFun (s, x)).2 = (e.toFun (t, x)).2 := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qc D.carrier := D.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qg (𝓡 n) ∞ D.carrier := D.isManifold
  let σ : ℝ → D.carrier := fun τ ↦ (e.toFun (τ, x)).2
  have hσ : Ql (𝓘(ℝ, ℝ)) (𝓡 n) ∞ σ (Ioo T' T) := by
    intro τ hτ
    exact ((e.cuy.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun u hu ↦ ⟨hu, hx⟩)) τ hτ).snd
  have yI : ∀ a ∈ Ioo T' T, ∀ b ∈ Ioo T' T, a ≤ b → σ a = σ b := by
    intro a ha b hb hab
    have hI : Icc a b ⊆ Ioo T' T := fun τ hτ ↦
      ⟨ha.1.trans_le hτ.1, hτ.2.trans_lt hb.2⟩
    have uj : (G.flow.metric 0).pathELength σ a b = 0 := by
      rw [RiemannianMetric.aUb]
      simp only [σ, e.zmV, RiemannianMetric.cV,
        map_zero, Real.sqrt_zero, ENNReal.ofReal_zero, lintegral_zero]
    let : Bundle.RiemannianBundle (Qf (𝓡 n) : D.carrier → Type _) :=
      ⟨(G.flow.metric 0).toRiemannianMetric⟩
    have hdist : (G.flow.metric 0).edist (σ a) (σ b) ≤ 0 := by
      exact (Manifold.riemannianEDist_le_pathELength ((hσ.mono hI).of_le (by simp))
        rfl rfl hab).trans uj.le
    let : EMetricSpace D.carrier := D.bck (G.w9 0)
    exact edist_eq_zero.mp (le_antisymm hdist bot_le)
  rcases le_total s t with hst | hts
  · exact yI s hs t ht hst
  · exact (yI t ht s hs hts).symm
end PoincareMT.aNa
namespace PoincareMT.adL
theorem iCF
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (j : ℕ) {t : ℝ} (ht : t ∈ Ioo T' T) :
    (G.embedding j).toFun (t, G.m4.base) =
      (t, (S.flow (G.subsequence j)).base) := by
  apply Prod.ext
  · exact (G.embedding j).bv0 t G.m4.base
  · have hbase := congrArg Prod.snd (G.ay7 j)
    exact ((G.embedding j).f0N (s := t) (t := 0) ht hT
      (G.a1H j)).trans hbase
end PoincareMT.adL
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, Jf (X i)] [∀ i, Nonempty (X i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
noncomputable def a7W : Poincare.Gluing.avO X where
  transition := qks hD L he c hc jG hopen hconn
  self := fun i => by
    apply OpenPartialHomeomorph.ext
    · exact mnx hD c hc jG i
    · exact mnx hD c hc jG i
    · exact qkt hD i
  inverse := fun _ _ => rfl
  ir0 := fun _ _ _ _ hx hy => (mny hD c hc jG hx hy).1
  comp_apply := fun _ _ _ _ hx hy => (mny hD c hc jG hx hy).2
include hD in
theorem lIX (i j : ι) (x : X i) (y : X j) :
    (a7W hD L he c hc jG hopen hconn).Rel ⟨i, x⟩ ⟨j, y⟩ ↔
      D i j (x, y) = 0 :=
  (esU hD c hc jG).symm
include hD in
theorem eO9 (i j : ι) :
    IsClosed {p : X i × X j |
      (a7W hD L he c hc jG hopen hconn).Rel ⟨i, p.1⟩ ⟨j, p.2⟩} := by
  have hset : {p : X i × X j |
      (a7W hD L he c hc jG hopen hconn).Rel ⟨i, p.1⟩ ⟨j, p.2⟩} =
      {p | D i j p = 0} := by
    ext p
    exact lIX hD L he c hc jG hopen hconn i j p.1 p.2
  rw [hset]
  exact qku (D i j)
end PoincareMT.adN
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {C D : d5 n}
    (F : anZ n T' T C) (G : anZ n T' T D)
    {U : Set C.carrier}
noncomputable def cvw
    (hU : @IsOpen C.carrier C.topologicalSpace U) (f : C.carrier → D.carrier)
    (hemb : letI : Qc C.carrier := C.topologicalSpace
      letI : Qc D.carrier := D.topologicalSpace
      Topology.IsOpenEmbedding (fun x : U => f x))
    (hf : letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qc D.carrier := D.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
      Jc (𝓡 n) (𝓡 n) ∞ f U)
    (I : Set ℝ) : aNa F G (I ×ˢ U) := by
  classical
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  letI : Qc D.carrier := D.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  letI : Qg (𝓡 n) ∞ D.carrier := D.isManifold
  let g : D.carrier → C.carrier := fun y =>
    if h : U.Nonempty then
      letI : Nonempty U := h.to_subtype
      (Function.invFun (fun x : U => f x) y : U)
    else F.base
  have hleft : ∀ x ∈ U, g (f x) = x := by
    intro x hx
    let : Nonempty U := ⟨⟨x, hx⟩⟩
    dsimp only [g]
    rw [dif_pos ⟨x, hx⟩]
    exact congrArg Subtype.val (Function.leftInverse_invFun hemb.injective ⟨x, hx⟩)
  have bR6 : Ql (𝓡 n) (𝓡 n) ∞ g (f '' U) := by
    rintro _ ⟨x, hx, rfl⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply Poincare.cxZ (hf ⟨x, hx⟩).contMDiffAt
      ((hf ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hleft z hz
  refine
    { toFun := fun p => (p.1, f p.2)
      bv0 := fun _ _ => rfl
      dDu := ?_
      inverse := fun p => (p.1, g p.2)
      tA := ?_
      z7 := ?_
      cuy := ?_
      cBr := ?_
      mnp := ?_ }
  · intro p hp q hq hpq
    refine Prod.ext (congrArg (fun y : ℝ × D.carrier => y.1) hpq) ?_
    exact congrArg Subtype.val (hemb.injective
      (show f (⟨p.2, hp.2⟩ : U) = f (⟨q.2, hq.2⟩ : U) from
        congrArg Prod.snd hpq))
  · intro p hp
    exact Prod.ext rfl (hleft p.2 hp.2)
  · rintro _ ⟨p, hp, rfl⟩
    exact Prod.ext rfl (congrArg f (hleft p.2 hp.2))
  · have buX : Ql (𝓡 n) (𝓡 n) ∞ f U :=
      fun x hx => (hf ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt
    exact contMDiffOn_fst.prodMk
      (buX.comp contMDiffOn_snd (fun _ hp => hp.2))
  · apply contMDiffOn_fst.prodMk
    apply bR6.comp contMDiffOn_snd
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem f hp.2
  · dsimp only
    intro t x
    simp only [F.dpn,
      G.dpn, mfderiv_const,
      zero_apply, map_zero, add_zero]
@[simp] theorem yEH
    (hU : @IsOpen C.carrier C.topologicalSpace U) (f : C.carrier → D.carrier)
    (hemb : letI : Qc C.carrier := C.topologicalSpace
      letI : Qc D.carrier := D.topologicalSpace
      Topology.IsOpenEmbedding (fun x : U => f x))
    (hf : letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qc D.carrier := D.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
      Jc (𝓡 n) (𝓡 n) ∞ f U)
    (I : Set ℝ) (t : ℝ) (x : C.carrier) :
    (cvw F G hU f hemb hf I).toFun (t, x) = (t, f x) := rfl
theorem znZ
    (hU : @IsOpen C.carrier C.topologicalSpace U) (f : C.carrier → D.carrier)
    (hemb : letI : Qc C.carrier := C.topologicalSpace
      letI : Qc D.carrier := D.topologicalSpace
      Topology.IsOpenEmbedding (fun x : U => f x))
    (hf : letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qc D.carrier := D.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
      Jc (𝓡 n) (𝓡 n) ∞ f U)
    (I : Set ℝ) (t : ℝ) (x : C.carrier) (v w : C.tangent x) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qg (𝓡 n) ∞ D.carrier := D.isManifold
    aL1 F G (cvw F G hU f hemb hf I) t x v w =
      (G.flow.metric t).inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := rfl
end PoincareMT.aNa
end
section
namespace PoincareMT
namespace auw
def subsequence {n : ℕ} {T' T : ℝ} (S : auw n T' T)
    (φ : ℕ → ℕ) : auw n T' T where
  carrier k := S.carrier (φ k)
  flow k := S.flow (φ k)
end auw
namespace axa
def subsequence {n : ℕ} {T' T : ℝ}
    (H : axa n T' T)
    (φ : ℕ → ℕ) (hφ : Jd φ) :
    axa n T' T where
  aTF := H.aTF
  sequence := H.sequence.subsequence φ
  dTu k := H.dTu (φ k)
  dpo A hA := hφ.tendsto_atTop.eventually (H.dpo A hA)
  evx A hA I hI hIc hI0 hIt := by
    obtain ⟨K, hK, he⟩ := H.evx A hA I hI hIc hI0 hIt
    exact ⟨K, hK, hφ.tendsto_atTop.eventually he⟩
  cmZ A hA := by
    obtain ⟨K, hK, hbound⟩ := H.cmZ A hA
    exact ⟨K, hK, hφ.tendsto_atTop.eventually hbound⟩
  cSE := by
    obtain ⟨r, κ, hr, hκ, z9⟩ := H.cSE
    exact ⟨r, κ, hr, hκ, hφ.tendsto_atTop.eventually z9⟩
end axa
namespace adL
def c2f {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    {φ : ℕ → ℕ} (hφ : Jd φ)
    (L : adL (S.subsequence φ)) :
    adL S where
  f9 := L.f9
  m4 := L.m4
  subsequence := φ ∘ L.subsequence
  ahP := hφ.comp L.ahP
  exhaustion := L.exhaustion
  ae9 := L.ae9
  bhm := L.bhm
  aWt := L.aWt
  aM9 := L.aM9
  aR6 := L.aR6
  embedding := L.embedding
  a1H := L.a1H
  ay7 := L.ay7
  b12 := L.b12
  aWC := L.aWC
end adL
def b17.c2f
    {n : ℕ} {T' T : ℝ} {H : axa n T' T}
    {φ : ℕ → ℕ} {hφ : Jd φ}
    (L : b17 (H.subsequence φ hφ)) :
    b17 H where
  apv := L.apv.c2f hφ
  drp := L.drp
end PoincareMT
end
section
open MeasureTheory Filter
open scoped Manifold ContDiff Bundle NNReal ENNReal Topology
namespace PoincareMT
theorem d5.piy
    {n : ℕ} (C : d5 n) (g : C.metric) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qn C.carrier := C.measurableSpace
    letI : Qv C.carrier := C.borelSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 n) ∞ C.carrier := C.isManifold
    letI : T3Space C.carrier := C.t3Space
    RiemannianMetric.e6 g =
      Measure.addHaarScalarFactor (volume : Measure (Qa ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)) • C.cg9 g := by
  rfl
theorem axa.zlH
    {n : ℕ} {T' T : ℝ} (H : axa n T' T) :
    ∃ r₀ κ : ℝ, 0 < r₀ ∧ 0 < κ ∧ ∀ᶠ k : ℕ in atTop,
      let C := H.sequence.carrier k
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qn C.carrier := C.measurableSpace
      letI : Qv C.carrier := C.borelSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qg (𝓡 n) ∞ C.carrier := C.isManifold
      letI : T3Space C.carrier := C.t3Space
      ENNReal.ofReal (κ * r₀ ^ n) ≤
        RiemannianMetric.e6 ((H.sequence.flow k).w9 0)
          ((H.sequence.flow k).azx r₀) := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor
    (volume : Measure (Qa ℝ (Fin n))) (Measure.hausdorffMeasure (n : ℝ))
  have hc : 0 < c := pos_iff_ne_zero.mpr
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n)
  obtain ⟨r₀, κ, hr₀, hκ, hbound⟩ := H.cSE
  refine ⟨r₀, (c : ℝ) * κ, hr₀, mul_pos (by exact_mod_cast hc) hκ, ?_⟩
  filter_upwards [hbound] with k hk
  let C := H.sequence.carrier k
  let : Qc C.carrier := C.topologicalSpace
  let : Qn C.carrier := C.measurableSpace
  let : Qv C.carrier := C.borelSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  let : T3Space C.carrier := C.t3Space
  change ENNReal.ofReal ((c : ℝ) * κ * r₀ ^ n) ≤
    RiemannianMetric.e6 ((H.sequence.flow k).w9 0)
      ((H.sequence.flow k).azx r₀)
  rw [C.piy]
  change ENNReal.ofReal ((c : ℝ) * κ * r₀ ^ n) ≤
    (c : ℝ≥0∞) * C.cg9 ((H.sequence.flow k).w9 0)
      ((H.sequence.flow k).azx r₀)
  rw [mul_assoc, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  gcongr
  have z9 : (H.sequence.flow k).e6 =
      C.cg9 ((H.sequence.flow k).w9 0) :=
    H.dTu k
  simpa only [anZ.c2e, z9] using hk
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
open Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem lh1 (D : aO g)
    {U : Set M} (hU : IsOpen U)
    {X Y Z X' Y' Z' : (x : M) → Qf (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U)
    (hX' : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X') U)
    (hY' : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y') U)
    (hZ' : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z') U)
    (heX : ∀ y ∈ U, X y = X' y) (heY : ∀ y ∈ U, Y y = Y' y)
    (heZ : ∀ y ∈ U, Z y = Z' y) {x : M} (hx : x ∈ U) :
    D.abO X Y Z x = D.abO X' Y' Z' x := by
  let V : Fin 2 → Fin 2 → (y : M) → Qf (𝓡 n) y := ![![X, Y], ![X', Y']]
  let S : Fin 2 → (y : M) → Qf (𝓡 n) y := ![Z, Z']
  have hV (j i : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (V j i)) U := by
    fin_cases j <;> fin_cases i
    · exact hX
    · exact hY
    · exact hX'
    · exact hY'
  have hS (j : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (S j)) U := by
    fin_cases j
    · exact hZ
    · exact hZ'
  let A (j i : Fin 2) := fun y ↦ D.connection (S j) y (V j i y)
  have hA (j i : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (A j i)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (A j i)
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) y
    have hy' : y ∈ U ∩ t.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      ((hV j i).mono Set.inter_subset_left) ((hS j).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hy')
  have hDZ {y : M} (hy : y ∈ U) : D.connection Z y = D.connection Z' y :=
    (D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
      ((hZ y hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp))
      ((hZ' y hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp))
      (hU.mem_nhds hy) heZ
  have heA (i : Fin 2) : ∀ y ∈ U, A 0 i y = A 1 i y := by
    intro y hy
    fin_cases i
    · change D.connection Z y (X y) = D.connection Z' y (X' y)
      rw [hDZ hy, heX y hy]
    · change D.connection Z y (Y y) = D.connection Z' y (Y' y)
      rw [hDZ hy, heY y hy]
  have hDA (i : Fin 2) : D.connection (A 0 i) x = D.connection (A 1 i) x :=
    (D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
      (((hA 0 i) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
      (((hA 1 i) x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
      (hU.mem_nhds hx) (heA i)
  have heX' : X =ᶠ[𝓝 x] X' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heX
  have uUu : Y =ᶠ[𝓝 x] Y' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heY
  have hB := heX'.mlieBracket_vectorField_eq (I := 𝓡 n) uUu
  change D.connection (A 0 1) x (X x) - D.connection (A 0 0) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) X Y x) =
    D.connection (A 1 1) x (X' x) - D.connection (A 1 0) x (Y' x) -
      D.connection Z' x (VectorField.mlieBracket (𝓡 n) X' Y' x)
  rw [hDA 1, hDA 0, heX x hx, heY x hx, hDZ hx, hB]
theorem d29 (D : aO g)
    {U : Set M} (hU : IsOpen U) {X X' Y Z : (x : M) → Qf (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hX' : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X') U)
    (_hY : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    D.abO (X + X') Y Z x =
      D.abO X Y Z x + D.abO X' Y Z x := by
  let : Qg (𝓡 n) 2 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  let V : Fin 2 → (y : M) → Qf (𝓡 n) y := ![X, X']
  have hV (i : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (V i)) U := by
    fin_cases i
    · exact hX
    · exact hX'
  let A (i : Fin 2) := fun y ↦ D.connection Z y (V i y)
  have hA (i : Fin 2) :
      Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (A i)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (A i)
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) y
    have hy' : y ∈ U ∩ t.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      ((hV i).mono Set.inter_subset_left) (hZ.mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hy')
  have hAD (i : Fin 2) :=
    (((hA i) x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : (fun y ↦ D.connection Z y ((X + X') y)) = A 0 + A 1 := by
    funext y
    exact map_add (D.connection Z y) (X y) (X' y)
  have hB := VectorField.mlieBracket_add_left (W := Y)
    ((hX x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
    ((hX' x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
  simp only [aO.abO]
  rw [he, D.connection.isCovariantDerivativeOnUniv.add (hAD 0) (hAD 1), hB]
  simp only [Pi.add_apply, map_add, add_apply, A, V, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  abel
theorem dMv (D : aO g)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    {X Y Z : (x : M) → Qf (𝓡 n) x}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hX : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (_hY : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    D.abO (f • X) Y Z x = f x • D.abO X Y Z x := by
  let : Qg (𝓡 n) 2 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  let A := fun y ↦ D.connection Z y (X y)
  have hA : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g A
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qf (𝓡 n) : M → Type _) y
    have hy' : y ∈ U ∩ t.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      (hX.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hy')
  have hAD := ((hA x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hfD := ((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have he : (fun y ↦ D.connection Z y ((f • X) y)) = f • A := by
    funext y
    exact map_smul (D.connection Z y) (f y) (X y)
  have hB := VectorField.mlieBracket_smul_left (W := Y) hfD
    ((hX x hx).contMDiffAt (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
  simp only [aO.abO]
  rw [he, D.connection.isCovariantDerivativeOnUniv.leibniz hAD hfD, hB]
  simp only [Pi.smul_apply', map_add, map_smul, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, A]
  module
theorem g77 (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z Z' : (x : M) → Qf (𝓡 n) x}
    (hX : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U)
    (hZ' : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z') U) {x : M} (hx : x ∈ U) :
    D.abO X Y (Z + Z') x =
      D.abO X Y Z x + D.abO X Y Z' x := by
  let a := D.abO X Y (Z + Z') x -
    (D.abO X Y Z x + D.abO X Y Z' x)
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qf (𝓡 n) : M → Type _) x
  have hx' : x ∈ U ∩ t.baseSet := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hX' := hX.mono (t := U ∩ t.baseSet) Set.inter_subset_left
  have hY' := hY.mono (t := U ∩ t.baseSet) Set.inter_subset_left
  have hW := (avC a).mono (t := U ∩ t.baseSet) Set.inter_subset_right
  have h0 := gwu D (hU.inter t.open_baseSet)
    hX' hY' ((hZ.add_section hZ').mono Set.inter_subset_left) hW hx'
  have h1 := gwu D (hU.inter t.open_baseSet)
    hX' hY' (hZ.mono Set.inter_subset_left) hW hx'
  have h2 := gwu D (hU.inter t.open_baseSet)
    hX' hY' (hZ'.mono Set.inter_subset_left) hW hx'
  simp only [FiberBundle.extend_apply_self, Pi.add_apply, map_add] at h0 h1 h2
  have hz : g.inner x a a = 0 := by
    change g.inner x (D.abO X Y (Z + Z') x -
      (D.abO X Y Z x + D.abO X Y Z' x)) a = 0
    simp only [map_sub, sub_apply, map_add, add_apply]
    linarith only [h0, h1, h2]
  apply sub_eq_zero.mp
  by_contra hne
  exact (ne_of_gt (g.pos x a hne)) hz
theorem glW (D : aO g)
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    {X Y Z : (x : M) → Qf (𝓡 n) x}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hX : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Ql (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    D.abO X Y (f • Z) x = f x • D.abO X Y Z x := by
  let a := D.abO X Y (f • Z) x - f x • D.abO X Y Z x
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qf (𝓡 n) : M → Type _) x
  have hx' : x ∈ U ∩ t.baseSet := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hX' := hX.mono (t := U ∩ t.baseSet) Set.inter_subset_left
  have hY' := hY.mono (t := U ∩ t.baseSet) Set.inter_subset_left
  have hW := (avC a).mono (t := U ∩ t.baseSet) Set.inter_subset_right
  have h0 := gwu D (hU.inter t.open_baseSet)
    hX' hY' ((hf.smul_section hZ).mono Set.inter_subset_left) hW hx'
  have h1 := gwu D (hU.inter t.open_baseSet)
    hX' hY' (hZ.mono Set.inter_subset_left) hW hx'
  simp only [FiberBundle.extend_apply_self, Pi.smul_apply', map_smul, smul_eq_mul] at h0 h1
  have hz : g.inner x a a = 0 := by
    change g.inner x (D.abO X Y (f • Z) x -
      f x • D.abO X Y Z x) a = 0
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [h0, h1]
    ring
  apply sub_eq_zero.mp
  by_contra hne
  exact (ne_of_gt (g.pos x a hne)) hz
end PoincareMT.aaH
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (cf3)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (ayW)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (jkO)
end PoincareMT.M13
end
