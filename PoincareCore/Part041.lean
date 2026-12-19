/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import PoincareCore.Part036
import PoincareCore.Part038
import PoincareCore.Part037
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => HasCompactSupport
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => ContDiff
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => AddCircle
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => HasDerivWithinAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => NormedSpace
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => Continuous
local notation:max "Qq" => IntervalIntegrable
local notation:max "Qr" => ContMDiffAt
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => AbsolutelyContinuousOnInterval
local notation:max "Qu" => TendstoUniformlyOn
local notation:max "Qv" => ContDiffAt
local notation:max "Qw" => FundamentalGroup
local notation:max "Qx" => CompleteSpace
local notation:max "Qy" => MeasurableSpace
local notation:max "Qz" => IsSimplyConnected
local notation:max "Ja" => MDifferentiableAt
local notation:max "Jb" => LocallyCompactSpace
local notation:max "Jc" => IsPathConnected
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped unitInterval
namespace VanKampen
variable {X : Type*} [Qb X] (U V : Set X)
noncomputable def nK6 (hW : Qz (U ∩ V))
    (w b : U) (hw : w.1 ∈ V) (x : U) (hx : Joined b x) :
    Path.Homotopic.Quotient b x := by
  classical
  exact if hbw : Joined b w then
    (Path.Homotopic.Quotient.mk hbw.somePath).trans
      (dLS U V hW w hw x (hbw.symm.trans hx))
  else Path.Homotopic.Quotient.mk hx.somePath
set_option backward.isDefEq.respectTransparency false in
theorem aeVK (hW : Qz (U ∩ V))
    (w b : U) (hw : w.1 ∈ V) (p : C(unitInterval, U))
    (hp : ∀ t, (p t).1 ∈ V) :
    Path.Homotopic.Quotient.cp8 b
      (nK6 U V hW w b hw) p = 1 := by
  classical
  let : SimplyConnectedSpace (U ∩ V : Set X) := hW
  have hw0 : Joined w (p 0) :=
    ⟨(PathConnectedSpace.somePath (⟨w.1, w.2, hw⟩ : (U ∩ V : Set X))
      ⟨(p 0).1, (p 0).2, hp 0⟩).map (dvr U V).continuous⟩
  have hw1 : Joined w (p 1) := hw0.trans ⟨p.toPath⟩
  by_cases hbw : Joined b w
  · rw [Path.Homotopic.Quotient.cp8,
      Path.Homotopic.Quotient.dKn b _ _
        (hbw.trans hw0) (hbw.trans hw1)]
    simp only [nK6, dif_pos hbw]
    have h := sng U V hW w hw p hp
    rw [Path.Homotopic.Quotient.cp8,
      Path.Homotopic.Quotient.dKn w _ _ hw0 hw1] at h
    have h' : (dLS U V hW w hw (p 0) hw0).trans
        ((Path.Homotopic.Quotient.mk p.toPath).trans
          (dLS U V hW w hw (p 1) hw1).symm) =
        Path.Homotopic.Quotient.refl w := congrArg MulOpposite.unop h
    apply MulOpposite.unop_injective
    change ((Path.Homotopic.Quotient.mk hbw.somePath).trans _).trans
      ((Path.Homotopic.Quotient.mk p.toPath).trans
        ((Path.Homotopic.Quotient.mk hbw.somePath).trans _).symm) =
      Path.Homotopic.Quotient.refl b
    have hrev {a c d : U} (r : Path.Homotopic.Quotient a c)
        (s : Path.Homotopic.Quotient c d) : (r.trans s).symm = s.symm.trans r.symm := by
      induction r using Path.Homotopic.Quotient.ind with
      | mk r =>
        induction s using Path.Homotopic.Quotient.ind with
        | mk s => exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm r s)
    rw [hrev]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p.toPath),
      ← Path.Homotopic.Quotient.trans_assoc (dLS U V hW w hw (p 0) hw0), h']
    simp only [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  · apply Path.Homotopic.Quotient.gYC
    exact fun hb0 => hbw (hb0.trans hw0.symm)
variable (b : U)
    (tails : ∀ x : U, Joined b x → Path.Homotopic.Quotient b x)
    (cuC : ∀ (p : C(unitInterval, U)), (∀ t, (p t).1 ∈ V) →
      Path.Homotopic.Quotient.cp8 b tails p = 1)
noncomputable def nK7 :
    buB (cover U V) (Qw U b)ᵐᵒᵖ := by
  classical
  let val (p : C(unitInterval, X)) : (Qw U b)ᵐᵒᵖ :=
    if hp : ∀ t, p t ∈ U then
      Path.Homotopic.Quotient.cp8 b tails (p.bRn U hp)
    else 1
  have fO (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ U) :
      val p = Path.Homotopic.Quotient.cp8 b tails
        (p.bRn U hp) := by simp only [val, dif_pos hp]
  have kJ (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ V) : val p = 1 := by
    by_cases hpU : ∀ t, p t ∈ U
    · rw [fO p hpU]
      exact cuC _ hp
    · simp only [val, dif_neg hpU]
  refine ⟨val, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [fO _ (fun _ => hx)]
      exact Path.Homotopic.Quotient.nb6 b tails ⟨x, hx⟩
    · exact dif_neg (fun h => hx (h 0))
  · intro H i hH
    cases i with
    | false =>
      have hU : ∀ z, H z ∈ U := hH
      rw [fO _ (fun t => hU (t, 0)), fO _ (fun t => hU (1, t)),
        fO _ (fun t => hU (0, t)), fO _ (fun t => hU (t, 1))]
      exact Path.Homotopic.Quotient.nb7 b tails (H.bRn U hU)
    | true =>
      have hV : ∀ z, H z ∈ V := hH
      rw [kJ _ (fun t => hV (t, 0)), kJ _ (fun t => hV (1, t)),
        kJ _ (fun t => hV (0, t)), kJ _ (fun t => hV (t, 1))]
set_option backward.isDefEq.respectTransparency false in
theorem aeVL (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) :
    (((nK7 U V b tails cuC).global (dvo U V hU hV)
      (dvp U V hcover)).toMonoidHom b.1).comp
      (FundamentalGroup.map (inclusion U) b) =
      (MulAut.conj (G := Qw U b) (tails b (Joined.refl b))⁻¹).toMonoidHom := by
  classical
  ext q
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    let L := nK7 U V b tails cuC
    change MulOpposite.unop (L.extend (dvo U V hU hV) (dvp U V hcover)
      (p.map (inclusion U).continuous).toContinuousMap) = _
    rw [L.fyw (dvo U V hU hV) (dvp U V hcover) _ false
      (fun t => (p t).2)]
    change MulOpposite.unop (if hp : ∀ t, (p.map (inclusion U).continuous) t ∈ U then
      Path.Homotopic.Quotient.cp8 b tails
        ((p.map (inclusion U).continuous).toContinuousMap.bRn U hp) else 1) = _
    have hpU : ∀ t, (p.map (inclusion U).continuous) t ∈ U := fun t => (p t).2
    rw [dif_pos hpU]
    have hp : (p.map (inclusion U).continuous).toContinuousMap.bRn U
        (fun t => (p t).2) = p.toContinuousMap := by ext t; rfl
    rw [hp, Path.Homotopic.Quotient.nb9,
      Path.Homotopic.Quotient.dKn b tails _ (Joined.refl b) (Joined.refl b)]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rfl
omit tails cuC in
set_option backward.isDefEq.respectTransparency false in
theorem myo (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hW : Qz (U ∩ V)) :
    ∃ r : Qw X b.1 →* Qw U b,
      r.comp (FundamentalGroup.map (inclusion U) b) = MonoidHom.id _ := by
  obtain ⟨w, hwU, hwV⟩ := hW.nonempty
  let tails := nK6 U V hW ⟨w, hwU⟩ b hwV
  let ht := aeVK U V hW ⟨w, hwU⟩ b hwV
  let L := nK7 U V b tails ht
  let e := MulAut.conj (G := Qw U b) (tails b (Joined.refl b))⁻¹
  refine ⟨e.symm.toMonoidHom.comp
    ((L.global (dvo U V hU hV) (dvp U V hcover)).toMonoidHom b.1), ?_⟩
  rw [MonoidHom.comp_assoc, aeVL U V b tails ht hU hV hcover]
  ext q
  exact e.symm_apply_apply q
omit tails cuC in
theorem pce (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hW : Qz (U ∩ V)) :
    Function.Injective (FundamentalGroup.map (inclusion U) b) := by
  obtain ⟨r, hr⟩ := myo U V b hU hV hcover hW
  exact (show Function.LeftInverse r (FundamentalGroup.map (inclusion U) b) from
    fun q => DFunLike.congr_fun hr q).injective
omit tails cuC in
noncomputable def z34 (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (hVs : Qz V)
    (hW : Qz (U ∩ V)) : Qw U b ≃* Qw X b.1 := by
  let w := hW.nonempty.choose
  have hwU : w ∈ U := hW.nonempty.choose_spec.1
  have hwV : w ∈ V := hW.nonempty.choose_spec.2
  exact MulEquiv.ofBijective (FundamentalGroup.map (inclusion U) b)
    ⟨pce U V b hU hV hcover hW,
      fun q => aeVM U V hU hV hcover hVs hW ⟨w, hwU⟩ hwV b b q⟩
end VanKampen
end
section
open Set
open scoped unitInterval
namespace VanKampen
variable {X Y : Type*} [Qb X] [Qb Y]
private theorem aeVN (f : C(X, Y)) (S : Set X)
    (aag : ∀ (x : X) (p : Path x x), (∀ t, p t ∈ S) →
      (p.map f.continuous).Homotopic (Path.refl (f x)))
    {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) :
    (Path.Homotopic.Quotient.mk p).map f = (Path.Homotopic.Quotient.mk q).map f := by
  have hrange : ∀ t, (p.trans q.symm) t ∈ S := by
    apply range_subset_iff.mp
    rw [Path.trans_range, Path.symm_range]
    exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq)
  have h := Path.Homotopic.Quotient.eq.mpr (aag x (p.trans q.symm) hrange)
  change ((Path.Homotopic.Quotient.mk p).trans
    (Path.Homotopic.Quotient.mk q).symm).map f = Path.Homotopic.Quotient.refl (f x) at h
  have h' := congrArg (fun r => r.trans ((Path.Homotopic.Quotient.mk q).map f)) h
  simpa only [Path.Homotopic.Quotient.map_trans, Path.Homotopic.Quotient.map_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h'
private noncomputable def jdE (U V : Set X) (hcover : U ∪ V = univ)
    (hV : Jc V) (b : U) (hb : b.1 ∈ V) (x : X) :
    Path (anchor U b x).1 x := by
  classical
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hV
  exact if hx : x ∈ U then
    (Path.refl x).cast (congrArg Subtype.val (d0j U b x hx)) rfl
  else
    ((PathConnectedSpace.somePath (⟨b.1, hb⟩ : V)
      ⟨x, (show x ∈ U ∪ V from hcover.symm ▸ mem_univ x).resolve_left hx⟩).map
        continuous_subtype_val).cast (by simp only [anchor, dif_neg hx]) rfl
private theorem nK8 (U V : Set X) (hcover : U ∪ V = univ)
    (hV : Jc V) (b : U) (hb : b.1 ∈ V) (x : X) (hx : x ∈ U)
    (t : unitInterval) : jdE U V hcover hV b hb x t = x := by
  simp only [jdE, dif_pos hx, Path.cast_coe, Path.refl_apply]
private theorem snh (U V : Set X) (hcover : U ∪ V = univ)
    (hV : Jc V) (b : U) (hb : b.1 ∈ V) (x : X) (hx : x ∈ V)
    (t : unitInterval) : jdE U V hcover hV b hb x t ∈ V := by
  classical
  by_cases hxU : x ∈ U
  · simpa only [nK8 U V hcover hV b hb x hxU t] using hx
  · simp only [jdE, dif_neg hxU, Path.cast_coe, Path.map_coe,
      Function.comp_apply]
    exact Subtype.prop _
set_option backward.isDefEq.respectTransparency false in
theorem abzF (f : C(X, Y)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hVp : Jc V) (hW : Jc (U ∩ V))
    (m2h : ∀ (x : X) (p : Path x x), (∀ t, p t ∈ U) →
      (p.map f.continuous).Homotopic (Path.refl (f x)))
    (iXE : ∀ (x : X) (p : Path x x), (∀ t, p t ∈ V) →
      (p.map f.continuous).Homotopic (Path.refl (f x)))
    (x : X) (p : Path x x) :
    (p.map f.continuous).Homotopic (Path.refl (f x)) := by
  classical
  obtain ⟨b, hbU, hbV⟩ := hW.nonempty
  let bU : U := ⟨b, hbU⟩
  let c := jdE U V hcover hVp bU hbV
  let P : ∀ {a d : X}, Path.Homotopic.Quotient a d → Prop := fun {a d} q =>
    ∃ r : Path.Homotopic.Quotient (anchor U bU a) (anchor U bU d),
      q.map f = ((Path.Homotopic.Quotient.mk (c a)).map f).symm.trans
        (((r.map (inclusion U)).map f).trans ((Path.Homotopic.Quotient.mk (c d)).map f))
  have hgen : ∀ {a d : X} (q : Path.Homotopic.Quotient a d), P q := by
    intro a d q
    refine Path.kpu (cover U V)
      (dvo U V hU hV) (eq_univ_of_univ_subset (dvp U V hcover))
      P ?_ ?_ ?_ q
    · intro a
      refine ⟨Path.Homotopic.Quotient.refl (anchor U bU a), ?_⟩
      simp only [Path.Homotopic.Quotient.map_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.symm_trans]
    · intro a d e q r hq hr
      obtain ⟨q', hq⟩ := hq
      obtain ⟨r', hr⟩ := hr
      refine ⟨q'.trans r', ?_⟩
      rw [Path.Homotopic.Quotient.map_trans, hq, hr]
      simp only [Path.Homotopic.Quotient.map_trans, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.iZ2]
    · intro a d q i hq
      cases i with
      | false =>
        change ∀ t, q t ∈ U at hq
        have ha : a ∈ U := by simpa using hq 0
        have hd : d ∈ U := by simpa using hq 1
        let qU : Path (anchor U bU a) (anchor U bU d) :=
          ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk hq⟩,
            Subtype.ext (by simpa only [d0j U bU a ha] using q.source),
            Subtype.ext (by simpa only [d0j U bU d hd] using q.target)⟩
        refine ⟨Path.Homotopic.Quotient.mk qU, ?_⟩
        have h := Path.Homotopic.Quotient.eq.mpr
          (Path.Homotopic.iZ3 (c a) (c d)
            (qU.map (inclusion U).continuous) q
            (nK8 U V hcover hVp bU hbV a ha)
            (nK8 U V hcover hVp bU hbV d hd) (fun _ => rfl))
        have hm := congrArg (fun r => r.map f) h.symm
        change (Path.Homotopic.Quotient.mk q).map f =
          ((Path.Homotopic.Quotient.mk (c a)).symm.trans
            (((Path.Homotopic.Quotient.mk qU).map (inclusion U)).trans
              (Path.Homotopic.Quotient.mk (c d)))).map f at hm
        simpa only [Path.Homotopic.Quotient.map_trans,
          Path.Homotopic.Quotient.map_symm] using hm
      | true =>
        change ∀ t, q t ∈ V at hq
        have ha : a ∈ V := by simpa using hq 0
        have hd : d ∈ V := by simpa using hq 1
        letI : PathConnectedSpace (U ∩ V : Set X) :=
          isPathConnected_iff_pathConnectedSpace.mp hW
        let qW := PathConnectedSpace.somePath
          (⟨(anchor U bU a).1, (anchor U bU a).2,
            gXU U V bU hbV a ha⟩ : (U ∩ V : Set X))
          ⟨(anchor U bU d).1, (anchor U bU d).2, gXU U V bU hbV d hd⟩
        let qU := qW.map (dvr U V).continuous
        let r := (c a).symm.trans ((qU.map (inclusion U).continuous).trans (c d))
        have hrange : Set.range r ⊆ V := by
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact union_subset
            (range_subset_iff.mpr (snh U V hcover hVp bU hbV a ha))
            (union_subset (range_subset_iff.mpr (fun t => (qW t).2.2))
              (range_subset_iff.mpr (snh U V hcover hVp bU hbV d hd)))
        refine ⟨Path.Homotopic.Quotient.mk qU, ?_⟩
        have hm := aeVN f V iXE q r hq (range_subset_iff.mp hrange)
        change (Path.Homotopic.Quotient.mk q).map f =
          ((Path.Homotopic.Quotient.mk (c a)).symm.trans
            (((Path.Homotopic.Quotient.mk qU).map (inclusion U)).trans
              (Path.Homotopic.Quotient.mk (c d)))).map f at hm
        simpa only [Path.Homotopic.Quotient.map_trans,
          Path.Homotopic.Quotient.map_symm] using hm
  obtain ⟨r, hr⟩ := hgen (Path.Homotopic.Quotient.mk p)
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  have aag := Path.Homotopic.Quotient.eq.mpr
    (m2h (anchor U bU x).1 (r.map (inclusion U).continuous) (fun t => (r t).2))
  change ((Path.Homotopic.Quotient.mk r).map (inclusion U)).map f =
    Path.Homotopic.Quotient.refl (f (anchor U bU x).1) at aag
  apply Path.Homotopic.Quotient.eq.mp
  change (Path.Homotopic.Quotient.mk p).map f = Path.Homotopic.Quotient.refl (f x)
  change (Path.Homotopic.Quotient.mk p).map f = _ at hr
  rw [hr, aag]
  change ((Path.Homotopic.Quotient.mk (c x)).map f).symm.trans
    ((Path.Homotopic.Quotient.refl (f (anchor U bU x).1)).trans
      ((Path.Homotopic.Quotient.mk (c x)).map f)) = _
  simp only [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]
end VanKampen
end
section
open CategoryTheory Limits
open scoped BigOperators
universe u
namespace Poincare.Topology
noncomputable section
variable {X : Type u} [Qb X]
theorem g5t (A : Set X) (p q : Nat)
    (c : (zY X).X (p + q))
    (hc : c ∈ LinearMap.range ((ahU A).f (p + q)).hom)
    (phi : (azc A).X q) :
    aMR p q c ((ao1 (agk A)).f q phi) = 0 := by
  classical
  have hsupport := (cd0 A (p + q) c).mp hc
  rw [cFP (p + q) c]
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  let a := aCU X (p + q) c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  have hg : ako s a =
      a.down • ako s (ULift.up 1) := by
    conv_lhs => rw [ha, map_zsmul]
  change aMR p q (ako s a) _ = 0
  rw [hg, cqD, gkk]
  have hsA : Set.range (s.comp (cFT p q)) ⊆ A := by
    rintro _ ⟨z, rfl⟩
    exact hsupport s hs ⟨cFT p q z, rfl⟩
  obtain ⟨b, hb⟩ := g5q A
    (s.comp (cFT p q)) hsA (ULift.up 1)
  have hzero : (agk A).f q
      (ako (s.comp (cFT p q)) (ULift.up 1)) = 0 := by
    rw [← hb]
    exact congrArg (fun f => f.f q b) (cokernel.condition (ahU A))
  change a.down • (((show (ahz A).X q ⟶ akY from phi)
    ((agk A).f q
      (ako (s.comp (cFT p q)) (ULift.up 1)))).down •
        ako (s.comp (dwR p q)) (ULift.up 1)) = 0
  rw [hzero, map_zero]
  simp only [ULift.zero_down, zero_smul]
  exact zsmul_zero _
private def nKB (A : Set X) (p q : Nat) :
    (zY X).X (p + q) →ₗ[Int]
      ((azc A).X q →ₗ[Int] (zY X).X p) := by
  let pull := ((ao1 (agk A)).f q).hom
  exact
    { toFun := fun c => (aMR p q c).comp pull
      map_add' := by
        intro c d
        apply LinearMap.ext
        intro phi
        exact congrArg (fun f : (aWQ X).X q →ₗ[Int]
          (zY X).X p => f (pull phi)) ((aMR p q).map_add c d)
      map_smul' := by
        intro a c
        apply LinearMap.ext
        intro phi
        change aMR p q (((zY X).X (p + q)).isModule.smul a c)
          (pull phi) = a • aMR p q c (pull phi)
        rw [int_smul_eq_zsmul]
        exact cqD p q a c (pull phi) }
def aDe (A : Set X) (p q : Nat) :
    (ahz A).X (p + q) →ₗ[Int]
      ((azc A).X q →ₗ[Int] (zY X).X p) := by
  let W := ModuleCat.of Int ((azc A).X q →ₗ[Int] (zY X).X p)
  let F : (zY X).X (p + q) ⟶ W := ModuleCat.ofHom (nKB A p q)
  let S := (cqf A).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) (p + q))
  letI : Epi S.g := ((bRw A).map_of_exact _).epi_g
  have hS : S.Exact := (bRw A).exact.map _
  have hzero : S.f ≫ F = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply LinearMap.ext
    intro phi
    exact g5t A p q _ ⟨c, rfl⟩ phi
  exact (hS.desc F hzero).hom
theorem cd2 (A : Set X) (p q : Nat)
    (c : (zY X).X (p + q)) (phi : (azc A).X q) :
    aDe A p q ((agk A).f (p + q) c) phi =
      aMR p q c ((ao1 (agk A)).f q phi) := by
  let : Epi (((cqf A).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) (p + q))).g) :=
      ((bRw A).map_of_exact _).epi_g
  unfold aDe
  have h := ShortComplex.Exact.g_desc
    ((bRw A).exact.map
      (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) (p + q)))
    (ModuleCat.ofHom (nKB A p q))
  have hz : ((ahU A).f (p + q)) ≫
      ModuleCat.ofHom (nKB A p q) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro psi
    exact g5t A p q _ ⟨b, rfl⟩ psi
  exact congrArg (fun f => f c phi) (h hz)
theorem gkl {Y : Type u} [Qb Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (p q : Nat)
    (c : (ahz A).X (p + q)) (phi : (azc B).X q) :
    (aju.map (TopCat.ofHom f)).f p
      (aDe A p q c ((ao1 (aqg f hf)).f q phi)) =
    aDe B p q ((aqg f hf).f (p + q) c) phi := by
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((agk A).f (p + q))).mp inferInstance c
  have hpi (n : Nat) (z : (zY X).X n) :
      (aqg f hf).f n ((agk A).f n z) =
      (agk B).f n
        ((aju.map (TopCat.ofHom f)).f n z) :=
    congrArg (fun k => k.f n z) (bjA f hf)
  have hco : (ao1 (agk A)).f q
        ((ao1 (aqg f hf)).f q phi) =
      (ao1 (aju.map (TopCat.ofHom f))).f q
        ((ao1 (agk B)).f q phi) := by
    change (agk A).f q ≫ (aqg f hf).f q ≫
      (show (ahz B).X q ⟶ akY from phi) =
        (aju.map (TopCat.ofHom f)).f q ≫
          (agk B).f q ≫
            (show (ahz B).X q ⟶ akY from phi)
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun k => k.f q ≫
      (show (ahz B).X q ⟶ akY from phi))
        (bjA f hf)
  rw [cd2, hpi, cd2, hco,
    aeUb]
end
end Poincare.Topology
end
section
noncomputable section
open CategoryTheory Limits
universe u
namespace Poincare.Topology
private theorem aeVm
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : f ≫ q = p ≫ g)
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : πf.f n ≫ r.f n = q.f n ≫ πg.f n :=
    congrArg (fun k => k.f n) (cokernel.π_desc f (q ≫ cokernel.π g) _)
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _
variable {X : Type u} [Qb X]
theorem eWw
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (aqg (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := a8l UA
  let jB := a8l UB
  let j := a8l U
  let : IsIso jA := smZ UA true hUA
  let : IsIso jB := smZ UB false hUB
  let f := ahU AB
  let g := e8t U A
  let q := inv jB ≫ e8t U B
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := aju.map (TopCat.ofHom a)
  let p := t ≫ inv jA
  have hg : g ≫ j = jA ≫ ahU A :=
    kE9 U A
  have hq : q ≫ j = ahU B := by
    dsimp only [q]
    rw [Category.assoc, kE9 U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : f ≫ ahU B = t ≫ ahU A := by
    change aju.map _ ≫ aju.map _ =
      aju.map _ ≫ aju.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : f ≫ q = p ≫ g := by
    let : Mono j := e6L U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have abR (m : Nat) (b : (zY B).X m) :
      j.f m (q.f m b) = (ahU B).f m b :=
    congrArg (fun k => k.f m b) hq
  have ag6 (m : Nat) (a' : (bYM UA).X m) :
      j.f m (g.f m a') = (ahU A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (bYM U).X m) :
      ∃ (b : (zY B).X m) (c : (bYM UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((ahU A).f m).hom ⊔
        LinearMap.range ((ahU B).f m).hom := by
      rw [← kEQ A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [abR, ag6]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (zY B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (slE A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [ag6, abR] at he
    exact he
  let : IsIso r := aeVm f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have bjv : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := g5I U A
  have hr : agk AB ≫ r = q ≫ nK0 U A :=
    cokernel.π_desc _ _ _
  have xg : r ≫ c = aqg
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (agk AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      nK1, ← Category.assoc, hq]
    exact (bjA
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    smY U hU bjv A n
  rw [← xg, HomologicalComplex.homologyMap_comp]
  infer_instance
end Poincare.Topology
end
end
section
open Filter Set Function
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
variable {d : ℕ} {E : Type*}
  [Qg E] [Qn ℝ E]
def a2s
    {X : Type*} [Qg X] [Qn ℝ X]
    (Ω : Set X) (f : ℕ → X → E) : Prop :=
  ∀ K : Set X, Qm K → K ⊆ Ω →
    ∀ᶠ j : ℕ in atTop, ∃ U : Set X,
      IsOpen U ∧ K ⊆ U ∧ Qo ℝ ∞ (f j) U
theorem j0K
    {X : Type*} [Qg X] [Qn ℝ X]
    {Ω : Set X} {f : ℕ → X → E}
    (hf : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ j in atTop, Qo ℝ ∞ (f j) U) :
    a2s Ω f := by
  intro K hK hKΩ
  refine hK.induction_on (p := fun S => ∀ᶠ j in atTop,
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧ Qo ℝ ∞ (f j) U) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun _ => ⟨∅, isOpen_empty, subset_rfl, contDiffOn_empty⟩)
  · intro S T hST hT
    exact hT.mono fun _ ⟨U, hU, hTU, hfd⟩ => ⟨U, hU, hST.trans hTU, hfd⟩
  · intro S T hS hT
    filter_upwards [hS, hT] with j ⟨U, hU, hSU, hfdU⟩ ⟨V, hV, hTV, hfdV⟩
    refine ⟨U ∪ V, hU.union hV, union_subset_union hSU hTV, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hfdU.contDiffAt (hU.mem_nhds hx)).contDiffWithinAt
    · exact (hfdV.contDiffAt (hV.mem_nhds hx)).contDiffWithinAt
  · intro x hx
    obtain ⟨U, hU, hxU, hfd⟩ := hf x (hKΩ hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU),
      hfd.mono fun _ h => ⟨U, hU, subset_rfl, h⟩⟩
private theorem aeLp
    {X : Type*} [Qg X] [Qn ℝ X]
    [FiniteDimensional ℝ X]
    {K U : Set X} (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : X → E) (hf : Qo ℝ ∞ f U) :
    ∃ F : X → E, Qh ℝ ∞ F ∧ EqOn F f K := by
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨a, ha, had, har⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, hb, hbd, hbr⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hab (x : X) : 0 < a x + b x := by
    have hax := (har (mem_range_self x)).1
    have hbx := (hbr (mem_range_self x)).1
    by_cases hx : x ∈ K
    · have hane : a x ≠ 0 := by
        rw [← mem_support, ha]
        exact hKV hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hax hane.symm) hbx
    · have hbne : b x ≠ 0 := by
        rwa [← mem_support, hb]
      exact add_pos_of_nonneg_of_pos hax (lt_of_le_of_ne hbx hbne.symm)
  let c : X → ℝ := fun x => a x / (a x + b x)
  have hc : Qh ℝ ∞ c := had.div (had.add hbd) (fun x => (hab x).ne')
  have hcs : tsupport c ⊆ U := by
    apply (closure_mono (show support c ⊆ V from ?_)).trans hVU
    intro x hx
    rw [← ha]
    exact fun h => hx (by simp [c, h])
  have hcK : EqOn c (fun _ => 1) K := by
    intro x hx
    have hbx : b x = 0 := by
      rw [← notMem_support, hb]
      exact not_not_intro hx
    simp only [c, hbx, add_zero]
    exact div_self (by simpa [hbx] using (hab x).ne')
  refine ⟨fun x => c x • f x, contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩
  · by_cases hx : x ∈ tsupport c
    · exact hc.contDiffAt.smul ((hf x (hcs hx)).contDiffAt (hU.mem_nhds (hcs hx)))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [hy, zero_smul]
  · intro x hx
    simp only [hcK hx, one_smul]
theorem g5M
    {X Y : ℕ → Type*}
    [∀ i, Qg (X i)] [∀ i, Qn ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)]
    [∀ i, Qg (Y i)] [∀ i, Qn ℝ (Y i)]
    [∀ i, FiniteDimensional ℝ (Y i)]
    {Ω : ∀ i, Set (X i)} (hΩ : ∀ i, IsOpen (Ω i))
    (f : ∀ i, ℕ → X i → Y i)
    (hf : ∀ i, a2s (Ω i) (f i))
    (hbound : ∀ i K, Qm K → K ⊆ Ω i →
      ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (f i k) x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f₀ : ∀ i, X i → Y i,
      (∀ i, Qo ℝ ∞ (f₀ i) (Ω i)) ∧
        ∀ i m K, Qm K → K ⊆ Ω i → Qu
          (fun k => iteratedFDeriv ℝ m (f i (σ k)))
          (iteratedFDeriv ℝ m (f₀ i)) atTop K := by
  classical
  let : ∀ i, Jb (Ω i) := fun i => (hΩ i).locallyCompactSpace
  let A : ∀ i, CompactExhaustion (Ω i) := fun i => CompactExhaustion.choice (Ω i)
  let K : ∀ i, ℕ → Set (X i) := fun i n => Subtype.val '' A i n
  have hK (i n : ℕ) : Qm (K i n) := (A i |>.isCompact n).image continuous_subtype_val
  have hKΩ (i n : ℕ) : K i n ⊆ Ω i := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have e95 (i : ℕ) : Monotone (K i) := fun _ _ h => image_mono (A i |>.subset h)
  have hKn (i n : ℕ) : K i n ⊆ interior (K i (n + 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_interior.mpr
    refine ⟨Subtype.val '' interior (A i (n + 1)), image_mono interior_subset,
      (hΩ i).isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior, ?_⟩
    exact ⟨x, (A i).subset_interior_succ n hx, rfl⟩
  have hcover (i : ℕ) {C : Set (X i)} (hC : Qm C) (hCΩ : C ⊆ Ω i) :
      ∃ n, C ⊆ interior (K i n) := by
    have hpre : Qm ((Subtype.val : Ω i → X i) ⁻¹' C) := by
      apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      rwa [image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hCΩ)]
    obtain ⟨n, hn⟩ := (A i).exists_superset_of_isCompact hpre
    refine ⟨n + 1, fun x hx => hKn i n ?_⟩
    exact ⟨⟨x, hCΩ hx⟩, hn hx, rfl⟩
  have hsmooth (n : ℕ) : ∀ᶠ k in atTop, ∀ i : Fin (n + 1),
      ∃ U : Set (X i), IsOpen U ∧ K i n ⊆ U ∧ Qo ℝ ∞ (f i k) U :=
    eventually_all.mpr (fun i => hf i (K i n) (hK i n) (hKΩ i n))
  obtain ⟨τ, hτ, j9a⟩ := Poincare.dBC hsmooth
  have hext (i n : ℕ) : ∃ F : X i → Y i, Qh ℝ ∞ F ∧
      (i ≤ n → EqOn F (f i (τ n)) (K i n)) := by
    by_cases hi : i ≤ n
    · obtain ⟨U, hU, hKU, hfd⟩ := j9a n n le_rfl ⟨i, Nat.lt_succ_of_le hi⟩
      obtain ⟨F, hF, heq⟩ := aeLp (hK i n) hU hKU
        (f i (τ n)) hfd
      exact ⟨F, hF, fun _ => heq⟩
    · exact ⟨fun _ => 0, contDiff_const, fun h => (hi h).elim⟩
  choose F hF hFeq using hext
  have nQ (i : ℕ) (C : Set (X i)) (hC : Qm C) (hCΩ : C ⊆ Ω i) (m : ℕ) :
      ∀ᶠ n in atTop, EqOn (iteratedFDeriv ℝ m (F i n))
        (iteratedFDeriv ℝ m (f i (τ n))) C := by
    obtain ⟨N, hN⟩ := hcover i hC hCΩ
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop i] with n hn hi x hx
    have hlocal : F i n =ᶠ[𝓝 x] f i (τ n) :=
      Filter.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hN hx))
        (fun y hy => hFeq i n hi (e95 i hn hy))
    exact (hlocal.iteratedFDeriv ℝ m).self_of_nhds
  have dMp (i : ℕ) (C : Set (X i)) (hC : Qm C) (hCΩ : C ⊆ Ω i) (m : ℕ) :
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ C, ‖iteratedFDeriv ℝ m (F i k) x‖ ≤ B := by
    obtain ⟨B, hB⟩ := hbound i C hC hCΩ m
    refine ⟨B, ?_⟩
    filter_upwards [nQ i C hC hCΩ m, hτ.tendsto_atTop.eventually hB] with n hn hb x hx
    rw [hn hx]
    exact hb x hx
  obtain ⟨σ, hσ, f₀, hf₀, hlim⟩ := dPG
    hΩ F (fun i n => (hF i n).contDiffOn) dMp
  refine ⟨τ ∘ σ, hτ.comp hσ, f₀, hf₀, fun i m C hC hCΩ => ?_⟩
  exact (hlim i m C hC hCΩ).congr (hσ.tendsto_atTop.eventually (nQ i C hC hCΩ m))
theorem aeLq
    {X : Type*} [Qg X] [Qn ℝ X]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    {Ω : Set X} (hΩ : IsOpen Ω) (f : ℕ → X → E)
    (hf : a2s Ω f)
    (hbound : ∀ K, Qm K → K ⊆ Ω →
      ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (f k) x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f₀ : X → E,
      Qo ℝ ∞ f₀ Ω ∧
        ∀ m K, Qm K → K ⊆ Ω → Qu
          (fun k => iteratedFDeriv ℝ m (f (σ k)))
          (iteratedFDeriv ℝ m f₀) atTop K := by
  obtain ⟨σ, hσ, f₀, hf₀, hlim⟩ :=
    g5M
      (X := fun _ => X) (Y := fun _ => E) (fun _ => hΩ) (fun _ => f)
      (fun _ => hf) (fun _ => hbound)
  exact ⟨σ, hσ, f₀ 0, hf₀ 0, hlim 0⟩
end Poincare.Analysis.Calculus
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace Poincare.Analysis.Sobolev.dMN
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma seD
    {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) (x : E) :
    aI1 (d := d) hε u x =
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε) x := by
  classical
  unfold aI1
  rw [convolution_lsmul, convolution_lsmul_swap]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [smul_eq_mul, smul_eq_mul, mul_comm]
omit [NeZero d] in
theorem nEf
    {ε : ℝ} (hε : 0 < ε)
    {u g : E → ℝ} {j : Fin d}
    (a8w : LocallyIntegrable u (volume : Measure E))
    (aaj : Weak.aaK (d := d) j g u Set.univ) (x : E) :
    (fderiv ℝ (aI1 (d := d) hε u) x)
        (EuclideanSpace.single j 1) =
      aI1 (d := d) hε g x := by
  classical
  have bBH : Qh ℝ (⊤ : ℕ∞) (azq (d := d) hε) :=
    crc hε
  have eGb : Qh ℝ 1 (azq (d := d) hε) :=
    bBH.of_le (by norm_cast)
  have beN : Qc (azq (d := d) hε) :=
    bOg hε
  have hderiv : HasFDerivAt
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε)
      ((u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E,
        (volume : Measure E)] fderiv ℝ (azq (d := d) hε)) x) x :=
    beN.hasFDerivAt_convolution_right
      (L := ContinuousLinearMap.lsmul ℝ ℝ) a8w eGb x
  have aer6 :
      (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε) x) (EuclideanSpace.single j 1) =
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        (fun y => (fderiv ℝ (azq (d := d) hε) y)
          (EuclideanSpace.single j 1))) x := by
    rw [hderiv.fderiv]
    exact convolution_precompR_apply (𝕜 := ℝ)
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      a8w (beN.fderiv ℝ)
      (bBH.continuous_fderiv (by simp)) x
        (EuclideanSpace.single j 1)
  have hcomm : aI1 (d := d) hε u =
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε) := by
    funext y
    exact seD hε u y
  rw [hcomm]
  rw [aer6]
  have aer7 : ∀ y : E,
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        (fun z => (fderiv ℝ (azq (d := d) hε) z)
          (EuclideanSpace.single j 1))) y =
      ((fun z => (fderiv ℝ (azq (d := d) hε) z)
          (EuclideanSpace.single j 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) y := by
    intro y
    rw [convolution_lsmul, convolution_lsmul_swap]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [aer7 x]
  have aer8 : Qh ℝ (⊤ : ℕ∞) (azq (d := d) hε) :=
    crc hε
  have aer9 :=
    Euclidean.kB6
      (d := d) (i := j) (g := g) (u := u) aaj aer8 beN x
  rw [aer9]
  rfl
omit [NeZero d] in
theorem nEW
    {ε : ℝ} (hε : 0 < ε) {u : E → ℝ}
    (hu : MemLp u 2 (volume : Measure E)) :
    eLpNorm (aI1 (d := d) hε u) 2 (volume : Measure E) ≤
      eLpNorm u 2 (volume : Measure E) := by
  classical
  have afIo : MemLp u (ENNReal.ofReal 2) (volume : Measure E) := by
    have h_eq : (ENNReal.ofReal 2 : ℝ≥0∞) = (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_cast]
      rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from by norm_cast]
      exact ENNReal.ofReal_natCast 2
    rw [h_eq]; exact hu
  set ψ : E → ℝ := azq (d := d) hε with ad96
  have giU : ∫ y, ψ y ∂(volume : Measure E) = 1 := jvf hε
  have gi1 : ∀ y, 0 ≤ ψ y := gmP hε
  have nFg : Integrable ψ (volume : Measure E) := aesa hε
  have hψ_cont : Qp ψ := eIj hε
  have c6D : Qc ψ := bOg hε
  set C : ℝ≥0∞ := eLpNorm u 2 (volume : Measure E) with hC_def
  have afIp : AEStronglyMeasurable u (volume : Measure E) := hu.aestronglyMeasurable
  have seE : ∀ x : E,
      ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x‖ ^ (2 : ℝ) ≤
      ((fun y => ‖u y‖ ^ (2 : ℝ))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] ψ) x := by
    intro x
    set seF : E → ℝ := fun y => ‖u y‖ ^ (2 : ℝ) with afIq
    set ρ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ y) with seG
    set ν : Measure E := (volume : Measure E).withDensity ρ with gi2
    have dLt : Measurable ρ := hψ_cont.measurable.ennreal_ofReal
    have dLu : ∀ᵐ y ∂(volume : Measure E), ρ y < ∞ := by
      filter_upwards with y
      simp [ρ]
    have sda : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [gi2, withDensity_apply _ MeasurableSet.univ]
      rw [Measure.restrict_univ]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal nFg
        (Filter.Eventually.of_forall gi1)]
      rw [giU]
      simp
    have a8w : LocallyIntegrable u (volume : Measure E) :=
      hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have aesb : ConvolutionExistsAt ψ u x
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E) :=
      c6D.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont a8w x
    have nD7 :
        ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x) =
          ∫ y, u (x - y) ∂ν := by
      rw [gi2]
      rw [integral_withDensity_eq_integral_toReal_smul dLt dLu]
      rw [MeasureTheory.convolution_def]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, gi1 y]
    have aesc : Integrable (fun y => (ρ y).toReal * ‖u (x - y)‖)
      (volume : Measure E) := by
      refine aesb.integrable.norm.congr ?_
      filter_upwards with y
      simp [ρ, ψ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, gi1 y]
    have aesd : Integrable (fun y => ‖u (x - y)‖) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' dLt dLu).2 <| by
        simpa [ρ, ψ, gi1] using aesc
    have aese : LocallyIntegrable (fun y => ‖u y‖ ^ (2 : ℝ)) (volume : Measure E) := by
      have ja7 : Integrable (fun y => ‖u y‖ ^ (2 : ℝ)) (volume : Measure E) := by
        have := hu.integrable_norm_rpow (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        simpa using this
      exact ja7.locallyIntegrable
    have nD6 : ConvolutionExistsAt ψ seF x
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E) :=
      c6D.convolutionExists_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) hψ_cont aese x
    have aesf :
        Integrable (fun y => (ρ y).toReal * ‖u (x - y)‖ ^ (2 : ℝ)) (volume : Measure E) := by
      refine nD6.integrable.congr ?_
      filter_upwards with y
      simp [ρ, ψ, seF, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        gi1 y]
    have aesg : Integrable (fun y => ‖u (x - y)‖ ^ (2 : ℝ)) ν := by
      exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' dLt dLu).2 <| by
        simpa [ρ, ψ, gi1] using aesf
    have aesh : ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ ≤
        ∫ y, ‖u (x - y)‖ ∂ν := by
      rw [nD7]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have nFh : (∫ y, ‖u (x - y)‖ ∂ν) ^ (2 : ℝ) ≤ ∫ y, ‖u (x - y)‖ ^ (2 : ℝ) ∂ν := by
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (2 : ℝ)) :=
        convexOn_rpow (by norm_num : (1 : ℝ) ≤ 2)
      have hcont : ContinuousOn (fun t : ℝ => t ^ (2 : ℝ)) (Set.Ici (0 : ℝ)) :=
        continuousOn_id.rpow_const (fun t _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2))
      have hmem : ∀ᵐ y ∂ν, ‖u (x - y)‖ ∈ Set.Ici (0 : ℝ) := by
        filter_upwards with y
        exact norm_nonneg _
      exact hconv.map_integral_le hcont isClosed_Ici hmem aesd aesg
    calc
      ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ ^ (2 : ℝ)
          ≤ (∫ y, ‖u (x - y)‖ ∂ν) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) aesh (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ ∫ y, ‖u (x - y)‖ ^ (2 : ℝ) ∂ν := nFh
      _ = ∫ y, ψ y * ‖u (x - y)‖ ^ (2 : ℝ) ∂(volume : Measure E) := by
            rw [gi2]
            rw [integral_withDensity_eq_integral_toReal_smul dLt dLu]
            refine integral_congr_ae ?_
            filter_upwards with y
            simp [ρ, ψ, gi1 y]
      _ = ((fun y => ‖u y‖ ^ (2 : ℝ))
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] ψ) x := by
            have hMP : MeasurePreserving (fun y : E => x - y) (volume : Measure E)
                (volume : Measure E) := by
              have h_neg : MeasurePreserving (fun t : E => -t) (volume : Measure E)
                  (volume : Measure E) :=
                Measure.measurePreserving_neg (volume : Measure E)
              have nFi : MeasurePreserving (fun t : E => x + t) (volume : Measure E)
                  (volume : Measure E) :=
                measurePreserving_add_left (volume : Measure E) x
              have heq : (fun y : E => x - y) = (fun y : E => x + (-y)) := by
                funext y; rw [sub_eq_add_neg]
              rw [heq]; exact nFi.comp h_neg
            have h_subst : ∫ y, ψ y * ‖u (x - y)‖ ^ (2 : ℝ) ∂(volume : Measure E) =
                ∫ t, ψ (x - t) * ‖u (x - (x - t))‖ ^ (2 : ℝ) ∂(volume : Measure E) :=
              (hMP.integral_comp (Homeomorph.subLeft x).measurableEmbedding
                (fun y : E => ψ y * ‖u (x - y)‖ ^ (2 : ℝ))).symm
            rw [h_subst]
            have aesi : ∀ t : E,
                ψ (x - t) * ‖u (x - (x - t))‖ ^ (2 : ℝ) =
                ‖u t‖ ^ (2 : ℝ) * ψ (x - t) := by
              intro t
              have kCp : x - (x - t) = t := by abel
              rw [kCp]
              ring
            rw [convolution_def]
            refine integral_congr_ae ?_
            filter_upwards with t
            rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
            exact aesi t
  have a8w : LocallyIntegrable u (volume : Measure E) :=
    hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have seH : Integrable (fun y => ‖u y‖ ^ (2 : ℝ)) (volume : Measure E) := by
    have := hu.integrable_norm_rpow (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa using this
  have ja8 : Qp
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u :
        E → ℝ) :=
    c6D.continuous_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hψ_cont a8w
  have seI : Integrable
      ((fun y => ‖u y‖ ^ (2 : ℝ))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] ψ)
      (volume : Measure E) :=
    seH.integrable_convolution (L := ContinuousLinearMap.lsmul ℝ ℝ) nFg
  have giS : Integrable
      (fun x => ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖
        ^ (2 : ℝ)) (volume : Measure E) := by
    refine Integrable.mono' seI ?_ ?_
    · exact (ja8.norm.rpow_const
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 2))).aestronglyMeasurable
    · filter_upwards with x
      have nCx :
          0 ≤ ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖
            ^ (2 : ℝ) :=
        Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_eq_abs, abs_of_nonneg nCx]
      exact seE x
  have eF7 :
      ∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ ^ (2 : ℝ)
        ∂(volume : Measure E) ≤
      ∫ x, ((fun y => ‖u y‖ ^ (2 : ℝ))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] ψ) x
        ∂(volume : Measure E) := by
    refine integral_mono_ae giS seI ?_
    filter_upwards with x
    exact seE x
  have nD8 :
      ∫ x, ((fun y => ‖u y‖ ^ (2 : ℝ))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] ψ) x
        ∂(volume : Measure E) =
      ∫ x, ‖u x‖ ^ (2 : ℝ) ∂(volume : Measure E) := by
    have h := MeasureTheory.integral_convolution
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure E))
      (ν := (volume : Measure E)) seH nFg
    rw [h]
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, giU]
  have nD9 : MemLp (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u : E → ℝ)
      2 (volume : Measure E) := by
    refine ⟨ja8.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := (volume : Measure E))
      (f := (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u : E → ℝ))
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
    have jbs : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [jbs]
    have aesj : ∫⁻ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ₑ
        ^ (2 : ℝ) ∂(volume : Measure E) < ∞ := by
      have aesk : ∀ x : E,
          ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ₑ
            ^ (2 : ℝ) =
          ENNReal.ofReal (‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖
            ^ (2 : ℝ)) := by
        intro x
        rw [← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      have aesl :
          (fun x => ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ₑ
            ^ (2 : ℝ)) =
          (fun x => ENNReal.ofReal
            (‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖
            ^ (2 : ℝ))) := by
        funext x
        exact aesk x
      rw [aesl]
      rw [← ofReal_integral_eq_lintegral_ofReal giS
        (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_lt_top
    refine ENNReal.rpow_lt_top_of_nonneg ?_ aesj.ne
    norm_num
  have seJ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have seK : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have aesm :
      eLpNorm (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u : E → ℝ)
        2 (volume : Measure E) =
      ENNReal.ofReal ((∫ x,
        ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ ^ (2 : ℝ)
          ∂(volume : Measure E)) ^ ((2 : ℝ)⁻¹)) := by
    have h := nD9.eLpNorm_eq_integral_rpow_norm seJ seK
    have jbs : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [jbs] at h
    exact h
  have aesn :
      eLpNorm u 2 (volume : Measure E) =
      ENNReal.ofReal ((∫ x, ‖u x‖ ^ (2 : ℝ) ∂(volume : Measure E)) ^ ((2 : ℝ)⁻¹)) := by
    have h := hu.eLpNorm_eq_integral_rpow_norm seJ seK
    have jbs : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [jbs] at h
    exact h
  have hcomm : aI1 (d := d) hε u =
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε) := by
    funext y
    exact seD hε u y
  rw [hcomm]
  have aeso : ∀ y : E,
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε) y =
      (azq (d := d) hε
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) y := by
    intro y
    rw [convolution_lsmul, convolution_lsmul_swap]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
  have jaY :
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        azq (d := d) hε) =
      (azq (d := d) hε
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) := by
    funext y; exact aeso y
  rw [jaY]
  change eLpNorm (azq (d := d) hε
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) 2
      (volume : Measure E) ≤ eLpNorm u 2 (volume : Measure E)
  rw [aesm, aesn]
  refine ENNReal.ofReal_le_ofReal ?_
  have aesp :
      ∫ x, ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) x)‖ ^ (2 : ℝ)
        ∂(volume : Measure E) ≤
      ∫ x, ‖u x‖ ^ (2 : ℝ) ∂(volume : Measure E) :=
    eF7.trans (le_of_eq nD8)
  refine Real.rpow_le_rpow ?_ aesp ?_
  · exact integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  · exact inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)
end Poincare.Analysis.Sobolev.dMN
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open Poincare.Analysis.Sobolev
open Poincare.Analysis.Sobolev.aOi
open Poincare.Analysis.Sobolev.eF5
open scoped ENNReal NNReal Convolution Pointwise BigOperators InnerProductSpace
namespace Poincare.Analysis.Sobolev.bR5
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private lemma ad7n (a b ε : ℝ) (hε : 0 < ε) :
    2 * |a| * |b| ≤ ε * a^2 + (1/ε) * b^2 := by
  have giv : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have nAX : Real.sqrt ε ≠ 0 := ne_of_gt giv
  set u : ℝ := Real.sqrt ε * |a|
  set v : ℝ := |b| / Real.sqrt ε
  have huv : 2 * u * v = 2 * |a| * |b| := by
    change 2 * (Real.sqrt ε * |a|) * (|b| / Real.sqrt ε) = 2 * |a| * |b|
    field_simp
  have giw : u^2 = ε * a^2 := by
    change (Real.sqrt ε * |a|)^2 = ε * a^2
    rw [mul_pow, Real.sq_sqrt hε.le, sq_abs]
  have gix : v^2 = (1/ε) * b^2 := by
    change (|b| / Real.sqrt ε)^2 = (1/ε) * b^2
    rw [div_pow, Real.sq_sqrt hε.le, sq_abs]
    field_simp
  calc 2 * |a| * |b| = 2 * u * v := huv.symm
    _ ≤ u^2 + v^2 := two_mul_le_add_sq u v
    _ = ε * a^2 + (1/ε) * b^2 := by rw [giw, gix]
private theorem ad7o
    {Ω : Set E} (B : apg d Ω)
    (u : E → ℝ) (g : Fin d → E → ℝ)
    {η : E → ℝ} (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E} {Λ : ℝ}
    (h_Λ : ∀ i j : Fin d, ∀ x ∈ closure Ω', |B.a x i j| ≤ Λ)
    (i j k : Fin d) {h : ℝ}
    (bxe : Metric.cthickening |h| (tsupport η) ⊆ Ω')
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    |2 * translate k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x| ≤
      ε * (η x)^2 *
        (oI k h (g i) x)^2 +
      (1/ε) * Λ^2 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2 := by
  classical
  by_cases hx : x ∈ tsupport η
  · have ad7p : x + h • EuclideanSpace.single k 1 ∈ closure Ω' := by
      have ad7q : x + h • EuclideanSpace.single k 1 ∈ Ω' := by
        refine bxe ?_
        refine Metric.mem_cthickening_of_dist_le _ x |h| (tsupport η) hx ?_
        have dLj : ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := by simp
        have gis :
            dist (x + h • EuclideanSpace.single k 1) x = |h| := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, dLj, mul_one,
            Real.norm_eq_abs]
        rw [gis]
      exact subset_closure ad7q
    have ad7r : |translate k h (fun y => B.a y i j) x| ≤ Λ := by
      unfold translate
      exact h_Λ i j _ ad7p
    have nAY : |(fderiv ℝ η x) (EuclideanSpace.single j 1)| ≤ N := by
      have dLj :
          ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ = 1 := by simp
      have h_apply :
          ‖(fderiv ℝ η x) (EuclideanSpace.single j 1)‖ ≤
            ‖fderiv ℝ η x‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
        (fderiv ℝ η x).le_opNorm _
      rw [dLj, mul_one] at h_apply
      have h2 : ‖(fderiv ℝ η x) (EuclideanSpace.single j 1)‖ ≤ N :=
        h_apply.trans (cNy x)
      rw [Real.norm_eq_abs] at h2
      exact h2
    have eGa : η x ∈ Set.Icc (0 : ℝ) 1 := blX ⟨x, rfl⟩
    have e7r : 0 ≤ η x := eGa.1
    set A : ℝ := η x * oI k h (g i) x with giy
    set B' : ℝ := translate k h (fun y => B.a y i j) x *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
      oI k h u x with ad7s
    have ad7t :
        |2 * translate k h (fun y => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            oI k h (g i) x *
            oI k h u x| =
        2 * |A| * |B'| := by
      have ad7u : 2 * A * B' =
          2 * translate k h (fun y => B.a y i j) x * (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            oI k h (g i) x *
            oI k h u x := by
        change 2 * (η x * oI k h (g i) x) *
            (translate k h (fun y => B.a y i j) x *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              oI k h u x) = _
        ring
      rw [← ad7u]
      rw [show (2 * A * B') = 2 * (A * B') by ring]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      ring
    rw [ad7t]
    have nAZ := ad7n A B' ε hε
    refine nAZ.trans ?_
    have nA0 : A^2 = (η x)^2 * (oI k h (g i) x)^2 := by
      change ((η x) * oI k h (g i) x)^2 = _
      ring
    have nA1 : B'^2 ≤ Λ^2 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2 := by
      have dwm : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 1 := by
        rw [Set.indicator_of_mem hx]
      rw [dwm]
      change (translate k h (fun y => B.a y i j) x *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          oI k h u x)^2 ≤ _
      have ad7v : (translate k h (fun y => B.a y i j) x)^2 ≤ Λ^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ad7r 2
      have ad7w : ((fderiv ℝ η x) (EuclideanSpace.single j 1))^2 ≤ N^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) nAY 2
      have sas : 0 ≤ Λ := by
        have ad7x : x ∈ Ω' :=
          bxe (self_subset_cthickening _ hx)
        have ad7y : x ∈ closure Ω' := subset_closure ad7x
        exact le_trans (abs_nonneg _) (h_Λ i j x ad7y)
      have elz : 0 ≤ N := le_trans (norm_nonneg _) (cNy x)
      have ad7z : 0 ≤ Λ^2 := sq_nonneg _
      have afGp : 0 ≤ N^2 := sq_nonneg _
      have elA : 0 ≤ (oI k h u x)^2 := sq_nonneg _
      have afGq : 0 ≤ (translate k h (fun y => B.a y i j) x)^2 := sq_nonneg _
      have ad7A : 0 ≤ ((fderiv ℝ η x) (EuclideanSpace.single j 1))^2 := sq_nonneg _
      have bpN : (translate k h (fun y => B.a y i j) x)^2 *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1))^2 *
            (oI k h u x)^2 ≤
          Λ^2 * N^2 * (oI k h u x)^2 := by
        have h_first :
            (translate k h (fun y => B.a y i j) x)^2 *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1))^2 ≤ Λ^2 * N^2 :=
          mul_le_mul ad7v ad7w ad7A ad7z
        exact mul_le_mul_of_nonneg_right h_first elA
      calc (translate k h (fun y => B.a y i j) x *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
              oI k h u x)^2
          = (translate k h (fun y => B.a y i j) x)^2 *
              ((fderiv ℝ η x) (EuclideanSpace.single j 1))^2 *
              (oI k h u x)^2 := by ring
        _ ≤ Λ^2 * N^2 * (oI k h u x)^2 := bpN
        _ = Λ^2 * N^2 * 1 * (oI k h u x)^2 := by rw [mul_one]
    have hε_pos : 0 < (1 : ℝ) / ε := one_div_pos.mpr hε
    have h_step :
        (1/ε) * B'^2 ≤ (1/ε) * (Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) :=
      mul_le_mul_of_nonneg_left nA1 hε_pos.le
    calc ε * A^2 + (1/ε) * B'^2
        ≤ ε * A^2 + (1/ε) * (Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) := by linarith
      _ = ε * (η x)^2 * (oI k h (g i) x)^2 +
          (1/ε) * Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2 := by
            rw [nA0]; ring
  · have giz : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have ad7B : 2 * translate k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x = 0 := by
      rw [giz]; ring
    rw [ad7B, abs_zero]
    have dwm : Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem hx _
    have ad7C : 0 ≤ ε * (η x)^2 *
        (oI k h (g i) x)^2 := by
      apply mul_nonneg
      · exact mul_nonneg hε.le (sq_nonneg _)
      · exact sq_nonneg _
    have ad7D : (1/ε) * Λ^2 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2 = 0 := by
      rw [dwm]; ring
    linarith
omit [NeZero d] in
private lemma ad7E
    (k : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v 2 (volume : Measure E)) :
    MemLp (translate k h v) 2 (volume : Measure E) :=
  d3X (d := d) (p := 2) k h hv
omit [NeZero d] in
lemma b35
    (k : Fin d) (h : ℝ) {v : E → ℝ}
    (hv : MemLp v 2 (volume : Measure E)) :
    MemLp (oI k h v) 2 (volume : Measure E) := by
  by_cases hh : h = 0
  · subst hh
    rw [dkv]
    exact MemLp.zero
  · have h_eq : oI k h v =
        fun x => h⁻¹ * (translate k h v x) + (-h⁻¹) * v x := by
      funext x
      rw [a3Y (d := d) k hh v x]
      change (v (x + h • EuclideanSpace.single k 1) - v x) / h =
        h⁻¹ * v (x + h • EuclideanSpace.single k 1) + (-h⁻¹) * v x
      field_simp; ring
    rw [h_eq]
    have ad7F : MemLp (translate k h v) 2 (volume : Measure E) :=
      ad7E k h hv
    have h1 : MemLp (fun x : E => h⁻¹ * translate k h v x) 2
        (volume : Measure E) := by
      have cXD : (fun x : E => h⁻¹ * translate k h v x) =
          fun x => h⁻¹ • translate k h v x := by
        funext x; rw [smul_eq_mul]
      rw [cXD]
      exact ad7F.const_smul h⁻¹
    have h2 : MemLp (fun x : E => (-h⁻¹) * v x) 2 (volume : Measure E) := by
      have cXD : (fun x : E => (-h⁻¹) * v x) = fun x => (-h⁻¹) • v x := by
        funext x; rw [smul_eq_mul]
      rw [cXD]
      exact hv.const_smul (-h⁻¹)
    exact h1.add h2
omit [NeZero d] in
lemma di5
    {f : E → ℝ} (hf_cont : Qp f) (buG : Qc f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  have ad7G : Qp (fun x : E => |f x|) :=
    hf_cont.abs
  have ad7H : Qc (fun x : E => |f x|) := by
    have heq : (fun x : E => |f x|) = (fun y : ℝ => |y|) ∘ f := rfl
    rw [heq]
    exact buG.comp_left abs_zero
  obtain ⟨M, hM⟩ := ad7G.bddAbove_range_of_hasCompactSupport ad7H
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have h : |f x| ≤ M := hM ⟨x, rfl⟩
  exact h.trans (le_max_left _ _)
omit [NeZero d] in
lemma fAW
    {f g : E → ℝ}
    (nA2 : AEStronglyMeasurable f (volume : Measure E))
    {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hg : MemLp g 2 (volume : Measure E)) :
    MemLp (fun x => f x * g x) 2 (volume : Measure E) := by
  have cXE : AEStronglyMeasurable (fun x => f x * g x) (volume : Measure E) :=
    nA2.mul hg.aestronglyMeasurable
  refine MemLp.of_le_mul (c := M) hg cXE ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)
private lemma ad7I
    {Ω : Set E} (B : apg d Ω)
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qh ℝ (⊤ : ℕ∞) η) (aLB : Qc η)
    (i j k : Fin d) (h : ℝ) :
    Integrable (fun x : E =>
      2 * translate k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x) volume := by
  classical
  have ad7J : Qp (fun x : E => B.a x i j) := B.cYn i j
  have ad7K : Qp
      (translate k h (fun y => B.a y i j)) := by
    unfold translate
    exact ad7J.comp (continuous_id.add continuous_const)
  have eGb : ContDiff ℝ 1 η := hη.of_le (by norm_cast)
  have nA3 : Qp
      (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single j 1)) :=
    ((eGb.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  set f₁ : E → ℝ := fun x =>
    2 * translate k h (fun y => B.a y i j) x * (η x) *
      ((fderiv ℝ η x) (EuclideanSpace.single j 1)) with ad7L
  have saM : Qp f₁ :=
    ((continuous_const.mul ad7K).mul hη.continuous).mul nA3
  have ad7M : Qc f₁ := by
    have bpN : Qc (fun x : E =>
        2 * translate k h (fun y => B.a y i j) x * (η x)) := by
      exact aLB.mul_left
    exact bpN.mul_right
  obtain ⟨M, aRD, hM⟩ :=
    di5 saM ad7M
  have e7s : MemLp (oI k h (g i)) 2 (volume : Measure E) :=
    b35 k h (aVc i)
  have i99 : MemLp (oI k h u) 2 (volume : Measure E) :=
    b35 k h a9J
  have ad7N : MemLp (fun x => f₁ x * oI k h (g i) x) 2
      (volume : Measure E) :=
    fAW saM.aestronglyMeasurable hM e7s
  have jaa :
      (fun x : E =>
        2 * translate k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          oI k h (g i) x *
          oI k h u x) =
      (fun x => f₁ x * oI k h (g i) x) * (oI k h u) := by
    funext x
    change 2 * translate k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x =
        (f₁ x * oI k h (g i) x) * oI k h u x
    simp only [ad7L]
  rw [jaa]
  exact MemLp.integrable_mul (p := 2) (q := 2) ad7N i99
omit [NeZero d] in
lemma fAT
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qh ℝ (⊤ : ℕ∞) η) (aLB : Qc η)
    (i k : Fin d) (h : ℝ) (c : ℝ) :
    Integrable (fun x : E => c * (η x)^2 *
      (oI k h (g i) x)^2)
      (volume : Measure E) := by
  classical
  have b36 : Qp (fun x : E => η x ^ 2) := hη.continuous.pow 2
  have dwn : Qc (fun x : E => η x ^ 2) := by
    have heq : (fun y : E => η y ^ 2) = (fun y : E => η y * η y) := by
      funext y; ring
    rw [heq]; exact aLB.mul_right
  obtain ⟨M, aRD, hM⟩ :=
    di5 b36 dwn
  have e7s : MemLp (oI k h (g i)) 2 (volume : Measure E) :=
    b35 k h (aVc i)
  have g3A : Integrable (fun x : E => (oI k h (g i) x)^2)
      (volume : Measure E) := by
    have giA : Integrable
        (fun x : E => ‖oI k h (g i) x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := e7s.integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have cFF : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [cFF] at hh
      have heq : (fun x : E => ‖oI k h (g i) x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖oI k h (g i) x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => (oI k h (g i) x)^2) =
        (fun x : E => ‖oI k h (g i) x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact giA
  have cXE : AEStronglyMeasurable
      (fun x : E => c * (η x)^2 * (oI k h (g i) x)^2)
      (volume : Measure E) := by
    have h1 : AEStronglyMeasurable (fun x : E => c * (η x)^2)
        (volume : Measure E) :=
      (continuous_const.mul b36).aestronglyMeasurable
    have jab : AEStronglyMeasurable (oI k h (g i))
        (volume : Measure E) :=
      elw (d := d) k h (aVc i).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E => (oI k h (g i) x)^2)
        (volume : Measure E) := jab.pow 2
    exact h1.mul h2
  have jad : Integrable
      (fun x : E => |c| * M * (oI k h (g i) x)^2)
      (volume : Measure E) := g3A.const_mul (|c| * M)
  refine jad.mono' cXE ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  have fAX : 0 ≤ (η x)^2 := sq_nonneg _
  have elA : 0 ≤ (oI k h (g i) x)^2 := sq_nonneg _
  have jae : (η x)^2 ≤ M := by
    have fAY := hM x
    rw [abs_of_nonneg fAX] at fAY
    exact fAY
  rw [Real.norm_eq_abs]
  have dLl : |c * (η x)^2 * (oI k h (g i) x)^2| =
      |c| * (η x)^2 * (oI k h (g i) x)^2 := by
    rw [show c * (η x)^2 * (oI k h (g i) x)^2 =
      c * ((η x)^2 * (oI k h (g i) x)^2) from by ring]
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg fAX, abs_of_nonneg elA]
    ring
  rw [dLl]
  have jaf : 0 ≤ |c| := abs_nonneg _
  have jag : |c| * (η x)^2 ≤ |c| * M :=
    mul_le_mul_of_nonneg_left jae jaf
  exact mul_le_mul_of_nonneg_right jag elA
omit [NeZero d] in
lemma saN
    {u : E → ℝ} (a9J : MemLp u 2 (volume : Measure E))
    {η : E → ℝ} (aLB : Qc η)
    (k : Fin d) (h : ℝ) (c : ℝ) :
    Integrable (fun x : E => c *
      (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
      (oI k h u x)^2)
      (volume : Measure E) := by
  classical
  have jah : MeasurableSet (tsupport η) :=
    isClosed_tsupport η |>.measurableSet
  have afGr : Qm (tsupport η) := aLB
  have i99 : MemLp (oI k h u) 2 (volume : Measure E) :=
    b35 k h a9J
  have ad7O : Integrable (fun x : E => (oI k h u x)^2)
      (volume : Measure E) := by
    have giA : Integrable
        (fun x : E => ‖oI k h u x‖ ^ (2 : ℕ)) (volume : Measure E) := by
      have hh := i99.integrable_norm_rpow
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      have cFF : (2 : ℝ≥0∞).toReal = 2 := by
        show ENNReal.toReal 2 = 2; rfl
      rw [cFF] at hh
      have heq : (fun x : E => ‖oI k h u x‖ ^ (2 : ℝ)) =
          (fun x : E => ‖oI k h u x‖ ^ (2 : ℕ)) := by
        funext x
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_cast,
          Real.rpow_natCast]
      rw [heq] at hh
      exact hh
    have heq2 : (fun x : E => (oI k h u x)^2) =
        (fun x : E => ‖oI k h u x‖ ^ (2 : ℕ)) := by
      funext x
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq2]
    exact giA
  have cXE : AEStronglyMeasurable
      (fun x : E => c *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2) (volume : Measure E) := by
    have jai :
        AEStronglyMeasurable (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)))
          (volume : Measure E) := by
      refine (aestronglyMeasurable_indicator_iff jah).mpr ?_
      exact aestronglyMeasurable_const
    have jab : AEStronglyMeasurable (oI k h u)
        (volume : Measure E) :=
      elw (d := d) k h a9J.aestronglyMeasurable
    have ad7P : AEStronglyMeasurable
        (fun x : E => (oI k h u x)^2) (volume : Measure E) :=
      jab.pow 2
    exact ((aestronglyMeasurable_const.mul jai).mul ad7P)
  refine (ad7O.const_mul |c|).mono' cXE ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ tsupport η
  · rw [Set.indicator_of_mem hx, mul_one]
    have elA : 0 ≤ (oI k h u x)^2 := sq_nonneg _
    rw [abs_mul, abs_of_nonneg elA]
  · rw [Set.indicator_of_notMem hx, mul_zero, zero_mul]
    rw [abs_zero]
    have elA : 0 ≤ (oI k h u x)^2 := sq_nonneg _
    refine mul_nonneg (abs_nonneg _) elA
omit [NeZero d] in
lemma saO
    {u : E → ℝ} (k : Fin d) (h : ℝ) (η : E → ℝ) (c : ℝ) :
    ∫ x, c * (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2 ∂(volume : Measure E) =
      c * ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E) := by
  have h_eq : (fun x : E => c *
      (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
      (oI k h u x)^2) =
      (fun x : E => c * ((Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * (oI k h u x)^2)) := by
    funext x; ring
  rw [h_eq, integral_const_mul]
  congr 1
  rw [show (fun x : E => (Set.indicator (tsupport η)
        (fun _ : E => (1 : ℝ)) x) * (oI k h u x)^2) =
      (fun x : E => Set.indicator (tsupport η)
        (fun y : E => (oI k h u y)^2) x) from by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring]
  rw [MeasureTheory.integral_indicator (isClosed_tsupport η).measurableSet]
omit [NeZero d] in
private lemma ad7Q
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qh ℝ (⊤ : ℕ∞) η) (aLB : Qc η)
    (i k : Fin d) (h : ℝ) :
    Integrable (fun x : E => (η x)^2 *
      (oI k h (g i) x)^2)
      (volume : Measure E) := by
  have hint := fAT (d := d) aVc hη aLB i k h 1
  have h_eq : (fun x : E => (η x)^2 * (oI k h (g i) x)^2) =
      fun x : E => 1 * (η x)^2 * (oI k h (g i) x)^2 := by
    funext x; ring
  rw [h_eq]
  exact hint
theorem ad6i
    {Ω : Set E} (B : apg d Ω)
    {u : E → ℝ}
    (a9J : MemLp u 2 (volume : Measure E))
    {g : Fin d → E → ℝ}
    (aVc : ∀ i, MemLp (g i) 2 (volume : Measure E))
    {η : E → ℝ} (hη : Qh ℝ (⊤ : ℕ∞) η) (aLB : Qc η)
    (blX : Set.range η ⊆ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (cNy : ∀ x : E, ‖fderiv ℝ η x‖ ≤ N)
    {Ω' : Set E}
    (a1c : Qm (closure Ω'))
    {R₀ : ℝ}
    (bxe : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω')
    (k : Fin d)
    (cNz : ∀ {h : ℝ}, h ≠ 0 → |h| ≤ R₀ →
      ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E) ≤
        ∫ x in Ω', ∑ i : Fin d, ((g i) x) ^ 2 ∂(volume : Measure E))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ ⦃h : ℝ⦄, h ≠ 0 → |h| ≤ R₀ →
      |- ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
            (Poincare.Analysis.Sobolev.translate k h
              (fun y : E => B.a y i j)) x *
            (η x) *
            ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
            Poincare.Analysis.Sobolev.oI k h (g i) x *
            Poincare.Analysis.Sobolev.oI k h u x
          ∂(volume : Measure E)| ≤
        ε * ∫ x, (η x)^2 *
            ∑ i : Fin d,
              Poincare.Analysis.Sobolev.oI k h (g i) x ^ 2
          ∂(volume : Measure E) +
        ((1 / (ε / (Fintype.card (Fin d) : ℝ)))
            * (Classical.choose
                (apg.gio
                  (d := d) B a1c))^2
            * N^2 * (Fintype.card (Fin d) : ℝ)^2) * ∫ x in Ω',
            ∑ i : Fin d, ((g i) x) ^ 2
          ∂(volume : Measure E) := by
  classical
  set Λ : ℝ := Classical.choose
    (apg.gio (d := d) B a1c)
    with ad6t
  have sas : 0 ≤ Λ :=
    (Classical.choose_spec
      (apg.gio (d := d) B a1c)).1
  have hΛ : ∀ i j : Fin d, ∀ x ∈ closure Ω', |B.a x i j| ≤ Λ :=
    (Classical.choose_spec
      (apg.gio (d := d) B a1c)).2
  set an0 : ℝ := (Fintype.card (Fin d) : ℝ) with eF8
  have hd_pos : 0 < an0 := by
    rw [eF8]; exact_mod_cast Fintype.card_pos
  have g3B : 0 ≤ an0 := hd_pos.le
  have cxG : 0 < ε / an0 := div_pos hε hd_pos
  set C : ℝ := (1 / (ε / an0)) * Λ^2 * N^2 * an0^2 with hC_def
  have cxH : 0 ≤ C := by
    rw [hC_def]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)
    exact (one_div_pos.mpr cxG).le
  intro h hh aS8
  have eGc : Metric.cthickening |h| (tsupport η) ⊆ Ω' := bxe aS8
  have jaj := fun (i j : Fin d) (x : E) =>
    ad7o (d := d) B u g blX cNy
      hΛ i j k eGc cxG x
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x, 2 *
        translate k h (fun y : E => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x
      ∂(volume : Measure E) with g3C
  rw [abs_neg]
  have jak : |S| ≤
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          translate k h (fun y : E => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          oI k h (g i) x *
          oI k h u x
        ∂(volume : Measure E)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro i _
    exact Finset.abs_sum_le_sum_abs _ _
  refine jak.trans ?_
  have jal : ∀ i j : Fin d, Integrable (fun x : E =>
      2 * translate k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x) volume :=
    fun i j => ad7I (d := d) B a9J aVc hη
      aLB i j k h
  have jam : ∀ i : Fin d, Integrable (fun x : E =>
      (ε / an0) * (η x)^2 *
        (oI k h (g i) x)^2) volume :=
    fun i => fAT aVc hη aLB
      i k h (ε / an0)
  have kBM : Integrable (fun x : E =>
      (1 / (ε / an0)) * Λ^2 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2) volume :=
    saN a9J aLB
      k h ((1 / (ε / an0)) * Λ^2 * N^2)
  have jan : ∀ i j : Fin d, Integrable (fun x : E =>
      (ε / an0) * (η x)^2 *
        (oI k h (g i) x)^2 +
      (1 / (ε / an0)) * Λ^2 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2) volume :=
    fun i _ => (jam i).add kBM
  have jao : ∀ i j : Fin d,
      |∫ x, 2 * translate k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          oI k h (g i) x *
          oI k h u x ∂(volume : Measure E)| ≤
      ∫ x, ((ε / an0) * (η x)^2 *
        (oI k h (g i) x)^2 +
      (1 / (ε / an0)) * Λ^2 * N^2 *
        (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
        (oI k h u x)^2) ∂(volume : Measure E) := by
    intro i j
    have dLk := abs_integral_le_integral_abs (μ := (volume : Measure E))
      (f := fun x : E => 2 * translate k h (fun y => B.a y i j) x * (η x) *
        ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
        oI k h (g i) x *
        oI k h u x)
    refine dLk.trans ?_
    refine integral_mono_ae ((jal i j).abs) (jan i j) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    exact jaj i j x
  have jap :
      ∑ i : Fin d, ∑ j : Fin d, |∫ x, 2 *
          translate k h (fun y => B.a y i j) x * (η x) *
          ((fderiv ℝ η x) (EuclideanSpace.single j 1)) *
          oI k h (g i) x *
          oI k h u x ∂(volume : Measure E)| ≤
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
          (oI k h (g i) x)^2 +
        (1 / (ε / an0)) * Λ^2 * N^2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (oI k h u x)^2) ∂(volume : Measure E) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      jao i j))
  refine jap.trans ?_
  have h_total_eq :
      ∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
          (oI k h (g i) x)^2 +
        (1 / (ε / an0)) * Λ^2 * N^2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (oI k h u x)^2) ∂(volume : Measure E) =
      ε * ∫ x, (η x)^2 *
          ∑ i : Fin d, (oI k h (g i) x)^2
        ∂(volume : Measure E) +
      an0^2 * ((1 / (ε / an0)) * Λ^2 * N^2 *
        ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E)) := by
    have nA4 : ∀ i j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
            (oI k h (g i) x)^2 +
          (1 / (ε / an0)) * Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2) ∂(volume : Measure E) =
        ∫ x, (ε / an0) * (η x)^2 *
            (oI k h (g i) x)^2 ∂(volume : Measure E) +
        ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2 ∂(volume : Measure E) := by
      intro i j
      rw [integral_add (jam i) kBM]
    rw [show (∑ i : Fin d, ∑ j : Fin d,
        ∫ x, ((ε / an0) * (η x)^2 *
          (oI k h (g i) x)^2 +
        (1 / (ε / an0)) * Λ^2 * N^2 *
          (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
          (oI k h u x)^2) ∂(volume : Measure E)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E) +
          ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) from
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
            (fun j _ => nA4 i j))]
    have jaq : ∀ i : Fin d, ∑ _j : Fin d,
          (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E) +
          ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) =
        an0 * (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E) +
          ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) := by
      intro i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (∑ i : Fin d, ∑ _j : Fin d,
          (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E) +
          ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E))) =
        ∑ i : Fin d, an0 * (∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E) +
          ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
              (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
              (oI k h u x)^2 ∂(volume : Measure E)) from
        Finset.sum_congr rfl (fun i _ => jaq i)]
    rw [← Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    rw [show (∑ _i : Fin d, ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2 ∂(volume : Measure E)) =
        an0 * ∫ x, (1 / (ε / an0)) * Λ^2 * N^2 *
            (Set.indicator (tsupport η) (fun _ : E => (1 : ℝ)) x) *
            (oI k h u x)^2 ∂(volume : Measure E)
        from by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
    have i93 := saO (d := d) k h η
      ((1 / (ε / an0)) * Λ^2 * N^2) (u := u)
    rw [i93]
    have nA5 : ∀ i : Fin d,
        ∫ x, (ε / an0) * (η x)^2 *
            (oI k h (g i) x)^2 ∂(volume : Measure E) =
        (ε / an0) * ∫ x, (η x)^2 *
            (oI k h (g i) x)^2 ∂(volume : Measure E) := by
      intro i
      rw [show (fun x : E => (ε / an0) * (η x)^2 *
            (oI k h (g i) x)^2) =
          fun x : E => (ε / an0) * ((η x)^2 *
            (oI k h (g i) x)^2) from by funext x; ring]
      rw [integral_const_mul]
    rw [show (∑ i : Fin d, ∫ x, (ε / an0) * (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E)) =
        ∑ i : Fin d, (ε / an0) * ∫ x, (η x)^2 *
              (oI k h (g i) x)^2 ∂(volume : Measure E) from
        Finset.sum_congr rfl (fun i _ => nA5 i)]
    rw [← Finset.mul_sum]
    have ad7R : ∀ i : Fin d, Integrable (fun x : E =>
        (η x)^2 * (oI k h (g i) x)^2) volume :=
      fun i => ad7Q (d := d) aVc hη aLB i k h
    have ad7S : ∑ i : Fin d, ∫ x, (η x)^2 *
            (oI k h (g i) x)^2 ∂(volume : Measure E) =
        ∫ x, (η x)^2 *
            ∑ i : Fin d, (oI k h (g i) x)^2 ∂(volume : Measure E) := by
      rw [← integral_finsetSum _ (fun i _ => ad7R i)]
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [Finset.mul_sum]
    rw [ad7S]
    rw [mul_add]
    congr 1
    · rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hd_pos)]
    · ring
  rw [h_total_eq]
  have ad7T := cNz hh aS8
  have nA6 : 0 ≤ (1 / (ε / an0)) * Λ^2 * N^2 := by
    refine mul_nonneg (mul_nonneg ?_ (sq_nonneg _)) (sq_nonneg _)
    exact (one_div_pos.mpr cxG).le
  have ad7U : 0 ≤ an0^2 := sq_nonneg _
  have g3D : C = an0^2 * ((1 / (ε / an0)) * Λ^2 * N^2) := by
    rw [hC_def]; ring
  have d1M :
      an0^2 * ((1 / (ε / an0)) * Λ^2 * N^2 *
          ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E)) ≤
      C * ∫ x in Ω',
          ∑ i : Fin d, ((g i) x) ^ 2
        ∂(volume : Measure E) := by
    rw [show an0^2 * ((1 / (ε / an0)) * Λ^2 * N^2 *
          ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E)) =
        (an0^2 * ((1 / (ε / an0)) * Λ^2 * N^2)) *
          ∫ x in tsupport η, (oI k h u x)^2 ∂(volume : Measure E)
        from by ring, ← g3D]
    refine mul_le_mul_of_nonneg_left ad7T ?_
    rw [g3D]; exact mul_nonneg ad7U nA6
  linarith
end Poincare.Analysis.Sobolev.bR5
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
def bBZ (O : Set E) (F : Fin n → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ O →
    (∫ x in O, ∑ i, F i x * aeK i φ x) = ∫ x in O, f x * φ x
theorem bBZ.restrict {O V : Set E} (hVO : V ⊆ O)
    {F : Fin n → E → ℝ} {f : E → ℝ} (heq : bBZ O F f) :
    bBZ V F f := by
  intro φ hφ hφc hφV
  have g3z : ∀ i x, x ∉ V → aeK i φ x = 0 := by
    intro i x hx
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hx (hφV (eIm i φ h)))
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
    (fun x hx => by simp [crm x hx])]
  exact z8
theorem bBZ.kLe {O : Set E}
    {F G : Fin n → E → ℝ} {f : E → ℝ}
    (heq : bBZ O F f)
    (hFG : ∀ i, F i =ᵐ[volume.restrict O] G i) :
    bBZ O G f := by
  intro φ hφ hφc hφO
  rw [← heq φ hφ hφc hφO]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hFG] with x hx
  exact Finset.sum_congr rfl (fun i _ => by rw [hx i])
theorem locallyIntegrable_finset_sum {ι : Type*} (s : Finset ι) {O : Set E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, LocallyIntegrable (f i) (volume.restrict O)) :
    LocallyIntegrable (fun x => ∑ i ∈ s, f i x) (volume.restrict O) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrable_zero : LocallyIntegrable
      (fun _ : E => (0 : ℝ)) (volume.restrict O))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
theorem seP {ι : Type*} (s : Finset ι) {O : Set E}
    {u g : ι → E → ℝ} {k : Fin n}
    (hu : ∀ i ∈ s, LocallyIntegrable (u i) (volume.restrict O))
    (hg : ∀ i ∈ s, LocallyIntegrable (g i) (volume.restrict O))
    (aaj : ∀ i ∈ s, Sobolev.Weak.aaK k (g i) (u i) O) :
    Sobolev.Weak.aaK k (fun x => ∑ i ∈ s, g i x)
      (fun x => ∑ i ∈ s, u i x) O := by
  intro φ hφ hφc hφO
  change (∫ x in O, (∑ i ∈ s, u i x) * aeK k φ x) =
    -(∫ x in O, (∑ i ∈ s, g i x) * φ x)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s (fun i hi => enH (hu i hi) hφ hφc k),
    integral_finsetSum s (fun i hi => buY (hg i hi) hφ hφc)]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i hi => aaj i hi φ hφ hφc hφO)
theorem bBZ.differentiate
    {O : Set E} {F G : Fin n → E → ℝ} {f g : E → ℝ} {k : Fin n}
    (heq : bBZ O F f)
    (hF : ∀ i, LocallyIntegrable (F i) (volume.restrict O))
    (hG : ∀ i, LocallyIntegrable (G i) (volume.restrict O))
    (hFG : ∀ i, Sobolev.Weak.aaK k (G i) (F i) O)
    (hfg : Sobolev.Weak.aaK k g f O) :
    bBZ O G g := by
  intro φ hφ hφc hφO
  have hDφ := aF7 hφ k
  have fAP := eIl hφc k
  have hDφO := (eIm k φ).trans hφO
  have hbase := heq (aeK k φ) hDφ fAP hDφO
  have hrhs := hfg φ hφ hφc hφO
  change (∫ x in O, f x * aeK k φ x) = -(∫ x in O, g x * φ x) at hrhs
  rw [integral_finsetSum Finset.univ
    (fun i _ => enH (hF i) hDφ fAP i)] at hbase
  have hterm : ∀ i, (∫ x in O, F i x * aeK i (aeK k φ) x) =
      -(∫ x in O, G i x * aeK i φ x) := by
    intro i
    rw [fDY hφ i k]
    exact hFG i (aeK i φ) (aF7 hφ i)
      (eIl hφc i) ((eIm i φ).trans hφO)
  simp_rw [hterm] at hbase
  rw [Finset.sum_neg_distrib, hrhs] at hbase
  rw [integral_finsetSum Finset.univ
    (fun i _ => enH (hG i) hφ hφc i)]
  exact neg_injective hbase
theorem bBZ.aesM
    {O : Set E} {F H S : Fin n → E → ℝ} {f : E → ℝ}
    (heq : bBZ O (fun i x => F i x + H i x) f)
    (hF : ∀ i, LocallyIntegrable (F i) (volume.restrict O))
    (hH : ∀ i, LocallyIntegrable (H i) (volume.restrict O))
    (hS : ∀ i, LocallyIntegrable (S i) (volume.restrict O))
    (hf : LocallyIntegrable f (volume.restrict O))
    (hHS : ∀ i, Sobolev.Weak.aaK i (S i) (H i) O) :
    bBZ O F (fun x => f x + ∑ i, S i x) := by
  intro φ hφ hφc hφO
  have hbase := heq φ hφ hφc hφO
  have hFφ i := enH (hF i) hφ hφc i
  have hHφ i := enH (hH i) hφ hφc i
  have hSφ i := buY (hS i) hφ hφc
  have seR i := hHS i φ hφ hφc hφO
  change ∀ i, (∫ x in O, H i x * aeK i φ x) =
    -(∫ x in O, S i x * φ x) at seR
  simp_rw [add_mul, Finset.sum_add_distrib] at hbase
  rw [integral_add (integrable_finsetSum _ (fun i _ => hFφ i))
    (integrable_finsetSum _ (fun i _ => hHφ i)),
    integral_finsetSum Finset.univ (fun i _ => hHφ i)] at hbase
  simp_rw [seR] at hbase
  rw [Finset.sum_neg_distrib] at hbase
  simp_rw [add_mul, Finset.sum_mul]
  rw [integral_add (buY hf hφ hφc)
    (integrable_finsetSum _ (fun i _ => hSφ i)),
    integral_finsetSum Finset.univ (fun i _ => hSφ i)]
  linarith
end Poincare.Analysis.Elliptic.Iteration
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff
namespace Poincare.Analysis.Sobolev.cYz
namespace jiU
variable {d : ℕ} [NeZero d]
local notation "EuN" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma aehI
    {f : EuN → ℝ} {Ω : Set EuN} (buG : tsupport f ⊆ Ω)
    {x : EuN} (hx : x ∉ Ω) : f x = 0 := by
  have nDm : x ∉ tsupport f := fun h => hx (buG h)
  exact image_eq_zero_of_notMem_tsupport nDm
omit [NeZero d] in
private lemma aehJ
    {f : EuN → ℝ} {Ω : Set EuN}
    (buG : tsupport f ⊆ Ω)
    {x : EuN} (hx : x ∉ Ω) : fderiv ℝ f x = 0 := by
  have nDm : x ∉ tsupport f := fun h => hx (buG h)
  have h_nhds : (tsupport f)ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport f).isOpen_compl.mem_nhds nDm
  have hf_zero : f =ᶠ[𝓝 x] (fun _ : EuN => (0 : ℝ)) := by
    refine Filter.eventuallyEq_of_mem h_nhds ?_
    intro y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [Filter.EventuallyEq.fderiv_eq hf_zero]
  simp
omit [NeZero d] in
private lemma aehK
    {f : EuN → ℝ} {Ω : Set EuN} (cxJ : MeasurableSet Ω)
    (buG : tsupport f ⊆ Ω) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict Ω) := by
  have h_eq : f = Ω.indicator f := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact aehI buG hx
  calc eLpNorm f p volume
      = eLpNorm (Ω.indicator f) p volume := by rw [← h_eq]
    _ = eLpNorm f p (volume.restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict cxJ
omit [NeZero d] in
private lemma aehL
    {f : EuN → ℝ} {Ω : Set EuN}
    (cxJ : MeasurableSet Ω) (buG : tsupport f ⊆ Ω) (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ f) p volume = eLpNorm (fderiv ℝ f) p (volume.restrict Ω) := by
  have h_eq : fderiv ℝ f = Ω.indicator (fderiv ℝ f) := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact aehJ buG hx
  calc eLpNorm (fderiv ℝ f) p volume
      = eLpNorm (Ω.indicator (fderiv ℝ f)) p volume := by rw [← h_eq]
    _ = eLpNorm (fderiv ℝ f) p (volume.restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict
          (μ := volume) (p := p) (f := fderiv ℝ f) (s := Ω) cxJ
omit [NeZero d] in
private lemma aehM
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) {Ω : Set EuN} (asU : IsOpen Ω)
    {f : EuN → ℝ} (bMa : Qh ℝ (⊤ : ℕ∞) f)
    (hf_compact : Qc f) (buG : tsupport f ⊆ Ω) (i : Fin d) :
    (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
      Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω := by
  have hf_mem : Poincare.Analysis.Sobolev.Euclidean.ac4 (d := d) 1 p f Ω :=
    Poincare.Analysis.Sobolev.Euclidean.enY
      (d := d) asU bMa hf_compact buG hp_one 1
  have c6F : Poincare.Analysis.Sobolev.Weak.awB (d := d) p f Ω :=
    Poincare.Analysis.Sobolev.Euclidean.ac4.cOY.mp hf_mem
  have aehN :
      Poincare.Analysis.Sobolev.Weak.aaK (d := d) i
        (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω :=
    Poincare.Analysis.Sobolev.Weak.aaK.of_contDiff (Ω := Ω) (i := i) (f := f)
      asU (bMa.of_le (by norm_cast))
  have aehO :
      Poincare.Analysis.Sobolev.Weak.aaK (d := d) i
        (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω) f Ω :=
    Poincare.Analysis.Sobolev.Euclidean.aMo
      c6F i
  have nCj : LocallyIntegrable
      (fun x : EuN => (fderiv ℝ f x) (EuclideanSpace.single i 1))
      (volume.restrict Ω) := by
    have h_cont : Qp (fun x : EuN => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      ((bMa.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.locallyIntegrable.mono_measure Measure.restrict_le_self
  have nCi : LocallyIntegrable
      (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
      (volume.restrict Ω) :=
    (Poincare.Analysis.Sobolev.Euclidean.aXW
      c6F i).locallyIntegrable hp_one
  exact Poincare.Analysis.Sobolev.Weak.aaK.ae_eq (Ω := Ω) asU
    aehN aehO nCj nCi
omit [NeZero d] in
private lemma aehP
    (f : EuN → ℝ) (x : EuN) :
    ‖fderiv ℝ f x‖ ≤ ∑ i : Fin d, ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖ := by
  classical
  set v : EuN := (InnerProductSpace.toDual ℝ EuN).symm (fderiv ℝ f x) with eFu
  have aehQ : (InnerProductSpace.toDual ℝ EuN) v = fderiv ℝ f x := by simp [v]
  have aehR : ‖fderiv ℝ f x‖ = ‖v‖ := by simp [v]
  have aehS : v =
      WithLp.toLp 2 (fun i : Fin d => (fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    ext i
    calc
      v i = inner ℝ v (EuclideanSpace.single i (1 : ℝ)) := by
        simpa using
          (EuclideanSpace.inner_single_right (i := i) (a := (1 : ℝ)) v).symm
      _ = ((InnerProductSpace.toDual ℝ EuN) v) (EuclideanSpace.single i (1 : ℝ)) := by
        rw [InnerProductSpace.toDual_apply_apply]
      _ = (fderiv ℝ f x) (EuclideanSpace.single i (1 : ℝ)) := by rw [aehQ]
      _ = (WithLp.toLp 2
            (fun j : Fin d => (fderiv ℝ f x) (EuclideanSpace.single j 1))) i := by simp
  have aehT :
      v = ∑ i : Fin d, EuclideanSpace.single i ((fderiv ℝ f x) (EuclideanSpace.single i 1)) := by
    ext j
    rw [aehS]
    simp [Finset.sum_apply]
  rw [aehR, aehT]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  simp
omit [NeZero d] in
private lemma aehU
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) {μ : Measure EuN}
    {f : EuN → ℝ} (bMa : Qh ℝ (⊤ : ℕ∞) f) :
    eLpNorm (fderiv ℝ f) p μ ≤
      ∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) p μ := by
  classical
  have aehV : ∀ i : Fin d,
      AEStronglyMeasurable
        (fun x : EuN => (fderiv ℝ f x) (EuclideanSpace.single i 1)) μ := by
    intro i
    have h_cont : Qp (fun x : EuN => (fderiv ℝ f x) (EuclideanSpace.single i 1)) :=
      ((bMa.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h_cont.aestronglyMeasurable
  have nDn : ∀ x : EuN,
      ‖fderiv ℝ f x‖ ≤ ∑ i : Fin d, ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖ :=
    fun x => aehP (d := d) f x
  have bpN : eLpNorm (fderiv ℝ f) p μ
      = eLpNorm (fun x => ‖fderiv ℝ f x‖) p μ := (eLpNorm_norm _).symm
  rw [bpN]
  have bVs : eLpNorm (fun x : EuN => ‖fderiv ℝ f x‖) p μ ≤
      eLpNorm
        (fun x : EuN => ∑ i : Fin d, ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖) p μ := by
    apply eLpNorm_mono_real
    intro x
    have h := nDn x
    have h_norm : ‖‖fderiv ℝ f x‖‖ = ‖fderiv ℝ f x‖ :=
      Real.norm_of_nonneg (norm_nonneg _)
    rw [h_norm]
    exact h
  refine bVs.trans ?_
  have elB := eLpNorm_sum_le (μ := μ) (p := p)
    (s := (Finset.univ : Finset (Fin d)))
    (f := fun i => fun x : EuN => ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖)
    (fun i _ => (aehV i).norm) hp_one
  have cXF :
      (fun x : EuN => ∑ i : Fin d, ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖) =
        ∑ i : Fin d, fun x : EuN => ‖(fderiv ℝ f x) (EuclideanSpace.single i 1)‖ := by
    funext x
    simp [Finset.sum_apply]
  rw [cXF]
  refine elB.trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [eLpNorm_norm]
omit [NeZero d] in
private lemma aehW
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) {Ω : Set EuN} (asU : IsOpen Ω)
    {f : EuN → ℝ} (bMa : Qh ℝ (⊤ : ℕ∞) f)
    (hf_compact : Qc f) (buG : tsupport f ⊆ Ω) (i : Fin d) :
    eLpNorm (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) p (volume.restrict Ω)
      = eLpNorm
          (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
          p (volume.restrict Ω) :=
  eLpNorm_congr_ae
    (aehM
      (d := d) hp_one asU bMa hf_compact buG i)
private lemma aehX
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) {Ω : Set EuN} (asU : IsOpen Ω)
    {f : EuN → ℝ} (bMa : Qh ℝ (⊤ : ℕ∞) f)
    (hf_compact : Qc f) (buG : tsupport f ⊆ Ω) :
    eLpNorm (fderiv ℝ f) p (volume.restrict Ω) ≤
      (d : ℝ≥0∞) *
        Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 p f
          Ω := by
  classical
  have jaX := aehU (d := d) hp_one
    (μ := volume.restrict Ω) bMa
  refine jaX.trans ?_
  have aehY : ∀ i : Fin d,
      eLpNorm (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) p (volume.restrict Ω)
        = eLpNorm
            (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
            p (volume.restrict Ω) := fun i =>
    aehW (d := d) hp_one asU bMa hf_compact buG i
  have bpN :
      ∑ i : Fin d,
        eLpNorm (fun x => (fderiv ℝ f x) (EuclideanSpace.single i 1)) p (volume.restrict Ω)
        = ∑ i : Fin d,
          eLpNorm
            (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
            p (volume.restrict Ω) :=
    Finset.sum_congr rfl (fun i _ => aehY i)
  rw [bpN]
  have aehZ :
      Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 p f Ω =
        ∑ j ∈ Finset.range 2,
          ∑ β : Fin j → Fin d,
            eLpNorm
              (Poincare.Analysis.Sobolev.Euclidean.aNp
                (d := d) p j β f Ω)
              p (volume.restrict Ω) :=
    Poincare.Analysis.Sobolev.Euclidean.aeh0 1 p f Ω
  have aeh1 :
      (∑ β : Fin 1 → Fin d,
          eLpNorm
            (Poincare.Analysis.Sobolev.Euclidean.aNp
              (d := d) p 1 β f Ω) p (volume.restrict Ω)) =
        ∑ i : Fin d,
          eLpNorm
            (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
            p (volume.restrict Ω) := by
    have kCs : ∀ β : Fin 1 → Fin d,
        eLpNorm
          (Poincare.Analysis.Sobolev.Euclidean.aNp
            (d := d) p 1 β f Ω) p (volume.restrict Ω) =
          eLpNorm
            (Poincare.Analysis.Sobolev.Euclidean.afg p (β 0) f Ω)
            p (volume.restrict Ω) := by
      intro β
      have hit :
          Poincare.Analysis.Sobolev.Euclidean.aNp
              (d := d) p 1 β f Ω =
            Poincare.Analysis.Sobolev.Euclidean.afg p (β 0) f Ω := by
        rw [Poincare.Analysis.Sobolev.Euclidean.cQx]
        simp [Poincare.Analysis.Sobolev.Euclidean.dmB]
      rw [hit]
    rw [Finset.sum_congr rfl (fun β _ => kCs β)]
    let e : (Fin 1 → Fin d) ≃ Fin d :=
      { toFun := fun β => β 0
        invFun := fun i _ => i
        left_inv := fun β => by
          funext j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e
      (fun β =>
        eLpNorm
          (Poincare.Analysis.Sobolev.Euclidean.afg p (β 0) f Ω)
          p (volume.restrict Ω))
      (fun i =>
        eLpNorm
          (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
          p (volume.restrict Ω))
      (fun _ => rfl)
  have aeh2 :
      (∑ i : Fin d,
          eLpNorm
            (Poincare.Analysis.Sobolev.Euclidean.afg p i f Ω)
            p (volume.restrict Ω)) ≤
        Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 p f
          Ω := by
    rw [aehZ, Finset.sum_range_succ, Finset.sum_range_one, ← aeh1]
    refine le_add_of_nonneg_left ?_
    exact zero_le
  refine aeh2.trans ?_
  have hd_pos : 0 < d := NeZero.pos d
  have dLo : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) := by exact_mod_cast hd_pos
  conv_lhs => rw [show Poincare.Analysis.Sobolev.Euclidean.avz
    (d := d) 1 p f Ω = 1 *
    Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 p f Ω from
    (one_mul _).symm]
  gcongr
private lemma aeh3
    {p : ℝ} (hp_one : 1 ≤ p) (cNA : p < (d : ℝ)) {Ω : Set EuN} (asU : IsOpen Ω)
    {φ : EuN → ℝ} (aBv : Qh ℝ (⊤ : ℕ∞) φ)
    (bNZ : Qc φ) (aBu : tsupport φ ⊆ Ω) :
    eLpNorm φ
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) ≤
      ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) *
        eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) (volume.restrict Ω) := by
  have cXF :
      eLpNorm φ
          (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume =
        eLpNorm φ
          (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) :=
    aehK (d := d)
      asU.measurableSet aBu _
  have dLm :
      eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) volume =
        eLpNorm (fderiv ℝ φ) (ENNReal.ofReal p) (volume.restrict Ω) :=
    aehL (d := d)
      asU.measurableSet aBu _
  have nDo := Poincare.Analysis.Sobolev.Weak.aeh4 (d := d) hp_one cNA
    (aBv.of_le (by norm_cast)) bNZ
  rw [← cXF, ← dLm]
  exact nDo
theorem jiW
    {p : ℝ} (hp_one : 1 ≤ p) (cNA : p < (d : ℝ)) {Ω : Set EuN} (asU : IsOpen Ω)
    {f : EuN → ℝ}
    (hf : Poincare.Analysis.Sobolev.Euclidean.ac4 (d := d)
      1 (ENNReal.ofReal p) f Ω)
    (hf_compact : Qc f) (buG : tsupport f ⊆ Ω) :
    eLpNorm f
        (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) (volume.restrict Ω) ≤
      ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) * (d : ℝ≥0∞) *
        Poincare.Analysis.Sobolev.Euclidean.avz (d := d)
          1 (ENNReal.ofReal p) f Ω := by
  classical
  set aGV : ℝ≥0∞ := ENNReal.ofReal p with jaT
  set scK : ℝ := (d : ℝ) * p / ((d : ℝ) - p) with aeh5
  set giR : ℝ≥0∞ := ENNReal.ofReal scK with afHD
  have hp_pos : 0 < p := by linarith
  have dLr : (1 : ℝ≥0∞) ≤ aGV := by
    rw [jaT, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_one
  have aeh6 : aGV ≠ ⊤ := by rw [jaT]; exact ENNReal.ofReal_ne_top
  have afHE : 0 < scK := by
    rw [aeh5]
    apply div_pos
    · exact mul_pos (by exact_mod_cast (NeZero.pos d)) hp_pos
    · linarith
  have aeh7 : aGV ≠ 0 := by
    rw [jaT]; exact ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have di8 : ∀ n : ℕ, ∃ φ : EuN → ℝ,
      Qh ℝ (⊤ : ℕ∞) φ ∧ Qc φ ∧ tsupport φ ⊆ Ω ∧
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV (fun x => f x - φ x) Ω ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have aeh8 : (0 : ℝ) < 1 / (n + 1 : ℝ) := by
      apply div_pos one_pos
      exact_mod_cast Nat.succ_pos n
    exact Poincare.Analysis.Sobolev.Euclidean.ac4.sbK
      (d := d) asU 1 aGV dLr aeh6 hf hf_compact buG
      (1 / (n + 1 : ℝ)) aeh8
  set φ : ℕ → EuN → ℝ := fun n => (di8 n).choose with aedh
  have aBv : ∀ n, Qh ℝ (⊤ : ℕ∞) (φ n) := fun n => (di8 n).choose_spec.1
  have bNZ : ∀ n, Qc (φ n) := fun n => (di8 n).choose_spec.2.1
  have aBu : ∀ n, tsupport (φ n) ⊆ Ω := fun n => (di8 n).choose_spec.2.2.1
  have fA5 : ∀ n,
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) 1 aGV (fun x => f x - φ n x) Ω ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    fun n => (di8 n).choose_spec.2.2.2
  have nDo : ∀ n,
      eLpNorm (φ n) giR (volume.restrict Ω) ≤
        ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) *
          eLpNorm (fderiv ℝ (φ n)) aGV (volume.restrict Ω) := fun n =>
    aeh3 (d := d) hp_one cNA asU
      (aBv n) (bNZ n) (aBu n)
  have aeh9 : ∀ n,
      eLpNorm (fderiv ℝ (φ n)) aGV (volume.restrict Ω) ≤
        (d : ℝ≥0∞) *
          Poincare.Analysis.Sobolev.Euclidean.avz
            (d := d) 1 aGV (φ n) Ω :=
    fun n => aehX
      (d := d) (p := aGV) dLr asU (aBv n) (bNZ n) (aBu n)
  have scL : ∀ n,
      Poincare.Analysis.Sobolev.Euclidean.ac4 (d := d)
        1 aGV (φ n) Ω := fun n =>
    Poincare.Analysis.Sobolev.Euclidean.enY
      (d := d) asU (aBv n) (bNZ n) (aBu n) dLr 1
  have aeia : ∀ n,
      Poincare.Analysis.Sobolev.Euclidean.ac4 (d := d)
        1 aGV (fun x => f x - φ n x) Ω := fun n =>
    Poincare.Analysis.Sobolev.Euclidean.ac4.sub
      (d := d) dLr asU hf (scL n)
  have aeib : ∀ n,
      Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 aGV (φ n)
        Ω ≤
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV f Ω +
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV (fun x => f x - φ n x) Ω := by
    intro n
    have aeic : (φ n) = (fun x => (φ n x - f x) + f x) := by funext x; ring
    rw [aeic]
    have aeid :
        Poincare.Analysis.Sobolev.Euclidean.ac4 (d := d)
          1 aGV (fun x => φ n x - f x) Ω :=
      Poincare.Analysis.Sobolev.Euclidean.ac4.sub
        (d := d) dLr asU (scL n) hf
    have dLk := Poincare.Analysis.Sobolev.Euclidean.sb8
      (d := d) dLr asU aeid hf
    refine dLk.trans ?_
    have nDp :
        Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 aGV
            (fun x => φ n x - f x) Ω =
          Poincare.Analysis.Sobolev.Euclidean.avz (d := d) 1 aGV
            (fun x => f x - φ n x) Ω := by
      have h_eq : (fun x : EuN => φ n x - f x) = (fun x : EuN => -(f x - φ n x)) := by
        funext x; ring
      rw [h_eq]
      have h_smul := Poincare.Analysis.Sobolev.Euclidean.sb9
        (d := d) dLr asU (aeia n) (-1)
      have jaN :
          (fun x : EuN => (-1 : ℝ) * (f x - φ n x)) = (fun x : EuN => -(f x - φ n x)) := by
        funext x; ring
      rw [jaN] at h_smul
      rw [h_smul]
      simp
    rw [nDp, add_comm]
    have g3Q : (fun x : EuN => f x - (φ n x - f x + f x)) = (fun x => f x - φ n x) := by
      funext x; ring
    rw [g3Q]
  have aeie : ∀ n,
      eLpNorm (fun x => f x - φ n x) aGV (volume.restrict Ω) ≤
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV (fun x => f x - φ n x) Ω :=
    fun n => by
      simpa only [Poincare.Analysis.Sobolev.Euclidean.kCu] using
        Poincare.Analysis.Sobolev.Euclidean.kCq
          (Nat.zero_le 1) (fun x => f x - φ n x) Ω (p := aGV)
  have scM : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ)))
      atTop (nhds 0) := by
    have aeif : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
        have h2 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop
        exact h2.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal aeif
  have aeig : Tendsto (fun n => eLpNorm
      (fun x => f x - φ n x) aGV (volume.restrict Ω)) atTop (nhds 0) := by
    have nDq : ∀ n,
        eLpNorm (fun x => f x - φ n x) aGV (volume.restrict Ω) ≤
          ENNReal.ofReal (1 / (n + 1 : ℝ)) := fun n =>
      (aeie n).trans (fA5 n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds scM
      (Filter.Eventually.of_forall (fun _ => zero_le))
      (Filter.Eventually.of_forall nDq)
  have nA2 : AEStronglyMeasurable f (volume.restrict Ω) := hf.memLp.aestronglyMeasurable
  have scN : ∀ n, AEStronglyMeasurable (φ n) (volume.restrict Ω) :=
    fun n => (aBv n).continuous.aestronglyMeasurable
  have aeih : TendstoInMeasure (volume.restrict Ω) φ atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm aeh7 scN nA2 ?_
    have nDp : ∀ n,
        eLpNorm (fun x => φ n x - f x) aGV (volume.restrict Ω) =
          eLpNorm (fun x => f x - φ n x) aGV (volume.restrict Ω) := by
      intro n
      have h_eq : (fun x : EuN => φ n x - f x) = (fun x : EuN => -(f x - φ n x)) := by
        funext x; ring
      rw [h_eq]
      have aeii : (fun x : EuN => -(f x - φ n x)) = -(fun x : EuN => f x - φ n x) := by
        funext x; rfl
      rw [aeii, eLpNorm_neg]
    refine (Filter.tendsto_congr nDp).mpr aeig
  obtain ⟨σ, aeij, aeik⟩ := aeih.exists_seq_tendsto_ae
  have aeil : ∀ n, AEStronglyMeasurable (φ (σ n)) (volume.restrict Ω) :=
    fun n => scN (σ n)
  have nDr : eLpNorm f giR (volume.restrict Ω) ≤
      atTop.liminf (fun n => eLpNorm (φ (σ n)) giR (volume.restrict Ω)) :=
    MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm aeil f aeik
  set C : ℝ≥0∞ := ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) * (d : ℝ≥0∞) with hC_def
  set N : ℝ≥0∞ := Poincare.Analysis.Sobolev.Euclidean.avz
    (d := d) 1 aGV f Ω with dK1
  have nDs : ∀ n,
      eLpNorm (φ (σ n)) giR (volume.restrict Ω) ≤
        C *
          Poincare.Analysis.Sobolev.Euclidean.avz
            (d := d) 1 aGV (φ (σ n)) Ω := by
    intro n
    have h1 := nDo (σ n)
    have h2 := aeh9 (σ n)
    calc eLpNorm (φ (σ n)) giR (volume.restrict Ω)
        ≤ ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) *
            eLpNorm (fderiv ℝ (φ (σ n))) aGV (volume.restrict Ω) := h1
      _ ≤ ENNReal.ofReal (Poincare.Analysis.Sobolev.Weak.cxK d p) *
            ((d : ℝ≥0∞) *
              Poincare.Analysis.Sobolev.Euclidean.avz
                (d := d) 1 aGV (φ (σ n)) Ω) := by gcongr
      _ = C *
            Poincare.Analysis.Sobolev.Euclidean.avz
              (d := d) 1 aGV (φ (σ n)) Ω := by rw [hC_def]; ring
  have aeim : ∀ n,
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) 1 aGV (φ (σ n)) Ω ≤ N +
          Poincare.Analysis.Sobolev.Euclidean.avz
            (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω :=
    fun n => aeib (σ n)
  have aein : ∀ n,
      eLpNorm (φ (σ n)) giR (volume.restrict Ω) ≤
        C * (N +
          Poincare.Analysis.Sobolev.Euclidean.avz
            (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω) := fun n =>
    (nDs n).trans (by gcongr; exact aeim n)
  have nDt :
      atTop.liminf (fun n => eLpNorm (φ (σ n)) giR (volume.restrict Ω))
      ≤ atTop.liminf (fun n => C * (N +
          Poincare.Analysis.Sobolev.Euclidean.avz
            (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω)) := by
    refine Filter.liminf_le_liminf (Filter.Eventually.of_forall aein) ?_ ?_
    · exact isBoundedUnder_of_eventually_ge (a := 0)
        (Filter.Eventually.of_forall (fun _ => zero_le))
    · exact isCoboundedUnder_ge_of_eventually_le atTop
        (Filter.Eventually.of_forall (fun _ => le_top))
  have aeio : Tendsto (fun n =>
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) 1 aGV (fun x => f x - φ n x) Ω) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds scM
      (Filter.Eventually.of_forall (fun _ => zero_le))
      (Filter.Eventually.of_forall fA5)
  have aeip : Tendsto (fun n =>
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω) atTop (nhds 0) :=
    aeio.comp aeij.tendsto_atTop
  have aeiq : C ≠ ⊤ := by
    rw [hC_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have aeir : Tendsto (fun n => C *
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω) atTop (nhds 0) := by
    simpa using
      (ENNReal.Tendsto.const_mul aeip (Or.inr aeiq))
  have h_alg : (fun n => C * (N +
      Poincare.Analysis.Sobolev.Euclidean.avz
        (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω)) =
      (fun n => C * N + C *
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω) := by
    funext n
    rw [mul_add]
  rw [h_alg] at nDt
  have aeis :
      atTop.liminf (fun n => C * N + C *
          Poincare.Analysis.Sobolev.Euclidean.avz
            (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω)
        = C * N := by
    rw [show (fun n => C * N + C *
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω) =
      (fun _ => C * N) + (fun n => C *
        Poincare.Analysis.Sobolev.Euclidean.avz
          (d := d) 1 aGV (fun x => f x - φ (σ n) x) Ω) by rfl]
    rw [ENNReal.liminf_add_of_right_tendsto_zero aeir]
    simp
  rw [aeis] at nDt
  exact nDr.trans nDt
end jiU
end Poincare.Analysis.Sobolev.cYz
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff
namespace Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma aemC
    (v : Qa ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v‖ := by
  classical
  have h_sq : (v i)^2 ≤ ‖v‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h_le := Finset.single_le_sum
      (f := fun j : Fin d => (v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    convert h_le
  have aemD : 0 ≤ ‖v‖ := norm_nonneg _
  have afHS : |v i|^2 = (v i)^2 := sq_abs _
  rw [show |v i| = Real.sqrt ((v i)^2) from (Real.sqrt_sq_eq_abs _).symm]
  rw [show ‖v‖ = Real.sqrt (‖v‖^2) from (Real.sqrt_sq aemD).symm]
  exact Real.sqrt_le_sqrt h_sq
omit [NeZero d] in
private lemma aemE
    {n : ℕ}
    (f : ContinuousMultilinearMap ℝ
      (fun _ : Fin n => Qa ℝ (Fin d)) ℝ) :
    ‖f‖ ≤ ∑ β : Fin n → Fin d,
      |f (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| := by
  classical
  set M : ℝ := ∑ β : Fin n → Fin d,
      |f (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| with hM_def
  have ely : 0 ≤ M :=
    Finset.sum_nonneg (fun β _ => abs_nonneg _)
  refine ContinuousMultilinearMap.opNorm_le_bound ely ?_
  intro m
  have h_expand : ∀ i : Fin n, m i =
      ∑ α : Fin d, (m i α) • EuclideanSpace.single α (1 : ℝ) := by
    intro i
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (m i)
    rw [show (fun α : Fin d => (m i α) • EuclideanSpace.single α (1 : ℝ)) =
      (fun α : Fin d => (EuclideanSpace.basisFun (Fin d) ℝ).repr (m i) α •
        (EuclideanSpace.basisFun (Fin d) ℝ) α) from ?_, h]
    funext α
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have aemF :
      f m = ∑ β : Fin n → Fin d,
        (∏ i : Fin n, m i (β i)) *
          f (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ)) := by
    have bpN : f m = f (fun i : Fin n =>
        ∑ α : Fin d, (m i α) • EuclideanSpace.single α (1 : ℝ)) := by
      congr; funext i; exact h_expand i
    rw [bpN]
    have aemG :
        (f.toMultilinearMap fun i : Fin n =>
          ∑ α : Fin d, (m i α) • EuclideanSpace.single α (1 : ℝ)) =
        ∑ β : Fin n → Fin d,
          f.toMultilinearMap fun i : Fin n =>
            (m i (β i)) • EuclideanSpace.single (β i) (1 : ℝ) := by
      exact f.toMultilinearMap.map_sum
        (fun (i : Fin n) (α : Fin d) =>
          (m i α) • EuclideanSpace.single α (1 : ℝ))
    change f.toMultilinearMap _ = _
    rw [aemG]
    refine Finset.sum_congr rfl ?_
    intro β _
    rw [f.toMultilinearMap.map_smul_univ
      (c := fun i : Fin n => m i (β i))
      (m := fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))]
    rw [smul_eq_mul]
    rfl
  rw [Real.norm_eq_abs]
  rw [aemF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have jbf : ∀ β : Fin n → Fin d,
      |(∏ i : Fin n, m i (β i)) *
          f (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| ≤
        (∏ i : Fin n, ‖m i‖) *
          |f (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| := by
    intro β
    rw [abs_mul]
    have aemH : |∏ i : Fin n, m i (β i)| ≤ ∏ i : Fin n, ‖m i‖ := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod ?_ ?_
      · intro i _; exact abs_nonneg _
      · intro i _; exact aemC (d := d) (m i) (β i)
    exact mul_le_mul_of_nonneg_right aemH (abs_nonneg _)
  refine (Finset.sum_le_sum (fun β _ => jbf β)).trans ?_
  have jaR :
      ∑ β : Fin n → Fin d,
        (∏ i : Fin n, ‖m i‖) *
          |f (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| =
      (∏ i : Fin n, ‖m i‖) * M := by
    rw [← Finset.mul_sum]
  rw [jaR]
  exact le_of_eq (mul_comm _ _)
omit [NeZero d] in
private lemma aemI
    (n : ℕ) {ψ : E → ℝ} (y : E) :
    ‖iteratedFDeriv ℝ n ψ y‖ ≤
      ∑ β : Fin n → Fin d,
        |iteratedFDeriv ℝ n ψ y
          (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| :=
  aemE (d := d) (iteratedFDeriv ℝ n ψ y)
omit [NeZero d] in
private lemma aemJ
    {n : ℕ} {F : Type*} [Qg F] [Qn ℝ F]
    {g : E → F →L[ℝ] ℝ} (hg : Qh ℝ (⊤ : ℕ∞) g)
    (v : F)
    (β : Fin n → Fin d) (y : E) :
    iteratedFDeriv ℝ n g y
      (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ)) v =
    iteratedFDeriv ℝ n (fun y' => g y' v) y
      (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ)) := by
  have h := iteratedFDeriv_clm_apply_const_apply (𝕜 := ℝ)
    (n := (⊤ : ℕ∞)) (c := g) (u := v) (i := n) (x := y)
    (m := fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))
    hg (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  exact h.symm
omit [NeZero d] in
private lemma aemK :
    ∀ (n : ℕ) (β : Fin n → Fin d) {f : E → ℝ},
      Qh ℝ (⊤ : ℕ∞) f → ∀ y : E,
        iteratedFDeriv ℝ n f y
          (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ)) =
        bHp (d := d) n (fun i : Fin n => β i.rev) f y := by
  intro n
  induction n with
  | zero =>
      intro β f _ y
      simp [iteratedFDeriv_zero_apply, kCa]
  | succ n ih =>
      intro β f hf y
      rw [show (fun i : Fin (n + 1) => EuclideanSpace.single (β i) (1 : ℝ)) =
        Fin.snoc (fun i : Fin n => EuclideanSpace.single (β i.castSucc) (1 : ℝ))
          (EuclideanSpace.single (β (Fin.last n)) (1 : ℝ)) by
        ext i
        induction i using Fin.lastCases with
        | last => simp
        | cast j => simp]
      rw [iteratedFDeriv_succ_apply_right]
      rw [Fin.init_snoc, Fin.snoc_last]
      have hfd : Qh ℝ (⊤ : ℕ∞) (fderiv ℝ f) := by
        have hf_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by simpa using hf
        have h := hf_top.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        simpa using h
      rw [aemJ (d := d)
        (g := fderiv ℝ f) hfd (EuclideanSpace.single (β (Fin.last n)) (1 : ℝ))
        (β := fun i : Fin n => β i.castSucc) y]
      have nEt : Qh ℝ (⊤ : ℕ∞)
          (fun y' : E => (fderiv ℝ f y') (EuclideanSpace.single (β (Fin.last n)) (1 : ℝ))) :=
        hfd.clm_apply contDiff_const
      rw [ih (fun i : Fin n => β i.castSucc) nEt y]
      rw [jaD]
      have aemL :
          (fun i : Fin n => β i.rev.castSucc) =
          (fun i : Fin n => β i.succ.rev) := by
        funext i
        rw [Fin.rev_succ]
      have nBu : β (Fin.last n) = β (Fin.rev 0) := by
        rw [Fin.rev_zero]
      rw [aemL, nBu]
omit [NeZero d] in
private lemma aemM
    (n : ℕ) {f : E → ℝ} (hf : Qh ℝ (⊤ : ℕ∞) f) (y : E) :
    ‖iteratedFDeriv ℝ n f y‖ ≤
      ∑ β : Fin n → Fin d, |bHp (d := d) n β f y| := by
  classical
  have h1 := aemI (d := d) n (ψ := f) y
  have h2 : ∀ β : Fin n → Fin d,
      |iteratedFDeriv ℝ n f y
        (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| =
      |bHp (d := d) n (fun i : Fin n => β i.rev) f y| := by
    intro β
    rw [aemK (d := d) n β hf y]
  have h3 : ∑ β : Fin n → Fin d,
      |iteratedFDeriv ℝ n f y
        (fun i : Fin n => EuclideanSpace.single (β i) (1 : ℝ))| =
      ∑ β : Fin n → Fin d,
        |bHp (d := d) n (fun i : Fin n => β i.rev) f y| :=
    Finset.sum_congr rfl (fun β _ => h2 β)
  rw [h3] at h1
  have h_equiv :
      ∑ β : Fin n → Fin d,
        |bHp (d := d) n (fun i : Fin n => β i.rev) f y| =
      ∑ β : Fin n → Fin d, |bHp (d := d) n β f y| := by
    have afHT : ∀ β : Fin n → Fin d,
        (fun i : Fin n => (fun j : Fin n => β j.rev) i.rev) = β := by
      intro β
      funext i
      simp [Fin.rev_rev]
    refine Finset.sum_bij (fun β _ => fun i : Fin n => β i.rev) ?_ ?_ ?_ ?_
    · intro β _; exact Finset.mem_univ _
    · intro β1 _ β2 _ h
      have h_apply : ∀ i : Fin n,
          (fun j : Fin n => β1 j.rev) i = (fun j : Fin n => β2 j.rev) i :=
        fun i => congrFun h i
      funext i
      have := h_apply i.rev
      simpa [Fin.rev_rev] using this
    · intro β _
      refine ⟨fun i : Fin n => β i.rev, Finset.mem_univ _, ?_⟩
      funext i
      simp [Fin.rev_rev]
    · intro β _; rfl
  rw [h_equiv] at h1
  exact h1
omit [NeZero d] in
private lemma aemO
    (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} (bMa : Qh ℝ (⊤ : ℕ∞) f)
    (Ω : Set E) :
    eLpNorm (fun y => ‖iteratedFDeriv ℝ n f y‖) p (volume.restrict Ω) ≤
      ∑ β : Fin n → Fin d,
        eLpNorm (bHp (d := d) n β f) p (volume.restrict Ω) := by
  classical
  have nDn : ∀ y, ‖iteratedFDeriv ℝ n f y‖ ≤
      ∑ β : Fin n → Fin d, |bHp (d := d) n β f y| :=
    fun y => aemM (d := d) n bMa y
  have g3T :
      eLpNorm (fun y => ‖iteratedFDeriv ℝ n f y‖) p (volume.restrict Ω) ≤
      eLpNorm (fun y => ∑ β : Fin n → Fin d,
        |bHp (d := d) n β f y|) p (volume.restrict Ω) := by
    refine eLpNorm_mono_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg]
    · exact nDn y
    · exact Finset.sum_nonneg (fun β _ => abs_nonneg _)
  refine g3T.trans ?_
  have aemP : ∀ β : Fin n → Fin d,
      AEStronglyMeasurable
        (fun y => |bHp (d := d) n β f y|) (volume.restrict Ω) := by
    intro β
    have h_smooth : Qh ℝ (⊤ : ℕ∞)
        (bHp (d := d) n β f) :=
      aecn (d := d) n β bMa
    have nCh : AEStronglyMeasurable
        (bHp (d := d) n β f) (volume.restrict Ω) :=
      h_smooth.continuous.aestronglyMeasurable
    have h_norm := nCh.norm
    refine h_norm.congr (Filter.Eventually.of_forall ?_)
    intro y
    exact (Real.norm_eq_abs _).symm
  have h_triangle :
      eLpNorm (fun y => ∑ β : Fin n → Fin d,
        |bHp (d := d) n β f y|) p (volume.restrict Ω) ≤
      ∑ β : Fin n → Fin d,
        eLpNorm (fun y => |bHp (d := d) n β f y|) p (volume.restrict Ω) := by
    have hsum := eLpNorm_sum_le
      (μ := volume.restrict Ω) (p := p)
      (s := (Finset.univ : Finset (Fin n → Fin d)))
      (f := fun β y => |bHp (d := d) n β f y|)
      (fun β _ => aemP β) hp
    have h_eq : (fun y => ∑ β : Fin n → Fin d,
        |bHp (d := d) n β f y|) =
        ((Finset.univ : Finset (Fin n → Fin d)).sum
          (fun β => fun y => |bHp (d := d) n β f y|)) := by
      funext y; rw [Finset.sum_apply]
    rw [h_eq]
    exact hsum
  refine h_triangle.trans ?_
  refine Finset.sum_le_sum (fun β _ => ?_)
  refine eLpNorm_mono_ae ?_
  refine Filter.Eventually.of_forall ?_
  intro y
  rw [Real.norm_eq_abs, abs_abs]
  exact le_of_eq rfl
omit [NeZero d] in
lemma sbU
    {Ω : Set E} (asU : IsOpen Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    (k : ℕ)
    {ψ : E → ℝ} (bsg : Qh ℝ (⊤ : ℕ∞) ψ)
    (cXH : Qc ψ) (fA1 : tsupport ψ ⊆ Ω) :
    ∑ n ∈ Finset.range (k + 1),
      eLpNorm (fun y => ‖iteratedFDeriv ℝ n ψ y‖) p (volume.restrict Ω) ≤
    avz (d := d) k p ψ Ω := by
  classical
  have nDs : ∀ n, n ≤ k →
      eLpNorm (fun y => ‖iteratedFDeriv ℝ n ψ y‖) p (volume.restrict Ω) ≤
      ∑ β : Fin n → Fin d,
        eLpNorm (bHp (d := d) n β ψ) p (volume.restrict Ω) := fun n _ =>
    aemO (d := d) n hp_one
      bsg Ω
  have nCG : ∀ n β,
      eLpNorm (bHp (d := d) n β ψ) p (volume.restrict Ω) =
      eLpNorm (aNp (d := d) p n β ψ Ω) p (volume.restrict Ω) := fun n β => by
    refine eLpNorm_congr_ae ?_
    exact (nCs
      (d := d) hp_one asU n β bsg cXH fA1).symm
  unfold avz
  refine Finset.sum_le_sum ?_
  intro n hn
  have aemQ : n ≤ k := by rw [Finset.mem_range] at hn; omega
  refine (nDs n aemQ).trans ?_
  refine Finset.sum_le_sum ?_
  intro β _
  rw [nCG]
end Poincare.Analysis.Sobolev.Euclidean
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff
namespace Poincare.ODE.aOT
variable {E : Type*} [Qg E] [Qn ℝ E] [Qx E]
section aeJS
def aeJT (f : ℝ → E → E) : ℝ → (E × (E →L[ℝ] E)) → (E × (E →L[ℝ] E)) :=
  fun t p => (f t p.1, ((fderiv ℝ (f t) p.1).comp p.2))
omit [Qx E] in
@[simp]
lemma afKP (f : ℝ → E → E) (t : ℝ) (x : E) (Z : E →L[ℝ] E) :
    aeJT f t (x, Z) = (f t x, ((fderiv ℝ (f t) x).comp Z)) := rfl
end aeJS
section aeJU
variable {f : ℝ → E → E}
omit [Qx E] in
lemma aeJV
    (hf : Qo ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E))) :
    ∀ p : ℝ × E, fderiv ℝ (f p.1) p.2
      = (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  intro p
  have jch : DifferentiableAt ℝ (uncurry f) p := by
    have nHC : (Set.univ : Set (ℝ × E)) ∈ 𝓝 p := isOpen_univ.mem_nhds (mem_univ _)
    exact (hf.contDiffAt nHC).differentiableAt one_ne_zero
  exact shR jch
omit [Qx E] in
theorem aeJH
    {k : ℕ∞} (kDZ : Qo ℝ (k + 1) (uncurry f) (Set.univ : Set (ℝ × E))) :
    Qo ℝ k (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (Set.univ : Set (ℝ × E)) := by
  have aeJW : Qo ℝ k (fderiv ℝ (uncurry f)) (Set.univ : Set (ℝ × E)) := by
    have h : Qo ℝ k (fderiv ℝ (uncurry f)) (Set.univ : Set (ℝ × E)) :=
      kDZ.fderiv_of_isOpen isOpen_univ le_rfl
    exact h
  set ete : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E) with afKQ
  have aeJX : ∀ R : (ℝ × E) →L[ℝ] E,
      ete R = R.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    intro R
    rfl
  have nIv : Qo ℝ k
      (fun p : ℝ × E => ete (fderiv ℝ (uncurry f) p)) (Set.univ : Set (ℝ × E)) :=
    aeJW.continuousLinearMap_comp ete
  have heq : ∀ p ∈ (Set.univ : Set (ℝ × E)),
      fderiv ℝ (f p.1) p.2 = ete (fderiv ℝ (uncurry f) p) := by
    intro p _
    have bl0 : Qo ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)) := by
      have h1 : (1 : ℕ∞) ≤ k + 1 := by
        calc (1 : ℕ∞) = 0 + 1 := by simp
          _ ≤ k + 1 := by gcongr; exact bot_le
      have h1' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((k + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast h1
      have := kDZ.of_le h1'
      simpa using this
    have h := aeJV bl0 p
    rw [aeJX]
    exact h
  exact nIv.congr heq
end aeJU
section aeJY
end aeJY
section aeJZ
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
end aeJZ
section aeJ0
end aeJ0
section aeJ1
end aeJ1
section aeJ2
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
def aeJ3 (Φ : E × ℝ → E) : E × ℝ → (E →L[ℝ] E) :=
  fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)
omit [Qx E] in
@[simp]
lemma afKR (Φ : E × ℝ → E) (q : E × ℝ) :
    aeJ3 Φ q = (fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E ℝ) := rfl
end aeJ2
section aeJ4
end aeJ4
section aeJ5
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
def aeJ6 (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)) :
    E × ℝ → (E →L[ℝ] E) :=
  fun q => (aΦ ⟨(q.1, ContinuousLinearMap.id ℝ E), q.2⟩).2
omit [Qx E] in
@[simp]
lemma afKS (aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E))
    (x : E) (t : ℝ) :
    aeJ6 aΦ (x, t) = (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).2 := rfl
end aeJ5
section aeJ7
end aeJ7
section aeJ8
end aeJ8
section aeJ9
end aeJ9
section aeKa
end aeKa
section aeKb
variable [FiniteDimensional ℝ E]
end aeKb
section aeKc
end aeKc
section aeKd
end aeKd
section aeKe
end aeKe
section aeKf
end aeKf
section aeKg
end aeKg
section aeKh
end aeKh
section aeKi
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
end aeKi
section aeKj
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
end aeKj
section aeKk
universe u
section aeKl
variable {E : Type*} [Qg E] [Qn ℝ E] [Qx E]
  [FiniteDimensional ℝ E]
end aeKl
end aeKk
end Poincare.ODE.aOT
end
end
section
noncomputable section
set_option maxSynthPendingDepth 3
open Set
open scoped ContDiff NNReal RealInnerProductSpace
namespace Poincare.acI.Interior
variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [Qg F] [Qn ℝ F]
def cNu (A : Matrix ι ι ℝ) (f : Qa ℝ ι × ℝ → F)
    (p : Qa ℝ ι × ℝ) : F :=
  azY f p - Kernel.a0t A (ajI (ajI f) p)
variable [Nonempty ι] [Qx F]
theorem adU3
    (A : Matrix ι ι ℝ) (hA : A.PosDef) {R S K Q δ t : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hδ : 0 < δ) (ht : 0 < t)
    (hL : ∀ y, ‖Kernel.bHo A hA y‖ ≤ R * ‖y‖)
    (hLi : ∀ y, ‖(Kernel.bHo A hA).symm y‖ ≤ S * ‖y‖)
    {f : Qa ℝ ι × ℝ → F} (hf : Qh ℝ ∞ f)
    (hc : Qc f) (hzero : ∀ y, f (y, 0) = 0)
    (x v w : Qa ℝ ι)
    (hsource : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y,
      ‖cNu A f (y, s)‖ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ) + Q)
    (aIB : ∀ s ∈ Ioo (0 : ℝ) t, t - δ < s → ∀ y,
      ‖cNu A f (y, s)‖ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ)) :
    ‖fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x v w‖ ≤
      (S ^ 2 * R ^ (1 / 2 : ℝ) * Kernel.dLe (V := Qa ℝ ι) (1 / 2) *
        4 * K * t ^ (1 / 4 : ℝ) +
        S ^ 2 * Kernel.bEP (Qa ℝ ι) * Q * δ⁻¹ * t) * ‖v‖ * ‖w‖ := by
  let L := Kernel.bHo A hA
  let g := e7e L f
  have hdist (y : Qa ℝ ι) :
      ‖L y - x‖ ^ (1 / 2 : ℝ) ≤ R ^ (1 / 2 : ℝ) * ‖y - L.symm x‖ ^ (1 / 2 : ℝ) := by
    calc
      _ = ‖L (y - L.symm x)‖ ^ (1 / 2 : ℝ) := by simp only [map_sub, L.apply_symm_apply]
      _ ≤ (R * ‖y - L.symm x‖) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow (norm_nonneg _) (hL _) (by norm_num)
      _ = _ := Real.mul_rpow hR (norm_nonneg _)
  have h := adU4
    (i87 L hf) (adUU L hc)
    (fun y => hzero (L y)) ht (mul_nonneg hK (Real.rpow_nonneg hR _)) hQ hδ
    (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
    (L.symm x) (L.symm v) (L.symm w)
    (fun s hs y => by
      rw [r6x A hA hf]
      norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
      exact (hsource s hs (L y)).trans (by
        simpa only [mul_assoc] using
          add_le_add (mul_le_mul_of_nonneg_left (hdist y) hK) (le_refl Q)))
    (fun s hs o8 y => by
      rw [r6x A hA hf]
      norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
      exact (aIB s hs o8 (L y)).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdist y) hK))
  have nQ : fderiv ℝ (fun y => fderiv ℝ (fun z => g (z, t)) y)
      (L.symm x) (L.symm v) (L.symm w) =
      fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x v w := by
    rw [cY3 (i87 L hf),
      r6v L hf,
      Kernel.r6w, L.apply_symm_apply, L.apply_symm_apply, L.apply_symm_apply,
      cY3 hf]
  change ‖fderiv ℝ (fun y => fderiv ℝ (fun z => g (z, t)) y)
    (L.symm x) (L.symm v) (L.symm w)‖ ≤ _ at h
  rw [nQ] at h
  norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] at h
  have hm := Kernel.adU5 (V := Qa ℝ ι) (1 / 2)
  have hm₂ := Kernel.fbe (V := Qa ℝ ι)
  refine h.trans ?_
  calc
    _ ≤ ((S * ‖v‖) * (S * ‖w‖) * (K * R ^ (1 / 2 : ℝ)) *
        Kernel.dLe (V := Qa ℝ ι) (1 / 2)) *
          ((2 / (1 / 2 : ℝ)) * t ^ ((1 / 2 : ℝ) / 2)) +
        ((S * ‖v‖) * (S * ‖w‖) * Q * δ⁻¹ * Kernel.bEP (Qa ℝ ι)) * t := by
      norm_num only
      gcongr <;> exact hLi _
    _ = _ := by norm_num; ring
theorem adU2
    (lam upper : ℝ) (aq3 : 0 < lam) (j4 : lam ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Matrix ι ι ℝ) (_hA : A.PosDef),
        (∀ y : Qa ℝ ι,
          lam * ‖y‖ ^ 2 ≤ inner ℝ y (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y)) →
        (∀ y : Qa ℝ ι,
          inner ℝ y (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A y) ≤ upper * ‖y‖ ^ 2) →
        ∀ (f : Qa ℝ ι × ℝ → F), Qh ℝ ∞ f → Qc f →
          (∀ y, f (y, 0) = 0) →
        ∀ (K Q δ t : ℝ), 0 ≤ K → 0 ≤ Q → 0 < δ → 0 < t →
        ∀ x : Qa ℝ ι,
          (∀ s ∈ Ioo (0 : ℝ) t, ∀ y,
            ‖cNu A f (y, s)‖ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ) + Q) →
          (∀ s ∈ Ioo (0 : ℝ) t, t - δ < s → ∀ y,
            ‖cNu A f (y, s)‖ ≤ K * ‖y - x‖ ^ (1 / 2 : ℝ)) →
          ∀ v w : Qa ℝ ι,
            ‖fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x v w‖ ≤
              C * (K * t ^ (1 / 4 : ℝ) + Q * δ⁻¹ * t) * ‖v‖ * ‖w‖ := by
  let D₁ := (Real.sqrt lam)⁻¹ ^ 2 * (Real.sqrt upper) ^ (1 / 2 : ℝ) *
    Kernel.dLe (V := Qa ℝ ι) (1 / 2) * 4
  let D₂ := (Real.sqrt lam)⁻¹ ^ 2 * Kernel.bEP (Qa ℝ ι)
  let C := max 1 (max D₁ D₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A hA jG gJV f hf hc hzero K Q δ t hK hQ hδ ht x hsource aIB v w
  have h := adU3 A hA
    (Real.sqrt_nonneg upper) (inv_nonneg.mpr (Real.sqrt_nonneg lam)) hK hQ hδ ht
    (Kernel.r6A A hA (aq3.le.trans j4) gJV)
    (Kernel.adU6 A hA aq3 jG) hf hc hzero x v w hsource aIB
  have h₁ : D₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : D₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine h.trans ?_
  change (D₁ * K * t ^ (1 / 4 : ℝ) + D₂ * Q * δ⁻¹ * t) * ‖v‖ * ‖w‖ ≤ _
  calc
    _ ≤ (C * K * t ^ (1 / 4 : ℝ) + C * Q * δ⁻¹ * t) * ‖v‖ * ‖w‖ := by
      gcongr
    _ = _ := by ring
end Poincare.acI.Interior
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology SchwartzMap
noncomputable section
universe u
namespace PoincareMT.aUD.a6P
open aw8 bIl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
variable (d : a6P (n := n) (M := M))
def fAJ (p : M) (V : akQ (n := n) (M := M)) (z : E) : ℝ :=
  kAS (d.bBG p) (fun i z => af5 p V z i)
    (PiLp.basisFun 2 ℝ (Fin n)) z
def d1E (p : M) (V : akQ (n := n) (M := M))
    (η : E → ℝ) (z : E) : ℝ :=
  gh1 (d.bBG p) (fun i z => af5 p V z i)
    (PiLp.basisFun 2 ℝ (Fin n)) η z
theorem r8z (p : M) (V : akQ (n := n) (M := M)) :
    Qo ℝ ∞ (d.fAJ p V) (chartAt E p).target :=
  adWY (chartAt E p).open_target
    (d.i9l p) (fun _ hz => d.i9m p hz)
    (dSG p V) _
theorem ad0n (p : M) (V : akQ (n := n) (M := M))
    {η : E → ℝ} (hη : Qo ℝ ∞ η (chartAt E p).target)
    {z : E} (hz : z ∈ (chartAt E p).target) :
    d.d1E p V η z =
      -fAG (fun i y => af5 p V y i)
        (PiLp.basisFun 2 ℝ (Fin n)) η z - d.fAJ p V z * η z :=
  adWZ (chartAt E p).open_target
    (d.i9l p) (fun _ hy => d.i9m p hy)
    (dSG p V) _ hη hz
theorem ad0o (p : M)
    (V : akQ (n := n) (M := M)) (η : 𝓢(E, ℝ)) (hη : Qc η)
    (hηU : tsupport η ⊆ (chartAt E p).target)
    {f : E → ℝ} (hf : Qo ℝ ∞ f (chartAt E p).target) :
    (∫ z, d.bBG p z *
      fAG (fun i y => af5 p V y i)
        (PiLp.basisFun 2 ℝ (Fin n)) f z * η z) =
      ∫ z, d.bBG p z * f z * d.d1E p V η z :=
  adW1 η hη (chartAt E p).open_target hηU
    (d.i9l p) (fun _ hz => d.i9m p hz)
    (dSG p V) _ hf
theorem ils (p : M) {φ : M → ℝ}
    (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφs : tsupport φ ⊆ (chartAt E p).source) {b : E → ℝ}
    (hb : Qo ℝ ∞ b (chartAt E p).target) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => φ x * b (chartAt E p x)) := by
  intro x
  by_cases hx : x ∈ (chartAt E p).source
  · have hlocal := hφ.contMDiffOn.mul (hb.contMDiffOn.comp
      (contMDiffOn_chart (I := 𝓡 n) (x := p)) (chartAt E p).mapsTo)
    exact hlocal.contMDiffAt ((chartAt E p).open_source.mem_nhds hx)
  · have hxφ : x ∉ tsupport φ := fun hs => hx (hφs hs)
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxφ] with y hy
    change φ y = 0 at hy
    rw [hy, zero_mul]
def d9V (V : akQ (n := n) (M := M)) (x : M) : ℝ :=
  ∑ i : d.centers, d.weight i x * d.fAJ i.val V (d.chart i x)
theorem il4 (V : akQ (n := n) (M := M)) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (d.d9V V) := by
  classical
  apply contMDiff_finsetSum
  intro i _
  exact ils i.val (d.b1L i)
    (d.cR6 i) (d.r8z i.val V)
theorem ad0p (i : d.centers)
    (V : akQ (n := n) (M := M)) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => d.weight i x * d.fAJ i.val V (d.chart i x)) :=
  ils i.val (d.b1L i)
    (d.cR6 i) (d.r8z i.val V)
def dcf (V : akQ (n := n) (M := M)) (f : M → ℝ) (x : M) : ℝ :=
  -ae1 V f x - d.d9V V x * f x
theorem r8A (V : akQ (n := n) (M := M))
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (d.dcf V f) :=
  (bPK hf V).neg.sub ((d.il4 V).mul hf)
theorem ad0q (p : M) (V : akQ (n := n) (M := M))
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {z : E} (hz : z ∈ (chartAt E p).target) :
    d.d1E p V (f ∘ (chartAt E p).symm) z =
      -ae1 V f ((chartAt E p).symm z) -
        d.fAJ p V z * f ((chartAt E p).symm z) := by
  rw [d.ad0n p V (euL p hf) hz]
  exact congrArg (fun a : ℝ => -a - d.fAJ p V z *
    f ((chartAt E p).symm z)) (jIv p V hf hz).symm
theorem ad0r (p : M)
    (V : akQ (n := n) (M := M)) (η : 𝓢(E, ℝ)) (hη : Qc η)
    (hηU : tsupport η ⊆ (chartAt E p).target)
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    (∫ z, d.bBG p z * ae1 V f ((chartAt E p).symm z) * η z) =
      ∫ z, d.bBG p z * f ((chartAt E p).symm z) * d.d1E p V η z := by
  calc
    _ = ∫ z, d.bBG p z *
        fAG (fun i y => af5 p V y i)
          (PiLp.basisFun 2 ℝ (Fin n)) (f ∘ (chartAt E p).symm) z * η z := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ (chartAt E p).target
      · exact congrArg (fun a : ℝ => d.bBG p z * a * η z)
          (jIv p V hf hz)
      · have hzero : η z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hηU hs))
        simp only [hzero, mul_zero]
    _ = _ := d.ad0o p V η hη hηU
      (euL p hf)
end PoincareMT.aUD.a6P
end
end
section
open MeasureTheory Set
noncomputable section
namespace PoincareMT
theorem i9v
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : Qq f volume 0 T) :
    Qt (aTq lambda c f) 0 T := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hi := hf.continuousOn_mul he.continuousOn
  have anz := hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := (0 : ℝ)) (by simp)
  have hconst : Qt (fun _ : ℝ => c) 0 T :=
    (contDiff_const.contDiffOn : Qo ℝ 1 (fun _ : ℝ => c)
      (uIcc (0 : ℝ) T)).absolutelyContinuousOnInterval
  have avF : Qt
      (fun s : ℝ => Real.exp (-lambda * s)) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  exact avF.fun_mul (hconst.fun_add anz)
theorem r75
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : Qq f volume 0 T) :
    ∀ᵐ t, t ∈ uIcc (0 : ℝ) T →
      Qs (aTq lambda c f)
        (f t - lambda * aTq lambda c f t) t := by
  have he : Continuous (fun s : ℝ => Real.exp (lambda * s)) := by fun_prop
  have hi := hf.continuousOn_mul he.continuousOn
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
  have anz := (hasDerivAt_const t c).add (ht hmem 0 (by simp))
  have avF : Qs (fun s : ℝ => Real.exp (-lambda * s))
      (-lambda * Real.exp (-lambda * t)) t := by
    have h := ((hasDerivAt_id t).const_mul (-lambda)).exp
    apply h.congr_deriv
    simp only [id_eq, mul_one]
    ring
  have hp := avF.mul anz
  change Qs (aTq lambda c f) _ t at hp
  apply hp.congr_deriv
  have hcancel : Real.exp (-lambda * t) * Real.exp (lambda * t) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  dsimp only [aTq]
  calc
    -lambda * Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s) +
        Real.exp (-lambda * t) * (0 + Real.exp (lambda * t) * f t) =
      -lambda * (Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)) +
        (Real.exp (-lambda * t) * Real.exp (lambda * t)) * f t := by ring
    _ = f t - lambda * (Real.exp (-lambda * t) *
          (c + ∫ s in (0 : ℝ)..t, Real.exp (lambda * s) * f s)) := by
      rw [hcancel]
      ring
theorem r8h
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : Qq f volume 0 T)
    (hf2 : Qq (fun t => f t ^ 2) volume 0 T) :
    Qq
      (fun t => (f t - lambda * aTq lambda c f t) ^ 2) volume 0 T := by
  have hu := (i9v
    (lambda := lambda) (c := c) hf).continuousOn
  have mD : Qq
      (fun t => 2 * lambda * aTq lambda c f t * f t) volume 0 T :=
    hf.continuousOn_mul (continuousOn_const.mul hu)
  have hA : Qq
      (fun t => (lambda * aTq lambda c f t) ^ 2) volume 0 T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable
  apply ((hf2.sub mD).add hA).congr
  intro t ht
  ring
theorem r76
    {lambda c T : ℝ} {f : ℝ → ℝ}
    (hf : Qq f volume 0 T)
    (hf2 : Qq (fun t => f t ^ 2) volume 0 T) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * aTq lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * aTq lambda c f t) ^ 2) +
        lambda * aTq lambda c f T ^ 2 =
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 := by
  let u := aTq lambda c f
  have nzA : Qt u 0 T :=
    i9v hf
  have hu := nzA.continuousOn
  have hdu : Qq (fun t => f t - lambda * u t) volume 0 T :=
    hf.sub ((continuousOn_const.mul hu).intervalIntegrable)
  have hD : Qq (fun t => (f t - lambda * u t) ^ 2) volume 0 T :=
    r8h hf hf2
  have hA : Qq (fun t => (lambda * u t) ^ 2) volume 0 T :=
    ((continuousOn_const.mul hu).pow 2).intervalIntegrable
  have hR : Qq
      (fun t => 2 * lambda * u t * (f t - lambda * u t)) volume 0 T :=
    hdu.continuousOn_mul (continuousOn_const.mul hu)
  have hqAC : Qt (fun t => lambda * u t ^ 2) 0 T := by
    simpa only [pow_two] using (nzA.fun_mul nzA).const_mul lambda
  have cyx : ∀ᵐ t, t ∈ uIcc (0 : ℝ) T →
      Qs (fun s => lambda * u s ^ 2)
        (2 * lambda * u t * (f t - lambda * u t)) t := by
    filter_upwards [r75 (lambda := lambda) (c := c) hf]
      with t ht hmem
    have hd := ((ht hmem).pow 2).const_mul lambda
    change Qs (fun s => lambda * u s ^ 2) _ t at hd
    apply hd.congr_deriv
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have d4X : (∫ t in (0 : ℝ)..T, 2 * lambda * u t * (f t - lambda * u t)) =
      lambda * u T ^ 2 - lambda * u 0 ^ 2 := by
    rw [← hqAC.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [cyx] with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem)).deriv.symm
  have hsplit : (∫ t in (0 : ℝ)..T, f t ^ 2) =
      (∫ t in (0 : ℝ)..T, (f t - lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, 2 * lambda * u t * (f t - lambda * u t)) := by
    rw [← intervalIntegral.integral_add hD hA,
      ← intervalIntegral.integral_add (hD.add hA) hR]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [d4X] at hsplit
  have hzero : u 0 = c := nzx lambda c f
  rw [hzero] at hsplit
  change (∫ t in (0 : ℝ)..T, (f t - lambda * u t) ^ 2) +
      (∫ t in (0 : ℝ)..T, (lambda * u t) ^ 2) + lambda * u T ^ 2 = _
  linarith
theorem e7i
    {T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    Qq f volume 0 T ∧
      Qq (fun t => f t ^ 2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact ⟨hf.integrable (by norm_num), hf.integrable_sq⟩
theorem adZT
    {lambda c T : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) T))) :
    (∫ t in (0 : ℝ)..T, (f t - lambda * aTq lambda c f t) ^ 2) +
        (∫ t in (0 : ℝ)..T, (lambda * aTq lambda c f t) ^ 2) +
        lambda * aTq lambda c f T ^ 2 =
      (∫ t in (0 : ℝ)..T, f t ^ 2) + lambda * c ^ 2 := by
  obtain ⟨hfi, hfi2⟩ := e7i hT hf
  exact r76 hfi hfi2
end PoincareMT
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace PoincareMT.amv
variable {iota : Type*}
abbrev aeL (T : ℝ) : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
def d1D (lambda : iota → NNReal) (F : ℝ → State iota)
    (t : ℝ) (i : iota) : ℝ :=
  aTq (lambda i) 0 (fun s => F s i) t
def diZ (lambda : iota → NNReal) (F : ℝ → State iota)
    (t : ℝ) (i : iota) : ℝ :=
  (lambda i : ℝ) * d1D lambda F t i
def di0 (lambda : iota → NNReal) (F : ℝ → State iota)
    (t : ℝ) (i : iota) : ℝ :=
  F t i - diZ lambda F t i
def bsP (lambda : iota → NNReal) (F : ℝ → State iota) (t : ℝ) : State iota :=
  csh (diZ lambda F t)
def a2M (lambda : iota → NNReal) (F : ℝ → State iota) (t : ℝ) : State iota :=
  csh (di0 lambda F t)
end PoincareMT.amv
end
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
private theorem i9P {g h : l9 n → ℝ}
    (hg : Qp g) (hh : Qp h) (hc : Qc h) :
    Integrable (fun z => g z * h z) :=
  (hg.mul hh).integrable_of_hasCompactSupport hc.mul_left
private theorem r9G {g : l9 n → ℝ}
    (hg : Qp g) (hc : Qc g) : Integrable (fun z => g z ^ 2) := by
  simpa only [pow_two] using i9P hg hg hc
private theorem ad3V {g : Fin n → l9 n → ℝ}
    (hg : ∀ i, Qc (g i)) : Qc (fun z => ∑ i, g i z) := by
  rw [show (fun z => ∑ i, g i z) = ∑ i, g i by funext z; simp only [Finset.sum_apply]]
  exact HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hg i)
theorem ad3O
    {a : Fin n → Fin n → l9 n → ℝ}
    {F : Fin n → l9 n → ℝ} {u f χ : l9 n → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (ha : ∀ i j, Qh ℝ ∞ (a i j))
    (hF : ∀ i, Qh ℝ ∞ (F i)) (hu : Qh ℝ ∞ u) (hf : Qh ℝ ∞ f)
    (hχ : Qh ℝ ∞ χ) (hχc : Qc χ)
    (aZT : ∀ z ∈ tsupport χ, ∀ ξ : Euclid n,
      κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j z * ξ i * ξ j)
    (heq : ∀ z ∈ tsupport χ, ait u z -
      ∑ i, wW i (fun y => ∑ j, a i j y * wW j u y) z =
      f z + ∑ i, wW i (F i) z) :
    (κ / 2) * (∫ z, ∑ i, (χ z * wW i u z) ^ 2) ≤
      (∫ z, χ z ^ 2 * f z * u z) + (∫ z, χ z * ait χ z * u z ^ 2) -
        2 * (∫ z, ∑ i, χ z * u z * F i z * wW i χ z) +
        (1 / (2 * κ)) * (∫ z, ∑ i,
          (χ z * F i z + 2 * u z * ∑ j, wW j χ z * a j i z) ^ 2) := by
  let G : Fin n → l9 n → ℝ := fun i z => χ z * wW i u z
  let R : Fin n → l9 n → ℝ := fun i z => ∑ j, wW j χ z * a j i z
  let P : Fin n → l9 n → ℝ := fun i z => χ z * F i z + 2 * u z * R i z
  have hG (i : Fin n) : Qh ℝ ∞ (G i) := hχ.mul (aVa hu i)
  have hGc (i : Fin n) : Qc (G i) := hχc.mul_right
  have hR (i : Fin n) : Qh ℝ ∞ (R i) :=
    ContDiff.sum (fun j _ => (aVa hχ j).mul (ha j i))
  have hRc (i : Fin n) : Qc (R i) :=
    ad3V (fun j => (elr j hχc).mul_right)
  have hP (i : Fin n) : Qh ℝ ∞ (P i) :=
    (hχ.mul (hF i)).add ((contDiff_const.mul hu).mul (hR i))
  have hPc (i : Fin n) : Qc (P i) := by
    change Qc (χ * F i + (fun z => 2 * u z) * R i)
    exact hχc.mul_right.add (hRc i).mul_left
  have hGG (i : Fin n) := r9G (hG i).continuous (hGc i)
  have hPP (i : Fin n) := r9G (hP i).continuous (hPc i)
  have hPG (i : Fin n) := i9P (hP i).continuous (hG i).continuous (hGc i)
  have zQ := ad3v ha hF hu hf hχ hχc heq
  have hE : Integrable (fun z => ∑ i, ∑ j, a i j z * G i z * G j z) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      i9P ((ha i j).continuous.mul (hG i).continuous)
        (hG j).continuous (hGc j)))
  have hpoint (z : l9 n) :
      κ * (∑ i, G i z ^ 2) ≤ ∑ i, ∑ j, a i j z * G i z * G j z := by
    by_cases hz : z ∈ tsupport χ
    · simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.toLp_apply] using
        aZT z hz (WithLp.toLp 2 (fun i => G i z))
    · simp [G, image_eq_zero_of_notMem_tsupport hz]
  have hmono := integral_mono_ae
    ((integrable_finsetSum _ (fun i _ => hGG i)).const_mul κ) hE
    (Eventually.of_forall hpoint)
  rw [integral_const_mul] at hmono
  have cO9 : (fun z => ∑ i, ∑ j, a i j z * G i z * G j z) =
      (fun z => ∑ i, ∑ j, χ z ^ 2 * a i j z * wW i u z * wW j u z) := by
    funext z
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [G]
    ring
  rw [cO9, zQ] at hmono
  have aqc : |∫ z, ∑ i, P i z * G i z| ≤
      (κ / 2) * (∫ z, ∑ i, G i z ^ 2) +
        (1 / (2 * κ)) * (∫ z, ∑ i, P i z ^ 2) := by
    rw [integral_finsetSum _ (fun i _ => hPG i),
      integral_finsetSum _ (fun i _ => hGG i), integral_finsetSum _ (fun i _ => hPP i)]
    calc
      |∑ i, ∫ z, P i z * G i z| ≤ ∑ i, |∫ z, P i z * G i z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((κ / 2) * (∫ z, G i z ^ 2) +
          (1 / (2 * κ)) * (∫ z, P i z ^ 2)) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [show 4 * (κ / 2) = 2 * κ by ring] using
          ad3M                                   (show 0 < κ / 2 by positivity) (hPP i) (hGG i) (hPG i)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have hA (i : Fin n) : Integrable (fun z => χ z ^ 2 * F i z * wW i u z) := by
    convert i9P (hχ.mul (hF i)).continuous (hG i).continuous (hGc i) using 1
    funext z
    dsimp only [G]
    ring
  have hD (i j : Fin n) : Integrable (fun z =>
      χ z * u z * wW i χ z * a i j z * wW j u z) := by
    convert i9P
      ((hu.mul (aVa hχ i)).mul (ha i j)).continuous
      (hG j).continuous (hGc j) using 1
    funext z
    dsimp only [G]
    ring
  have hJ : (fun z => ∑ i, P i z * G i z) =
      (fun z => (∑ i, χ z ^ 2 * F i z * wW i u z) +
        2 * (∑ i, ∑ j, χ z * u z * wW i χ z * a i j z * wW j u z)) := by
    funext z
    simp only [P, G, add_mul, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      ring
    · simp only [R, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
  rw [hJ, integral_add (integrable_finsetSum _ (fun i _ => hA i))
    ((integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hD i j))).const_mul 2),
    integral_const_mul] at aqc
  change (κ / 2) * (∫ z, ∑ i, G i z ^ 2) ≤ _ +
    (1 / (2 * κ)) * (∫ z, ∑ i, P i z ^ 2)
  linarith [neg_le_abs ((∫ z, ∑ i, χ z ^ 2 * F i z * wW i u z) +
    2 * (∫ z, ∑ i, ∑ j, χ z * u z * wW i χ z * a i j z * wW j u z))]
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory ContinuousLinearMap
open Poincare.Analysis.Convolution
open scoped ContDiff Topology Convolution
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
local instance {n : ℕ} : (volume : Measure (l9 n)).IsAddHaarMeasure := by
  change ((volume : Measure (Euclid n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  infer_instance
theorem ad30
    {n : ℕ} {u ρ : l9 n → ℝ}
    (hu : Qp u) (huc : Qc u)
    (hρ : Qh ℝ ∞ ρ) (hρc : Qc ρ)
    (al5 : (∫ y, ρ y) = 1)
    {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (hlim : Tendsto r atTop (𝓝 0)) :
    TendstoUniformly (fun m => aBP u ρ (r m)) u atTop := by
  have b3F : UniformContinuous u := huc.uniformContinuous_of_continuous hu
  let M : ℝ := ∫ y, ‖ρ y‖
  have hM : 0 ≤ M := integral_nonneg (fun y => norm_nonneg _)
  obtain ⟨R, aja, hR⟩ := hρc.isBounded.exists_pos_norm_lt
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have gil : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff.mp b3F (ε / (2 * (M + 1))) gil
  filter_upwards [hlim.eventually_lt_const (div_pos hδ aja)] with m hm
  intro z
  have jg : Qh ℝ ∞ (aqB ρ (r m)) :=
    contDiff_const.mul (hρ.comp (contDiff_id.const_smul (r m)⁻¹))
  have hcompact : Qc (aqB ρ (r m)) :=
    (hρc.comp_homeomorph
      (Homeomorph.smul (Units.mk0 (r m)⁻¹ (inv_ne_zero (hr m).ne')))).mul_left
  have hsupport : Function.support (aqB ρ (r m)) ⊆
      Metric.ball (0 : l9 n) (r m * R) := by
    intro y hy
    have hρy : ρ ((r m)⁻¹ • y) ≠ 0 := by
      intro he
      exact hy (by simp [aqB, he])
    have hb := hR _ (subset_tsupport ρ hρy)
    have hn : ‖(r m)⁻¹ • y‖ = (r m)⁻¹ * ‖y‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (hr m)]
    rw [hn] at hb
    have hb' := mul_lt_mul_of_pos_left hb (hr m)
    simpa [mem_ball_zero_iff, ← mul_assoc, (hr m).ne'] using hb'
  have habs : (∫ y, ‖aqB ρ (r m) y‖) = M := by
    have he : (fun y => ‖aqB ρ (r m) y‖) =
        aqB (fun y => ‖ρ y‖) (r m) := by
      funext y
      simp only [aqB, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
        abs_of_pos (hr m)]
    rw [he, fAN volume _ (hr m)]
  have hd := dist_convolution_le' (μ := volume) (lsmul ℝ ℝ) gil.le
    (jg.continuous.integrable_of_hasCompactSupport hcompact) hsupport
    hu.aestronglyMeasurable (x₀ := z) (z₀ := u z)
    (fun y hy => (hmod ((Metric.mem_ball.mp hy).trans
      ((lt_div_iff₀ aja).mp hm))).le)
  simp only [lsmul_apply, smul_eq_mul, integral_mul_const,
    fAN volume ρ (hr m), al5, one_mul, habs] at hd
  have hb : (‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * M) * (ε / (2 * (M + 1))) ≤
      M * (ε / (2 * (M + 1))) := by
    apply mul_le_mul_of_nonneg_right _ gil.le
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := ℝ)) hM
  have cQ : M * (ε / (2 * (M + 1))) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
    nlinarith
  rw [dist_comm]
  simpa only [aBP, gij] using
    hd.trans_lt (hb.trans_lt cQ)
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory Filter
open Poincare.Analysis.Convolution
open scoped Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
theorem i9R
    {n : ℕ} {K U : Set (l9 n)} {ρ : l9 n → ℝ}
    (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hρc : Qc ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε → ∀ z ∈ K,
      tsupport (a44 (aqB ρ r) z) ⊆ U := by
  obtain ⟨R, aja, hR⟩ := hρc.isBounded.exists_pos_norm_le
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ / R, div_pos hδ aja, ?_⟩
  intro r hr hrδ z hz
  have hs : tsupport (a44 (aqB ρ r) z) ⊆
      {y | ‖z - y‖ ≤ r * R} := by
    apply closure_minimal _
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const)
    intro y hy
    have hρy : ρ (r⁻¹ • (z - y)) ≠ 0 := by
      intro he
      exact hy (by simp [a44, aqB, he])
    have hb := hR _ (subset_tsupport ρ hρy)
    have hn : ‖r⁻¹ • (z - y)‖ = r⁻¹ * ‖z - y‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [hn] at hb
    have hm := mul_le_mul_of_nonneg_left hb hr.le
    simpa [← mul_assoc, hr.ne'] using hm
  intro y hy
  apply hδU
  apply Metric.mem_cthickening_of_dist_le y z δ K hz
  rw [dist_eq_norm, norm_sub_rev]
  exact (hs hy).trans ((le_div_iff₀ aja).mp hrδ)
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option autoImplicit true
open Set MeasureTheory
open scoped ContDiff
namespace Poincare.Analysis.acI.aq7.Canonical
open Poincare.Analysis.acI.aq7.Interior
theorem ad34
    {n : ℕ} {U V : Set (l9 n)} (hU : IsOpen U) (hV : IsOpen V)
    {C : Coefficients n} (hC : C.bv3 U)
    {u f : l9 n → ℝ} (hu : LocallyIntegrableOn u U volume)
    (hf : LocallyIntegrableOn f U volume)
    (ayH : ∀ φ : l9 n → ℝ, Qh ℝ ∞ φ → Qc φ →
      tsupport φ ⊆ U → (∫ y, u y * C.adjoint φ y) = ∫ y, φ y * f y)
    {g : Fin n → l9 n → ℝ}
    (hg : ∀ i, LocallyIntegrableOn (g i) U volume)
    (aaj : ∀ i (ψ : l9 n → ℝ), Qh ℝ ∞ ψ →
      Qc ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * g i y) = -(∫ y in U, wW i ψ y * u y))
    {η : l9 n → ℝ} (hη : Qh ℝ ∞ η) (hηc : Qc η)
    (hs : ∀ x ∈ V, tsupport (a44 η x) ⊆ U)
    {z : l9 n} (hz : z ∈ V) :
    ait (asz η u) z -
      (∑ i : Fin n, ∑ j : Fin n, C.principal i j z *
        akD i j (asz η u) z) =
      -(∑ i : Fin n, ∑ j : Fin n,
        (C.principal i j z * asz (wW i η) (g j) z -
          asz (wW i η) (fun y => C.principal i j y * g j y) z +
          asz η (fun y => wW i (C.principal i j) y * g j y) z)) -
      (∑ i : Fin n, asz η (fun y => C.drift i y * g i y) z) -
      asz η (fun y => C.zeroth y * u y) z +
      asz η f z := by
  have heq := ad4n hU hV hC hu hf ayH
    hg aaj hη hηc hs hz
  have fO (i : Fin n) : wW i (asz η u) z =
      asz η (g i) z :=
    i9T hU hu (hg i) (aaj i) hη hηc (hs z hz)
  simp only [Coefficients.operator, fO, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at heq
  simp only [akD, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [heq]
end Poincare.Analysis.acI.aq7.Canonical
end
section
set_option autoImplicit true
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Poincare.Analysis.acI.aq7.Canonical
variable {n : ℕ}
private theorem ad3g
    {v : l9 n → ℝ} (hv : Qh ℝ ∞ v)
    (hvc : Qc v) (i j : Fin n) :
    (∫ z, ait v z * akD i j v z) = 0 := by
  have h := ad3h hv hvc i j
  have he : akD j i v = akD i j v := by
    funext z
    exact r9t v hv j i z
  rw [he] at h
  linarith
private theorem ad3i
    {A : Fin n → Fin n → ℝ} {v : l9 n → ℝ}
    (hv : Qh ℝ ∞ v) (hvc : Qc v) :
    (∫ z, ait v z * a43 A v z) = 0 := by
  have hterm (i j : Fin n) :
      Integrable (fun z => A i j * (ait v z * akD i j v z)) := by
    exact (ad3j hv hvc i j).const_mul (A i j) |>.congr
      (Eventually.of_forall (fun z => by ring))
  have he : (fun z => ait v z * a43 A v z) =
      (fun z => ∑ i, ∑ j, A i j * (ait v z * akD i j v z)) := by
    funext z
    simp only [a43, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he, integral_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
  apply Finset.sum_eq_zero
  intro i hi
  rw [integral_finsetSum Finset.univ (fun j _ => hterm i j)]
  simp_rw [integral_const_mul, ad3g hv hvc]
  simp
private theorem r9u
    {a : Fin n → Fin n → l9 n → ℝ}
    (ha : ∀ i j, Qp (a i j))
    {v : l9 n → ℝ} (hv : Qh ℝ ∞ v)
    (hvc : Qc v) :
    Integrable (fun z => (∑ i, ∑ j, a i j z * akD i j v z) ^ 2) := by
  have hc : Qp (fun z => ∑ i, ∑ j, a i j z * akD i j v z) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (ha i j).mul (dwh hv i j).continuous))
  have hs : Qc (fun z => ∑ i, ∑ j, a i j z * akD i j v z) := by
    have hs' : Qc (∑ i : Fin n, ∑ j : Fin n,
        a i j * akD i j v) :=
      HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ =>
        HasCompactSupport.finset_sum (s := Finset.univ) (fun j _ =>
          (fAM i j hvc).mul_left
            (f := a i j)))
    have he : (∑ i : Fin n, ∑ j : Fin n, a i j * akD i j v) =
        (fun z => ∑ i, ∑ j, a i j z * akD i j v z) := by
      funext z
      simp
    rw [← he]
    exact hs'
  convert (hc.mul hc).integrable_of_hasCompactSupport
    (μ := (volume : Measure (l9 n))) hs.mul_right using 1
  ext z
  simp only [pow_two, Pi.mul_apply]
private theorem ad3k
    {v : l9 n → ℝ} {z : l9 n} (hz : z ∉ tsupport v)
    (i j : Fin n) : akD i j v z = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  apply hz
  exact ((tsupport_fderiv_apply_subset ℝ (ajA i)).trans
    (tsupport_fderiv_apply_subset ℝ (ajA j))) h
private theorem ad3l
    {A : Fin n → Fin n → ℝ} {a : Fin n → Fin n → l9 n → ℝ}
    {v : l9 n → ℝ} {ε : ℝ}
    (aE5 : ∀ z ∈ tsupport v, (∑ i, ∑ j, (a i j z - A i j) ^ 2) ≤ ε ^ 2)
    (z : l9 n) :
    (∑ i, ∑ j, (a i j z - A i j) * akD i j v z) ^ 2 ≤
      ε ^ 2 * (∑ i, ∑ j, (akD i j v z) ^ 2) := by
  by_cases hz : z ∈ tsupport v
  · have hCS := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin n × Fin n))
      (fun p => a p.1 p.2 z - A p.1 p.2)
      (fun p => akD p.1 p.2 v z)
    simp only [Fintype.sum_prod_type] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_right (aE5 z hz)
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))))
  · simp only [ad3k hz, mul_zero, Finset.sum_const_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, le_refl]
theorem ad3m
    {A : Fin n → Fin n → ℝ} {a : Fin n → Fin n → l9 n → ℝ}
    {κ ε : ℝ} (hκ : 0 < κ) (_hsmall : 2 * ε ^ 2 < κ ^ 2)
    (aZT : ∀ ξ : Euclid n, κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j)
    (ha : ∀ i j, Qp (a i j))
    {v : l9 n → ℝ} (hv : Qh ℝ ∞ v) (hvc : Qc v)
    (aE5 : ∀ z ∈ tsupport v, (∑ i, ∑ j, (a i j z - A i j) ^ 2) ≤ ε ^ 2) :
    (∫ z, (ait v z) ^ 2) + (κ ^ 2 - 2 * ε ^ 2) *
        (∫ z, ∑ i, ∑ j, (akD i j v z) ^ 2) ≤
      2 * (∫ z, (ait v z - ∑ i, ∑ j, a i j z * akD i j v z) ^ 2) := by
  let R : l9 n → ℝ := fun z =>
    ait v z - ∑ i, ∑ j, a i j z * akD i j v z
  let E : l9 n → ℝ := fun z =>
    ∑ i, ∑ j, (a i j z - A i j) * akD i j v z
  let H : l9 n → ℝ := fun z => ∑ i, ∑ j, (akD i j v z) ^ 2
  have hE : Integrable (fun z => E z ^ 2) :=
    r9u (fun i j => (ha i j).sub continuous_const) hv hvc
  have hH : Integrable H := integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => i9K hv hvc i j))
  have hP := r9u ha hv hvc
  have hT := nAb hv hvc
  have hR : Integrable (fun z => R z ^ 2) := by
    apply ((hT.const_mul 2).add (hP.const_mul 2)).mono_nonneg
    · exact (((dwj hv).continuous.sub
        (continuous_finsetSum _ (fun i _ => continuous_finsetSum _
          (fun j _ => (ha i j).mul (dwh hv i j).continuous)))).pow 2).aestronglyMeasurable
    · exact Eventually.of_forall (fun z => sq_nonneg _)
    · filter_upwards [] with z
      dsimp [R]
      nlinarith [sq_nonneg (ait v z + ∑ i, ∑ j, a i j z * akD i j v z)]
  have heq : (fun z => R z + E z) =
      (fun z => ait v z - a43 A v z) := by
    funext z
    simp only [R, E, a43, sub_mul, Finset.sum_sub_distrib]
    ring
  have hRE : Integrable (fun z => (R z + E z) ^ 2) := by
    simp_rw [congrFun heq]
    have hPA := nz5 (A := A) hv hvc
    apply ((hT.const_mul 2).add (hPA.const_mul 2)).mono_nonneg
    · exact (((dwj hv).sub (g3u hv)).pow 2).continuous.aestronglyMeasurable
    · exact Eventually.of_forall (fun z => sq_nonneg _)
    · filter_upwards [] with z
      dsimp
      nlinarith [sq_nonneg (ait v z + a43 A v z)]
  have hbound : (∫ z, E z ^ 2) ≤ ε ^ 2 * (∫ z, H z) := by
    calc
      (∫ z, E z ^ 2) ≤ ∫ z, ε ^ 2 * H z :=
        integral_mono_ae hE (hH.const_mul _) (Eventually.of_forall (ad3l aE5))
      _ = ε ^ 2 * (∫ z, H z) := integral_const_mul _ _
  have hsplit := ad3n hR hE hRE
  simp_rw [congrFun heq] at hsplit
  have fOB := ad3o hv hvc
    (ad3i hv hvc) (ad26 hv hvc hκ.le aZT)
  change (∫ z, (ait v z) ^ 2) + (κ ^ 2 - 2 * ε ^ 2) * (∫ z, H z) ≤
    2 * (∫ z, R z ^ 2)
  change (∫ z, (ait v z) ^ 2) + κ ^ 2 * (∫ z, H z) ≤ _ at fOB
  linarith
end Poincare.Analysis.acI.aq7.Canonical
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private def aZK (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * x 0 - 1)
private theorem d6E (n : ℕ) :
    Qh ℝ (⊤ : ℕ∞) (aZK (d := d) n) := by
  have hp : Qh ℝ (⊤ : ℕ∞) (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).contDiff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul hp).sub contDiff_const)
private theorem jvW (n : ℕ) (x : E) : ‖aZK n x‖ ≤ 1 := by
  rw [aZK, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _
private theorem jvZ (n : ℕ) :
    tsupport (aZK (d := d) n) ⊆ acT d := by
  have hs : tsupport (aZK (d := d) n) ⊆
      {x : E | 1 ≤ ((n : ℝ) + 1) * x 0} := by
    apply closure_minimal ?_
      (isClosed_le continuous_const
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))
    intro x hx
    change 1 ≤ ((n : ℝ) + 1) * x 0
    have hn : ¬ ((n : ℝ) + 1) * x 0 - 1 ≤ 0 := by
      intro h
      exact hx (Real.smoothTransition.zero_of_nonpos h)
    linarith
  intro x hx
  have hx' := hs hx
  change 1 ≤ ((n : ℝ) + 1) * x 0 at hx'
  change 0 < x 0
  by_contra! h
  have hmul := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) h
  linarith
private theorem jvY (n : ℕ) (k : Fin d) (hk : k ≠ 0) (x : E) :
    fderiv ℝ (aZK n) x (EuclideanSpace.single k 1) = 0 := by
  have hi := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).hasFDerivAt
    (x := x)).const_mul ((n : ℝ) + 1)).sub_const 1
  have ho := (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable_one
  have hc := (ho (((n : ℝ) + 1) * x 0 - 1)).hasFDerivAt.comp x hi
  change HasFDerivAt (aZK (d := d) n) _ x at hc
  have h := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hc.fderiv
  simpa [ContinuousLinearMap.comp_apply, hk.symm] using h
private theorem jvX {x : E} (hx : x ∈ acT d) :
    Tendsto (fun n => aZK n x) atTop (𝓝 1) := by
  change 0 < x 0 at hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x 0)
  have hN' : 2 < (N : ℝ) * x 0 := (div_lt_iff₀ hx).mp hN
  have heq : ∀ᶠ n : ℕ in atTop, aZK n x = 1 := by
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    apply Real.smoothTransition.one_of_one_le
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact tendsto_const_nhds.congr' (heq.mono fun _ hn => hn.symm)
private theorem sfG {f : E → ℝ}
    (hf : Integrable f (volume.restrict (acT d))) :
    Tendsto (fun n => ∫ x in acT d, aZK n x * f x) atTop
      (𝓝 (∫ x in acT d, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
  · intro n
    exact ((d6E n).continuous.aestronglyMeasurable.restrict).mul
      hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (jvW n x) (norm_nonneg _)).trans_eq
        (one_mul _)
  · filter_upwards [ae_restrict_mem ayw.measurableSet] with x hx
    simpa using (jvX hx).mul_const (f x)
theorem aewJ
    {w g : E → ℝ} (k : Fin d) (hk : k ≠ 0)
    (hw : MemLp w 2 (volume.restrict (acT d)))
    (hg : MemLp g 2 (volume.restrict (acT d)))
    (aaj : Weak.aaK k g w (acT d)) :
    Weak.aaK k ((acT d).indicator g)
      ((acT d).indicator w) Set.univ := by
  intro φ hφ hc _
  let dφ : E → ℝ := fun x => fderiv ℝ φ x (EuclideanSpace.single k 1)
  have a6j : Qp dφ :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have m3E : Qc dφ := hc.fderiv_apply (𝕜 := ℝ) _
  have hdmem : MemLp dφ 2 (volume.restrict (acT d)) :=
    (a6j.memLp_of_hasCompactSupport m3E).restrict _
  have eXq : MemLp φ 2 (volume.restrict (acT d)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict _
  have hleft := sfG (hw.integrable_mul hdmem)
  have hright := sfG (hg.integrable_mul eXq)
  have heq (n : ℕ) :
      (∫ x in acT d, aZK n x * (w x * dφ x)) =
        -(∫ x in acT d, aZK n x * (g x * φ x)) := by
    have hprod (x : E) :
        fderiv ℝ (fun y => aZK n y * φ y) x (EuclideanSpace.single k 1) =
          aZK n x * dφ x := by
      have hd := (((d6E n).differentiable (by simp) x).hasFDerivAt.mul
        ((hφ.differentiable (by simp) x).hasFDerivAt)).fderiv
      have h := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single k 1)) hd
      simpa [dφ, Pi.mul_def, jvY n k hk x] using h
    have ht := aaj (fun x => aZK n x * φ x)
      ((d6E n).mul hφ) hc.mul_left
      (tsupport_mul_subset_left.trans (jvZ n))
    calc
      _ = ∫ x in acT d,
          w x * fderiv ℝ (fun y => aZK n y * φ y) x
            (EuclideanSpace.single k 1) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only
          rw [hprod]
          ring
      _ = _ := ht
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by ring
  have abE : (∫ x in acT d, w x * dφ x) =
      -(∫ x in acT d, g x * φ x) :=
    tendsto_nhds_unique hleft
      (hright.neg.congr' (Eventually.of_forall fun n => (heq n).symm))
  simp only [Measure.restrict_univ]
  have hi (f q : E → ℝ) :
      (∫ x, (acT d).indicator f x * q x) = ∫ x in acT d, f x * q x := by
    rw [← integral_indicator ayw.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ acT d <;> simp [hx]
  rw [hi w dφ, hi g φ]
  exact abE
end Poincare.Analysis.Sobolev.aPG
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.Analysis.Sobolev.eM0
open aPG
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
def aZK (n : ℕ) (x : E) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * x 0 - 1)
theorem d6E (n : ℕ) :
    Qh ℝ (⊤ : ℕ∞) (aZK (d := d) n) := by
  have hp : Qh ℝ (⊤ : ℕ∞) (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).contDiff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul hp).sub contDiff_const)
theorem jvW (n : ℕ) (x : E) : ‖aZK n x‖ ≤ 1 := by
  rw [aZK, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _
theorem jvZ (n : ℕ) :
    tsupport (aZK (d := d) n) ⊆ acT d := by
  have hs : tsupport (aZK (d := d) n) ⊆
      {x : E | 1 ≤ ((n : ℝ) + 1) * x 0} := by
    apply closure_minimal ?_
      (isClosed_le continuous_const
        (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))
    intro x hx
    change 1 ≤ ((n : ℝ) + 1) * x 0
    have hn : ¬ ((n : ℝ) + 1) * x 0 - 1 ≤ 0 := by
      intro h
      exact hx (Real.smoothTransition.zero_of_nonpos h)
    linarith
  intro x hx
  have hx' := hs hx
  change 1 ≤ ((n : ℝ) + 1) * x 0 at hx'
  change 0 < x 0
  by_contra! h
  have hmul := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) h
  linarith
theorem nFS (n : ℕ) (x : E) :
    fderiv ℝ (aZK n) x =
      deriv Real.smoothTransition (((n : ℝ) + 1) * x 0 - 1) •
        (((n : ℝ) + 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)) := by
  have hi := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).hasFDerivAt
    (x := x)).const_mul ((n : ℝ) + 1)).sub_const 1
  have ho := (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable_one
  exact ((ho _).hasDerivAt.comp_hasFDerivAt x hi).fderiv
theorem jvY (n : ℕ) (k : Fin d) (hk : k ≠ 0) (x : E) :
    fderiv ℝ (aZK n) x (EuclideanSpace.single k 1) = 0 := by
  simp [nFS, hk.symm]
theorem aewP (n : ℕ) (x : E) :
    fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1) =
      deriv Real.smoothTransition (((n : ℝ) + 1) * x 0 - 1) * ((n : ℝ) + 1) := by
  simp [nFS]
theorem aewQ {x : E} (hx : x ∈ acT d) :
    ∀ᶠ n : ℕ in atTop, aZK n x = 1 := by
  change 0 < x 0 at hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x 0)
  have hN' : 2 < (N : ℝ) * x 0 := (div_lt_iff₀ hx).mp hN
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  apply Real.smoothTransition.one_of_one_le
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith
theorem jvX {x : E} (hx : x ∈ acT d) :
    Tendsto (fun n => aZK n x) atTop (𝓝 1) := by
  exact tendsto_const_nhds.congr'
    ((aewQ hx).mono fun _ hn => hn.symm)
private theorem aewR {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hs] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  simpa using h.deriv_eq
private theorem sfN {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hs] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  simpa using h.deriv_eq
private theorem aewS :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ C := by
  have hs : tsupport (deriv Real.smoothTransition) ⊆ Icc (0 : ℝ) 1 := by
    apply closure_minimal ?_ isClosed_Icc
    intro s hs
    constructor
    · by_contra! h
      exact hs (aewR h)
    · by_contra! h
      exact hs (sfN h)
  have hc : Qc (deriv Real.smoothTransition) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hcont : Qp (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv_one
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
theorem k95 (n : ℕ) (x : E)
    (hx : 2 < ((n : ℝ) + 1) * x 0) : fderiv ℝ (aZK n) x = 0 := by
  rw [nFS,
    sfN (by linarith), zero_smul]
theorem aewT {x : E} (hx : x ∈ acT d) :
    ∀ᶠ n : ℕ in atTop, fderiv ℝ (aZK n) x = 0 := by
  change 0 < x 0 at hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x 0)
  have hN' : 2 < (N : ℝ) * x 0 := (div_lt_iff₀ hx).mp hN
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  apply k95
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith
theorem oAf :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E), 0 ≤ x 0 →
      x 0 * ‖fderiv ℝ (aZK n) x (EuclideanSpace.single 0 1)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := aewS
  refine ⟨2 * C, mul_nonneg (by norm_num) hC0, ?_⟩
  intro n x hx
  by_cases cQ : ((n : ℝ) + 1) * x 0 ≤ 2
  · rw [aewP, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    calc
      _ = (((n : ℝ) + 1) * x 0) *
          ‖deriv Real.smoothTransition (((n : ℝ) + 1) * x 0 - 1)‖ := by ring
      _ ≤ (((n : ℝ) + 1) * x 0) * C :=
        mul_le_mul_of_nonneg_left (hC _) (mul_nonneg (by positivity) hx)
      _ ≤ 2 * C := mul_le_mul_of_nonneg_right cQ hC0
  · rw [k95 n x (lt_of_not_ge cQ)]
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC0
end Poincare.Analysis.Sobolev.eM0
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Poincare.Analysis.Sobolev.aPG
open Weak dM7 aOi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem sfs {F : Type*} [Qg F]
    {a : E → F} (ha : Qp a) (hc : Qc a) :
    ∃ C ≥ 0, ∀ x, ‖a x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩
private theorem nFF {X : Type*} [Qy X]
    {μ : Measure X} {a : X → ℝ} {C : ℝ} (hC : ∀ x, ‖a x‖ ≤ C)
    {v : ℕ → X → ℝ} (hv : Tendsto (fun j => eLpNorm (v j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => a x * v j x) 2 μ) atTop (𝓝 0) := by
  have hb (j : ℕ) : eLpNorm (fun x => a x * v j x) 2 μ ≤
      ENNReal.ofReal C * eLpNorm (v j) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ => bot_le) hb
  simpa using ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)
omit [NeZero d] in
private theorem sft {O W : Set E} {v : ℕ → E → ℝ}
    (hv : Tendsto (fun j => eLpNorm (v j) 2 (volume.restrict O)) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (v j) 2 (volume.restrict (W ∩ O))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => bot_le)
  intro j
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_right)
omit [NeZero d] in
theorem aewf
    {O W : Set E} (hO : IsOpen O) (hW : IsOpen W) {u χ : E → ℝ}
    (hu : aLR 2 u O)
    (hχ : Qh ℝ (⊤ : ℕ∞) χ) (hc : Qc χ)
    (hs : tsupport χ ⊆ W) :
    aLR 2 (fun x => χ x * u x) (W ∩ O) := by
  rcases hu with ⟨_, w, φ, hφ, hφc, hφs, hv, hd⟩
  obtain ⟨C₀, hC₀, hCχ⟩ := sfs hχ.continuous hc
  obtain ⟨C₁, hC₁, kC5⟩ := sfs
    (hχ.continuous_fderiv (by simp)) (hc.fderiv ℝ)
  let w' := w.dmD (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO hχ hC₀ hC₁
    (by simpa only [Real.norm_eq_abs] using hCχ) kC5
  let w'' := w'.restrict (hW.inter hO) inter_subset_right
  refine ⟨w''.aDZ, w'', fun j x => χ x * φ j x, fun j => hχ.mul (hφ j),
    fun j => (hφc j).mul_left, ?_, ?_, ?_⟩
  · intro j x hx
    exact ⟨hs (tsupport_mul_subset_left hx), hφs j (tsupport_mul_subset_right hx)⟩
  · apply sft
    have hlim := nFF hCχ hv
    convert hlim using 1
    ext j
    congr 1
    funext x
    ring
  · intro i
    apply sft
    let a : E → ℝ := fun x => fderiv ℝ χ x (EuclideanSpace.single i 1)
    have hCa (x : E) : ‖a x‖ ≤ C₁ := by
      have hop : ‖a x‖ ≤ ‖fderiv ℝ χ x‖ := by
        simpa [a] using (fderiv ℝ χ x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      exact hop.trans (kC5 x)
    have ha : Continuous a := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    have nFG := nFF hCχ (hd i)
    have ipp := nFF hCa hv
    have hb (j : ℕ) : eLpNorm
        (fun x => fderiv ℝ (fun y => χ y * φ j y) x (EuclideanSpace.single i 1) -
          w''.ak8 x i) 2 (volume.restrict O) ≤
        eLpNorm (fun x => χ x *
          (fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - w.ak8 x i)) 2 (volume.restrict O) +
        eLpNorm (fun x => a x * (φ j x - u x)) 2 (volume.restrict O) := by
      have heq : (fun x => fderiv ℝ (fun y => χ y * φ j y) x (EuclideanSpace.single i 1) -
          w''.ak8 x i) = fun x =>
          χ x * (fderiv ℝ (φ j) x (EuclideanSpace.single i 1) - w.ak8 x i) +
            a x * (φ j x - u x) := by
        funext x
        have hmul : fderiv ℝ (fun y => χ y * φ j y) x =
            χ x • fderiv ℝ (φ j) x + φ j x • fderiv ℝ χ x := by
          convert! fderiv_mul (hχ.differentiable (by simp) x)
            ((hφ j).differentiable (by simp) x) using 1
        rw [hmul]
        simp [w'', w', aLN.restrict, aLN.dmD, a]
        ring
      rw [heq]
      apply eLpNorm_add_le _ _ (by norm_num)
      · exact hχ.continuous.aestronglyMeasurable.mul
          ((((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
            (w.aJC i).aestronglyMeasurable)
      · exact ha.aestronglyMeasurable.mul
          ((hφ j).continuous.aestronglyMeasurable.sub w.memLp.aestronglyMeasurable)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ => bot_le) hb
    simpa using nFG.add ipp
omit [NeZero d] in
theorem aewg
    {O W : Set E} (hO : IsOpen O) (hW : IsOpen W) {u : E → ℝ}
    (hu : aLR 2 u O) (hc : Qc u) (hs : tsupport u ⊆ W) :
    aLR 2 u (W ∩ O) := by
  obtain ⟨χ, hχ, hχc, _, awy, hχs⟩ :=
    apg.bzR hc.isCompact hW hs
  have hm := aewf hO hW hu hχ hχc hχs
  convert hm using 1
  funext x
  by_cases hx : x ∈ tsupport u
  · rw [awy x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
theorem aewh
    {W : Set E} (hW : IsOpen W) {u η : E → ℝ}
    (hu : aLR 2 u (acT d))
    (hη : Qh ℝ (⊤ : ℕ∞) η) (hc : Qc η)
    (k : Fin d) (hk : k ≠ 0) (h : ℝ)
    (hthick : Metric.cthickening |h| (tsupport η) ⊆ W) :
    aLR 2 (bsE k h η u) (W ∩ acT d) := by
  apply aewg ayw hW
    (aewi hu hη hc k hk h)
    (ji3 k h hc u)
  exact (beM.giC η u k h).trans hthick
end Poincare.Analysis.Sobolev.aPG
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
private theorem jbD {O : Set E} (hO : IsOpen O) (k : ℕ)
    {ι : Type*} (s : Finset ι) {v : ι → E → ℝ}
    (hv : ∀ i ∈ s, ac4 k 2 (v i) O) :
    ac4 k 2 (fun x => ∑ i ∈ s, v i x) O := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nEm (d := d) (k := k) (by norm_num) hO)
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      ac4.add (by norm_num) hO (hv a (Finset.mem_insert_self a s))
        (ih (fun i hi => hv i (Finset.mem_insert_of_mem hi)))
private theorem nFV {O : Set E} {v : Fin d → Fin d → E → ℝ}
    (hv : ∀ i j, Integrable (v i j) (volume.restrict O)) :
    (∫ x in O, ∑ i, ∑ j, v i j x) = ∑ i, ∑ j, ∫ x in O, v i j x := by
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hv i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hv i j)
private theorem jbF {W O : Set E} (hW : IsOpen W) {v : E → ℝ}
    (hv : ∀ x, x ∉ W → v x = 0) :
    (∫ x in W ∩ O, v x) = ∫ x in O, v x := by
  rw [← Measure.restrict_restrict hW.measurableSet]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hv
theorem k8x
    (k : ℕ) {O W : Set E} (hO : IsOpen O) (hW : IsOpen W)
    (a : E → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, Qh ℝ ∞ (fun x => a x i j))
    {u f χ : E → ℝ} (hu : ac4 (k + 1) 2 u (W ∩ O))
    (hf : ac4 k 2 f (W ∩ O))
    (hχ : Qh ℝ ∞ χ) (hc : Qc χ) (hs : tsupport χ ⊆ W)
    (heq : ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ W ∩ O →
      (∫ x in W ∩ O, ∑ i, ∑ j, a x i j * afg 2 j u (W ∩ O) x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in W ∩ O, f x * φ x) :
    let p := fun j => afg 2 j u (W ∩ O)
    let F := fun x => χ x * f x - ∑ i, ∑ j,
      (fderiv ℝ (fun y => a y i j * fderiv ℝ χ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) * u x +
        a x i j * fderiv ℝ χ x (EuclideanSpace.single j 1) * p i x +
        a x i j * p j x * fderiv ℝ χ x (EuclideanSpace.single i 1))
    ac4 k 2 F O ∧
      ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ O →
        (∫ x in O, ∑ i, ∑ j, a x i j *
          afg 2 j (fun y => χ y * u y) O x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, F x * φ x := by
  classical
  let p (j : Fin d) := afg 2 j u (W ∩ O)
  let Dχ (j : Fin d) (x : E) := fderiv ℝ χ x (EuclideanSpace.single j 1)
  have hp (j : Fin d) : ac4 k 2 (p j) (W ∩ O) := hu.bO8 j
  have hw (j : Fin d) : aaK j (p j) u (W ∩ O) :=
    aMo hu.aDZ j
  have hDχ (j : Fin d) : Qh ℝ ∞ (Dχ j) :=
    (hχ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have nFW (j : Fin d) : Qc (Dχ j) := hc.fderiv_apply ℝ _
  have kDb (j : Fin d) : tsupport (Dχ j) ⊆ W := (tsupport_fderiv_apply_subset ℝ _).trans hs
  let b (i j : Fin d) (x : E) := a x i j * Dχ j x
  have hb (i j : Fin d) : Qh ℝ ∞ (b i j) := (ha i j).mul (hDχ j)
  have hbc (i j : Fin d) : Qc (b i j) := (nFW j).mul_left
  have hbs (i j : Fin d) : tsupport (b i j) ⊆ W := tsupport_mul_subset_right.trans (kDb j)
  let Db (i j : Fin d) (x : E) := fderiv ℝ (b i j) x (EuclideanSpace.single i 1)
  have hDb (i j : Fin d) : Qh ℝ ∞ (Db i j) :=
    ((hb i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hDbc (i j : Fin d) : Qc (Db i j) := (hbc i j).fderiv_apply ℝ _
  have hDbs (i j : Fin d) : tsupport (Db i j) ⊆ W :=
    (tsupport_fderiv_apply_subset ℝ _).trans (hbs i j)
  let S (i j : Fin d) (x : E) := Db i j x * u x + b i j x * p i x
  let T (i j : Fin d) (x : E) := a x i j * p j x * Dχ i x
  have hS (i j : Fin d) : ac4 k 2 (S i j) O :=
    ac4.add (by norm_num) hO
      (cfe k hO hW hu.le_succ (hDb i j) (hDbc i j) (hDbs i j))
      (cfe k hO hW (hp i) (hb i j) (hbc i j) (hbs i j))
  have hT (i j : Fin d) : ac4 k 2 (T i j) O := by
    have hm := cfe k hO hW (hp j)
      ((ha i j).mul (hDχ i)) (nFW i).mul_left (tsupport_mul_subset_right.trans (kDb i))
    convert hm using 1
    funext x
    dsimp only [T]
    ring
  have hST (i j : Fin d) := ac4.add (by norm_num : (1 : ℝ≥0∞) ≤ 2) hO (hS i j) (hT i j)
  have hsum : ac4 k 2 (fun x => ∑ i, ∑ j, (S i j x + T i j x)) O :=
    jbD hO k _ (fun i _ => jbD hO k _ (fun j _ => hST i j))
  have hχf := cfe k hO hW hf hχ hc hs
  refine ⟨ac4.sub (by norm_num) hO hχf hsum, ?_⟩
  intro φ hφ hφc hφs
  let Dφ (i : Fin d) (x : E) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have bgL : MemLp φ 2 (volume.restrict O) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict O
  have fBh (i : Fin d) : MemLp (Dφ i) 2 (volume.restrict O) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ _)).restrict O
  let c (i j : Fin d) (x : E) := a x i j * χ x
  have kDc (i j : Fin d) : MemLp (fun x => c i j x * p j x) 2 (volume.restrict O) :=
    cfe 0 hO hW (hp j).memLp
      ((ha i j).mul hχ) hc.mul_left (tsupport_mul_subset_right.trans hs)
  have hbu (i j : Fin d) : MemLp (fun x => b i j x * u x) 2 (volume.restrict O) :=
    cfe 0 hO hW hu.memLp (hb i j) (hbc i j) (hbs i j)
  have nFa (i j : Fin d) : (∫ x in O, b i j x * u x * Dφ i x) =
      -(∫ x in O, S i j x * φ x) := by
    have ht := nFT hW i hu.memLp
      (hp i).memLp (hw i) (hb i j) (hbc i j) (hbs i j) φ hφ hφc hφs
    convert ht using 1
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only [S, Db]; ring
  have bsI (x : E) (hx : x ∉ W) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
  have nFU (i : Fin d) (x : E) (hx : x ∉ W) : Dχ i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun ht => hx (kDb i ht))
  have hmain := heq (fun x => χ x * φ x) (hχ.mul hφ) hc.mul_right
    (fun x hx => ⟨hs (tsupport_mul_subset_left hx), hφs (tsupport_mul_subset_right hx)⟩)
  have aexh : (∫ x in W ∩ O, ∑ i, ∑ j, a x i j * p j x *
      fderiv ℝ (fun y => χ y * φ y) x (EuclideanSpace.single i 1)) =
      ∫ x in O, ∑ i, ∑ j, (c i j x * p j x * Dφ i x + T i j x * φ x) := by
    calc
      _ = ∫ x in W ∩ O, ∑ i, ∑ j, (c i j x * p j x * Dφ i x + T i j x * φ x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by
            rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
            simp only [add_apply, smul_apply, smul_eq_mul]
            dsimp only [c, T, Dχ, Dφ]
            ring
      _ = _ := jbF hW fun x hx => by simp [c, T, bsI x hx, nFU _ x hx]
  have aexi : (∫ x in W ∩ O, f x * (χ x * φ x)) = ∫ x in O, χ x * f x * φ x := by
    calc
      _ = ∫ x in W ∩ O, χ x * f x * φ x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by ring
      _ = _ := jbF hW fun x hx => by simp [bsI x hx]
  change (∫ x in W ∩ O, ∑ i, ∑ j, a x i j * p j x *
    fderiv ℝ (fun y => χ y * φ y) x (EuclideanSpace.single i 1)) = _ at hmain
  rw [aexh, aexi] at hmain
  have aexj : (∫ x in O, ∑ i, ∑ j, (c i j x * p j x * Dφ i x + T i j x * φ x)) =
      (∑ i, ∑ j, ∫ x in O, c i j x * p j x * Dφ i x) +
        ∑ i, ∑ j, ∫ x in O, T i j x * φ x := by
    rw [nFV (v := fun i j x => c i j x * p j x * Dφ i x + T i j x * φ x)
      (fun i j => ((kDc i j).integrable_mul (fBh i)).add
      ((hT i j).memLp.integrable_mul bgL))]
    have hadd (i j : Fin d) :
        (∫ x in O, c i j x * p j x * Dφ i x + T i j x * φ x) =
        (∫ x in O, c i j x * p j x * Dφ i x) + ∫ x in O, T i j x * φ x := by
      simpa only [Pi.mul_apply] using integral_add ((kDc i j).integrable_mul (fBh i))
        ((hT i j).memLp.integrable_mul bgL)
    simp_rw [hadd, Finset.sum_add_distrib]
  rw [aexj] at hmain
  have hχu := cfe (k + 1) hO hW hu hχ hc hs
  have aOl (j : Fin d) : afg 2 j (fun x => χ x * u x) O =ᵐ[volume.restrict O]
      fun x => χ x * p j x + Dχ j x * u x := by
    have hpχ := cfe 0 hO hW (hp j).memLp hχ hc hs
    have huDχ := cfe 0 hO hW hu.memLp
      (hDχ j) (nFW j) (kDb j)
    exact aaK.ae_eq hO
      (aMo hχu.aDZ j)
      (nFT hW j hu.memLp (hp j).memLp (hw j) hχ hc hs)
      ((aXW hχu.aDZ j).locallyIntegrable (by norm_num))
      ((hpχ.memLp.add huDχ.memLp).locallyIntegrable (by norm_num))
  have hnew : (∫ x in O, ∑ i, ∑ j, a x i j *
      afg 2 j (fun y => χ y * u y) O x * Dφ i x) =
      (∑ i, ∑ j, ∫ x in O, c i j x * p j x * Dφ i x) -
        ∑ i, ∑ j, ∫ x in O, S i j x * φ x := by
    calc
      _ = ∫ x in O, ∑ i, ∑ j, (c i j x * p j x * Dφ i x + b i j x * u x * Dφ i x) := by
        apply integral_congr_ae
        filter_upwards [eventually_all.mpr aOl] with x hx
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hx j]
        dsimp only [c, b]
        ring
      _ = ∑ i, ∑ j, ((∫ x in O, c i j x * p j x * Dφ i x) +
          ∫ x in O, b i j x * u x * Dφ i x) := by
        rw [nFV (v := fun i j x => c i j x * p j x * Dφ i x + b i j x * u x * Dφ i x)
          (fun i j => ((kDc i j).integrable_mul (fBh i)).add
          ((hbu i j).integrable_mul (fBh i)))]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact integral_add ((kDc i j).integrable_mul (fBh i)) ((hbu i j).integrable_mul (fBh i))
      _ = _ := by simp_rw [nFa, Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  have hsource : (∫ x in O, (χ x * f x - ∑ i, ∑ j, (S i j x + T i j x)) * φ x) =
      (∫ x in O, χ x * f x * φ x) -
        ((∑ i, ∑ j, ∫ x in O, S i j x * φ x) + ∑ i, ∑ j, ∫ x in O, T i j x * φ x) := by
    simp_rw [sub_mul]
    have ht := integral_sub (hχf.memLp.integrable_mul bgL) (hsum.memLp.integrable_mul bgL)
    simp only [Pi.mul_apply] at ht
    rw [ht]
    congr 1
    simp_rw [Finset.sum_mul, add_mul]
    rw [nFV (v := fun i j x => S i j x * φ x + T i j x * φ x)
      (fun i j => ((hS i j).memLp.integrable_mul bgL).add
      ((hT i j).memLp.integrable_mul bgL))]
    have hadd (i j : Fin d) : (∫ x in O, S i j x * φ x + T i j x * φ x) =
        (∫ x in O, S i j x * φ x) + ∫ x in O, T i j x * φ x := by
      simpa only [Pi.mul_apply] using integral_add ((hS i j).memLp.integrable_mul bgL)
        ((hT i j).memLp.integrable_mul bgL)
    simp_rw [hadd, Finset.sum_add_distrib]
  change (∫ x in O, ∑ i, ∑ j, a x i j *
    afg 2 j (fun y => χ y * u y) O x * Dφ i x) =
    ∫ x in O, (χ x * f x - ∑ i, ∑ j, (S i j x + T i j x)) * φ x
  rw [hnew, hsource]
  linarith
end Poincare.Analysis.Sobolev.b9A
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace Poincare.Analysis.Sobolev.dN9
open Weak Poincare.Analysis.Sobolev.Euclidean aOi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aeww
    (B : apg d univ)
    {O : Set E} (hO : IsOpen O) (hOc : Qm (closure O))
    {u f : E → ℝ} (hu : ac4 2 2 u O) (hf : awB 2 f O)
    (aks : ∀ k : Fin d, k ≠ 0 → ac4 2 2 (afg 2 k u O) O)
    (heq : ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, B.a x i j * afg 2 j u O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ac4 3 2 u O := by
  let p (i : Fin d) := afg 2 i u O
  have hp (i : Fin d) : awB 2 (p i) O := (hu.bO8 i).aDZ
  have hw (i : Fin d) : aaK i (p i) u O :=
    aMo hu.aDZ i
  let q (i : Fin d) := afg 2 i (p 0) O
  have hq (i : Fin d) : MemLp (q i) 2 (volume.restrict O) :=
    aXW (hp 0) i
  have hwq (i : Fin d) : aaK i (q i) (p 0) O :=
    aMo (hp 0) i
  obtain ⟨F, hF, hFeq⟩ := aPG.aewe
    hO hOc B.a B.bxB hu hf heq 0
  have aewx (k : Fin d) (hk : k ≠ 0) (i : Fin d) :
      ∃ r, MemLp r 2 (volume.restrict O) ∧ aaK k r (q i) O := by
    let v := afg 2 0 (p k) O
    have hv : awB 2 v O := ((aks k hk).bO8 0).aDZ
    have hwv : aaK k v (p 0) O :=
      aPG.ern k 0 (hw k) (hw 0)
        (aMo (hp k) 0)
    refine ⟨afg 2 i v O, aXW hv i, ?_⟩
    exact aPG.ern k i hwv (hwq i)
      (aMo hv i)
  have hp0 : ac4 2 2 (p 0) O :=
    hE5 B hO hOc (hp 0).1 hF hq hwq aewx hFeq
  refine ⟨hu.aDZ, fun i => ?_⟩
  by_cases hi : i = 0
  · simpa only [hi] using hp0
  · exact aks i hi
end Poincare.Analysis.Sobolev.dN9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace Poincare.Analysis.Sobolev.dN9
open Weak aOi Poincare.Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem jbD {O : Set E} (hO : IsOpen O) (k : ℕ)
    {ι : Type*} (s : Finset ι) {v : ι → E → ℝ}
    (hv : ∀ i ∈ s, ac4 k 2 (v i) O) :
    ac4 k 2 (fun x => ∑ i ∈ s, v i x) O := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nEm (d := d) (k := k) (by norm_num) hO)
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      ac4.add (by norm_num) hO (hv a (Finset.mem_insert_self a s))
        (ih (fun i hi => hv i (Finset.mem_insert_of_mem hi)))
theorem lbf
    (k : ℕ) (B : apg d univ)
    {O : Set E} (hO : IsOpen O) (hOc : Qm (closure O))
    {u f : E → ℝ} (hu : ac4 (k + 2) 2 u O) (hf : ac4 (k + 1) 2 f O)
    (heq : ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, B.a x i j * afg 2 j u O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x)
    (ell : Fin d) :
    ∃ F : E → ℝ, ac4 k 2 F O ∧
      ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ O →
        (∫ x in O, ∑ i, ∑ j, B.a x i j *
          afg 2 j (afg 2 ell u O) O x *
          fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, F x * φ x := by
  let p (j : Fin d) := afg 2 j u O
  let q (i j : Fin d) := afg 2 j (p i) O
  have hp (j : Fin d) : ac4 (k + 1) 2 (p j) O := hu.bO8 j
  have hq (i j : Fin d) : ac4 k 2 (q i j) O := (hp i).bO8 j
  have hw (i j : Fin d) : aaK i (q i j) (p j) O :=
    aPG.ern i j
      (aMo hu.aDZ i)
      (aMo hu.aDZ j)
      (aMo (hp i).aDZ j)
  let da (i j : Fin d) (x : E) :=
    fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single ell 1)
  have hda (i j : Fin d) : Qh ℝ ∞ (da i j) :=
    ((B.bxB i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let G (i j : Fin d) (x : E) :=
    fderiv ℝ (da i j) x (EuclideanSpace.single i 1) * p j x + da i j x * q i j x
  have hG (i j : Fin d) : ac4 k 2 (G i j) O :=
    ac4.add (by norm_num) hO
      (b9A.hE8 k hO hOc (hp j).le_succ
        (((hda i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
      (b9A.hE8 k hO hOc (hq i j) (hda i j))
  let F : E → ℝ := fun x => afg 2 ell f O x + ∑ i, ∑ j, G i j x
  have hF : ac4 k 2 F O :=
    ac4.add (by norm_num) hO (hf.bO8 ell)
      (jbD hO k _ (fun i _ => jbD hO k _ (fun j _ => hG i j)))
  refine ⟨F, hF, ?_⟩
  exact (aPG.nFE hO hOc B.a B.bxB ell
    (fun j => (hp j).memLp) (fun i j => (hq i j).memLp) hw hf.memLp
    (hf.bO8 ell).memLp
    (aMo hf.aDZ ell) heq).2
theorem aewD
    (k : ℕ) (B : apg d univ)
    {O : Set E} (hO : IsOpen O) (hOc : Qm (closure O))
    {u f : E → ℝ} (hu : ac4 (k + 1) 2 u O) (hf : ac4 k 2 f O)
    (aks : ∀ i : Fin d, i ≠ 0 → ac4 (k + 1) 2 (afg 2 i u O) O)
    (heq : ∀ φ : E → ℝ, Qh ℝ ∞ φ → Qc φ → tsupport φ ⊆ O →
      (∫ x in O, ∑ i, ∑ j, B.a x i j * afg 2 j u O x *
        fderiv ℝ φ x (EuclideanSpace.single i 1)) = ∫ x in O, f x * φ x) :
    ac4 (k + 2) 2 u O := by
  induction k generalizing u f with
  | zero =>
    apply hE5 B hO hOc hu.memLp hf.memLp
      (fun i => aXW hu.aDZ i)
      (fun i => aMo hu.aDZ i)
      (heq := heq)
    intro i hi j
    refine ⟨afg 2 j (afg 2 i u O) O,
      aXW (aks i hi).aDZ j, ?_⟩
    exact aPG.ern i j
      (aMo hu.aDZ i)
      (aMo hu.aDZ j)
      (aMo (aks i hi).aDZ j)
  | succ k ih =>
    let p (i : Fin d) := afg 2 i u O
    have hp (i : Fin d) : ac4 (k + 1) 2 (p i) O := hu.bO8 i
    obtain ⟨F, hF, hFeq⟩ :=
      lbf k B hO hOc hu hf heq 0
    have aewG (i : Fin d) (hi : i ≠ 0) :
        ac4 (k + 1) 2 (afg 2 i (p 0) O) O := by
      let v := afg 2 0 (p i) O
      have hv : ac4 (k + 1) 2 v O := (aks i hi).bO8 0
      have hwv : aaK i v (p 0) O :=
        aPG.ern i 0
          (aMo hu.aDZ i)
          (aMo hu.aDZ 0)
          (aMo (aks i hi).aDZ 0)
      have hae : afg 2 i (p 0) O =ᵐ[volume.restrict O] v :=
        aaK.ae_eq hO
          (aMo (hp 0).aDZ i) hwv
          ((aXW (hp 0).aDZ i).locallyIntegrable (by norm_num))
          (hv.memLp.locallyIntegrable (by norm_num))
      exact (bu0 (by norm_num) hO hae).mpr hv
    have hp0 : ac4 (k + 2) 2 (p 0) O := ih (hp 0) hF aewG hFeq
    refine ⟨hu.aDZ, fun i => ?_⟩
    by_cases hi : i = 0
    · simpa only [hi] using hp0
    · exact aks i hi
end Poincare.Analysis.Sobolev.dN9
end
end
section
open Set Filter Topology
namespace Poincare.Alexandrov
theorem sz4
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ j, MetricSpace (X j)]
    (hX : ∀ j, bsn (X j))
    (ow : ∀ j, ∀ x y : X j, ∃ γ : ℝ → X j, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y)
    (p y q : ∀ j, X j) {b θ c : ℝ}
    (hy : Tendsto (fun j => dist (p j) (y j)) l (𝓝 0))
    (hq : Tendsto (fun j => dist (p j) (q j)) l (𝓝 b)) (hb : 0 < b)
    (hθ : 0 < θ) (bN7 : θ < Real.pi / 2)
    (hc : 0 ≤ c) (bBR : c < Real.cos (2 * θ))
    (hypos : ∀ᶠ j in l, 0 < dist (p j) (y j))
    (hbad : ∀ᶠ j in l, ¬ (∀ s : ℝ, 0 < s → ∃ z : X j,
      dist (y j) z < s ∧ c * dist (y j) z < dist (p j) z - dist (p j) (y j))) :
    ∀ᶠ j in l,
      θ < aLG (dist (p j) (y j)) (dist (p j) (q j)) (dist (y j) (q j)) := by
  have iJ : Tendsto (fun j => dist (y j) (q j)) l (𝓝 b) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun j => dist (p j) (q j) - dist (p j) (y j)) l (𝓝 b) by
        simpa only [sub_zero] using hq.sub hy)
      (show Tendsto (fun j => dist (p j) (y j) + dist (p j) (q j)) l (𝓝 b) by
        simpa only [zero_add] using hy.add hq)
    · intro j
      linarith only [dist_triangle (p j) (y j) (q j)]
    · intro j
      simpa only [dist_comm (y j) (p j)] using dist_triangle (y j) (p j) (q j)
  let E : ι → ℝ := fun j =>
    (Real.sinh (dist (p j) (y j)) * Real.cosh (dist (p j) (q j)) -
      Real.cosh (dist (p j) (y j)) * Real.sinh (dist (p j) (q j)) * Real.cos θ) /
        Real.sinh (dist (y j) (q j))
  have hE : Tendsto E l (𝓝 (-Real.cos θ)) := by
    have h := (((Real.continuous_sinh.tendsto 0 |>.comp hy).mul
        (Real.continuous_cosh.tendsto b |>.comp hq)).sub
      (((Real.continuous_cosh.tendsto 0 |>.comp hy).mul
        (Real.continuous_sinh.tendsto b |>.comp hq)).mul_const (Real.cos θ))).div
      (Real.continuous_sinh.tendsto b |>.comp iJ) (Real.sinh_pos_iff.mpr hb).ne'
    convert h using 1
    · rfl
    · simp only [Real.sinh_zero, Real.cosh_zero, zero_mul, one_mul, zero_sub, neg_div]
      field_simp
  have sAQ : Real.cos (2 * θ) < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hθ.le (by linarith) (by linarith)
  have sAR : ∀ᶠ j in l, E j < -c :=
    hE.eventually_lt_const (by linarith only [bBR, sAQ])
  filter_upwards [hypos, hq.eventually_const_lt hb, iJ.eventually_const_lt hb,
    hbad, sAR] with j hyj hqj kH5 sAS hEj
  by_contra! hangle
  have nW : |dist (p j) (y j) - dist (p j) (q j)| ≤ dist (y j) (q j) := by
    simpa only [dist_comm (y j) (p j), dist_comm (q j) (p j)] using
      abs_dist_sub_le (y j) (q j) (p j)
  have tW : dist (y j) (q j) ≤ dist (p j) (y j) + dist (p j) (q j) := by
    simpa only [dist_comm (y j) (p j)] using dist_triangle (y j) (p j) (q j)
  have kH6 : Real.cos θ ≤
      Real.cos (aLG (dist (p j) (y j)) (dist (p j) (q j))
        (dist (y j) (q j))) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (g7l _ _ _)
      (by linarith [Real.pi_pos]) hangle
  have j4 : Real.cos (aLG (dist (y j) (p j)) (dist (y j) (q j))
      (dist (p j) (q j))) ≤ E j := by
    rw [dist_comm (y j) (p j), nPv hyj hqj kH5 nW tW]
    apply div_le_div_of_nonneg_right _ (Real.sinh_pos_iff.mpr kH5).le
    have hmul := mul_le_mul_of_nonneg_left kH6
      (mul_nonneg (Real.cosh_pos (dist (p j) (y j))).le (Real.sinh_pos_iff.mpr hqj).le)
    linarith only [hmul]
  obtain ⟨γ, hγ0, hγ1, c7q⟩ := ow j (y j) (q j)
  apply sAS
  apply (hX j).nPl
    (dist_pos.mp hyj) (dist_pos.mp kH5).symm γ hγ0 hγ1 c7q hc
  linarith only [j4, hEj]
end Poincare.Alexandrov
end
section
noncomputable section
namespace Poincare.Alexandrov
theorem stg
    {X : Type*} [MetricSpace X]
    (hX : bsn X)
    (ow : ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y)
    (djE : ∀ α : ℝ, 0 < α → ∃ N : ℕ, bdk X α N)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (p : X) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : X, 0 < dist p y → dist p y < r →
      ∀ s : ℝ, 0 < s → ∃ z : X,
        dist y z < s ∧ c * dist y z < dist p z - dist p y := by
  let α := Real.arccos ((c + 1) / 2) / 2
  have hα : 0 < α := half_pos (Real.arccos_pos.mpr (by linarith))
  have jfz : α < Real.pi / 2 := by
    exact div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr (by linarith)) (by norm_num)
  have hcos : Real.cos (2 * α) = (c + 1) / 2 := by
    dsimp [α]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.cos_arccos (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := djE α hα
  obtain ⟨r, hr, iJ⟩ := hN.sAd hα jfz p
  refine ⟨r, hr, ?_⟩
  intro y hpy hyr
  obtain ⟨q, hqy, hangle⟩ := iJ y hpy hyr
  obtain ⟨γ, hγ0, hγ1, c7q⟩ := ow y q
  apply hX.nPl (dist_pos.mp hpy) hqy
    γ hγ0 hγ1 c7q hc0
  have sAe := Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith : 0 ≤ Real.pi - 2 * α)
    (szY (dist y p) (dist y q) (dist p q)) hangle
  rw [Real.cos_pi_sub, hcos] at sAe
  linarith
end Poincare.Alexandrov
end
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
theorem PoincareMT.aO.svC
    {n k : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (f h : Fin k → M → ℝ) (u v : M → ℝ)
    (hf : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (hu : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    {S : Set M} {δ H : ℝ} (hδ : 0 < δ)
    (cQ : δ ≤ 1 / (16 * ((k : ℝ) + 1))) (hH : 0 ≤ H)
    (hunit : ∀ x ∈ S,
      g.cV x (D.gradient u x) ≤ 1 ∧
      g.cV x (D.gradient v x) ≤ 1 ∧
      ∀ i, g.cV x (D.gradient (f i) x) ≤ 1 ∧
        g.cV x (D.gradient (h i) x) ≤ 1)
    (aJw : ∀ x ∈ S, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ S, ∀ w : Qd (𝓡 n) x,
      D.k8 u x w w ≤ H * g.inner x w w ∧
      D.k8 v x w w ≤ H * g.inner x w w ∧
      ∀ i, D.k8 (f i) x w w ≤ H * g.inner x w w ∧
        D.k8 (h i) x w w ≤ H * g.inner x w w) :
    let ε := δ / (8 * ((k : ℝ) + 1))
    (∀ x ∈ S,
      g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + 2 * ε ∧
      ∀ i, g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * ε) →
    (∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε) →
    (∀ x ∈ S, ∀ i,
      |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (h i) x)| ≤ ε) →
    let a := δ / 4
    let β := a / ((k : ℝ) + 1)
    let F := fun x => (1 - a) * u x + β * ∑ i, h i x
    let G := fun x => (1 - a) * v x + β * ∑ i, h i x
    let f' := Fin.cons F f
    let h' := Fin.cons G h
    (∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f' i)) ∧
      (∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h' i)) ∧
      (∀ x ∈ S,
        (∀ i,
          (1 - 2 * δ ≤ g.cV x (D.gradient (f' i) x) ∧
            g.cV x (D.gradient (f' i) x) ≤ 1) ∧
          (1 - 2 * δ ≤ g.cV x (D.gradient (h' i) x) ∧
            g.cV x (D.gradient (h' i) x) ≤ 1) ∧
          g.inner x (D.gradient (f' i) x) (D.gradient (h' i) x) ≤ -1 + 2 * δ) ∧
        (∀ i j, i ≠ j →
          |g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x)| ≤ δ ∧
          |g.inner x (D.gradient (h' i) x) (D.gradient (f' j) x)| ≤ δ ∧
          g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x) ≤ 0) ∧
        (∀ i : Fin k,
          g.inner x (D.gradient (f' 0) x) (D.gradient (f' i.succ) x) < 0) ∧
        ∀ w : Qd (𝓡 n) x, ∀ i,
          D.k8 (f' i) x w w ≤ H * g.inner x w w ∧
          D.k8 (h' i) x w w ≤ H * g.inner x w w) ∧
      ∀ x ∈ S, Function.Surjective
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun y i => f' i y) x) := by
  dsimp only
  let ε := δ / (8 * ((k : ℝ) + 1))
  intro hpair cF5 d2L
  let a := δ / 4
  let β := a / ((k : ℝ) + 1)
  let F := fun x => (1-a) * u x + β * ∑ i, h i x
  let G := fun x => (1-a) * v x + β * ∑ i, h i x
  let f' : Fin (k+1) → M → ℝ := Fin.cons F f
  let h' : Fin (k+1) → M → ℝ := Fin.cons G h
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hden : 0 < 16 * ((k : ℝ) + 1) := by positivity
  have hmul := (le_div_iff₀ hden).mp cQ
  have g6S : δ ≤ 1/16 := by nlinarith [mul_nonneg hk hδ.le]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have cyd : ((k : ℝ)+1)*ε = δ/8 := by dsimp [ε]; field_simp
  have hε8 : ε ≤ δ/8 := by nlinarith [mul_nonneg hk hε]
  have hεδ : ε ≤ δ := by linarith
  have aPp : ε + 2*a ≤ δ := by dsimp [a]; linarith
  have aeWy : 2*ε+4*a ≤ 2*δ := by dsimp [a]; linarith
  have aby : ((Fintype.card (Fin k) : ℝ)+1)*ε < a := by
    simp only [Fintype.card_fin]
    dsimp [a]
    linarith
  obtain ⟨hF, _, hbF⟩ := D.nNZ f h u v
    hf hh hu hv hε ha ha1 hH aby hunit hpair
    (fun x hx i j hij => (cF5 x hx i j hij).2) d2L agQ
  have aT8 : ∀ x ∈ S,
      g.inner x (D.gradient v x) (D.gradient u x) ≤ -1+2*ε ∧
      ∀ i, g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1+2*ε := by
    intro x hx
    rw [g.symm x (D.gradient v x) (D.gradient u x)]
    exact hpair x hx
  obtain ⟨hG, _, hbG⟩ := D.nNZ f h v u
    hf hh hv hu hε ha ha1 hH aby
    (fun x hx => ⟨(hunit x hx).2.1,(hunit x hx).1,(hunit x hx).2.2⟩)
    aT8 (fun x hx i j hij => (cF5 x hx i j hij).2)
    (fun x hx i => ⟨(d2L x hx i).2.2.1,(d2L x hx i).2.2.2,
      (d2L x hx i).1,(d2L x hx i).2.1⟩)
    (fun x hx w => ⟨(agQ x hx w).2.1,(agQ x hx w).1,(agQ x hx w).2.2⟩)
  simp only [Fintype.card_fin] at hF hG hbF hbG
  have hf' : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f' i) :=
    fun i => Fin.cases hF (fun j => hf j) i
  have hh' : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h' i) :=
    fun i => Fin.cases hG (fun j => hh j) i
  obtain ⟨_, g6T, _⟩ := D.gk7 u h hu hh a
  obtain ⟨_, dMb, _⟩ := D.gk7 v h hv hh a
  simp only [Fintype.card_fin] at g6T dMb
  have hFG (x : M) (hx : x ∈ S) :
      g.inner x (D.gradient F x) (D.gradient G x) ≤ -1+2*δ := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hFn : ‖D.gradient F x‖ ≤ 1 ∧ ‖D.gradient F x-D.gradient u x‖ ≤ 2*a := by
      rw [g6T x]
      simpa only [Fintype.card_fin] using
        (Poincare.apI.gk8 (D.gradient u x)
          (fun i : Fin k => D.gradient (h i) x) ha ha1
          (hunit x hx).1 (fun i => ((hunit x hx).2.2 i).2))
    have hGn : ‖D.gradient G x‖ ≤ 1 ∧ ‖D.gradient G x-D.gradient v x‖ ≤ 2*a := by
      rw [dMb x]
      simpa only [Fintype.card_fin] using
        (Poincare.apI.gk8 (D.gradient v x)
          (fun i : Fin k => D.gradient (h i) x) ha ha1
          (hunit x hx).2.1 (fun i => ((hunit x hx).2.2 i).2))
    have h := Poincare.apI.nN0
      (D.gradient u x) (D.gradient v x) (D.gradient F x) (D.gradient G x)
      (hunit x hx).1 hGn.1 hFn.2 hGn.2 (hpair x hx).1
    change ⟪D.gradient F x,D.gradient G x⟫_ℝ ≤ -1+2*δ
    linarith
  have hb (x : M) (hx : x ∈ S) :
      (∀ i, g.cV x (D.gradient (f' i) x) ≤ 1 ∧
        g.cV x (D.gradient (h' i) x) ≤ 1 ∧
        g.inner x (D.gradient (f' i) x) (D.gradient (h' i) x) ≤ -1+2*δ) ∧
      (∀ i j, i ≠ j →
        |g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x)| ≤ δ ∧
        |g.inner x (D.gradient (h' i) x) (D.gradient (f' j) x)| ≤ δ ∧
        g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x) ≤ 0) ∧
      (∀ i : Fin k,
        g.inner x (D.gradient (f' 0) x) (D.gradient (f' i.succ) x) < 0) ∧
      ∀ w : Qd (𝓡 n) x, ∀ i,
        D.k8 (f' i) x w w ≤ H*g.inner x w w ∧
        D.k8 (h' i) x w w ≤ H*g.inner x w w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨(hbF x hx).1.2, (hbG x hx).1.2, hFG x hx⟩
      · exact ⟨((hunit x hx).2.2 j).1, ((hunit x hx).2.2 j).2,
          ((hpair x hx).2 j).trans (by linarith)⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · exact fun h => (h rfl).elim
        · intro _
          exact ⟨((hbF x hx).2.2.2.1 j').1.trans aPp,
            ((hbG x hx).2.2.2.1 j').1.trans aPp,
            ((hbF x hx).2.2.2.1 j').2.2.2.2.2.le⟩
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          change |g.inner x (D.gradient (f i') x) (D.gradient F x)| ≤ δ ∧
            |g.inner x (D.gradient (h i') x) (D.gradient F x)| ≤ δ ∧
            g.inner x (D.gradient (f i') x) (D.gradient F x) ≤ 0
          rw [g.symm x (D.gradient (f i') x) (D.gradient F x),
            g.symm x (D.gradient (h i') x) (D.gradient F x)]
          exact ⟨((hbF x hx).2.2.2.1 i').1.trans aPp,
            ((hbF x hx).2.2.2.1 i').2.1.trans aPp,
            ((hbF x hx).2.2.2.1 i').2.2.2.2.2.le⟩
        · intro hij
          have hij' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
          exact ⟨(cF5 x hx i' j' hij').1.trans hεδ,
            (cF5 x hx i' j' hij').2.trans hεδ, aJw x hx i' j' hij'⟩
    · intro i
      exact ((hbF x hx).2.2.2.1 i).2.2.2.2.2
    · intro w i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨((hbF x hx).2.2.2.2 w).1, ((hbG x hx).2.2.2.2 w).1⟩
      · exact (agQ x hx w).2.2 j
  refine ⟨hf', hh', ?_, ?_⟩
  · intro x hx
    obtain ⟨bHE, bn2, kHe, dL6⟩ := hb x hx
    refine ⟨?_, bn2, kHe, dL6⟩
    intro i
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have eHk := Poincare.apI.e8S
      (D.gradient (f' i) x) (D.gradient (h' i) x) (bHE i).2.1 (bHE i).2.2
    have svE := Poincare.apI.e8S
      (D.gradient (h' i) x) (D.gradient (f' i) x) (bHE i).1
      (by rw [real_inner_comm]; exact (bHE i).2.2)
    exact ⟨⟨eHk, (bHE i).1⟩, ⟨svE, (bHE i).2.1⟩, (bHE i).2.2⟩
  · intro x hx
    have aEn : (Fintype.card (Fin (k+1)) : ℝ)*δ < (1-2*δ)^2 := by
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg (2*δ)]
    have hs := (g.kHf f' x
      (fun i => D.gradient (h' i) x) hδ.le (by linarith) aEn
      (fun i => ((hb x hx).1 i).2.1)
      (fun i => ((hb x hx).1 i).2.2)
      (fun i j hij => ((hb x hx).2.1 i j hij).1)).2
    intro z
    obtain ⟨w, hw⟩ := hs z
    refine ⟨w, ?_⟩
    funext i
    rw [Poincare.Geometry.Manifold.dwU f' hf' x w i]
    exact congrFun hw i
theorem PoincareMT.aO.svF
    {n k : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (f h : Fin k → M → ℝ) (u v : M → ℝ)
    (hf : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    (hu : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    {S : Set M} {δ H : ℝ} (hδ : 0 < δ)
    (cQ : δ ≤ 1 / (16 * ((k : ℝ) + 1))) (hH : 0 ≤ H)
    (hunit : ∀ x ∈ S,
      g.cV x (D.gradient u x) ≤ 1 ∧
      g.cV x (D.gradient v x) ≤ 1 ∧
      ∀ i, g.cV x (D.gradient (f i) x) ≤ 1 ∧
        g.cV x (D.gradient (h i) x) ≤ 1)
    (aJw : ∀ x ∈ S, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ S, ∀ w : Qd (𝓡 n) x,
      D.k8 u x w w ≤ H * g.inner x w w ∧
      D.k8 v x w w ≤ H * g.inner x w w ∧
      ∀ i, D.k8 (f i) x w w ≤ H * g.inner x w w ∧
        D.k8 (h i) x w w ≤ H * g.inner x w w) :
    let ε := δ / (8 * ((k : ℝ) + 1))
    (∀ x ∈ S,
      g.inner x (D.gradient u x) (D.gradient v x) ≤ -1 + 2 * ε ∧
      ∀ i, g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * ε) →
    (∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ ε ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ ε) →
    (∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ ε) →
    (∀ x ∈ S, ∀ i,
      |g.inner x (D.gradient u x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient u x) (D.gradient (h i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (f i) x)| ≤ ε ∧
      |g.inner x (D.gradient v x) (D.gradient (h i) x)| ≤ ε) →
    let a := δ / 4
    let β := a / ((k : ℝ) + 1)
    let F := fun x => (1 - a) * u x + β * ∑ i, h i x
    let G := fun x => (1 - a) * v x + β * ∑ i, h i x
    let f' := Fin.cons F f
    let h' := Fin.cons G h
    (∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f' i)) ∧
      (∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h' i)) ∧
      (∀ x ∈ S,
        (∀ i,
          (1 - 2 * δ ≤ g.cV x (D.gradient (f' i) x) ∧
            g.cV x (D.gradient (f' i) x) ≤ 1) ∧
          (1 - 2 * δ ≤ g.cV x (D.gradient (h' i) x) ∧
            g.cV x (D.gradient (h' i) x) ≤ 1) ∧
          g.inner x (D.gradient (f' i) x) (D.gradient (h' i) x) ≤ -1 + 2 * δ) ∧
        (∀ i j, i ≠ j →
          |g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x)| ≤ δ ∧
          |g.inner x (D.gradient (h' i) x) (D.gradient (f' j) x)| ≤ δ ∧
          |g.inner x (D.gradient (h' i) x) (D.gradient (h' j) x)| ≤ δ ∧
          g.inner x (D.gradient (f' i) x) (D.gradient (f' j) x) ≤ 0) ∧
        (∀ i : Fin k,
          g.inner x (D.gradient (f' 0) x) (D.gradient (f' i.succ) x) < 0) ∧
        ∀ w : Qd (𝓡 n) x, ∀ i,
          D.k8 (f' i) x w w ≤ H * g.inner x w w ∧
          D.k8 (h' i) x w w ≤ H * g.inner x w w) ∧
      ∀ x ∈ S, Function.Surjective
        (mfderiv (𝓡 n) 𝓘(ℝ, Fin (k + 1) → ℝ) (fun y i => f' i y) x) := by
  dsimp only
  let ε := δ / (8 * ((k : ℝ) + 1))
  intro hpair cF5 fCU d2L
  let a := δ / 4
  let β := a / ((k : ℝ) + 1)
  let F := fun x => (1-a) * u x + β * ∑ i, h i x
  let G := fun x => (1-a) * v x + β * ∑ i, h i x
  let f' : Fin (k+1) → M → ℝ := Fin.cons F f
  let h' : Fin (k+1) → M → ℝ := Fin.cons G h
  obtain ⟨hf', hh', hb, hreg⟩ :=
    D.svC f h u v hf hh hu hv hδ cQ hH
      hunit aJw agQ hpair cF5 d2L
  refine ⟨hf', hh', ?_, hreg⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hmul := (le_div_iff₀ (by positivity : 0 < 16*((k : ℝ)+1))).mp cQ
  have g6S : δ ≤ 1/16 := by nlinarith [mul_nonneg hk hδ.le]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have cyd : ((k : ℝ)+1)*ε = δ/8 := by dsimp [ε]; field_simp
  have hε8 : ε ≤ δ/8 := by nlinarith [mul_nonneg hk hε]
  have hεδ : ε ≤ δ := by linarith
  have aPp : ε+2*a ≤ δ := by dsimp [a]; linarith
  obtain ⟨_, dMb, _⟩ := D.gk7 v h hv hh a
  simp only [Fintype.card_fin] at dMb
  intro x hx
  obtain ⟨bHE, bn2, kHe, dL6⟩ := hb x hx
  refine ⟨bHE, ?_, kHe, dL6⟩
  have hnew (i : Fin k) :
      |g.inner x (D.gradient G x) (D.gradient (h i) x)| ≤ δ := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have aJy : ‖D.gradient G x-D.gradient v x‖ ≤ 2*a := by
      rw [dMb x]
      simpa only [Fintype.card_fin] using
        (Poincare.apI.gk8 (D.gradient v x)
          (fun i : Fin k => D.gradient (h i) x) ha ha1
          (hunit x hx).2.1 (fun i => ((hunit x hx).2.2 i).2)).2
    exact (Poincare.apI.fCS
      (D.gradient v x) (D.gradient G x) (D.gradient (h i) x)
      ((hunit x hx).2.2 i).2 aJy (d2L x hx i).2.2.2).trans aPp
  intro i j hij
  obtain ⟨hff, hhf, hneg⟩ := bn2 i j hij
  refine ⟨hff, hhf, ?_, hneg⟩
  revert hij
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · exact fun h => (h rfl).elim
    · exact fun _ => hnew j'
  · refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      change |g.inner x (D.gradient (h i') x) (D.gradient G x)| ≤ δ
      rw [g.symm x (D.gradient (h i') x) (D.gradient G x)]
      exact hnew i'
    · intro hij
      exact (fCU x hx i' j' (fun h => hij (congrArg Fin.succ h))).trans hεδ
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin (m + k))) M] [Qf (𝓡 (m + k)) ∞ M]
  (g : RiemannianMetric (m + k) M) (f : Fin k → M → ℝ)
  (hf : ∀ i, Qk (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ (f i)) (U : Opens M)
  (w : ∀ x : M, Fin k → Qd (𝓡 (m + k)) x)
  {δ : ℝ} (hδ : 0 ≤ δ) (aqE : δ < 1 / 2)
  (cQ : (k : ℝ) * δ < (1 - 2 * δ) ^ 2)
  (hh : ∀ x ∈ U, ∀ i, g.cV x (w x i) ≤ 1)
  (atY : ∀ x ∈ U, ∀ i,
    g.inner x (g.gradient (f i) x) (w x i) ≤ -1 + 2 * δ)
  (mD : ∀ x ∈ U, ∀ i j, i ≠ j →
    |g.inner x (g.gradient (f i) x) (g.gradient (f j) x)| ≤ δ)
include g hf w hδ aqE cQ hh atY mD in
theorem kHh (x : M) (hx : x ∈ U) :
    Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) (fun y i => f i y) x) := by
  have hsurj := (g.kHf f x (w x) hδ aqE
    (by simpa using cQ) (hh x hx) (atY x hx) (mD x hx)).2
  intro y
  obtain ⟨v, hv⟩ := hsurj y
  refine ⟨v, ?_⟩
  funext i
  rw [Poincare.Geometry.Manifold.dwU f hf x v i]
  exact congrFun hv i
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open scoped InnerProductSpace
namespace Poincare.apI
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
theorem swj
    (u v : E) {η : ℝ} (hη : 0 ≤ η) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hpair : ⟪u, v⟫_ℝ ≤ -1 + 2 * η) :
    ‖u + v‖ ≤ 2 * Real.sqrt η := by
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hadd := norm_add_sq_real u v
  have yT := Real.sq_sqrt hη
  have hnonneg := Real.sqrt_nonneg η
  nlinarith [norm_nonneg (u + v)]
theorem nOh
    (u v w : E) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hpair : ⟪u, v⟫_ℝ ≤ -1 + ε ^ 2 / 8)
    (mD : |⟪u, w⟫_ℝ| ≤ ε / 2) :
    |⟪v, w⟫_ℝ| ≤ ε := by
  have hsum : ‖u + v‖ ≤ ε / 2 := by
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have hadd := norm_add_sq_real u v
    nlinarith [norm_nonneg (u + v)]
  have h := fCS (-u) v w hw
    (by simpa only [sub_neg_eq_add, add_comm] using hsum)
    (by simpa only [inner_neg_left, abs_neg] using mD)
  linarith
end Poincare.apI
end
end
section
open Set
open scoped Manifold ContDiff Bundle
theorem PoincareMT.aO.nNx
    {n k : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (f h : Fin k → M → ℝ)
    (hf : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i))
    (hh : ∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i))
    {S : Set M} {δ C : ℝ}
    (hunit : ∀ x ∈ S, ∀ i,
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1)
    (hpair : ∀ x ∈ S, ∀ i,
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * δ)
    (mD : ∀ x ∈ S, ∀ i j, i ≠ j →
      |g.inner x (D.gradient (f i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (f i) x) (D.gradient (h j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (f j) x)| ≤ δ ∧
      |g.inner x (D.gradient (h i) x) (D.gradient (h j) x)| ≤ δ)
    (aJw : ∀ x ∈ S, ∀ i j, i ≠ j →
      g.inner x (D.gradient (f i) x) (D.gradient (f j) x) ≤ 0)
    (agQ : ∀ x ∈ S, ∀ i, ∀ z : Qd (𝓡 n) x,
      D.k8 (f i) x z z ≤ C * g.inner x z z ∧
      D.k8 (h i) x z z ≤ C * g.inner x z z)
    {a : ℝ} (ha : 0 < a) :
    let G := PoincareMT.ac3 g a ha
    let DS := PoincareMT.asA g D a ha
    let F := fun i x => Real.sqrt a * f i x
    let H := fun i x => Real.sqrt a * h i x
    (∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F i)) ∧
      (∀ i, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (H i)) ∧
      (∀ x ∈ S, ∀ i,
        G.cV x (DS.gradient (F i) x) ≤ 1 ∧
        G.cV x (DS.gradient (H i) x) ≤ 1) ∧
      (∀ x ∈ S, ∀ i,
        G.inner x (DS.gradient (F i) x) (DS.gradient (H i) x) ≤ -1 + 2 * δ) ∧
      (∀ x ∈ S, ∀ i j, i ≠ j →
        |G.inner x (DS.gradient (F i) x) (DS.gradient (F j) x)| ≤ δ ∧
        |G.inner x (DS.gradient (F i) x) (DS.gradient (H j) x)| ≤ δ ∧
        |G.inner x (DS.gradient (H i) x) (DS.gradient (F j) x)| ≤ δ ∧
        |G.inner x (DS.gradient (H i) x) (DS.gradient (H j) x)| ≤ δ) ∧
      (∀ x ∈ S, ∀ i j, i ≠ j →
        G.inner x (DS.gradient (F i) x) (DS.gradient (F j) x) ≤ 0) ∧
      ∀ x ∈ S, ∀ i, ∀ z : Qd (𝓡 n) x,
        DS.k8 (F i) x z z ≤ (C / Real.sqrt a) * G.inner x z z ∧
        DS.k8 (H i) x z z ≤ (C / Real.sqrt a) * G.inner x z z := by
  dsimp only
  have hs : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => Real.sqrt a) :=
    contMDiff_const
  refine ⟨fun i => hs.smul (hf i), fun i => hs.smul (hh i), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i
    simpa only [PoincareMT.aO.c7j,
      PoincareMT.jeW] using hunit x hx i
  · intro x hx i
    simpa only [PoincareMT.aO.c7j,
      PoincareMT.fCR] using hpair x hx i
  · intro x hx i j hij
    simpa only [PoincareMT.aO.c7j,
      PoincareMT.fCR] using mD x hx i j hij
  · intro x hx i j hij
    simpa only [PoincareMT.aO.c7j,
      PoincareMT.fCR] using aJw x hx i j hij
  · intro x hx i z
    exact ⟨PoincareMT.gk4 g D a ha (f i) x z C
      (agQ x hx i z).1,
      PoincareMT.gk4 g D a ha (h i) x z C
        (agQ x hx i z).2⟩
end
section
open scoped BigOperators Manifold ContDiff Bundle
namespace Poincare.Geometry.avP.Operator
variable {I : Type*} [Fintype I]
theorem szp
    (f : I → I → I → I → ℝ) (K : ℝ)
    (hK : 0 ≤ K)
    (hcomp : ∀ i j k l, |f i j k l| ≤ K) :
    Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l, (f i j k l) ^ 2) ≤
      (Fintype.card I : ℝ) ^ 2 * K := by
  have hsq : ∀ i j k l, (f i j k l) ^ 2 ≤ K ^ 2 := by
    intro i j k l
    nlinarith [sq_abs (f i j k l), hcomp i j k l,
      abs_nonneg (f i j k l), hK]
  have hsum : (∑ i, ∑ j, ∑ k, ∑ l, (f i j k l) ^ 2) ≤
      (Fintype.card I : ℝ) ^ 4 * K ^ 2 := by
    calc
      (∑ i, ∑ j, ∑ k, ∑ l, (f i j k l) ^ 2) ≤
          ∑ i, ∑ j, ∑ k, ∑ l, K ^ 2 := by
            exact Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦
                Finset.sum_le_sum fun k _ ↦
                  Finset.sum_le_sum fun l _ ↦ hsq i j k l
      _ = (Fintype.card I : ℝ) ^ 4 * K ^ 2 := by
        simp [Finset.card_univ, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  have hcard : 0 ≤ (Fintype.card I : ℝ) ^ 2 * K := by positivity
  apply (Real.sqrt_le_iff).2
  constructor
  · exact hcard
  · nlinarith [hsum]
theorem szq
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M]
    {g : PoincareMT.RiemannianMetric n M}
    (D : PoincareMT.aO g) (x : M) (K : ℝ)
    (hK : 0 ≤ K)
    (hcomp : ∀ i j k l : Fin (Module.finrank ℝ (Qd (𝓡 n) x)),
      |D.jW x (g.orthonormalBasis x i)
        (g.orthonormalBasis x j) (g.orthonormalBasis x k)
        (g.orthonormalBasis x l)| ≤ K) :
    D.iQ x ≤
      (Fintype.card (Fin (Module.finrank ℝ (Qd (𝓡 n) x))) : ℝ) ^ 2 * K := by
  unfold PoincareMT.aO.iQ
  exact szp _ _ hK hcomp
end Poincare.Geometry.avP.Operator
namespace PoincareMT
open scoped Manifold ContDiff Bundle BigOperators
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
namespace aO
theorem szs
    {g : RiemannianMetric n M} (D : aO g) (x : M) (K : ℝ)
    (hK : 0 ≤ K) (yZ : bEA D K x)
    (aDO : D.adt)
    (i j k l : Fin (Module.finrank ℝ (Qd (𝓡 n) x))) :
    |D.jW x (g.orthonormalBasis x i)
      (g.orthonormalBasis x j) (g.orthonormalBasis x k)
      (g.orthonormalBasis x l)| ≤ K := by
  let b := g.orthonormalBasis x
  let R := fun i j k l ↦ D.jW x (b i) (b j) (b k) (b l)
  have hsym := aDO.2.2.2.1
  have hlast : ∀ i j k l, R i j k l = -R i j l k := by
    intro i j k l
    exact (hsym x (b i) (b j) (b k) (b l)).1
  have hpair : ∀ i j k l, R i j k l = R k l i j := by
    intro i j k l
    exact (hsym x (b i) (b j) (b k) (b l)).2.1
  have fO : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    rw [hpair i j k l, hlast k l i j, hpair k l j i]
  exact Poincare.Geometry.avP.Operator.szg
    R K hK fO hlast hpair yZ i j k l
theorem jfs
    {g : RiemannianMetric n M} (D : aO g) (x : M) (K : ℝ)
    (hK : 0 ≤ K) (yZ : bEA D K x)
    (aDO : D.adt) :
    D.iQ x ≤ (n : ℝ) ^ 2 * K := by
  have hdim : Module.finrank ℝ (Qd (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  simpa only [Fintype.card_fin, hdim] using
    Poincare.Geometry.avP.Operator.szq
      D x K hK (szs
        D x K hK yZ aDO)
end aO
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.gnx
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem usq
    {u : E → ℝ} (w : aLN 2 u univ)
    (hc : Qc u) (k : Fin d)
    (hzero : ∀ x : E, x k < 0 → u x = 0) :
    aLR 2 u {x : E | 0 < x k} := by
  let H : Set E := {x | 0 < x k}
  have hH : IsOpen H := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hs : tsupport u ⊆ {x : E | 0 ≤ x k} := by
    apply closure_minimal ?_
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous)
    intro x hx
    exact le_of_not_gt fun hneg => hx (hzero x hneg)
  have hu : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using w.memLp
  have hg (i : Fin d) : MemLp (fun x => w.ak8 x i) 2 volume := by
    simpa only [Measure.restrict_univ] using w.aJC i
  let delta := fun j : ℕ => 1 / ((j : ℝ) + 1)
  let v := fun j : ℕ => delta j • EuclideanSpace.single k (1 : ℝ)
  let f := fun j : ℕ => fun x : E => u (x - v j)
  have hd (j : ℕ) : 0 < delta j := by dsimp [delta]; positivity
  have hv : Tendsto v atTop (𝓝 (0 : E)) := by
    have hdelta : Tendsto delta atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [zero_smul] using hdelta.smul_const (EuclideanSpace.single k (1 : ℝ))
  have hshift (j : ℕ) : MeasurePreserving (fun x : E => x - v j) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure E) (-v j)
  have aaj (j : ℕ) (i : Fin d) :
      aaK i (fun x => w.ak8 (x - v j) i) (f j) univ := by
    have h := ozR k i (delta j) (w.aWg i)
    change aaK i
      (fun x => w.ak8 (x + (-delta j) • EuclideanSpace.single k 1) i)
      (fun x => u (x + (-delta j) • EuclideanSpace.single k 1)) univ at h
    simpa only [v, f, neg_smul, ← sub_eq_add_neg] using h
  let ws := fun j : ℕ => ({
    memLp := (hu.comp_measurePreserving (hshift j)).restrict H
    ak8 := fun x => w.ak8 (x - v j)
    aJC := fun i => ((hg i).comp_measurePreserving (hshift j)).restrict H
    aWg := fun i => (aaj j i).restrict hH (subset_univ H)
  } : aLN 2 (f j) H)
  let wr : aLN 2 u H := {
    memLp := hu.restrict H
    ak8 := w.ak8
    aJC := fun i => (hg i).restrict H
    aWg := fun i => (w.aWg i).restrict hH (subset_univ H) }
  have hseq (j : ℕ) : aLR 2 (f j) H := by
    let tau : E ≃ₜ E := Homeomorph.addRight (-v j)
    have hcompact : Qc (f j) := by
      have h := hc.comp_homeomorph tau
      change Qc (fun x => u (x + (-v j))) at h
      simpa only [f, sub_eq_add_neg] using h
    have hsupport : tsupport (f j) ⊆ H := by
      intro x hx
      have hx' : x - v j ∈ tsupport u := by
        exact tsupport_comp_subset_preimage u (continuous_id.sub continuous_const) hx
      have hnonneg := hs hx'
      have jU : (x - v j) k = x k - delta j := by
        simp [v]
      change 0 ≤ (x - v j) k at hnonneg
      rw [jU] at hnonneg
      change 0 < x k
      linarith [hd j]
    simpa using ji5 hH (by norm_num : (1 : ℝ) < 2)
      (by simpa using (ws j).aDZ) hcompact hsupport
  apply aLR.ozS hH hseq ws wr
  · have ht := (k9U
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hu).comp hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le)
    intro j
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · intro i
    have ht := (k9U
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hg i)).comp hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le)
    intro j
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.amO
theorem tVm {h : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (hh : MemLp h 2 volume)
    (hs : Function.support h ⊆ closedBall (0 : ℂ) R)
    (hb : ∀ z, ‖h z‖ ≤ B) :
    ∃ f : ℕ → 𝓢(ℂ, ℂ),
      (∀ n, Qc (f n : ℂ → ℂ)) ∧
      (∀ n z, ‖f n z‖ ≤ B) ∧
      (∀ n z, ‖av2 (f n) z‖ ≤ 8 * (R + 1) * B) ∧
      Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 (hh.toLp h)) ∧
      TendstoUniformly (fun n => av2 (f n)) (av2 h) atTop := by
  obtain ⟨f, hf, hfs, hfb, hconv⟩ := tUI hB hh.1 hs hb
  have hfc (n : ℕ) : Qc (f n) :=
    (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (hfs n) isClosed_closedBall)
  let F (n : ℕ) : 𝓢(ℂ, ℂ) := (hfc n).toSchwartzMap (hf n)
  have hgs : Function.support h ⊆ closedBall (0 : ℂ) (R + 1) :=
    hs.trans (closedBall_subset_closedBall (by linarith))
  have hL1 : Tendsto (fun n => ∫ z : ℂ, ‖f n z - h z‖) atTop (𝓝 0) := by
    simpa only [pow_one] using omN
      (fun n => (hf n).continuous.aestronglyMeasurable) hh.1 hfs hgs hfb hb hconv 1
      (by norm_num)
  have hL2 : Tendsto (fun n => (F n).toLp 2 volume) atTop (𝓝 (hh.toLp h)) :=
    tUJ (fun n => (F n).memLp 2 volume) hh
      hfs hgs hfb hb hconv
  have hC : TendstoUniformly (fun n => av2 (F n)) (av2 h) atTop :=
    tVk hB
      (fun n => (hf n).continuous.aestronglyMeasurable) hh.1 hfs hgs hfb hb hL1
  refine ⟨F, hfc, hfb, ?_, hL2, hC⟩
  intro n z
  exact omV (by linarith) hB
    (hf n).continuous.aestronglyMeasurable (hfs n) (hfb n) z
end PoincareMT.amO
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace PoincareMT.amO
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
def a8V (A : ℂ → B) : ℕ → ℂ → B
  | 0 => fun _ => 1
  | n + 1 => av2 (fun z => A z * a8V A n z)
theorem k25 {A : ℂ → B} (hA : Qh ℝ 1 A)
    (hs : Qc A) (n : ℕ) : Qh ℝ 1 (a8V A n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact k28 (hA.mul ih) hs.mul_right
variable [Qx B]
theorem tUW {A : ℂ → B} (hA : Qh ℝ 1 A)
    (hs : Qc A) (n : ℕ) (z : ℂ) :
    ahO (a8V A (n + 1)) z = A z * a8V A n z :=
  om2 (hA.mul (k25 hA hs n)) hs.mul_right z
theorem tUU [NormOneClass B] {A : ℂ → B} {R B0 B1 δ : ℝ}
    (hR : 0 < R) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hδ : 0 < δ)
    (hA : Qh ℝ 1 A) (hsupport : tsupport A ⊆ closedBall (0 : ℂ) R)
    (hvalue : ∀ z, ‖A z‖ ≤ B0) (hderiv : ∀ z, ‖fderiv ℝ A z‖ ≤ B1)
    (n : ℕ) (z : ℂ) :
    ‖a8V A n z‖ ≤ (8 * R * (B0 + δ * B1)) ^ n ∧
      ‖fderiv ℝ (a8V A n) z‖ ≤ δ⁻¹ * (8 * R * (B0 + δ * B1)) ^ n := by
  let q := 8 * R * (B0 + δ * B1)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hs : Qc A :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hsupport
  change ‖a8V A n z‖ ≤ q ^ n ∧ ‖fderiv ℝ (a8V A n) z‖ ≤ δ⁻¹ * q ^ n
  induction n generalizing z with
  | zero =>
    constructor
    · simp only [a8V, norm_one, pow_zero, le_refl]
    · change ‖fderiv ℝ (fun _ : ℂ => (1 : B)) z‖ ≤ δ⁻¹ * q ^ 0
      rw [(hasFDerivAt_const (𝕜 := ℝ) (1 : B) z).fderiv, norm_zero, pow_zero, mul_one]
      exact inv_nonneg.mpr hδ.le
  | succ n ih =>
    have hT := k25 hA hs n
    have hprod : Qh ℝ 1 (fun w => A w * a8V A n w) := hA.mul hT
    have om3 : tsupport (fun w => A w * a8V A n w) ⊆
        closedBall (0 : ℂ) R := (tsupport_mul_subset_left).trans hsupport
    have tVb (w : ℂ) : ‖A w * a8V A n w‖ ≤ B0 * q ^ n :=
      (norm_mul_le _ _).trans (mul_le_mul (hvalue w) (ih w).1 (norm_nonneg _) hB0)
    have tVc (w : ℂ) :
        ‖fderiv ℝ (fun y => A y * a8V A n y) w‖ ≤
          (B0 * δ⁻¹ + B1) * q ^ n := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [fderiv_fun_mul' (hA.differentiable one_ne_zero w) (hT.differentiable one_ne_zero w)]
      change ‖A w * fderiv ℝ (a8V A n) w v +
        fderiv ℝ A w v * a8V A n w‖ ≤ _
      have hDv : ‖fderiv ℝ (a8V A n) w v‖ ≤ (δ⁻¹ * q ^ n) * ‖v‖ :=
        ((fderiv ℝ (a8V A n) w).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (ih w).2 (norm_nonneg v))
      have hAv : ‖fderiv ℝ A w v‖ ≤ B1 * ‖v‖ :=
        ((fderiv ℝ A w).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hderiv w) (norm_nonneg v))
      calc
        _ ≤ ‖A w‖ * ‖fderiv ℝ (a8V A n) w v‖ +
            ‖fderiv ℝ A w v‖ * ‖a8V A n w‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ B0 * ((δ⁻¹ * q ^ n) * ‖v‖) + (B1 * ‖v‖) * q ^ n :=
          add_le_add (mul_le_mul (hvalue w) hDv (norm_nonneg _) hB0)
            (mul_le_mul hAv (ih w).1 (norm_nonneg _) (by positivity))
        _ = _ := by ring
    constructor
    · change ‖av2 (fun w => A w * a8V A n w) z‖ ≤ _
      apply (om4 hR (by positivity) hprod.continuous
        ((subset_tsupport _).trans om3) (fun w _ => tVb w) z).trans
      have hco : 8 * R * B0 ≤ q :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hδ.le hB1)) (by positivity)
      calc
        _ = (8 * R * B0) * q ^ n := by ring
        _ ≤ q * q ^ n := mul_le_mul_of_nonneg_right hco (pow_nonneg hq n)
        _ = _ := by rw [pow_succ]; ring
    · change ‖fderiv ℝ (av2 (fun w => A w * a8V A n w)) z‖ ≤ _
      apply (tVd hR (by positivity) hprod
        om3 (fun w _ => tVc w) z).trans_eq
      rw [pow_succ]
      dsimp only [q]
      field_simp
end PoincareMT.amO
end
end
section
open Set MeasureTheory Metric
open scoped Manifold ContDiff Topology SchwartzMap LineDeriv BigOperators
universe u
namespace PoincareMT
variable {M : Type u} {N : ℕ}
structure atO (e : M → Qa ℝ (Fin N)) (U : Set aW) where
  value : aW → M
  derivative : Fin 2 → aW → Qa ℝ (Fin N)
  bmw : ∀ K : Set aW, Qm K → K ⊆ U →
    MemLp (fun z => e (value z)) 2 (volume.restrict K)
  a0B : ∀ i (K : Set aW), Qm K → K ⊆ U →
    MemLp (derivative i) 2 (volume.restrict K)
  aUg : ∀ (test : 𝓢(aW, ℝ)), Qc test → tsupport test ⊆ U →
    ∀ (i : Fin 2) (j : Fin N),
      (∫ z in U, test z * derivative i z j) =
        -(∫ z in U,
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (value z) j)
namespace atO
variable {e : M → Qa ℝ (Fin N)} {U : Set aW}
theorem eL6 (F : atO e U) (test : 𝓢(aW, ℝ))
    (hc : Qc test) (hs : tsupport test ⊆ U) (i : Fin 2) (j : Fin N) :
    IntegrableOn (fun z => test z * F.derivative i z j) U := by
  have hi := (F.a0B i (tsupport test) hc hs).eval_piLp j
  have ht := (test.memLp 2 volume).restrict (tsupport test)
  have hsupport : Function.support (fun z => test z * F.derivative i z j) ⊆
      tsupport test := by
    intro z hz
    apply subset_tsupport test
    exact (mul_ne_zero_iff.mp hz).1
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp
    (ht.integrable_mul hi)).integrableOn
theorem fJd (F : atO e U) (test : 𝓢(aW, ℝ))
    (hc : Qc test) (hs : tsupport test ⊆ U) (i : Fin 2) (j : Fin N) :
    IntegrableOn (fun z =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (F.value z) j) U := by
  let k3o := ∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test
  have hi := (F.bmw (tsupport test) hc hs).eval_piLp j
  have ht := (k3o.memLp 2 volume).restrict (tsupport test)
  have hsupport : Function.support (fun z => k3o z * e (F.value z) j) ⊆
      tsupport test := by
    intro z hz
    exact (SchwartzMap.tsupport_lineDerivOp_subset _ test)
      (subset_tsupport k3o ((mul_ne_zero_iff.mp hz).1))
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp
    (ht.integrable_mul hi)).integrableOn
variable [Qb M] [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem boa (F : atO e U) (g : RiemannianMetric 3 M)
    (he : Qk (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qm (univ : Set M))
    (K : Set aW) (hc : Qm K) (hs : K ⊆ U) :
    IntegrableOn (axJ g e F.value F.derivative) K :=
  gs1 g e he hinj hemb compact
    (F.bmw K hc hs).1 (fun i => F.a0B i K hc hs)
end atO
variable [Qb M] [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
def czI {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (g : RiemannianMetric 3 M) (F : atO e U) : Prop :=
  ∀ (x : aW) (r : ℝ), 0 < r → closedBall x r ⊆ U →
    ∀ G : atO e U,
      (G.value =ᵐ[volume.restrict (U \ closedBall x r)] F.value) →
        (∫ z in closedBall x r, axJ g e F.value F.derivative z) ≤
          ∫ z in closedBall x r, axJ g e G.value G.derivative z
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
variable {t₀ t₁ : ℝ}
structure awg
    (F : bY n M (Set.Icc t₀ t₁)) (K₀ K₁ K₂ : ℝ) : Prop where
  cPK : ∀ t ∈ Set.Icc t₀ t₁, ∀ x : M,
    ∀ v : Fin 4 → Qd (𝓡 n) x,
      (∀ i, (F.metric t).cV x (v i) ≤ 1) →
        |(F.connection t).jW x (v 0) (v 1) (v 2) (v 3)| ≤ K₀
  e4_derivative : ∀ t ∈ Set.Icc t₀ t₁, ∀ x : M,
    ∀ v : Fin 3 → Qd (𝓡 n) x,
      (∀ i, (F.metric t).cV x (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).v9 x v| ≤ K₁
  e4 : ∀ t ∈ Set.Icc t₀ t₁, ∀ x : M,
    ∀ v w : Qd (𝓡 n) x,
      (F.metric t).cV x v ≤ 1 → (F.metric t).cV x w ≤ 1 →
        |(F.connection t).e4 x v w| ≤ K₂
end PoincareMT
end
section
open AddCircle MeasureTheory Set
open scoped BigOperators
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tMa {ι : Type*} [Fintype ι]
    (Φ : (ι → ℂ) → ℂ) (Φ1 : (ι → ℂ) → (ι → ℂ) →L[ℝ] ℂ)
    (hΦ : ∀ z, HasFDerivAt Φ (Φ1 z) z) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z, ‖Φ1 z‖ ≤ A)
    (zO : ∀ z w, ‖Φ1 z - Φ1 w‖ ≤ B * ‖z - w‖) :
    ∃ f : {u : ι → lp (fun _ : ℤ => ℂ) 2 // ∀ i, u i ∈ dl0 (L := L)} →
        lp (fun _ : ℤ => ℂ) 2,
      (∀ u x, aAw (L := L) 0 0 (by omega) (f u) x =
        Φ (cP2 (L := L) ι u x)) ∧
      ∀ u v, ‖f u - f v‖ ≤ 4 * (1 + (Fintype.card ι : ℝ)) *
        (A * ‖u.val - v.val‖ + B *
          ‖cP2 (L := L) ι (u.val - v.val)‖ * ‖v.val‖) := by
  classical
  let H := lp (fun _ : ℤ => ℂ) 2
  let X := ι → H
  let s : Set X := {u | ∀ i, u i ∈ dl0 (L := L)}
  let D := aAw (L := L) 0 0 (by omega)
  let DX := cP2 (L := L) ι
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hi (q : C(Qj L, ℂ)) :
      Integrable (fun x => ‖q x‖ ^ 2) haarAddCircle :=
    (q.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiV (q : C(Qj L, ι → ℂ)) :
      Integrable (fun x => ‖q x‖ ^ 2) haarAddCircle :=
    (q.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnon (q : C(Qj L, ℂ)) :
      0 ≤ ∫ x : Qj L, ‖q x‖ ^ 2 ∂haarAddCircle :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hpi (z : ι → ℂ) : ‖z‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 := by
    have hsum : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    apply (Real.le_sqrt (norm_nonneg _) hsum).mp
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i))
  have zQ (u : X) (v : C(Qj L, ι → ℂ))
      (hv : ∀ i (x : ℝ), Qs (fun y : ℝ => D (u i) (y : Qj L))
        (v (x : Qj L) i) x) :
      (∫ x : Qj L, ‖DX u x‖ ^ 2 ∂haarAddCircle) ≤ N * ‖u‖ ^ 2 ∧
      (∫ x : Qj L, ‖v x‖ ^ 2 ∂haarAddCircle) ≤ N * ‖u‖ ^ 2 := by
    have hsum (q : C(Qj L, ι → ℂ))
        (hq : ∀ i, (∫ x : Qj L, ‖q x i‖ ^ 2 ∂haarAddCircle) ≤ ‖u i‖ ^ 2) :
        (∫ x : Qj L, ‖q x‖ ^ 2 ∂haarAddCircle) ≤ N * ‖u‖ ^ 2 := by
      have hqi (i : ι) : Integrable (fun x : Qj L => ‖q x i‖ ^ 2) haarAddCircle :=
        (((continuous_apply i).comp q.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        _ ≤ ∫ x : Qj L, ∑ i, ‖q x i‖ ^ 2 ∂haarAddCircle :=
          integral_mono (hiV q) (integrable_finsetSum _ (fun i _ => hqi i)) (fun x => hpi (q x))
        _ = ∑ i, ∫ x : Qj L, ‖q x i‖ ^ 2 ∂haarAddCircle :=
          integral_finsetSum _ (fun i _ => hqi i)
        _ ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_le_sum (fun i _ => hq i)
        _ ≤ ∑ _ : ι, ‖u‖ ^ 2 := Finset.sum_le_sum (fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2)
        _ = N * ‖u‖ ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    have he (i : ι) : ‖u i‖ ^ 2 =
        (∫ x : Qj L, ‖D (u i) x‖ ^ 2 ∂haarAddCircle) +
          ∫ x : Qj L, ‖v x i‖ ^ 2 ∂haarAddCircle :=
      tMf (L := L) (u i)
        ⟨fun x => v x i, (continuous_apply i).comp v.continuous⟩ (hv i)
    constructor
    · apply hsum (DX u)
      intro i
      change (∫ x : Qj L, ‖D (u i) x‖ ^ 2 ∂haarAddCircle) ≤ ‖u i‖ ^ 2
      have hn : 0 ≤ ∫ x : Qj L, ‖v x i‖ ^ 2 ∂haarAddCircle :=
        integral_nonneg (fun _ => sq_nonneg _)
      linarith [he i]
    · apply hsum v
      intro i
      have hn := hnon (D (u i))
      linarith [he i]
  have dOO : Qp Φ := continuous_iff_continuousAt.mpr (fun z => (hΦ z).continuousAt)
  have grD : Qp Φ1 :=
    (lipschitzWith_iff_norm_sub_le.mpr zO : LipschitzWith ⟨B, hB⟩ Φ1).continuous
  have tMP (z w : ι → ℂ) : ‖Φ z - Φ w‖ ≤ A * ‖z - w‖ :=
    (convex_univ : Convex ℝ (univ : Set (ι → ℂ))).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hΦ x).hasFDerivWithinAt) (fun x _ => hbound x) (mem_univ w) (mem_univ z)
  let g (u : s) (i : ι) : C(Qj L, ℂ) := (u.property i).choose
  have hg (u : s) (i : ι) (x : ℝ) :
      Qs (fun y : ℝ => D (u.val i) (y : Qj L)) (g u i (x : Qj L)) x :=
    (u.property i).choose_spec x
  let G (u : s) : C(Qj L, ι → ℂ) :=
    ⟨fun x i => g u i x, continuous_pi (fun i => (g u i).continuous)⟩
  let C (u : s) : C(Qj L, ℂ) :=
    ⟨fun x => Φ (DX u x), dOO.comp (DX u).continuous⟩
  let C1 (u : s) : C(Qj L, ℂ) :=
    ⟨fun x => Φ1 (DX u x) (G u x),
      (grD.comp (DX u).continuous).clm_apply (G u).continuous⟩
  have hC (u : s) (x : ℝ) : Qs (fun y : ℝ => C u (y : Qj L))
      (C1 u (x : Qj L)) x := by
    have hvec : Qs (fun y : ℝ => DX u (y : Qj L))
        (G u (x : Qj L)) x := hasDerivAt_pi.mpr (fun i => hg u i x)
    exact (hΦ (DX u (x : Qj L))).comp_hasDerivAt x hvec
  let f (u : s) := bxS (C u) (C1 u) (hC u)
  have aWj (u : s) : D (f u) = C u := dO2 _ _ (hC u)
  refine ⟨f, fun u x => congrArg (fun q : C(Qj L, ℂ) => q x) (aWj u), ?_⟩
  intro u v
  let P := ‖u.val - v.val‖
  let U := ‖DX (u.val - v.val)‖
  let Q := ‖v.val‖
  have hP : 0 ≤ P := norm_nonneg _
  have hU : 0 ≤ U := norm_nonneg _
  have hQ : 0 ≤ Q := norm_nonneg _
  have hdelta := zQ (u.val - v.val) (G u - G v) (fun i x => by
    change Qs (fun y : ℝ => D ((u.val - v.val) i) (y : Qj L))
      (g u i (x : Qj L) - g v i (x : Qj L)) x
    simpa only [Pi.sub_apply, map_sub, ContinuousMap.sub_apply] using
      (hg u i x).fun_sub (hg v i x))
  have hv := zQ v.val (G v) (hg v)
  have hfun : (∫ x : Qj L, ‖(C u - C v) x‖ ^ 2 ∂haarAddCircle) ≤
      A ^ 2 * (N * P ^ 2) := by
    calc
      _ ≤ ∫ x : Qj L, A ^ 2 * ‖DX (u.val - v.val) x‖ ^ 2 ∂haarAddCircle := by
        apply integral_mono (hi (C u - C v)) ((hiV (DX (u.val - v.val))).const_mul _)
        intro x
        change ‖Φ (DX u x) - Φ (DX v x)‖ ^ 2 ≤ A ^ 2 * ‖DX (u.val - v.val) x‖ ^ 2
        simpa only [map_sub, ContinuousMap.sub_apply, mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (tMP (DX u x) (DX v x)) 2
      _ = A ^ 2 * ∫ x : Qj L, ‖DX (u.val - v.val) x‖ ^ 2 ∂haarAddCircle :=
        integral_const_mul _ _
      _ ≤ A ^ 2 * (N * P ^ 2) := mul_le_mul_of_nonneg_left hdelta.1 (sq_nonneg _)
  have hder (x : Qj L) : ‖(C1 u - C1 v) x‖ ≤
      A * ‖(G u - G v) x‖ + (B * U) * ‖G v x‖ := by
    have hx : ‖DX u x - DX v x‖ ≤ U := by
      simpa only [U, map_sub, ContinuousMap.sub_apply] using (DX (u.val - v.val)).norm_coe_le_norm x
    have hsplit : (C1 u - C1 v) x =
        Φ1 (DX u x) ((G u - G v) x) + (Φ1 (DX u x) - Φ1 (DX v x)) (G v x) := by
      change Φ1 (DX u x) (G u x) - Φ1 (DX v x) (G v x) = _
      simp only [ContinuousMap.sub_apply, map_sub, sub_apply]
      abel
    rw [hsplit]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (Φ1 (DX u x)).le_of_opNorm_le (hbound _) _
    · exact (Φ1 (DX u x) - Φ1 (DX v x)).le_of_opNorm_le
        ((zO _ _).trans (mul_le_mul_of_nonneg_left hx hB)) _
  have tMQ : (∫ x : Qj L, ‖(C1 u - C1 v) x‖ ^ 2 ∂haarAddCircle) ≤
      2 * A ^ 2 * (N * P ^ 2) + 2 * (B * U) ^ 2 * (N * Q ^ 2) := by
    calc
      _ ≤ ∫ x : Qj L, 2 * A ^ 2 * ‖(G u - G v) x‖ ^ 2 +
          2 * (B * U) ^ 2 * ‖G v x‖ ^ 2 ∂haarAddCircle := by
        apply integral_mono (hi (C1 u - C1 v))
          (((hiV (G u - G v)).const_mul _).add ((hiV (G v)).const_mul _))
        intro x
        change ‖(C1 u - C1 v) x‖ ^ 2 ≤
          2 * A ^ 2 * ‖(G u - G v) x‖ ^ 2 + 2 * (B * U) ^ 2 * ‖G v x‖ ^ 2
        have ht := pow_le_pow_left₀ (norm_nonneg _) (hder x) 2
        nlinarith [sq_nonneg (A * ‖(G u - G v) x‖ - (B * U) * ‖G v x‖)]
      _ = 2 * A ^ 2 * (∫ x : Qj L, ‖(G u - G v) x‖ ^ 2 ∂haarAddCircle) +
          2 * (B * U) ^ 2 * ∫ x : Qj L, ‖G v x‖ ^ 2 ∂haarAddCircle := by
        rw [integral_add ((hiV (G u - G v)).const_mul _) ((hiV (G v)).const_mul _),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left hdelta.2 (by positivity))
        (mul_le_mul_of_nonneg_left hv.2 (by positivity))
  have hCd (x : ℝ) : Qs (fun y : ℝ => (C u - C v) (y : Qj L))
      ((C1 u - C1 v) (x : Qj L)) x := by
    simpa only [ContinuousMap.sub_apply] using (hC u x).fun_sub (hC v x)
  have jp8 : bxS (C u - C v) (C1 u - C1 v) hCd = f u - f v := by
    apply c9e (L := L)
    rw [dO2, map_sub, aWj, aWj]
  have he : ‖f u - f v‖ ^ 2 =
      (∫ x : Qj L, ‖(C u - C v) x‖ ^ 2 ∂haarAddCircle) +
        ∫ x : Qj L, ‖(C1 u - C1 v) x‖ ^ 2 ∂haarAddCircle := by
    rw [← jp8]
    exact gsc _ _ hCd
  have hs : ‖f u - f v‖ ^ 2 ≤ N * (3 * (A * P) ^ 2 + 2 * (B * U * Q) ^ 2) := by
    rw [he]
    exact (add_le_add hfun tMQ).trans_eq (by ring)
  have ha : 0 ≤ A * P := mul_nonneg hA hP
  have hb : 0 ≤ B * U * Q := mul_nonneg (mul_nonneg hB hU) hQ
  have hnum : 3 * (A * P) ^ 2 + 2 * (B * U * Q) ^ 2 ≤
      (4 * (A * P + B * U * Q)) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  have hNs : N ≤ (1 + N) ^ 2 := by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4 * (1 + N) *
    (A * P + B * U * Q))).mp
  calc
    _ ≤ N * (3 * (A * P) ^ 2 + 2 * (B * U * Q) ^ 2) := hs
    _ ≤ (1 + N) ^ 2 * (3 * (A * P) ^ 2 + 2 * (B * U * Q) ^ 2) :=
      mul_le_mul_of_nonneg_right hNs (by positivity)
    _ ≤ (1 + N) ^ 2 * (4 * (A * P + B * U * Q)) ^ 2 :=
      mul_le_mul_of_nonneg_left hnum (sq_nonneg _)
    _ = _ := by ring
end PoincareMT.u9
end
section
open Set Filter
namespace Poincare.acI
theorem tMx
    {U V : ℝ → ℝ → ℝ} {p a b D R : ℝ} (hp : 0 < p) (hab : a < b)
    (hD : 0 ≤ D) (hR : 0 < R) (tO : D * R * (b - a) ≤ 1 / 2)
    (hU : ContinuousOn (Function.uncurry U) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => U x t) p)
    (hderiv : ∀ x t, t ∈ Ioo a b → Qs (U x) (V x t) t)
    (hmax : ∀ x t, t ∈ Ioo a b → IsLocalMax (fun y => U y t) x →
      V x t ≤ D * U x t ^ 2)
    (oC : ∀ x, U x a ≤ R) :
    ∀ x t, t ∈ Icc a b →
      U x t ≤ R / (1 - D * R * (t - a)) ∧ R / (1 - D * R * (t - a)) ≤ 2 * R := by
  let H := fun t => R / (1 - D * R * (t - a))
  have hden {t : ℝ} (ht : t ∈ Icc a b) : (1 / 2 : ℝ) ≤ 1 - D * R * (t - a) := by
    have h := (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
      (mul_nonneg hD hR.le)).trans tO
    linarith
  have cyh {t : ℝ} (ht : t ∈ Icc a b) : 0 < 1 - D * R * (t - a) := by
    linarith [hden ht]
  have bpX {t : ℝ} (ht : t ∈ Icc a b) : H t ≤ 2 * R := by
    apply (div_le_iff₀ (cyh ht)).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hden ht) hR.le]
  have hH : ContinuousOn H (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun _ ht => (cyh ht).ne')
  have hHd {t : ℝ} (ht : t ∈ Ioo a b) : Qs H (D * H t ^ 2) t := by
    have hd : Qs (fun s => 1 - D * R * (s - a)) (-(D * R)) t := by
      simpa only [id_eq, mul_one] using
        ((((hasDerivAt_id t).sub_const a).const_mul (D * R)).const_sub 1)
    convert! (hasDerivAt_const t R).div hd (cyh (Ioo_subset_Icc_self ht)).ne' using 1
    dsimp only [H]
    field_simp [(cyh (Ioo_subset_Icc_self ht)).ne']
    ring
  obtain ⟨Q, hQ⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (hU.mono (Set.prod_mono (show Icc (0 : ℝ) p ⊆ univ from subset_univ _) Subset.rfl))
  have djC (x t : ℝ) (ht : t ∈ Icc a b) : U x t ≤ Q := by
    obtain ⟨y, hy, hxy⟩ := (hper t ht).exists_mem_Ico₀ hp x
    rw [hxy]
    exact hQ ⟨(y, t), ⟨Ico_subset_Icc_self hy, ht⟩, rfl⟩
  have hW := ojh
    (F := fun x t => U x t - H t) (V := fun x t => V x t - D * H t ^ 2)
    (K := D * (max Q 0 + 2 * R)) hp hab
    (hU.sub (hH.comp continuous_snd.continuousOn (fun _ hz => hz.2)))
    (fun t ht x => by simp only [(hper t ht) x])
    (fun x t ht => (hderiv x t ht).sub (hHd ht))
    (fun x t ht hpos hlocal => by
      have csl : IsLocalMax (fun y => U y t) x := by
        filter_upwards [hlocal] with y hy
        change U y t - H t ≤ U x t - H t at hy
        change U y t ≤ U x t
        linarith
      have hsum : U x t + H t ≤ max Q 0 + 2 * R :=
        add_le_add ((djC x t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
          (bpX (Ioo_subset_Icc_self ht))
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hD) hpos.le
      nlinarith only [hmax x t ht csl, hmul])
    (fun x => by simpa only [H, sub_self, mul_zero, sub_zero, div_one, sub_nonpos] using oC x)
  intro x t ht
  exact ⟨sub_nonpos.mp (hW x t ht), bpX ht⟩
end Poincare.acI
end
section
open Set
open scoped RealInnerProductSpace
namespace PoincareMT.u9
theorem oiZ
    {E : Type*} [Qg E] [InnerProductSpace ℝ E]
    {w wx wxx wt : ℝ → ℝ → E} {A : ℝ → ℝ → ℝ} {p a b alpha C : ℝ}
    (hp : 0 < p) (hab : a < b) (aal : 0 < alpha) (_hC : 0 ≤ C)
    (hw : ContinuousOn (Function.uncurry w) (univ ×ˢ Icc a b))
    (hper : ∀ t ∈ Icc a b, Function.Periodic (fun x => w x t) p)
    (hx : ∀ x t, t ∈ Ioo a b → Qs (fun y => w y t) (wx x t) x)
    (hxx : ∀ x t, t ∈ Ioo a b → Qs (fun y => wx y t) (wxx x t) x)
    (htime : ∀ x t, t ∈ Ioo a b → Qs (w x) (wt x t) t)
    (hA : ∀ x t, t ∈ Ioo a b → alpha ≤ A x t)
    (yJ : ∀ x t, t ∈ Ioo a b →
      ‖wt x t - A x t • wxx x t‖ ≤ C * (‖w x t‖ + ‖wx x t‖))
    (oC : ∀ x, w x a = 0) :
    ∀ x t, t ∈ Icc a b → w x t = 0 := by
  let K := 2 * C + C ^ 2 / alpha
  have kJ (x t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (deriv (fun y => ‖w y t‖ ^ 2)) x =
        2 * ‖wx x t‖ ^ 2 + 2 * ⟪w x t, wxx x t⟫ := by
    have fO : deriv (fun y => ‖w y t‖ ^ 2) =
        fun y => 2 * ⟪w y t, wx y t⟫ := funext (fun y => (hx y t ht).norm_sq.deriv)
    rw [fO, (((hx x t ht).inner ℝ (hxx x t ht)).const_mul 2).deriv]
    rw [real_inner_self_eq_norm_sq]
    ring
  have aXY (x t : ℝ) (ht : t ∈ Ioo a b) :
      2 * ⟪w x t, wt x t⟫ ≤
        A x t * deriv (deriv (fun y => ‖w y t‖ ^ 2)) x + K * ‖w x t‖ ^ 2 := by
    have hinner : ⟪w x t, wt x t - A x t • wxx x t⟫ ≤
        ‖w x t‖ * (C * (‖w x t‖ + ‖wx x t‖)) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (yJ x t ht) (norm_nonneg _))
    rw [inner_sub_right, real_inner_smul_right] at hinner
    have aRM : 2 * C * ‖w x t‖ * ‖wx x t‖ ≤
        alpha * ‖wx x t‖ ^ 2 + (C ^ 2 / alpha) * ‖w x t‖ ^ 2 := by
      apply (mul_le_mul_iff_right₀ aal).mp
      have hcancel : (C ^ 2 / alpha) * ‖w x t‖ ^ 2 * alpha = C ^ 2 * ‖w x t‖ ^ 2 := by
        field_simp
      nlinarith only [sq_nonneg (C * ‖w x t‖ - alpha * ‖wx x t‖), hcancel]
    have aBS := mul_le_mul_of_nonneg_right (hA x t ht) (sq_nonneg ‖wx x t‖)
    rw [kJ x t ht]
    dsimp only [K]
    nlinarith only [hinner, aRM, aBS,
      mul_nonneg aal.le (sq_nonneg ‖wx x t‖)]
  have hzero := Poincare.acI.k0q
    (F := fun x t => ‖w x t‖ ^ 2) (V := fun x t => 2 * ⟪w x t, wt x t⟫)
    (A := A) (B := fun _ _ => 0) (C := fun _ _ => K) (K := K) hp hab
    (by convert! hw.norm.pow 2 using 1)
    (fun t ht x => congrArg (fun z : E => ‖z‖ ^ 2) (hper t ht x))
    (fun x t ht => (htime x t ht).norm_sq)
    (fun x t ht => aal.le.trans (hA x t ht)) (fun _ _ _ => le_rfl)
    (fun x t ht => by simpa only [zero_mul, add_zero] using aXY x t ht)
    (fun x => by simp only [oC, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), le_refl])
  intro x t ht
  apply norm_eq_zero.mp
  nlinarith only [hzero x t ht, norm_nonneg (w x t)]
end PoincareMT.u9
end
section
namespace Poincare.acI
theorem tL1 {f g w : ℝ → ℝ} {x : ℝ}
    (hf : Qh ℝ 2 f) (hg : Qh ℝ 2 g)
    (hw : DifferentiableAt ℝ w x) :
    w x * deriv (fun y => w y * deriv (fun z => f z * g z) y) x =
      f x * (w x * deriv (fun y => w y * deriv g y) x) +
        2 * (w x * deriv f x) * (w x * deriv g x) +
        g x * (w x * deriv (fun y => w y * deriv f y) x) := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have fO : deriv (fun y => f y * g y) =
      fun y => deriv f y * g y + f y * deriv g y := by
    funext y
    exact deriv_fun_mul (hfd y) (hgd y)
  have kJ : deriv (deriv (fun y => f y * g y)) x =
      (deriv (deriv f) x * g x + deriv f x * deriv g x) +
        (deriv f x * deriv g x + f x * deriv (deriv g) x) := by
    rw [fO]
    exact (((hf.differentiable_deriv_two x).hasDerivAt.mul
      (hgd x).hasDerivAt).add ((hfd x).hasDerivAt.mul
        (hg.differentiable_deriv_two x).hasDerivAt)).deriv
  rw [h1H hw ((hf.mul hg).differentiable_deriv_two x),
    h1H hw (hg.differentiable_deriv_two x),
    h1H hw (hf.differentiable_deriv_two x), kJ, fO]
  ring
theorem tL2 {f g w : ℝ → ℝ} {x : ℝ}
    (hf : Qh ℝ 2 f) (hg : Qh ℝ 2 g)
    (hne : ∀ y, g y ≠ 0) (hw : DifferentiableAt ℝ w x) :
    (w x * deriv (fun y => w y * deriv f y) x) / g x -
        f x * (w x * deriv (fun y => w y * deriv g y) x) / g x ^ 2 =
      w x * deriv (fun y => w y * deriv (fun z => f z / g z) y) x +
        2 * (w x * deriv g x) / g x * (w x * deriv (fun y => f y / g y) x) := by
  have hq : Qh ℝ 2 (fun y => f y / g y) := hf.div hg hne
  have hcancel : (fun y => (f y / g y) * g y) = f :=
    funext (fun y => div_mul_cancel₀ _ (hne y))
  have h := tL1 hq hg hw
  rw [hcancel] at h
  field_simp [hne x] at h ⊢
  nlinarith [h]
end Poincare.acI
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
variable {t₀ t₁ : ℝ}
abbrev odO (n : ℕ) (M : Type u) [Qb M]
    [Qe (Qa ℝ (Fin n)) M] (p : M) :=
  Qd (𝓡 n) p × ℝ
structure joO where
  flow : bY n M (Set.Icc t₀ t₁)
  cPM : t₀ < t₁
  compact : Qm (Set.univ : Set M)
  hausdorff : T2Space M
  eK6 : SecondCountableTopology M
  apC : ℝ
  ae0e : 0 ≤ apC
  odP : ∀ t ∈ Set.Icc t₀ t₁, ∀ p : M,
    (flow.connection t).iQ p ≤ apC
noncomputable def tBC
    (A : joO (n := n) (M := M) (t₀ := t₀) (t₁ := t₁))
    (t : ℝ) (p : M) (v w : odO n M p) : ℝ :=
  (A.flow.metric t).inner p v.1 w.1 + v.2 * w.2
noncomputable def adf
    {g : RiemannianMetric n M} (D : aO g)
    (curve : ℝ → M) (Y : ∀ x, Qd (𝓡 n) (curve x))
    (x : ℝ) : Qd (𝓡 n) (curve x) :=
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) (curve x)
  e.symmL ℝ (curve x)
      (deriv (fun y ↦ (e ⟨curve y, Y y⟩).2) x) +
    D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y x))
      (curve x) (jV (n := n) curve x)
end PoincareMT
namespace PoincareMT
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
private theorem nMk
    {E : Type*} [Qg E] [Qn ℝ E]
    {M : Type*} [Qb M] [Qe E M] {k : ℕ}
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : Qk 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : Qk 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ)
    (x : M) (v : Qd 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)) x v =
      Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x v) := by
  have hcons (i : Fin (k + 1)) :
      Qk 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using hφ
    · simpa only [Fin.cons_succ] using contMDiff_pi_space.mp hf j
  apply funext
  intro i
  rw [Poincare.Geometry.Manifold.dwU
    (fun i y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y) i) hcons]
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (Poincare.Geometry.Manifold.dwU
      (fun i y => f y i) (contMDiff_pi_space.mp hf) x v j).symm
theorem sqi
    {E : Type*} [Qg E] [Qn ℝ E]
    {M : Type*} [Qb M] [Qe E M] {k : ℕ}
    {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : Qk 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : Qk 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ)
    (x : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y)) x)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x) := by
  intro z
  obtain ⟨v, hv⟩ := hreg (Fin.cons (α := fun _ : Fin (k + 1) => ℝ) 0 z)
  rw [nMk hf hφ] at hv
  exact ⟨v, funext (fun i => by simpa using congrFun hv i.succ)⟩
theorem nMl
    {E : Type*} [Qg E] [Qn ℝ E]
    {M : Type*} [Qb M] [Qe E M]
    {m k : ℕ} [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m + k)]
    [Qf 𝓘(ℝ, E) ∞ M] {f : M → Fin k → ℝ} {φ : M → ℝ}
    (hf : Qk 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (hφ : Qk 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ)
    (U : Opens M)
    (hreg : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f x))
    (c : Fin k → ℝ) (x : afj f U c)
    (d2t : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun y => Fin.cons (α := fun _ : Fin (k + 1) => ℝ) (φ y) (f y))
      (abe f U c x))) :
    letI := ajb (m := m) hf U hreg c
    mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x ≠ 0 := by
  let := ajb (m := m) hf U hreg c
  change mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x ≠ 0
  obtain ⟨v, hv⟩ := d2t (Fin.cons (α := fun _ : Fin (k + 1) => ℝ) 1 0)
  rw [nMk hf hφ] at hv
  have hvφ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (abe f U c x) v = (1 : ℝ) := by
    simpa using congrFun hv 0
  have hvf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f (abe f U c x) v = 0 :=
    funext (fun i => by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f (abe f U c x) v i = (0 : ℝ)
      simpa using congrFun hv i.succ)
  have jef : v ∈ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) f
      (abe f U c x)).ker := hvf
  rw [← kGg (m := m) hf U hreg c x] at jef
  obtain ⟨w, hw⟩ := jef
  intro hzero
  have hw1 : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (φ ∘ abe f U c) x w = (1 : ℝ) := by
    rw [mfderiv_comp x ((hφ _).mdifferentiableAt (by simp))
      ((aF1 hf U hreg c x).mdifferentiableAt (by simp))]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ (abe f U c x)
      (mfderiv (𝓡 m) 𝓘(ℝ, E) (abe f U c) x w) = (1 : ℝ)
    exact (congrArg (fun v => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ
      (abe f U c x) v) hw).trans hvφ
  rw [hzero] at hw1
  have : (0 : ℝ) = 1 := hw1
  norm_num at this
end Poincare.Geometry.Manifold.aEk
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
variable {k : ℕ} {M : Type*} [Qb M]
  {f h : M → Fin k → ℝ} {U V : Opens M} {c d : Fin k → ℝ}
def eG3
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d)) :
    afj f U c ≃ afj h V d where
  toFun x := ⟨⟨x.1.1, (he x.1.1).mp ⟨x.1.2, x.2⟩ |>.1⟩,
    (he x.1.1).mp ⟨x.1.2, x.2⟩ |>.2⟩
  invFun x := ⟨⟨x.1.1, (he x.1.1).mpr ⟨x.1.2, x.2⟩ |>.1⟩,
    (he x.1.1).mpr ⟨x.1.2, x.2⟩ |>.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] theorem aeWq
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d))
    (x : afj f U c) :
    abe h V d (eG3 he x) = abe f U c x := rfl
variable {m : ℕ} {E : Type*} [Qg E] [Qn ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = m+k)]
  [Qe E M] [Qf 𝓘(ℝ,E) ∞ M]
  (hf : Qk 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) ∞ f)
  (hh : Qk 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) ∞ h)
  (a47 : ∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) f x))
  (a1f : ∀ x ∈ V, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) h x))
def eG4
    (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d)) :
    letI := ajb (m := m) hf U a47 c
    letI := ajb (m := m) hh V a1f d
    afj f U c ≃ₘ⟮𝓡 m, 𝓡 m⟯ afj h V d := by
  letI := ajb (m := m) hf U a47 c
  letI := ajb (m := m) hh V a1f d
  refine { eG3 he with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro x
    apply (dwY (m := m) hh d V a1f
      (eG3 he) x).mpr
    exact aF1 (m := m) hf U a47 c x
  · intro x
    apply (dwY (m := m) hf c U a47
      (eG3 he).symm x).mpr
    exact aF1 (m := m) hh V a1f d x
end Poincare.Geometry.Manifold.aEk
end
end
section
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
theorem sql
    {k : ℕ} {E : Type*} [Qg E] [Qn ℝ E]
    {M : Type*} [Qb M] [Qe E M]
    {f : M → Fin k → ℝ} {x : M}
    (hf : Ja 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) f x)
    (hreg : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) f x))
    {a : ℝ} (ha : a ≠ 0) :
    Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) (fun y => a • f y) x) := by
  change Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) (a • f) x)
  rw [const_smul_mfderiv hf a]
  intro z
  obtain ⟨v,hv⟩ := hreg (a⁻¹ • z)
  refine ⟨v, ?_⟩
  change a • mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) f x v = z
  rw [hv]
  change a • (a⁻¹ • (z : Fin k → ℝ)) = z
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
end Poincare.Geometry.Manifold.aEk
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem mdm
    {X Y : Type*} [Qg X] [Qn ℝ X]
    [Qg Y] [Qn ℝ Y] (f : X → Y) (r : ℕ) (K : Set X) :
    Qu (fun _ : ℕ => iteratedFDeriv ℝ r f) (iteratedFDeriv ℝ r f) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
theorem p5m
    {E : Type*} [Qg E] [Qn ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {U V : Set E} (hJ : IsOpen J) (hU : IsOpen U) (hV : IsOpen V)
    {a : E → E} (ha : Qo ℝ ∞ a U) (hUV : MapsTo a U V)
    {B : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    {B₀ : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB₀ : Qo ℝ ∞ B₀ (J ×ˢ V))
    (bfK : ∀ z ∈ J ×ˢ V, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k in atTop, Qo ℝ ∞ (B k) W)
    (bfW : ∀ m K, Qm K → K ⊆ J ×ˢ V → Qu
      (fun k => iteratedFDeriv ℝ m (B k)) (iteratedFDeriv ℝ m B₀) atTop K) :
    ∀ m K, Qm K → K ⊆ J ×ˢ U → Qu
      (fun k => iteratedFDeriv ℝ m (fun z : ℝ × E =>
        (B k (z.1, a z.2)).bilinearComp (fderiv ℝ a z.2) (fderiv ℝ a z.2)))
      (iteratedFDeriv ℝ m (fun z : ℝ × E =>
        (B₀ (z.1, a z.2)).bilinearComp (fderiv ℝ a z.2) (fderiv ℝ a z.2))) atTop K := by
  let T := E →L[ℝ] E →L[ℝ] ℝ
  let : Qg T := inferInstance
  let : Qn ℝ T := inferInstance
  let : Qg (E →L[ℝ] E) := inferInstance
  let lift : ℝ × E → ℝ × E := fun z => (z.1, a z.2)
  let deriv : ℝ × E → E →L[ℝ] E := fun z => fderiv ℝ a z.2
  have hlift : Qo ℝ ∞ lift (J ×ˢ U) :=
    contDiff_fst.contDiffOn.prodMk (ha.comp contDiff_snd.contDiffOn (fun _ hz => hz.2))
  have hderiv : Qo ℝ ∞ deriv (J ×ˢ U) :=
    (ha.fderiv_of_isOpen hU (by simp)).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  obtain ⟨c3u, dUs⟩ := jN0
    (hJ.prod hV) (hJ.prod hU) hB₀ hlift (fun z hz => ⟨hz.1, hUV hz.2⟩) bfK
    (fun z hz => ⟨J ×ˢ U, hJ.prod hU, hz, Eventually.of_forall fun _ => hlift⟩)
    bfW (fun m K _ _ => mdm lift m K)
  have hC₀ : Qo ℝ ∞ (B₀ ∘ lift) (J ×ˢ U) :=
    hB₀.comp hlift (fun z hz => ⟨hz.1, hUV hz.2⟩)
  let flip : T →L[ℝ] T :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let op : T →L[ℝ] (E →L[ℝ] E) →L[ℝ] T :=
    (ContinuousLinearMap.compL ℝ (E →L[ℝ] E) T T flip).comp
      (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ))
  have hop (b : T) (A : E →L[ℝ] E) : op b A = (b.comp A).flip := rfl
  have czL : ∀ z ∈ J ×ˢ U, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ᶠ k : ℕ in atTop, Qo ℝ ∞ deriv W :=
    fun z hz => ⟨J ×ˢ U, hJ.prod hU, hz, Eventually.of_forall fun _ => hderiv⟩
  obtain ⟨eWO, dEz⟩ := fkf
    (hJ.prod hU) op hC₀ hderiv
    (fun z hz => let ⟨W, hW, hzW, _, hks⟩ := c3u z hz; ⟨W, hW, hzW, hks⟩)
    czL dUs (fun m K _ _ => mdm deriv m K)
  have cIQ : Qo ℝ ∞ (fun z => op (B₀ (lift z)) (deriv z)) (J ×ˢ U) :=
    op.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hC₀ hderiv
  have kJ := fkf (hJ.prod hU) op
    cIQ hderiv
    (fun z hz => let ⟨W, hW, hzW, _, hks⟩ := eWO z hz; ⟨W, hW, hzW, hks⟩)
    czL dEz (fun m K _ _ => mdm deriv m K)
  simpa only [hop, Function.comp_apply, ContinuousLinearMap.bilinearComp,
    lift, deriv] using kJ.2
end Poincare.Analysis.Calculus
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem p5P
    {n : ℕ} (L C : d5.{0} n) {g : ℝ → C.metric} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (hJ : IsOpen J)
    {e : L.carrier → C.carrier} {U : Set L.carrier}
    (hU : IsOpen U) (he : Qi (𝓡 n) (𝓡 n) ∞ e U)
    (q : L.carrier) (a b : Fin n) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ J)
    (hp : p.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    Qv ℝ ∞ (L.ahT q
      (fun t x v w => bX6 L C (g t) e x v w) a b) p := by
  let c := extChartAt (𝓡 n) q
  have hc {x : Qa ℝ (Fin n)} (hx : x ∈ c.target) :
      Qr (𝓡 n) (𝓡 n) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have cd9 {x : L.carrier} (hx : x ∈ U) : Qr (𝓡 n) (𝓡 n) ∞ e x :=
    he.contMDiffAt (hU.mem_nhds hx)
  have hcomp : Qr (𝓡 n) (𝓡 n) ∞ (e ∘ c.symm) p.2 :=
    (cd9 hp.2).comp p.2 (hc hp.1)
  have hs := ((hg.cbK hJ hcomp ht).clm_apply
    (contDiffAt_const (c := EuclideanSpace.basisFun (Fin n) ℝ a))).clm_apply
      (contDiffAt_const (c := EuclideanSpace.basisFun (Fin n) ℝ b))
  apply hs.congr_of_eventuallyEq
  have htarget := continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp.1)
  have hdomain := ((hc hp.1).continuousAt.comp continuousAt_snd).preimage_mem_nhds
    (hU.mem_nhds hp.2)
  filter_upwards [htarget, hdomain] with z hz hzU
  have hderiv := mfderiv_comp z.2 ((cd9 hzU).mdifferentiableAt (by simp))
    ((hc hz).mdifferentiableAt (by simp))
  change (g z.1).inner (e (c.symm z.2))
      (mfderiv (𝓡 n) (𝓡 n) e (c.symm z.2)
        (mfderiv (𝓡 n) (𝓡 n) c.symm z.2 (EuclideanSpace.basisFun (Fin n) ℝ a)))
      (mfderiv (𝓡 n) (𝓡 n) e (c.symm z.2)
        (mfderiv (𝓡 n) (𝓡 n) c.symm z.2 (EuclideanSpace.basisFun (Fin n) ℝ b))) =
    (g z.1).inner (e (c.symm z.2))
      (mfderiv (𝓡 n) (𝓡 n) (e ∘ c.symm) z.2 (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (e ∘ c.symm) z.2 (EuclideanSpace.basisFun (Fin n) ℝ b))
  rw [hderiv]
  rfl
theorem yFP
    {n : ℕ} (C : d5.{0} n) {g : ℝ → C.metric} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (hJ : IsOpen J)
    (q : C.carrier) (a b : Fin n) (p : ℝ × Qa ℝ (Fin n))
    (ht : p.1 ∈ J) (hp : p.2 ∈ (extChartAt (𝓡 n) q).target) :
    Qv ℝ ∞ (C.ahT q
      (fun t x v w => C.aGK (g t) x v w) a b) p := by
  simpa only [bX6, id_eq, mfderiv_id, ContinuousLinearMap.id_apply,
    d5.aGK] using
    p5P C C hg hJ
      (e := id) isOpen_univ contMDiffOn_id q a b p ht ⟨hp, mem_univ _⟩
namespace al3
variable {n : ℕ} {C : ℕ → d5.{0} n} {g : ∀ k, ℝ → (C k).metric}
  {p : ∀ k, (C k).carrier} {T : ℝ}
  (G : al3 C g p T)
theorem yFQ
    (hg : ∀ k, RiemannianMetric.ahF (g k) (Iio T))
    (l u : ℝ) (hlu : l < u) (huT : u < T)
    (q : G.f9.carrier) (j r : ℕ)
    (K : Set (ℝ × Qa ℝ (Fin n))) (hK : Qm K)
    (hKU : K ⊆ {z | z.1 ∈ Icc l u ∧ z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ a b : Fin n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ r
          (G.f9.ahT q
            (fun t x v w => bX6 G.f9 (C (G.subsequence k))
              (g (G.subsequence k) t) (G.embedding k) x v w) a b)
          (Icc l u ×ˢ Set.univ) z -
        iteratedFDerivWithin ℝ r
          (G.f9.ahT q
            (fun t x v w => G.f9.aGK (G.m4.metric t) x v w) a b)
          (Icc l u ×ˢ Set.univ) z‖ < ε := by
  have aya : K ⊆ {z | z.1 ∈ Iio T ∧ z.2 ∈ (extChartAt (𝓡 n) q).target ∧
      (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion j} := by
    intro z hz
    exact ⟨(hKU hz).1.2.trans_lt huT, (hKU hz).2⟩
  obtain ⟨N, hjN, hN⟩ := G.aWC q j r K hK aya ε hε
  refine ⟨N, hjN, ?_⟩
  intro k hk a b z hz
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  have hxk : (extChartAt (𝓡 n) q).symm z.2 ∈ G.exhaustion k :=
    hmono (hjN.trans hk) (hKU hz).2.2
  have hsource := p5P
    G.f9 (C (G.subsequence k)) (hg (G.subsequence k)) isOpen_Iio
    (G.ae9 k) (fun x hx =>
      (G.aRj k ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt)
    q a b z (aya hz).1 ⟨(hKU hz).2.1, hxk⟩
  have abE := yFP G.f9
    G.m4.smooth isOpen_Iio q a b z (aya hz).1 (hKU hz).2.1
  have hdiff : UniqueDiffOn ℝ (Icc l u ×ˢ (univ : Set (Qa ℝ (Fin n)))) :=
    (uniqueDiffOn_Icc hlu).prod uniqueDiffOn_univ
  have hmem : z ∈ Icc l u ×ˢ (univ : Set (Qa ℝ (Fin n))) :=
    ⟨(hKU hz).1, mem_univ _⟩
  have hr : (r : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hdiff (hsource.of_le hr) hmem,
    iteratedFDerivWithin_eq_iteratedFDeriv hdiff (abE.of_le hr) hmem]
  exact hN k hk a b z hz
end al3
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] [Qy M] [BorelSpace M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
structure yEx
    (K : oz n M) (t : ℝ) where
  agF : t ≤ 0
  isz : ∀ p : M,
    flB (K.flow.metric t) p
  yEy : ∀ p : M,
    p5w (K.flow.metric t) p
  yEz :
    p5x (K.flow.metric t)
def pvz (n : ℕ) : Prop :=
  ∀ (M : Type u) [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g), D.adt
structure lPk (n : ℕ) : Prop where
  slice : ∀ {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qy M] [BorelSpace M]
    [T2Space M] [T3Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (K : oz n M) (t : ℝ), t ≤ 0 →
    Nonempty (yEx K t)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem yxg {J : Set ℝ} (F : bY n M J)
    (f : aZ → M) (z : aW) {t : ℝ} (ht : t ∈ J) :
    Ql (fun s => a3S (F.metric s) f z)
      (-bKW (F.connection t) f z) J t := by
  by_cases hdeg : Matrix.det (xZ (F.metric t) (f ∘ aeJ) z) = 0
  · exact yxf F f z t hdeg
  let G := fun s => xZ (F.metric s) (f ∘ aeJ) z
  let e := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 n) (f ∘ aeJ) z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => (F.connection t).e4 ((f ∘ aeJ) z) (e i) (e j)
  have hG : ∀ i j, Ql (fun s => G s i j) (-2 * R i j) J t :=
    fun i j => F.equation t ht ((f ∘ aeJ) z) (e i) (e j)
  have hnonneg (s : ℝ) : 0 ≤ Matrix.det (G s) :=
    dj4 (F.metric s) (f ∘ aeJ) z
  have hpos : 0 < Matrix.det (G t) := lt_of_le_of_ne (hnonneg t) (Ne.symm hdeg)
  have hd := q6.sPf hG hpos
  have aeW : (fun s => Real.sqrt (Matrix.det (G s))) =
      fun s => a3S (F.metric s) f z := by
    funext s
    exact congrArg Real.sqrt (max_eq_right (hnonneg s)).symm
  rw [aeW] at hd
  convert hd using 1
  unfold bKW
  rw [if_neg hdeg]
  unfold abV
  rw [max_eq_right (hnonneg t)]
  simp only [Fin.sum_univ_two]
  dsimp only [G, R, e]
  ring
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M30.Cylinder
private noncomputable def ase (F : uO.{u})
    {s t : ℝ} (h : s = t) :
    (F.slice s).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (F.slice t).carrier := by
  subst t
  exact Diffeomorph.refl (𝓡 3) (F.slice s).carrier ∞
private theorem mfW (F : uO.{u})
    {s t : ℝ} (h : s = t) (x : (F.slice s).carrier) :
    (⟨t, ase F h x⟩ : F.point) = (⟨s, x⟩ : F.point) := by
  subst t
  rfl
private theorem f05 (origin scale : ℝ) (jg : 0 < scale) (s : ℝ) :
    origin + (scale * s) / scale = origin + s / 1 := by
  rw [mul_div_cancel_left₀ _ jg.ne', div_one]
variable {F : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I J : Set ℝ} {U : Set C.carrier}
noncomputable def mfX
    (e : abI F C origin scale I U)
    (hJ : J ⊆ (fun s : ℝ => scale * s) ⁻¹' I) :
    abI F C origin 1 J U where
  iO := zero_lt_one
  forward s hs := ase F (f05 origin scale e.iO s) ∘
    e.forward (scale * s) (hJ hs)
  inverse s hs := e.inverse (scale * s) (hJ hs) ∘
    (ase F (f05 origin scale e.iO s)).symm
  aa6 s hs :=
    (ase F (f05 origin scale e.iO s)).contMDiff.comp_contMDiffOn
      (e.aa6 (scale * s) (hJ hs))
  yF s hs := by
    apply (e.yF (scale * s) (hJ hs)).comp
      (ase F (f05 origin scale e.iO s)).symm.contMDiff.contMDiffOn
    rintro y ⟨x, hx, rfl⟩
    simpa only [mem_preimage, Function.comp_apply, Diffeomorph.symm_apply_apply] using
      (mem_image_of_mem (e.forward (scale * s) (hJ hs)) hx)
  tA s hs x hx := by
    simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using
      e.tA (scale * s) (hJ hs) hx
  z7 s hs y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply,
      e.tA (scale * s) (hJ hs) hx]
  embedding := by
    have lB : Topology.IsEmbedding (fun s : J => scale * s.val) := by
      convert (bLZ scale e.iO 0).toHomeomorph.isEmbedding.comp
        (Topology.IsEmbedding.subtypeVal :
          Topology.IsEmbedding (Subtype.val : J → ℝ)) using 1
      funext s
      change scale * s.val = scale * (s.val - 0)
      rw [sub_zero]
    have h := e.embedding.comp
      ((lB.codRestrict I (fun s => hJ s.property)).prodMap Topology.IsEmbedding.id)
    convert h using 1
    funext p
    exact mfW F (f05 origin scale e.iO p.1.val) _
  aAZ s hs x hx := by
    obtain ⟨b, y, δ, hδ, agg⟩ := e.aAZ (scale * s) (hJ hs) x hx
    refine ⟨b, y, δ / scale, div_pos hδ e.iO, ?_⟩
    intro s' hs' iJ
    have bpW : |scale * s' - scale * s| < δ := by
      rw [← mul_sub, abs_mul, abs_of_pos e.iO]
      simpa only [mul_comm] using (lt_div_iff₀ e.iO).mp iJ
    obtain ⟨hb, yI⟩ := agg (scale * s') (hJ hs') bpW
    have ht := f05 origin scale e.iO s'
    have hb' : origin + s' / 1 ∈ (F.box b).interval := ht ▸ hb
    refine ⟨hb', ?_⟩
    have aAW :
        (⟨origin + s' / 1,
          ase F ht (e.forward (scale * s') (hJ hs') x)⟩ : F.point) =
        (⟨origin + s' / 1, (F.box b).forward _ hb' y⟩ : F.point) := by
      calc
        _ = (⟨origin + (scale * s') / scale,
          e.forward (scale * s') (hJ hs') x⟩ : F.point) :=
            mfW F ht _
        _ = (⟨origin + (scale * s') / scale, (F.box b).forward _ hb y⟩ : F.point) :=
          congrArg (Sigma.mk _) yI
        _ = _ := congrArg
          (fun t : (F.box b).interval =>
            (⟨t.val, (F.box b).forward t.val t.property y⟩ : F.point))
          (show (⟨origin + (scale * s') / scale, hb⟩ : (F.box b).interval) =
            ⟨origin + s' / 1, hb'⟩ from Subtype.ext ht)
    exact eq_of_heq (Sigma.mk.inj_iff.mp aAW).2
@[simp] theorem mfY
    (e : abI F C origin scale I U)
    (hJ : J ⊆ (fun s : ℝ => scale * s) ⁻¹' I)
    (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (mfX e hJ).aaF s hs x = e.aaF (scale * s) (hJ hs) x :=
  mfW F (f05 origin scale e.iO s) _
end PoincareMT.M30.Cylinder
end
section
open scoped ENNReal
namespace PoincareMT.M30
@[simp] theorem p8o :
    acV ⊤ = Set.Iic 0 := by
  ext t
  simp [acV]
@[simp] theorem yQY {T : ℝ≥0∞} :
    0 ∈ acV T ↔ 0 < T := by
  simp [acV]
theorem gLC {T : ℝ} (hT : 0 < T) :
    acV (ENNReal.ofReal T) = Set.Ioc (-T) 0 := by
  ext t
  simp only [acV, Set.mem_ofPred_eq, Set.mem_Ioc,
    ENNReal.ofReal_lt_ofReal_iff hT]
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨neg_lt.mp h, ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨ht, neg_lt.mpr h⟩
theorem iDA {T : ℝ} {T₀ : ℝ≥0∞}
    (hT : ENNReal.ofReal T < T₀) :
    Set.Icc (-T) 0 ⊆ acV T₀ := by
  intro t ht
  exact ⟨ht.2, (ENNReal.ofReal_le_ofReal (neg_le.mp ht.1)).trans_lt hT⟩
end PoincareMT.M30
end
section
open Set Filter
open scoped ENNReal Topology
namespace PoincareMT.M30
theorem mgn
    {T0 : ℝ≥0∞} (hT0 : 0 < T0) :
    ∃ T : ℕ → ℝ, StrictMono T ∧
      (∀ k, 0 < T k ∧ ENNReal.ofReal (T k) < T0) ∧
      (∀ r : ℝ, ENNReal.ofReal r < T0 → ∀ᶠ k : ℕ in atTop, r < T k) ∧
      ∀ K : Set ℝ, Qm K → K ⊆ acV T0 →
        ∀ᶠ k : ℕ in atTop, K ⊆ Icc (-(T k)) 0 := by
  obtain ⟨U, hU, hmem, hlim⟩ := exists_seq_strictMono_tendsto' hT0
  have hfinite (k : ℕ) : U k ≠ ⊤ := ((hmem k).2.trans_le le_top).ne
  let T (k : ℕ) : ℝ := (U k).toReal
  have hpos (k : ℕ) : 0 < T k := ENNReal.toReal_pos (hmem k).1.ne' (hfinite k)
  have hvalue (k : ℕ) : ENNReal.ofReal (T k) = U k :=
    ENNReal.ofReal_toReal (hfinite k)
  have aV7 (r : ℝ) (hr : ENNReal.ofReal r < T0) :
      ∀ᶠ k : ℕ in atTop, r < T k := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hr)] with k hk
    rw [← hvalue k] at hk
    exact (ENNReal.ofReal_lt_ofReal_iff (hpos k)).mp hk
  refine ⟨T, ?_, ?_, aV7, ?_⟩
  · intro i j hij
    exact (ENNReal.toReal_lt_toReal (hfinite i) (hfinite j)).mpr (hU hij)
  · intro k
    exact ⟨hpos k, (hvalue k).trans_lt (hmem k).2⟩
  · intro K hK hKJ
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ => empty_subset _
    obtain ⟨a, haK, ha⟩ := hK.exists_isLeast hKne
    filter_upwards [aV7 (-a) (hKJ haK).2] with k hk t ht
    exact ⟨(by linarith [ha ht]), (hKJ ht).1⟩
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
private theorem yL8
    {n : ℕ} (U : Opens (Qa ℝ (Fin n))) (p : U) :
    (extChartAt (𝓡 n) p).target = (U : Set (Qa ℝ (Fin n))) := by
  simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr]
private theorem p7P
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    (g : RiemannianMetric n U) (p x : U) :
    g.c7 (extChartAt (𝓡 n) p).symm
      (x : Qa ℝ (Fin n)) = g.inner x := by
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have hc : extChartAt (𝓡 n) p = extChartAt (𝓡 n) x := by
    simp [extChartAt, Opens.chartAt_eq]
  rw [hc]
  ext v w
  change g.inner ((extChartAt (𝓡 n) x).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x w) = g.inner x v w
  have hx : (extChartAt (𝓡 n) x).symm (x : Qa ℝ (Fin n)) = x :=
    (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
    (x : Qa ℝ (Fin n)) = ContinuousLinearMap.id ℝ _ at hd
  rw [hd, hx]
  rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem yL9
    (bJI : cTX.{0})
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (aeN : ℕ → bY n U J)
    (apT : ℕ → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qo ℝ ∞ B (J ×ˢ (U : Set (Qa ℝ (Fin n)))))
    (hcoeff : ∀ k t, t ∈ J → ∀ (x : U) (v w : Qd (𝓡 n) x),
      ((aeN k).metric t).inner x v w = apT k (t, x) v w)
    (hsymm : ∀ t ∈ J, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ∈ J, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v)
    (qO : ∀ m (K : Set (ℝ × Qa ℝ (Fin n))),
      Qm K → K ⊆ J ×ˢ (U : Set (Qa ℝ (Fin n))) →
      Qu
        (fun k => iteratedFDerivWithin ℝ m (apT k)
          (J ×ˢ (U : Set (Qa ℝ (Fin n)))))
        (iteratedFDerivWithin ℝ m B
          (J ×ˢ (U : Set (Qa ℝ (Fin n))))) atTop K) :
    ∃ F : bY n U J, ∀ t ∈ J,
      ∀ (x : U) (v w : Qd (𝓡 n) x),
        (F.metric t).inner x v w = B (t, x) v w := by
  obtain ⟨t₀, ht₀⟩ := (aeN 0).nontrivial.nonempty
  obtain ⟨g, hg, dTx⟩ :=
    yLp U t₀ ht₀ B hB hsymm jG
  obtain ⟨F, hF⟩ := bJI aeN g hJ hg (by
    intro p m K hK cZN
    rw [yL8 U p] at cZN ⊢
    have hsource (k : ℕ) : EqOn
        (fun z : ℝ × Qa ℝ (Fin n) =>
          ((aeN k).metric z.1).c7 (extChartAt (𝓡 n) p).symm z.2)
        (apT k) (J ×ˢ (U : Set (Qa ℝ (Fin n)))) := by
      intro z hz
      dsimp only
      rw [p7P U ((aeN k).metric z.1) p ⟨z.2, hz.2⟩]
      ext v w
      exact hcoeff k z.1 hz.1 ⟨z.2, hz.2⟩ v w
    have htarget : EqOn
        (fun z : ℝ × Qa ℝ (Fin n) =>
          (g z.1).c7 (extChartAt (𝓡 n) p).symm z.2)
        B (J ×ˢ (U : Set (Qa ℝ (Fin n)))) := by
      intro z hz
      dsimp only
      rw [p7P U (g z.1) p ⟨z.2, hz.2⟩]
      ext v w
      exact dTx z.1 hz.1 ⟨z.2, hz.2⟩ v w
    exact ((qO m K hK cZN).congr
      (Eventually.of_forall fun k =>
        ((hsource k).iteratedFDerivWithin m).symm.mono cZN)).congr_right
      ((htarget.iteratedFDerivWithin m).symm.mono cZN))
  refine ⟨F, ?_⟩
  simpa only [hF] using dTx
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.M30.bep
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qf (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k} {A : ℝ}
  (G : bep g p A)
theorem auQ : Monotone G.exhaustion := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  exact monotone_nat_of_le_succ (fun j => subset_closure.trans (G.bkG j))
theorem aoZ {K : Set G.f9.carrier}
    (hK : @IsCompact G.f9.carrier G.f9.topologicalSpace K) :
    ∃ j, K ⊆ G.exhaustion j := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  exact hK.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) G.auQ.directed_le
private theorem kOk (q : G.f9.carrier) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∃ N ∈ 𝓝 q, ∀ᶠ k in atTop, ∀ x ∈ N, x ∈ G.exhaustion k →
      ∀ v : Qd (𝓡 n) x,
        (g (G.subsequence k)).inner (G.embedding k x)
          (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v)
          (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v) ≤
        2 * G.adP.inner x v v := by
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let E := Qa ℝ (Fin n)
  let : Qg (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 n) q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hi (z : E) (hz : z ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm z).IsInvertible :=
    Poincare.Manifold.VectorField.b4g hz
  have hc (z : E) (hz : z ∈ c.target) : Qr (𝓡 n) (𝓡 n) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz)
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds (c.map_source hq))
  let C := Metric.closedBall (c q) (r / 2)
  have hC : Qm C := isCompact_closedBall _ _
  have hCt : C ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans aQe
  have hcont : ContinuousOn (G.adP.c7 c.symm) C := by
    intro z hz
    exact (G.adP.aii
      (hc z (hCt hz))).continuousAt.continuousWithinAt
  have hpos : ∀ z ∈ C, ∀ v : E, v ≠ 0 →
      0 < G.adP.c7 c.symm z v v := by
    intro z hz v hv
    apply G.adP.pos
    intro hzero
    apply hv
    apply (hi z (hCt hz)).injective
    rw [map_zero]
    exact hzero
  obtain ⟨a, ha, jG⟩ := b4G hC hcont hpos
  have d7 : Qu
      (fun k => (g (G.subsequence k)).c7 (G.embedding k ∘ c.symm))
      (G.adP.c7 c.symm) atTop C := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using!
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → E)).comp_tendstoUniformlyOn (G.cRq q 0 C hC hCt)
  have hconv := (Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ)).mp d7 a ha
  let N := c.source ∩ c ⁻¹' Metric.ball (c q) (r / 2)
  have hN : N ∈ 𝓝 q := inter_mem ((isOpen_extChartAt_source q).mem_nhds hq)
    (((continuousOn_extChartAt q).continuousAt
      ((isOpen_extChartAt_source q).mem_nhds hq)).preimage_mem_nhds
        (Metric.ball_mem_nhds (c q) (by positivity)))
  refine ⟨N, hN, ?_⟩
  filter_upwards [hconv] with k hk x hx fpD v
  have hxc : c x ∈ C := Metric.ball_subset_closedBall hx.2
  have hxi := hi (c x) (hCt hxc)
  let w : E := (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).inverse v
  let B := G.adP.c7 c.symm (c x)
  let Bk := (g (G.subsequence k)).c7 (G.embedding k ∘ c.symm) (c x)
  have zL : |Bk w w - B w w| ≤ a * ‖w‖ ^ 2 := by
    have hd : ‖Bk - B‖ ≤ a := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk (c x) hxc).le
    calc
      _ ≤ ‖Bk - B‖ * ‖w‖ * ‖w‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using (Bk - B).le_opNorm₂ w w
      _ ≤ a * ‖w‖ ^ 2 := by
        simpa only [pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg w) (norm_nonneg w))
  have hbound : Bk w w ≤ 2 * B w w := by
    have hh := (abs_le.mp zL).2
    have hb := jG (c x) hxc w
    change a * ‖w‖ ^ 2 ≤ B w w at hb
    linarith
  have hmap : Ja (𝓡 n) (𝓡 n) (G.embedding k) (c.symm (c x)) := by
    rw [c.left_inv hx.1]
    exact (G.aRj k ⟨x, fpD⟩).contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (c x) hmap ((hc (c x) (hCt hxc)).mdifferentiableAt (by simp))
  change (g (G.subsequence k)).inner (G.embedding k (c.symm (c x)))
      (mfderiv (𝓡 n) (𝓡 n) (G.embedding k ∘ c.symm) (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) (G.embedding k ∘ c.symm) (c x) w) ≤
    2 * G.adP.inner (c.symm (c x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) at hbound
  have yLv : mfderiv (𝓡 n) (𝓡 n) (G.embedding k ∘ c.symm) (c x) w =
      mfderiv (𝓡 n) (𝓡 n) (G.embedding k) (c.symm (c x)) v := by
    rw [hchain]
    change mfderiv (𝓡 n) (𝓡 n) (G.embedding k) (c.symm (c x))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c x)
        ((mfderiv (𝓡 n) (𝓡 n) c.symm (c x)).inverse v)) = _
    rw [hxi.self_apply_inverse]
  rw [yLv] at hbound
  have aeF := congrArg (fun z : G.f9.carrier =>
    (g (G.subsequence k)).inner (G.embedding k z)
      (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) z v)
      (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) z v) ≤
      2 * G.adP.inner z v v) (c.left_inv hx.1)
  apply aeF.mp
  simpa only [w, hxi.self_apply_inverse] using hbound
theorem p7D {K : Set G.f9.carrier}
    (hK : @IsCompact G.f9.carrier G.f9.topologicalSpace K) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v : Qd (𝓡 n) x,
      (g (G.subsequence k)).inner (G.embedding k x)
        (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v)
        (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v) ≤
      2 * G.adP.inner x v v := by
  classical
  let : Qb G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  choose N hN hbound using fun q => G.kOk q
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun q (_ : q ∈ K) => N q)
    (fun q (_ : q ∈ K) => hN q)
  have hall := (Filter.eventually_all_finite s.finite_toSet).mpr
    (fun (q : K) (_ : q ∈ s) => hbound q)
  obtain ⟨j, hj⟩ := G.aoZ hK
  filter_upwards [hall, eventually_ge_atTop j] with k hk hjk x hx v
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hs hx)
  exact hk q hq x hxq (G.auQ hjk (hj hx)) v
end PoincareMT.M30.bep
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.dph
variable {X : Type*} [MetricSpace X]
theorem jK6
    (hsplit : ∀ x y : X, ∀ r ε : ℝ, 0 < r → 0 < ε → r < dist x y →
      ∃ z, dist x z = r ∧ dist z y < dist x y - r + ε)
    (p : X) {r : ℝ} (hr : 0 < r) :
    closure (ball p r) = closedBall p r := by
  apply subset_antisymm closure_ball_subset_closedBall
  intro x hx
  by_cases hxr : dist p x < r
  · exact subset_closure (by simpa only [mem_ball, dist_comm] using hxr)
  have heq : dist p x = r := by
    have hle : dist p x ≤ r := by simpa only [mem_closedBall, dist_comm] using hx
    exact le_antisymm hle (le_of_not_gt hxr)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := min (r / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨z, hpz, hzx⟩ := hsplit p x (r - δ) δ (by linarith) hδ (by rw [heq]; linarith)
  refine ⟨z, ?_, ?_⟩
  · rw [mem_ball, dist_comm, hpz]
    linarith
  · rw [dist_comm]
    rw [heq] at hzx
    linarith
variable [ProperSpace X]
theorem weL
    (hclosure : ∀ p : X, ∀ r : ℝ, 0 < r → closure (ball p r) = closedBall p r)
    (a : X → ℝ) (ha : Qp a) (hpos : ∀ x, 0 < a x) (p : X) :
    ∃ r : ℝ, 0 < r ∧ (∀ y ∈ ball p r, r ≤ a y) ∧
      ∃ x ∈ closedBall p r, a x = r := by
  let F := fun x ↦ max (dist p x) (a x)
  have hF : Qp F := (continuous_const.dist continuous_id).max ha
  have hp : p ∈ closedBall p (a p) := mem_closedBall_self (hpos p).le
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall p (a p)).exists_isMinOn ⟨p, hp⟩ hF.continuousOn
  let r := F x
  have hr : 0 < r := (hpos x).trans_le (le_max_right _ _)
  have hrp : r ≤ a p := by
    calc
      r ≤ F p := hmin hp
      _ = a p := by simp only [F, dist_self, max_eq_right (hpos p).le]
  have weM (y : X) : r ≤ F y := by
    by_cases hy : y ∈ closedBall p (a p)
    · exact hmin hy
    · have hy' : a p < dist p y := by
        simpa only [mem_closedBall, dist_comm, not_le] using hy
      exact hrp.trans (hy'.le.trans (le_max_left _ _))
  have hball (y : X) (hy : y ∈ ball p r) : r ≤ a y := by
    have hyd : dist p y < r := by simpa only [mem_ball, dist_comm] using hy
    by_contra hya
    exact (not_lt_of_ge (weM y)) (max_lt hyd (lt_of_not_ge hya))
  have apn : x ∈ closedBall p r := by
    simpa only [mem_closedBall, dist_comm] using (le_max_left (dist p x) (a x))
  have hcl : closure (ball p r) ⊆ {y | r ≤ a y} :=
    closure_minimal hball (isClosed_le continuous_const ha)
  rw [hclosure p r hr] at hcl
  exact ⟨r, hr, hball, x, apn, le_antisymm (le_max_right _ _) (hcl apn)⟩
theorem lFd {f : X → ℝ} (hf : Qp f) (p : X) (r : ℝ) :
    BddAbove (f '' ball p r) :=
  ((isCompact_closedBall p r).image hf).bddAbove.mono (image_mono ball_subset_closedBall)
theorem lFe
    (hclosure : ∀ p : X, ∀ r : ℝ, 0 < r → closure (ball p r) = closedBall p r)
    (f : X → ℝ) (hf : Qp f) (hpos : ∀ x, 0 < f x) (p : X) :
    ∃ r : ℝ, 0 < r ∧ sSup (f '' ball p r) = r⁻¹ ^ 2 ∧
      ∃ x ∈ closedBall p r, (Real.sqrt (f x))⁻¹ = r := by
  let a := fun x ↦ (Real.sqrt (f x))⁻¹
  have ha : Qp a := (Real.continuous_sqrt.comp hf).inv₀
    (fun x ↦ (Real.sqrt_pos.mpr (hpos x)).ne')
  have hapos : ∀ x, 0 < a x := fun x ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hpos x))
  obtain ⟨r, hr, jg, x, hx, hxr⟩ := weL hclosure a ha hapos p
  have j4 (y : X) (hy : y ∈ ball p r) : f y ≤ r⁻¹ ^ 2 := by
    have yT : Real.sqrt (f y) ≤ r⁻¹ := by
      simpa only [a, inv_inv] using inv_anti₀ hr (jg y hy)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (f y)) yT 2
    simpa only [Real.sq_sqrt (hpos y).le] using hsq
  have hxval : f x = r⁻¹ ^ 2 := by
    have yT := congrArg Inv.inv hxr
    change ((Real.sqrt (f x))⁻¹)⁻¹ = r⁻¹ at yT
    rw [inv_inv] at yT
    rw [← yT, Real.sq_sqrt (hpos x).le]
  have hne : (f '' ball p r).Nonempty := ⟨f p, mem_image_of_mem f (mem_ball_self hr)⟩
  have hbounded := lFd hf p r
  have weN : sSup (f '' ball p r) ≤ r⁻¹ ^ 2 := by
    apply csSup_le hne
    rintro _ ⟨y, hy, rfl⟩
    exact j4 y hy
  have hcl : closure (ball p r) ⊆ {y | f y ≤ sSup (f '' ball p r)} :=
    closure_minimal (fun y hy ↦ le_csSup hbounded (mem_image_of_mem f hy))
      (isClosed_le hf continuous_const)
  rw [hclosure p r hr] at hcl
  have heq : sSup (f '' ball p r) = r⁻¹ ^ 2 :=
    le_antisymm weN (hxval ▸ hcl hx)
  exact ⟨r, hr, heq, x, hx, hxr⟩
theorem pex
    (hclosure : ∀ p : X, ∀ r : ℝ, 0 < r → closure (ball p r) = closedBall p r)
    (f : X → ℝ) (hf : Qp f) (hpos : ∀ x, 0 < f x) (p : X) :
    ∃! r : ℝ, 0 < r ∧ sSup (f '' ball p r) = r⁻¹ ^ 2 := by
  obtain ⟨r, hr, heq, _⟩ := lFe hclosure f hf hpos p
  refine ⟨r, ⟨hr, heq⟩, ?_⟩
  intro s hs
  have acM {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
      (heu : sSup (f '' ball p u) = u⁻¹ ^ 2)
      (hev : sSup (f '' ball p v) = v⁻¹ ^ 2) : u ≤ v → v ≤ u := by
    intro huv
    have hsup : u⁻¹ ^ 2 ≤ v⁻¹ ^ 2 := by
      rw [← heu, ← hev]
      exact csSup_le_csSup (lFd hf p v)
        ⟨f p, mem_image_of_mem f (mem_ball_self hu)⟩ (image_mono (ball_subset_ball huv))
    by_contra hvu
    have hlt : u < v := lt_of_not_ge hvu
    have hinv : v⁻¹ < u⁻¹ := inv_strictAnti₀ hu hlt
    have hnonneg : 0 < v⁻¹ := inv_pos.mpr hv
    nlinarith
  rcases le_total s r with hsr | hrs
  · exact le_antisymm hsr (acM hs.1 hr hs.2 heq hsr)
  · exact le_antisymm (acM hr hs.1 heq hs.2 hrs) hrs
end PoincareMT.dph
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.gDg
variable {M N : Type u} [Qb M] [Qb N]
  (e : OpenPartialHomeomorph M N)
theorem gDh {S : Set M} (hS : S ⊆ e.source) : e.IsImage S (e '' S) := by
  apply OpenPartialHomeomorph.IsImage.of_image_eq
  rw [inter_eq_right.mpr hS,
    inter_eq_right.mpr ((image_mono hS).trans e.image_source_subset)]
theorem image_interior {S : Set M} (hS : S ⊆ e.source) :
    e '' interior S = interior (e '' S) := by
  have h := (gDh e hS).interior.image_eq
  rwa [inter_eq_right.mpr (interior_subset.trans hS),
    inter_eq_right.mpr (interior_subset.trans
      ((image_mono hS).trans e.image_source_subset))] at h
theorem image_closure [T2Space N] {S : Set M} (hS : Qm (closure S))
    (hsource : closure S ⊆ e.source) :
    e '' closure S = closure (e '' S) := by
  have hclosed := (hS.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
  have hsubset : closure (e '' S) ⊆ e '' closure S :=
    closure_minimal (image_mono subset_closure) hclosed
  have h := (gDh e (subset_closure.trans hsource)).closure.image_eq
  rwa [inter_eq_right.mpr hsource,
    inter_eq_right.mpr (hsubset.trans
      ((image_mono hsource).trans e.image_source_subset))] at h
theorem image_frontier [T2Space N] {S : Set M} (hS : Qm (closure S))
    (hsource : closure S ⊆ e.source) :
    e '' frontier S = frontier (e '' S) := by
  have htarget : closure (e '' S) ⊆ e.target := by
    rw [← image_closure e hS hsource]
    exact (image_mono hsource).trans e.image_source_subset
  have h := (gDh e (subset_closure.trans hsource)).frontier.image_eq
  rwa [inter_eq_right.mpr (frontier_subset_closure.trans hsource),
    inter_eq_right.mpr (frontier_subset_closure.trans htarget)] at h
end PoincareMT.gDg
namespace PoincareMT.nJ
variable {M N : Type u} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qy M] [BorelSpace M] [T3Space M]
  {g : RiemannianMetric 3 M} (A : nJ g)
  (e : OpenPartialHomeomorph M N) (hA : A.carrier ⊆ e.source)
include hA
theorem pde : IsOpen (e '' A.carrier) :=
  e.isOpen_image_of_subset_source A.rO hA
theorem pdg : Qm (e '' A.vQ) :=
  A.aCB.image_of_continuousOn
    (e.continuousOn.mono (A.a3e.trans hA))
theorem pdh :
    e '' A.core = interior (e '' A.vQ) := by
  rw [A.ar6]
  exact gDg.image_interior e (A.a3e.trans hA)
theorem pdi :
    e '' A.vQ = e '' A.carrier \ e '' A.j9.carrier := by
  rw [A.al8]
  exact (e.injOn.mono hA).image_sdiff_subset A.aoh
theorem pdj :
    e '' A.aa4 = e '' A.carrier ∩ frontier (e '' A.j9.carrier) := by
  have j6 := gDg.gDh e (A.aoh.trans hA)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := A.a87 ▸ hx
    exact ⟨mem_image_of_mem e hx'.1,
      (j6.frontier.apply_mem_iff (hA hx'.1)).mpr hx'.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, cW⟩
    refine ⟨x, ?_, rfl⟩
    rw [A.a87]
    exact ⟨hx, (j6.frontier.apply_mem_iff (hA hx)).mp cW⟩
theorem pdk :
    e '' A.aa4 ⊆
      closure (e '' A.j9.region (-A.epsilon⁻¹) (-A.epsilon⁻¹ / 2)) := by
  rintro _ ⟨x, hx, rfl⟩
  have wD := gDg.gDh e
    (show A.j9.region (-A.epsilon⁻¹) (-A.epsilon⁻¹ / 2) ⊆ e.source from
      fun _ hz ↦ hA (A.aoh hz.1))
  exact (wD.closure.apply_mem_iff (hA (A.aoY hx))).mpr
    (A.aUy hx)
variable [T2Space N]
theorem pdl :
    frontier (e '' A.vQ) = e '' A.aa4 := by
  rw [← gDg.image_frontier e
    (by simpa only [A.eSu.closure_eq] using A.aCB)
    (by simpa only [A.eSu.closure_eq] using
      A.a3e.trans hA), A.aFw]
variable [Qe (Qa ℝ (Fin 3)) N] [Qf (𝓡 3) ∞ N]
noncomputable def lEu
    (he : Qi (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    aRl A.aqJ A.puncture (e '' A.carrier) := by
  let F := A.aIN
  let : Qb F.model := F.az6
  let : Qe (Qa ℝ (Fin 3)) F.model := F.aEV
  let : Qf (𝓡 3) ∞ F.model := F.aKT
  refine
    { model := F.model
      az6 := F.az6
      aEV := F.aEV
      aKT := F.aKT
      aXi := F.aXi
      aZO := F.aZO
      forward := F.forward ∘ e.symm
      inverse := e ∘ F.inverse
      auh := fun y ↦ mem_image_of_mem e (F.auh y)
      tA := ?_
      z7 := ?_
      aa6 := ?_
      yF := ?_ }
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, e.left_inv (hA hx), F.tA x hx]
  · intro y
    simp only [Function.comp_apply, e.left_inv (hA (F.auh y)), F.z7]
  · apply F.aa6.comp (hei.mono ((image_mono hA).trans e.image_source_subset))
    rintro _ ⟨x, hx, rfl⟩
    simpa only [mem_preimage, e.left_inv (hA hx)] using hx
  · exact he.comp F.yF (fun y _ ↦ hA (F.auh y))
omit [T2Space N] [Qf (𝓡 3) ∞ N] in
theorem inN
    (he : Qi (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qi (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    ∀ y ∈ e '' A.aa4, ∃ V : Set N, ∃ f : N → ℝ,
      IsOpen V ∧ y ∈ V ∧ V ⊆ e '' A.carrier ∧
        (∀ z ∈ V, z ∈ e '' A.vQ ↔ f z ≤ 0) ∧ f y = 0 ∧
        Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V ∧
        ∃ d : Qd (𝓡 3) y, d ≠ 0 ∧ mvfderiv (𝓡 3) f y d ≠ 0 := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, f, hV, hxV, hVA, oW, hfzero, hf, d, hd, hdf⟩ :=
    A.bdR x hx
  have hVs : V ⊆ e.source := hVA.trans hA
  have hxs : x ∈ e.source := hVs hxV
  have gDi : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨fun _ hz ↦ (he _ hz).mdifferentiableWithinAt (by simp),
      fun _ hz ↦ (hei _ hz).mdifferentiableWithinAt (by simp)⟩
  refine ⟨e '' V, f ∘ e.symm, e.isOpen_image_of_subset_source hV hVs,
    mem_image_of_mem e hxV, image_mono hVA, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [(gDg.gDh e
      (A.a3e.trans hA)).apply_mem_iff (hVs hz)]
    simpa only [Function.comp_apply, e.left_inv (hVs hz)] using oW z hz
  · simpa only [Function.comp_apply, e.left_inv hxs] using hfzero
  · apply hf.comp (hei.mono ((image_mono hVs).trans e.image_source_subset))
    rintro _ ⟨z, hz, rfl⟩
    simpa only [mem_preimage, e.left_inv (hVs hz)] using hz
  · refine ⟨mfderiv (𝓡 3) (𝓡 3) e x d, ?_, ?_⟩
    · intro hzero
      apply hd
      have wL := congrArg (fun L ↦ L d) (gDi.symm_comp_deriv hxs)
      change mfderiv (𝓡 3) (𝓡 3) e.symm (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x d) = d at wL
      simpa only [hzero, map_zero, e.left_inv hxs] using wL.symm
    · have hfx : Ja (𝓡 3) 𝓘(ℝ, ℝ) f (e.symm (e x)) := by
        rw [e.left_inv hxs]
        exact ((hf x hxV).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
      have wL := congrArg (fun L ↦ L d) (gDi.symm_comp_deriv hxs)
      change mfderiv (𝓡 3) (𝓡 3) e.symm (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x d) = d at wL
      rw [mvfderiv_comp_apply (e x) hfx
        (gDi.mdifferentiableAt_symm (e.map_source hxs)), wL, e.left_inv hxs]
      exact hdf
end PoincareMT.nJ
end
section
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [T3Space M] [Qy M] [BorelSpace M]
  {g : RiemannianMetric 3 M} (N : d9 g)
noncomputable def boK (φ : ℝ → ℝ) : M → ℝ :=
  N.carrier.indicator (fun x => φ (N.dD x).2)
theorem es1 (φ : ℝ → ℝ) {x : M} (hx : x ∈ N.carrier) :
    N.boK φ x = φ (N.dD x).2 :=
  Set.indicator_of_mem hx _
theorem jBS (φ : ℝ → ℝ) {x : M}
    (hx : x ∉ N.carrier) : N.boK φ x = 0 :=
  Set.indicator_of_notMem hx _
theorem pfB {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : support φ ⊆ Icc a b) :
    support (N.boK φ) ⊆ N.cO '' (univ ×ˢ Icc a b) := by
  intro x hx
  change N.boK φ x ≠ 0 at hx
  have hxc : x ∈ N.carrier := by
    by_contra hn
    exact hx (N.jBS φ hn)
  have hφx : φ (N.dD x).2 ≠ 0 := by
    simpa only [N.es1 φ hxc] using hx
  refine ⟨N.dD x, ⟨mem_univ _, hφ hφx⟩, ?_⟩
  have hi := congrArg Subtype.val (N.dD_right x hxc)
  rw [N.cO_eq] at hi
  exact hi
theorem jBQ {φ : ℝ → ℝ} {a b : ℝ}
    (ha : -N.epsilon⁻¹ < a) (hb : b < N.epsilon⁻¹)
    (hs : Qh ℝ ∞ φ) (hφ : support φ ⊆ Icc a b) :
    Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ (N.boK φ) := by
  intro x
  by_cases hx : x ∈ N.carrier
  · have mJ := contMDiff_snd.contMDiffAt.comp x
      (N.afX.contMDiffAt (N.rO.mem_nhds hx))
    apply (hs.contMDiff.contMDiffAt.comp x mJ).congr_of_eventuallyEq
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.es1 φ hy
  · let K := N.cO '' (univ ×ˢ Icc a b)
    have hK : Qm K := N.aOz ha hb
    have hxK : x ∉ K := by
      rintro ⟨z, hz, rfl⟩
      let zd : axX N.epsilon :=
        (z.1, ⟨z.2, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩)
      apply hx
      have hm := (N.coordinate zd).property
      rw [N.cO_eq] at hm
      exact hm
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    by_contra hn
    exact hy (N.pfB hφ hn)
theorem fgU (D : aO g) {φ : ℝ → ℝ}
    (hφ : Qh ℝ ∞ φ) {x : M} (hx : x ∈ N.carrier) :
    D.gradient (N.boK φ) x =
      deriv φ (N.dD x).2 •
        D.gradient (fun y => (N.dD y).2) x := by
  have he : N.boK φ =ᶠ[𝓝 x]
      φ ∘ (fun y => (N.dD y).2) := by
    filter_upwards [N.rO.mem_nhds hx] with y hy
    exact N.es1 φ hy
  have hg : D.gradient (N.boK φ) x =
      D.gradient (φ ∘ (fun y => (N.dD y).2)) x := by
    unfold aO.gradient mvfderiv
    rw [he.mfderiv_eq, he.eq_of_nhds]
  rw [hg]
  exact D.cx0
    ((contMDiff_snd.contMDiffAt.comp x
      (N.afX.contMDiffAt
        (N.rO.mem_nhds hx))).mdifferentiableAt (by simp))
    (hφ.differentiable (by simp) _)
end PoincareMT.d9
end
section
open Set
open scoped InnerProductSpace Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.d9
universe u
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qy M] [BorelSpace M]
  [T2Space M] [T3Space M]
theorem wky
    {f v acc : ℝ → ℝ} {L r ε α C δ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (aHu : ε < 1 / 2)
    (hL : r / (100 * ε) < L)
    (hpos : 0 < (r * Real.sqrt (1 + ε))⁻¹ -
      C / (r / (200 * Real.sqrt ε)) - δ * (r / (200 * Real.sqrt ε)))
    (fkw : 1 - α ≤ r * ((r * Real.sqrt (1 + ε))⁻¹ -
      C / (r / (200 * Real.sqrt ε)) - δ * (r / (200 * Real.sqrt ε))))
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ u ∈ Icc 0 L, Qs v (acc u) u)
    (hacc : ∀ u ∈ Icc 0 L, |acc u| ≤ δ)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      a ≤ b → b - a ≤ r * Real.sqrt (1 + ε) * (|f b - f a| + C))
    (aAg : f 0 < f L) :
    ∀ t ∈ Icc 0 L, 1 - α ≤ r * v t := by
  have nW := wkb hr hε aHu hL hf hv hacc hmin
    aAg hpos
  intro t ht
  have hvt := nW t ht
  have hmul := mul_le_mul_of_nonneg_left hvt hr.le
  nlinarith [fkw, hmul]
theorem pgv
    {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qf (𝓡 3) ∞ M]
    {f v acc : ℝ → ℝ} {L r ε α C δ : ℝ}
    (g : RiemannianMetric 3 M) (U : Set M)
    {x : ℝ → M}
    (hr : 0 < r) (hε : 0 < ε) (aHu : ε < 1 / 2)
    (hL : r / (100 * ε) < L)
    (hpos : 0 < (r * Real.sqrt (1 + ε))⁻¹ -
      C / (r / (200 * Real.sqrt ε)) - δ * (r / (200 * Real.sqrt ε)))
    (fkw : 1 - α ≤ r * ((r * Real.sqrt (1 + ε))⁻¹ -
      C / (r / (200 * Real.sqrt ε)) - δ * (r / (200 * Real.sqrt ε))))
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ u ∈ Icc 0 L, Qs v (acc u) u)
    (hacc : ∀ u ∈ Icc 0 L, |acc u| ≤ δ)
    (hC : 0 ≤ C)
    (ahG : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → ENNReal.ofReal (b - a) ≤
        adk g U (x a) (x b))
    (dcA : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → adk g U (x a) (x b) ≤
        ENNReal.ofReal (r * Real.sqrt (1 + ε) *
          (|f b - f a| + C)))
    (aAg : f 0 < f L) :
    ∀ t ∈ Icc 0 L, 1 - α ≤ r * v t := by
  have hmin := wkz g U
    hr.le hε.le hC ahG dcA
  exact wky hr hε aHu hL hpos
    fkw hf hv hacc hmin aAg
theorem wkk
    {g : RiemannianMetric 3 M} (N : d9 g)
    {f v acc : ℝ → ℝ} {L α C δ : ℝ} {x : ℝ → M}
    (hL : N.scale / (100 * N.epsilon) < L)
    (hpos : 0 < (N.scale * Real.sqrt (1 + N.epsilon))⁻¹ -
      C / (N.scale / (200 * Real.sqrt N.epsilon)) -
      δ * (N.scale / (200 * Real.sqrt N.epsilon)))
    (fkw : 1 - α ≤ N.scale *
      ((N.scale * Real.sqrt (1 + N.epsilon))⁻¹ -
        C / (N.scale / (200 * Real.sqrt N.epsilon)) -
        δ * (N.scale / (200 * Real.sqrt N.epsilon))))
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ u ∈ Icc 0 L, Qs v (acc u) u)
    (hacc : ∀ u ∈ Icc 0 L, |acc u| ≤ δ)
    (hC : 0 ≤ C)
    (ahG : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → ENNReal.ofReal (b - a) ≤
        adk g N.carrier (x a) (x b))
    (dcA : ∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
      a ≤ b → adk g N.carrier (x a) (x b) ≤
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) *
          (|f b - f a| + C)))
    (aAg : f 0 < f L) :
    ∀ t ∈ Icc 0 L, 1 - α ≤ N.scale * v t := by
  exact pgv g N.carrier
    N.iO N.epsilon_pos N.aiJ hL hpos fkw hf hv hacc hC
    ahG dcA aAg
end PoincareMT.d9
end
section
open Set
namespace Poincare.Topology
theorem pfI
    {M : Type*} [Qb M]
    (h : M ≃ₜ Qa ℝ (Fin 3))
    {S₁ A₁ B₁ S₂ A₂ B₂ : Set M}
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁) (glP : IsPreconnected B₂)
    (cq4 : Disjoint A₁ B₁) (cyp : Disjoint A₂ B₂)
    (a8F : A₁ ∪ B₁ = S₁ᶜ) (cOr : A₂ ∪ B₂ = S₂ᶜ)
    (fDo : frontier B₁ = S₁) (fDp : frontier B₂ = S₂)
    (hAb : Bornology.IsBounded (h '' A₁))
    (hBu : ¬ Bornology.IsBounded (h '' B₂)) (hS : S₁ ⊆ A₂) :
    closure A₁ ⊆ A₂ := by
  have whY : B₂ ⊆ A₁ ∪ B₁ := by
    intro x hx
    rw [a8F]
    exact fun hxS => Set.disjoint_left.mp cyp (hS hxS) hx
  have whZ : B₂ ⊆ B₁ := by
    rcases glP.subset_or_subset hA₁ hB₁ cq4 whY with hleft | hright
    · exact False.elim (hBu (hAb.subset (image_mono hleft)))
    · exact hright
  have wh0 := cq4.closure_left hB₁
  intro x hx
  by_contra pfJ
  have wh1 : x ∈ closure B₂ := by
    rw [closure_eq_self_union_frontier, fDp]
    by_cases wh2 : x ∈ S₂
    · exact Or.inr wh2
    · have bci : x ∈ A₂ ∪ B₂ := by rwa [cOr]
      exact Or.inl (bci.resolve_left pfJ)
  have pfK := closure_mono whZ wh1
  rw [closure_eq_self_union_frontier, fDo] at pfK
  rcases pfK with hxB₁ | wh3
  · exact Set.disjoint_left.mp wh0 hx hxB₁
  · exact pfJ (hS wh3)
theorem sDz
    {M : Type*} [Qb M]
    (h : M ≃ₜ Qa ℝ (Fin 3))
    {S₁ A₁ B₁ S₂ A₂ B₂ : Set M}
    (hS₁ : IsConnected S₁) (hS₂ : IsConnected S₂)
    (jgc : IsPreconnected A₁)
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂)
    (jgd : IsPreconnected B₁) (glP : IsPreconnected B₂)
    (cq4 : Disjoint A₁ B₁) (cyp : Disjoint A₂ B₂)
    (a8F : A₁ ∪ B₁ = S₁ᶜ) (cOr : A₂ ∪ B₂ = S₂ᶜ)
    (eHP : frontier A₁ = S₁)
    (fDo : frontier B₁ = S₁) (fDp : frontier B₂ = S₂)
    (wh4 : Bornology.IsBounded (h '' A₁))
    (wh5 : Bornology.IsBounded (h '' A₂))
    (wh6 : ¬ Bornology.IsBounded (h '' B₁))
    (wh7 : ¬ Bornology.IsBounded (h '' B₂))
    (fhj : Disjoint S₁ S₂) (agh : (A₁ ∩ A₂).Nonempty) :
    closure A₁ ⊆ A₂ ∨ closure A₂ ⊆ A₁ := by
  have wh8 : S₁ ⊆ A₂ ∪ B₂ := by
    rw [cOr]
    exact fhj.subset_compl_right
  rcases hS₁.isPreconnected.subset_or_subset hA₂ hB₂ cyp wh8 with hleft | hright
  · exact Or.inl (pfI h hA₁ hB₁ glP
      cq4 cyp a8F cOr fDo fDp wh4 wh7 hleft)
  have wh9 : S₂ ⊆ A₁ ∪ B₁ := by
    rw [a8F]
    exact fhj.symm.subset_compl_right
  rcases hS₂.isPreconnected.subset_or_subset hA₁ hB₁ cq4 wh9 with hleft | wia
  · exact Or.inr (pfI h hA₂ hB₂ jgd
      cyp cq4 cOr a8F fDp fDo wh5 wh6 hleft)
  have wib : A₁ ⊆ A₂ ∪ B₂ := by
    intro x hx
    rw [cOr]
    exact fun hxS => Set.disjoint_left.mp cq4 hx (wia hxS)
  rcases jgc.subset_or_subset hA₂ hB₂ cyp wib with lU | abY
  · obtain ⟨x, hx⟩ := hS₁.nonempty
    have an3 : x ∈ closure A₁ := frontier_subset_closure (eHP.symm ▸ hx)
    exact False.elim (Set.disjoint_left.mp (cyp.closure_left hB₂)
      (closure_mono lU an3) (hright hx))
  · obtain ⟨x, hx₁, hx₂⟩ := agh
    exact False.elim (Set.disjoint_left.mp cyp hx₂ (abY hx₁))
end Poincare.Topology
open scoped Manifold ContDiff
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qy M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem sDC
    (N₁ N₂ : d9 g) {A₁ B₁ A₂ B₂ : Set M}
    (hA₁ : IsOpen A₁) (hB₁ : IsOpen B₁)
    (hA₂ : IsOpen A₂) (hB₂ : IsOpen B₂)
    (cq4 : Disjoint A₁ B₁) (cyp : Disjoint A₂ B₂)
    (a8F : A₁ ∪ B₁ = N₁.lKᶜ)
    (cOr : A₂ ∪ B₂ = N₂.lKᶜ)
    (eHP : frontier A₁ = N₁.lK)
    (ach : Disjoint N₁.carrier N₂.carrier)
    (ake : closure A₁ ⊆ A₂) :
    N₁.carrier ⊆ A₂ ∧ Disjoint A₁ N₂.carrier ∧ A₁ ⊆ A₂ := by
  have pfL : A₁ ⊆ A₂ := subset_closure.trans ake
  have b1p : N₁.center ∈ A₂ := ake
    (frontier_subset_closure (eHP.symm ▸ N₁.aay))
  have wic : N₁.carrier ⊆ A₂ ∪ B₂ := by
    rw [cOr]
    exact (ach.mono_right N₂.abQ).subset_compl_right
  have wid : N₁.carrier ⊆ A₂ := by
    rcases N₁.aNT.isPreconnected.subset_or_subset
      hA₂ hB₂ cyp wic with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp cyp b1p
        (h (N₁.abQ N₁.aay)))
  have wie : N₂.carrier ⊆ A₁ ∪ B₁ := by
    rw [a8F]
    exact (ach.symm.mono_right N₁.abQ).subset_compl_right
  have wif : N₂.carrier ⊆ B₁ := by
    rcases N₂.aNT.isPreconnected.subset_or_subset
      hA₁ hB₁ cq4 wie with h | h
    · have hc : N₂.center ∈ A₂ ∪ B₂ := Or.inl (pfL
        (h (N₂.abQ N₂.aay)))
      rw [cOr] at hc
      exact False.elim (hc N₂.aay)
    · exact h
  exact ⟨wid, cq4.mono_right wif, pfL⟩
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.t2Space
variable {n : ℕ} {C : ℕ → d5.{0} n}
  {g : ∀ k, ℝ → (C k).metric} {p : ∀ k, (C k).carrier} {T : ℝ}
theorem aoZ
    (G : al3 C g p T)
    {K : Set G.f9.carrier} (hK : Qm K) :
    ∃ j, K ⊆ G.exhaustion j := by
  have hmono : Monotone G.exhaustion :=
    monotone_nat_of_le_succ G.aM9
  exact hK.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) hmono.directed_le
end PoincareMT.al3
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.adL
theorem zmT
    {n : ℕ} {T' T : ℝ} {S : auw n T' T}
    (G : adL S) (j k : ℕ)
    {s : ℝ} (hs : s ∈ Ioo T' T)
    {x : G.f9.carrier}
    (v : G.f9.tangent x)
    (lZ : ∀ u w : G.f9.tangent x,
      G.f9.bJH (G.m4.w9 s) x u ≤ 1 →
      G.f9.bJH (G.m4.w9 s) x w ≤ 1 →
      |aL1 G.m4 (S.flow (G.subsequence k))
          (G.embedding k) s x u w -
        G.f9.aGK (G.m4.w9 s) x u w| < 1)
    : aL1 G.m4 (S.flow (G.subsequence k)) (G.embedding k)
          s x v v ≤
        2 * G.f9.aGK (G.m4.w9 s) x v v := by
  letI : Qb G.f9.carrier := G.f9.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  letI : Qf (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let C := S.carrier (G.subsequence k)
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let q := aL1 G.m4 (S.flow (G.subsequence k))
    (G.embedding k) s x
  let g := G.f9.aGK (G.m4.w9 s) x
  let a := G.f9.bJH (G.m4.w9 s) x v
  by_cases hv : v = 0
  · subst v
    simp [q, g, a, aL1, d5.bJH,
      d5.aGK, RiemannianMetric.cV]
  have ha : 0 < a := by
    dsimp [a, d5.bJH, d5.aGK]
    exact Real.sqrt_pos.2 ((G.m4.w9 s).pos x v hv)
  let u : G.f9.tangent x := a⁻¹ • v
  have hu : G.f9.bJH (G.m4.w9 s) x u = 1 := by
    dsimp [u, d5.bJH, d5.aGK]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have ha2 : a ^ 2 = ((G.m4.w9 s).inner x) v v :=
      Real.sq_sqrt (le_of_lt ((G.m4.w9 s).pos x v hv))
    have hainv : a⁻¹ ^ 2 * a ^ 2 = 1 := by
      field_simp
    rw [show a⁻¹ * (a⁻¹ * ((G.m4.w9 s).inner x) v v) =
      a⁻¹ ^ 2 * a ^ 2 by rw [ha2]; ring]
    rw [hainv, Real.sqrt_one]
  have hc := lZ u u hu.le hu.le
  have hq : q u u ≤ g u u + 1 := by
    have := (le_abs_self (q u u - g u u)).trans_lt hc
    linarith
  have hqv : q v v ≤ 2 * g v v := by
    simp only [u, q, g, aL1, d5.aGK,
      map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at hq
    dsimp [a, d5.bJH, d5.aGK] at hu
    dsimp [g, d5.aGK]
    dsimp [q, aL1]
    have ha2 : a ^ 2 = ((G.m4.w9 s).inner x) v v := Real.sq_sqrt
      (le_of_lt ((G.m4.w9 s).pos x v hv))
    have hainv : a⁻¹ ^ 2 * a ^ 2 = 1 := by field_simp
    nlinarith [ha2, hainv]
  exact hqv
end PoincareMT.adL
namespace PoincareMT
variable {n : ℕ} {T' T : ℝ} {L C : d5 n}
theorem aNa.zmU
    {F : anZ n T' T L} {G : anZ n T' T C}
    {domain : Set (ℝ × L.carrier)}
    (e : aNa F G domain)
    {s : ℝ} {γ : ℝ → L.carrier}
    (hbound :
      letI : Qb L.carrier := L.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) L.carrier := L.chartedSpace
      letI : Qf (𝓡 n) ∞ L.carrier := L.isManifold
      letI : Qb C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
      ∀ u ∈ Icc (0 : ℝ) 1,
        C.bJH (G.flow.metric s) ((e.toFun (s, γ u)).2)
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
              (fun z ↦ (e.toFun (s, γ z)).2) u 1) ≤
          Real.sqrt 2 * L.bJH (F.flow.metric s) (γ u)
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)) :
    letI : Qb L.carrier := L.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) L.carrier := L.chartedSpace
    letI : Qf (𝓡 n) ∞ L.carrier := L.isManifold
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    (G.flow.metric s).pathELength (fun z ↦ (e.toFun (s, γ z)).2) 0 1 ≤
      ENNReal.ofReal (Real.sqrt 2) * (F.flow.metric s).pathELength γ 0 1 := by
  letI : Qb L.carrier := L.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) L.carrier := L.chartedSpace
  letI : Qf (𝓡 n) ∞ L.carrier := L.isManifold
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  rw [RiemannianMetric.aUb,
    RiemannianMetric.aUb]
  calc
    (∫⁻ u in Icc (0 : ℝ) 1,
        ENNReal.ofReal
          ((G.flow.metric s).cV (e.toFun (s, γ u)).2
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
              (fun z ↦ (e.toFun (s, γ z)).2) u 1))) ≤
      ∫⁻ u in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt 2 *
          (F.flow.metric s).cV (γ u)
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact ENNReal.ofReal_le_ofReal (hbound u hu)
    _ = ∫⁻ u in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.sqrt 2) *
          ENNReal.ofReal ((F.flow.metric s).cV (γ u)
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)) := by
      congr 1
      funext u
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt 2)]
    _ = ENNReal.ofReal (Real.sqrt 2) *
        ∫⁻ u in Icc (0 : ℝ) 1,
          ENNReal.ofReal ((F.flow.metric s).cV (γ u)
            (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)) := by
      rw [lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {C D : d5 n}
  {F : anZ n T' T C} {G : anZ n T' T D}
  {U : Set C.carrier}
theorem aVQ
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U) {t : ℝ} (ht : t ∈ Ioo T' T)
    {x : C.carrier} (hx : x ∈ U) :
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qb D.carrier := D.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
    Qr (𝓡 n) (𝓡 n) ∞ (fun y ↦ (e.toFun (t, y)).2) x := by
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  letI : Qb D.carrier := D.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  have hdomain : Ioo T' T ×ˢ U ∈ 𝓝 (t, x) := by
    exact (isOpen_Ioo.prod hU).mem_nhds ⟨ht, hx⟩
  have lSb := e.cuy.contMDiffAt hdomain
  have sO : Qr (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun y : C.carrier ↦ (t, y)) x := by
    exact contMDiffAt_const.prodMk contMDiffAt_id
  exact (lSb.comp x sO).snd
theorem f0Z
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U) {t : ℝ} (ht : t ∈ Ioo T' T)
    {x : C.carrier} (hx : x ∈ U) :
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qb D.carrier := D.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y ↦ (e.toFun (t, y)).2) x) := by
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  letI : Qb D.carrier := D.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  let f : C.carrier → D.carrier := fun y ↦ (e.toFun (t, y)).2
  let g : D.carrier → C.carrier := fun y ↦ (e.inverse (t, y)).2
  have hpair (y : C.carrier) : e.toFun (t, y) = (t, f y) :=
    Prod.ext (e.bv0 t y) rfl
  have hmaps : MapsTo (fun y : D.carrier ↦ (t, y)) (f '' U)
      (e.toFun '' (Ioo T' T ×ˢ U)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(t, y), ⟨ht, hy⟩, hpair y⟩
  have hinv : ContMDiffWithinAt (𝓡 n) (𝓡 n) ∞ g (f '' U) (f x) := by
    have hs := e.cBr (t, f x) (hmaps ⟨x, hx, rfl⟩)
    have sO : ContMDiffWithinAt (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : D.carrier ↦ (t, y)) (f '' U) (f x) :=
      contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
    exact (hs.comp (f x) sO hmaps).snd
  have hleft : ∀ y ∈ U, (g ∘ f) y = id y := by
    intro y hy
    have h := congrArg Prod.snd (e.tA (t, y) ⟨ht, hy⟩)
    simpa only [hpair, Function.comp_apply, id_eq, g] using h
  have hf : Ja (𝓡 n) (𝓡 n) f x :=
    (e.aVQ hU ht hx).mdifferentiableAt (by simp)
  have hu : UniqueMDiffWithinAt (𝓡 n) U x := hU.uniqueMDiffWithinAt hx
  have hcomp := mfderivWithin_comp x (hinv.mdifferentiableWithinAt (by simp))
    hf.mdifferentiableWithinAt (fun y hy ↦ ⟨y, hy, rfl⟩) hu
  rw [mfderivWithin_congr_of_mem hleft hx, mfderivWithin_id hu,
    mfderivWithin_eq_mfderiv hu hf] at hcomp
  change Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)
  intro v w hvw
  have h := congrArg (mfderivWithin (𝓡 n) (𝓡 n) g (f '' U) (f x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
theorem dcy
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen C.carrier C.topologicalSpace U) {t : ℝ} (ht : t ∈ Ioo T' T)
    {x : C.carrier} (hx : x ∈ U) :
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qb D.carrier := D.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (fun y ↦ (e.toFun (t, y)).2) x) := by
  letI : Qb C.carrier := C.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  letI : Qb D.carrier := D.topologicalSpace
  letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  have hi := e.f0Z hU ht hx
  have hfin : Module.finrank ℝ (Qd (𝓡 n) x) =
      Module.finrank ℝ (Qd (𝓡 n) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    rfl
  letI : FiniteDimensional ℝ (Qd (𝓡 n) x) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
  letI : FiniteDimensional ℝ (Qd (𝓡 n) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
  refine ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi
end PoincareMT.aNa
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
include hD he
theorem llV
    {i j : ι} {x : X i} {K : Set (X j)} (hK : Qm K)
    (himage : ∃ᶠ k in atTop, e k i x ∈ e k j '' K) :
    ∃ y ∈ K, D i j (x, y) = 0 := by
  obtain ⟨k, y, hy, _⟩ := himage.exists
  obtain ⟨σ, hσ, hrep⟩ := subseq_forall_of_frequently
    (x := id) (p := fun k => e k i x ∈ e k j '' K) tendsto_id himage
  exact mnz
    (M := fun k => M (σ k)) (e := fun k => e (σ k))
    (fun i j x y => (hD i j x y).comp hσ) L (fun k => he (σ k)) hK ⟨y, hy⟩
    (Eventually.of_forall hrep)
theorem znf
    (s : Finset ι) (K : ∀ j, Set (X j)) (hK : ∀ j ∈ s, Qm (K j))
    {i : ι} {x : X i}
    (himage : ∀ᶠ k in atTop, ∃ j ∈ s, e k i x ∈ e k j '' K j) :
    ∃ j ∈ s, ∃ y ∈ K j, D i j (x, y) = 0 := by
  obtain ⟨j, hjs, hj⟩ := s.frequently_exists.mp himage.frequently
  obtain ⟨y, hy, hzero⟩ := llV hD L he (hK j hjs) hj
  exact ⟨j, hjs, y, hy, hzero⟩
theorem zng
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (s : Finset ι) (K : ∀ j, Set (X j)) (hK : ∀ j ∈ s, Qm (K j))
    {i₀ : ι} (p : X i₀) (R : ℝ)
    (hcover : ∀ᶠ k in atTop, ball (e k i₀ p) R ⊆ ⋃ j ∈ s, e k j '' K j) :
    Qm (⋃ j ∈ s, O.include j '' K j) ∧
      ∀ i (x : X i), D i₀ i (p, x) < R →
        O.include i x ∈ ⋃ j ∈ s, O.include j '' K j := by
  constructor
  · exact s.finite_toSet.isCompact_biUnion fun j hj =>
      (hK j hj).image (O.buM j).continuous
  · intro i x hx
    have hdist : ∀ᶠ k in atTop, dist (e k i x) (e k i₀ p) < R := by
      simpa only [dist_comm] using (hD i₀ i p x).eventually (gt_mem_nhds hx)
    have hrep : ∀ᶠ k in atTop, ∃ j ∈ s, e k i x ∈ e k j '' K j := by
      filter_upwards [hcover, hdist] with k hk hd
      simpa only [mem_iUnion, exists_prop] using hk hd
    obtain ⟨j, hjs, y, hy, hzero⟩ :=
      znf hD L he s K hK hrep
    have heq : O.include i x = O.include j y := Quotient.sound ((hrel i j x y).mpr hzero)
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, y, hy, heq.symm⟩⟩
end PoincareMT.adN
end
section
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
noncomputable def azr {i j : ι} (f : Piece U i → Piece U j)
    (x : Qa ℝ (Fin n)) : Qa ℝ (Fin n) :=
  f ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm x)
@[simp] theorem dBD {i j : ι}
    (f : Piece U i → Piece U j) (x : Piece U i) :
    azr U hU f x = (f x : Qa ℝ (Fin n)) := by
  simp [azr, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
theorem pGF {i j : ι} {f : Piece U i → Piece U j}
    {V : Set (Piece U i)}
    (hf : letI : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Qi (𝓡 n) (𝓡 n) ∞ f V) :
    Qo ℝ ∞ (azr U hU f) (Subtype.val '' V) := by
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hinv := contMDiffOn_isOpenEmbedding_symm (I := 𝓡 n) (n := ∞)
    (hU i).isOpenEmbedding_subtypeVal
  have hval := contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞)
    (hU j).isOpenEmbedding_subtypeVal
  have hmap : MapsTo ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph.symm)
      (Subtype.val '' V) V := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hx
  exact (hval.comp_contMDiffOn
    (hf.comp (hinv.mono (image_subset_range _ _)) hmap)).contDiffOn
theorem znv {i j : ι} {f : Piece U i → Piece U j}
    {V : Set (Piece U i)}
    (hf : Qo ℝ ∞ (azr U hU f) (Subtype.val '' V)) :
    letI : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    Qi (𝓡 n) (𝓡 n) ∞ f V := by
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hval := contMDiff_isOpenEmbedding (I := 𝓡 n) (n := ∞)
    (hU i).isOpenEmbedding_subtypeVal
  have jU := hf.contMDiffOn.comp hval.contMDiffOn (mapsTo_image _ _)
  have hinv := contMDiffOn_isOpenEmbedding_symm (I := 𝓡 n) (n := ∞)
    (hU j).isOpenEmbedding_subtypeVal
  have hmap : MapsTo (fun x : Piece U i => azr U hU f x)
      V (range (Subtype.val : Piece U j → Qa ℝ (Fin n))) := by
    intro x hx
    exact ⟨f x, (dBD U hU f x).symm⟩
  apply (hinv.comp jU hmap).congr
  intro x hx
  simp only [Function.comp_apply, dBD,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
set_option backward.isDefEq.respectTransparency false in
theorem pGm {i j : ι} {f : Piece U i → Piece U j}
    (x : Piece U i)
    (hf : letI : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      Ja (𝓡 n) (𝓡 n) f x) :
    letI : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ (azr U hU f) x := by
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  rw [mfderiv, if_pos hf]
  change fderivWithin ℝ (azr U hU f) (range id) x = _
  rw [range_id, fderivWithin_univ]
variable {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn in
omit [∀ k, Qf (𝓡 n) ∞ (M k)]
  [∀ k, Qe (Qa ℝ (Fin n)) (M k)] in
theorem gHy (i j : ι)
    {x : Qa ℝ (Fin n)}
    (hx : x ∈ Subtype.val '' overlap (fun i j => D i j) i j) :
    Tendsto (fun k => azr U hU
      (fun y => Function.invFun (e k j) (e k i y)) x) atTop
      (𝓝 (azr U hU (transition (fun i j => D i j) i j) x)) := by
  let : ∀ i, Jb (Piece U i) := fun i => (hU i).locallyCompactSpace
  obtain ⟨x, hx, rfl⟩ := hx
  simp only [dBD]
  exact continuous_subtype_val.continuousAt.tendsto.comp
    (qkv hD L he c hc jG hopen hconn hx)
include hD he hc jG hopen hconn hsmooth in
theorem iGc (i j : ι)
    {x : Qa ℝ (Fin n)}
    (hx : x ∈ Subtype.val '' overlap (fun i j => D i j) i j) :
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧
      V ⊆ Subtype.val '' overlap (fun i j => D i j) i j ∧
      ∀ᶠ k in atTop, Qo ℝ ∞
        (azr U hU (fun y => Function.invFun (e k j) (e k i y))) V := by
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qf (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Jb (Piece U i) := fun i => (hU i).locallyCompactSpace
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨V, hV, hxV, znw, bhe⟩ :=
    znx hD L he c hc jG hopen hconn hsmooth hx
  refine ⟨Subtype.val '' V, (hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hV,
    mem_image_of_mem _ hxV, image_mono znw, ?_⟩
  exact bhe.mono fun k hk => pGF U hU hk
include hD he hc jG hopen hconn hsmooth in
theorem cIh
    (hbound : ∀ i j, ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x)))) :
    letI : ∀ i, Jb (Piece U i) := fun i => (hU i).locallyCompactSpace
    buN U hU (a7W hD L he c hc jG hopen hconn) := by
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qf (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Jb (Piece U i) := fun i => (hU i).locallyCompactSpace
  intro i j
  apply znv U hU
  exact gp3
    (fun _ hx => gHy U hU hD L he c hc jG hopen hconn
      i j hx)
    (fun _ hx => iGc U hU hD L he c hc
      jG hopen hconn hsmooth i j hx) (hbound i j)
include hD he hc jG hopen hconn hsmooth in
theorem pGk (i j : ι)
    (hbound : ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    (m : ℕ) {x : Qa ℝ (Fin n)}
    (hx : x ∈ Subtype.val '' overlap (fun i j => D i j) i j) :
    Tendsto (fun k => iteratedFDeriv ℝ m (azr U hU
      (fun y => Function.invFun (e k j) (e k i y))) x) atTop
      (𝓝 (iteratedFDeriv ℝ m
        (azr U hU (transition (fun i j => D i j) i j)) x)) :=
  qko
    (fun _ hx => gHy U hU hD L he c hc jG hopen hconn
      i j hx)
    (fun _ hx => iGc U hU hD L he c hc
      jG hopen hconn hsmooth i j hx) hbound m hx
include hD he hc jG hopen hconn hsmooth in
theorem zny (i j : ι)
    (hbound : ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    (m : ℕ) {K : Set (Qa ℝ (Fin n))} (hK : Qm K)
    (hKU : K ⊆ Subtype.val '' overlap (fun i j => D i j) i j) :
    Qu (fun k => iteratedFDeriv ℝ m (azr U hU
      (fun y => Function.invFun (e k j) (e k i y))))
      (iteratedFDeriv ℝ m
        (azr U hU (transition (fun i j => D i j) i j))) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  exact (gK8
    (fun _ hx => gHy U hU hD L he c hc jG hopen hconn
      i j hx)
    (fun _ hx => iGc U hU hD L he c hc
      jG hopen hconn hsmooth i j hx) hbound m).mono hKU
end PoincareMT.adN
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {C D : d5 n}
    (F : anZ n T' T C) (G : anZ n T' T D)
    {U : Set C.carrier}
    (hU : @IsOpen C.carrier C.topologicalSpace U) (f : C.carrier → D.carrier)
    (hemb : letI : Qb C.carrier := C.topologicalSpace
      letI : Qb D.carrier := D.topologicalSpace
      Topology.IsOpenEmbedding (fun x : U => f x))
    (hf : letI : Qb C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      letI : Qb D.carrier := D.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ f U)
    (I : Set ℝ) (q : C.carrier) (a b : Fin n)
theorem zn1
    (t : ℝ) (x : Qa ℝ (Fin n))
    (hx : letI : Qb C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      x ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm x ∈ U) :
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qb D.carrier := D.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
    C.ahT q (aL1 F G (cvw F G hU f hemb hf I))
      a b (t, x) =
        (G.flow.metric t).c7 (f ∘ (extChartAt (𝓡 n) q).symm) x
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b) := by
  let : Qb C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qb D.carrier := D.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  let c := extChartAt (𝓡 n) q
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hx.1).contMDiffAt
    (extChartAt_target_mem_nhds' hx.1)
  have hd : mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x =
      (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)).comp
        (mfderiv (𝓡 n) (𝓡 n) c.symm x) :=
    mfderiv_comp x ((hf ⟨c.symm x, hx.2⟩).contMDiffAt.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
  change (G.flow.metric t).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x (EuclideanSpace.basisFun (Fin n) ℝ a)))
      (mfderiv (𝓡 n) (𝓡 n) f (c.symm x)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x (EuclideanSpace.basisFun (Fin n) ℝ b))) =
    (G.flow.metric t).inner (f (c.symm x))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ a))
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) x (EuclideanSpace.basisFun (Fin n) ℝ b))
  erw [hd]
  rfl
theorem znY
    (r : ℕ) (p : ℝ × Qa ℝ (Fin n))
    (hp : letI : Qb C.carrier := C.topologicalSpace
      letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p.2 ∈ (extChartAt (𝓡 n) q).target ∧ (extChartAt (𝓡 n) q).symm p.2 ∈ U) :
    letI : Qb C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qf (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qb D.carrier := D.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qf (𝓡 n) ∞ D.carrier := D.isManifold
    iteratedFDeriv ℝ r
      (C.ahT q (aL1 F G (cvw F G hU f hemb hf I)) a b) p =
    iteratedFDeriv ℝ r
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (G.flow.metric z.1).c7 (f ∘ (extChartAt (𝓡 n) q).symm) z.2
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) p := by
  let : Qb C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qf (𝓡 n) ∞ C.carrier := C.isManifold
  let : Qb D.carrier := D.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  let : Qf (𝓡 n) ∞ D.carrier := D.isManifold
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp.1).contMDiffAt
    (extChartAt_target_mem_nhds' hp.1)
  have heq :
      (C.ahT q (aL1 F G (cvw F G hU f hemb hf I)) a b)
        =ᶠ[𝓝 p]
      (fun z : ℝ × Qa ℝ (Fin n) =>
        (G.flow.metric z.1).c7 (f ∘ (extChartAt (𝓡 n) q).symm) z.2
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) := by
    filter_upwards
      [continuousAt_snd.preimage_mem_nhds (extChartAt_target_mem_nhds' hp.1),
        (hc.continuousAt.comp continuousAt_snd).preimage_mem_nhds (hU.mem_nhds hp.2)]
      with z hz hUz
    exact zn1 F G hU f hemb hf I q a b z.1 z.2 ⟨hz, hUz⟩
  exact (heq.iteratedFDeriv ℝ r).self_of_nhds
end PoincareMT.aNa
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem d5.zmW (C : d5 0) (g : C.metric) :
    C.aio g := by
  let : Subsingleton C.carrier := C.subsingleton_zero
  unfold d5.aio
  infer_instance
noncomputable def auw.zmX
    {T' T : ℝ} (S : auw 0 T' T) : adL S := by
  let : ∀ k, Qb (S.carrier k).carrier := fun k => (S.carrier k).topologicalSpace
  let : ∀ k, Qe (Qa ℝ (Fin 0)) (S.carrier k).carrier :=
    fun k => (S.carrier k).chartedSpace
  let : ∀ k, Qf (𝓡 0) ∞ (S.carrier k).carrier := fun k => (S.carrier k).isManifold
  let : ∀ k, Subsingleton (S.carrier k).carrier := fun k => (S.carrier k).subsingleton_zero
  let e : ∀ k, (S.carrier 0).carrier ≃ₘ⟮𝓡 0, 𝓡 0⟯ (S.carrier k).carrier := fun k =>
    { toEquiv :=
        { toFun := fun _ => (S.flow k).base
          invFun := fun _ => (S.flow 0).base
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }
  have hemb (k : ℕ) : Topology.IsOpenEmbedding
      (fun x : (univ : Set (S.carrier 0).carrier) => e k x) :=
    (e k).toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hsmooth (k : ℕ) : IsLocalDiffeomorphOn (𝓡 0) (𝓡 0) ∞ (e k) univ :=
    (e k).isLocalDiffeomorph.isLocalDiffeomorphOn univ
  refine
    { f9 := S.carrier 0
      m4 := S.flow 0
      subsequence := id
      ahP := strictMono_id
      exhaustion := fun _ => univ
      ae9 := fun _ => isOpen_univ
      bhm := fun _ => (S.carrier 0).connected
      aWt := fun _ => by simpa only [closure_univ] using isCompact_univ
      aM9 := fun _ => subset_rfl
      aR6 := iUnion_const univ
      embedding := fun k => aNa.cvw (S.flow 0) (S.flow k)
        isOpen_univ (e k) (hemb k) (hsmooth k) (Ioo T' T)
      a1H := fun _ => mem_univ _
      ay7 := fun _ => rfl
      b12 := ?_
      aWC := ?_ }
  · intro j K I _ _ _ _ ε hε
    refine ⟨j, le_rfl, ?_⟩
    intro k _ t _ x _ v w _ _
    have hv : v = 0 := @Subsingleton.elim (Qa ℝ (Fin 0)) _ v 0
    simpa only [aL1, d5.aGK, hv, map_zero, zero_apply,
      sub_self, abs_zero] using hε
  · intro q j r K _ _ ε _
    refine ⟨j, le_rfl, ?_⟩
    intro k _ a
    exact a.elim0
theorem zmY
    {T' T : ℝ} (H : axa 0 T' T) :
    Nonempty (b17 H) := by
  refine ⟨{ apv := H.sequence.zmX
            drp := ?_ }⟩
  intro t _
  exact (H.sequence.carrier 0).zmW
    ((H.sequence.flow 0).w9 t)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
def aNa.refl
    {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (domain : Set (ℝ × C.carrier)) :
    aNa F F domain where
  toFun := id
  bv0 := fun _ _ => rfl
  dDu := Function.injective_id.injOn
  inverse := id
  tA := fun _ _ => rfl
  z7 := fun _ _ => rfl
  cuy := by
    let := C.topologicalSpace
    let := C.chartedSpace
    let := C.isManifold
    exact contMDiffOn_id
  cBr := by
    let := C.topologicalSpace
    let := C.chartedSpace
    let := C.isManifold
    exact contMDiffOn_id
  mnp := by
    let := C.topologicalSpace
    let := C.chartedSpace
    let := C.isManifold
    intro t x
    simp [F.dpn, mfderiv_const]
namespace axa
end axa
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*}
namespace aO
variable [Qb M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem wlF (D : aO g) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    D.laplacian (fun y ↦ Real.exp (-f y)) x =
      Real.exp (-f x) * (g.inner x (D.gradient f x) (D.gradient f x) -
        D.laplacian f x) := by
  have hd : deriv (fun a : ℝ ↦ Real.exp (-a)) = fun a ↦ -Real.exp (-a) := by
    funext a
    simpa using ((hasDerivAt_id a).neg.exp).deriv
  have hdd (a : ℝ) : deriv (fun b : ℝ ↦ -Real.exp (-b)) a = Real.exp (-a) := by
    simpa using ((hasDerivAt_id a).neg.exp.neg).deriv
  have he : Qh ℝ ∞ (fun a : ℝ ↦ Real.exp (-a)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  have h := D.c7B hf he x
  rw [hd, hdd] at h
  change D.laplacian (fun y ↦ Real.exp (-f y)) x = _ at h
  rw [h]
  ring
end aO
namespace bY
end bY
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma evo
    {E G : Type*} [Qg E] [Qn ℝ E]
    [Qg G] [Qn ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {t : ℝ}
    (hf : ∀ v, Qv ℝ ∞ (fun s => f s v) t) :
    Qv ℝ ∞ f t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contDiffAt.comp t
    (contDiffAt_pi.mpr fun i => hf _)
lemma cq7 (F : bY n M J) {t : ℝ}
    (ht : t ∈ interior J) {x : M}
    {X Y : (x : M) → Qd (𝓡 n) x}
    (hX : Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.metric p.1).inner p.2 (X p.2) (Y p.2)) (t, x) := by
  have hg := (F.smooth (t, x) ⟨interior_subset ht, mem_univ x⟩).contMDiffAt
    (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem)
  have hX' : Qr (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.2))
      (t, x) := hX.comp (t, x) contMDiffAt_snd
  have hY' : Qr (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Y p.2))
      (t, x) := hY.comp (t, x) contMDiffAt_snd
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hX' hY'
  exact (contMDiffAt_totalSpace.mp h).2
private lemma lGm
    {f : ℝ × M → ℝ} {t : ℝ} {x : M}
    (hf : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (v : Qd (𝓡 n) x) :
    Qv ℝ ∞ (fun s => mvfderiv (𝓡 n) (fun y => f (s, y)) x v) t := by
  let e := extChartAt (𝓡 n) x
  have hx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hs : Qr 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hc : Qv ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => f (p.1, e.symm p.2)) (t, e x) := by
    have hp : Qr (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × Qa ℝ (Fin n) => (p.1, e.symm p.2)) (t, e x) :=
      contMDiffAt_fst.prodMk (hs.comp (t, e x) contMDiffAt_snd)
    have h := hf.comp_of_eq hp (by simp [hx])
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  have hd := hc.fderiv (f := fun s z => f (s, e.symm z))
    (g := fun _ : ℝ => e x) contDiffAt_const (m := ∞) (by simp)
  let w : Qa ℝ (Fin n) :=
    (mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm (e x)).inverse v
  have hh := hd.clm_apply (contDiffAt_const (c := w))
  apply hh.congr_of_eventuallyEq
  have ae3 : ∀ᶠ s in 𝓝 t,
      Ja (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f (s, y)) x := by
    have iJ := ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)))
    have htime : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [htime.eventually iJ] with s hs
    exact (hs.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  filter_upwards [ae3] with s hs
  have h := Poincare.Manifold.VectorField.g6e
    (p := x) (by simpa [e, hx] using hs) (mem_extChartAt_target x) w
  have hi := Poincare.Manifold.VectorField.b4g
    (I := 𝓡 n) (p := x) (mem_extChartAt_target x)
  change fderiv ℝ ((fun y => f (s, y)) ∘ e.symm) (e x) w =
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f (s, y)) (e.symm (e x))
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin n)) (𝓡 n) e.symm (e x) w) at h
  dsimp only [w] at h
  rw [hi.self_apply_inverse, hx] at h
  exact h.symm
lemma gDy (F : bY n M J) {t : ℝ}
    (ht : t ∈ interior J) (x : M) (v w : Qd (𝓡 n) x) :
    Qv ℝ ∞ (fun s => (F.metric s).inner x v w) t := by
  have h := F.cq7 ht
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v)
    (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
  have h' := h.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  simpa only [Function.comp_def, id_eq, FiberBundle.extend_apply_self] using h'.contDiffAt
lemma contDiffAt_inner (F : bY n M J) {t : ℝ}
    (ht : t ∈ interior J) (x : M) :
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    letI : Qg (Qd (𝓡 n) x) := inferInstance
    letI : Qn ℝ (Qd (𝓡 n) x) := inferInstance
    letI : Qg (Qd (𝓡 n) x →L[ℝ] ℝ) := inferInstance
    letI : Qn ℝ (Qd (𝓡 n) x →L[ℝ] ℝ) := inferInstance
    Qv ℝ ∞ (fun s => (F.metric s).inner x) t := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Qg (Qd (𝓡 n) x) := inferInstance
  let : Qn ℝ (Qd (𝓡 n) x) := inferInstance
  let : Qg (Qd (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qn ℝ (Qd (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qd (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) x
  exact evo fun v => evo fun w =>
    gDy F ht x v w
private lemma wkP
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {X Y Z : (x : M) → Qd (𝓡 n) x}
    (hX : Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) x)
    (hY : Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (hZ : Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) x) :
    Qv ℝ ∞ (fun s =>
      (F.metric s).inner x ((F.connection s).connection Y x (X x)) (Z x)) t := by
  have h := (((((lGm
    (F.cq7 ht hY hZ) (X x)).add
    (lGm (F.cq7 ht hZ hX) (Y x))).sub
    (lGm (F.cq7 ht hX hY) (Z x))).add
    (gDy F ht x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x))).sub
    (gDy F ht x (VectorField.mlieBracket (𝓡 n) Y Z x) (X x))).add
    (gDy F ht x (VectorField.mlieBracket (𝓡 n) Z X x) (Y x))
  apply (h.const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s => by
    have hk := (F.connection s).djU
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp))
    dsimp only [aO.aiR] at hk
    simp only [smul_eq_mul]
    linarith
private lemma wkQ
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y : (y : M) → Qd (𝓡 n) y}
    (hY : Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x)
    (v : Qd (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qv ℝ ∞ (fun s => (F.connection s).connection Y x v) t := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : Qg (Qd (𝓡 n) x) := inferInstance
  let : Qn ℝ (Qd (𝓡 n) x) := inferInstance
  let : Qg (Qd (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : Qn ℝ (Qd (𝓡 n) x →L[ℝ] ℝ) := inferInstance
  let : FiniteDimensional ℝ (Qd (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) x
  have hg : Qv ℝ ∞ (fun s => (F.metric s).inner x) t :=
    evo fun u => evo fun w =>
      gDy F ht x u w
  have ays : Qv ℝ ∞ (fun s =>
      (F.metric s).inner x ((F.connection s).connection Y x v)) t := by
    apply evo
    intro w
    have h := wkP F ht
      (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) v) hY
      (FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
    simpa only [FiberBundle.extend_apply_self] using h
  have hi := ((F.metric t).akx x).contDiffAt_map_inverse.comp t hg
  have h := hi.clm_apply ays
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun s =>
    (((F.metric s).akx x).inverse_apply_self _).symm
theorem dA6
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J) {x : M}
    {Y : (y : M) → Qd (𝓡 n) y}
    (hY : Qr (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qv ℝ ∞ (fun s => (F.connection s).connection Y x) t := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qd (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) x
  exact evo (wkQ F ht hY)
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
structure ai0 : Prop where
  acO :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g), D.adt
  dA4 :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (g : RiemannianMetric n M) (D : aO g) (x : M),
      D.aah 0 x = D.iQ x
  azp :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J),
      Qi ((𝓘(ℝ, ℝ)).prod (𝓡 n)) (𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M ↦ (F.connection p.1).aF p.2) (J ×ˢ Set.univ)
  ay4 :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (t : ℝ), t ∈ J → ∀ x : M,
      Ql (fun s ↦ (F.connection s).aF x)
        ((F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x) J t
  bSP :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v₁ v₂ v₃ v₄ : Qd (𝓡 n) x),
      Ql (fun s ↦ (F.connection s).jW x v₁ v₂ v₃ v₄)
        ((F.connection t).agS (F.connection t).wX x
          ![v₁, v₂, v₃, v₄] + (F.connection t).aMV x v₁ v₂ v₃ v₄) J t
  e4_evolution :
    ∀ (n : ℕ) (M : Type u) [Qb M]
      [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
      (J : Set ℝ) (F : bY n M J) (t : ℝ), t ∈ J →
      ∀ (x : M) (v w : Qd (𝓡 n) x),
      Ql (fun s ↦ (F.connection s).e4 x v w)
        ((F.connection t).agS (F.connection t).v9 x ![v, w] +
          (F.connection t).bhf x v w) J t
  bfE :
    ∀ (n k : ℕ) (K α r : ℝ), 0 < K → 0 < α → 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (M : Type u) [Qb M]
          [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
          [T2Space M] [SecondCountableTopology M],
        ∀ (T : ℝ), 0 < T → T ≤ α / K →
        ∀ (F : bY n M (Set.Icc 0 T)) (p : M),
          Qm (closure ((F.metric 0).ball p r)) →
          (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
            (F.connection t).iQ x ≤ K) →
          ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
            (F.connection t).aah k x ≤ C / t ^ ((k : ℝ) / 2)
theorem kD.toCalculus (hC : kD.{u}) :
    ai0.{u} where
  acO := hC.acO
  dA4 := hC.dA4
  azp := hC.azp
  ay4 := hC.ay4
  bSP := hC.bSP
  e4_evolution := hC.e4_evolution
  bfE := hC.bfE
instance : Coe kD.{u} ai0.{u} :=
  ⟨kD.toCalculus⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
open Topology
universe u v
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uUr (D : aO g)
    {U : Set M} (hU : IsOpen U) {α : Type v} (s : Finset α)
    {X : α → (x : M) → Qd (𝓡 n) x}
    {Y Z : (x : M) → Qd (𝓡 n) x}
    (hX : ∀ i ∈ s, Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    D.abO (fun y ↦ ∑ i ∈ s, X i y) Y Z x =
      ∑ i ∈ s, D.abO (X i) Y Z x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.smul_def', zero_smul] using!
      dMv D hU
      (f := fun _ ↦ (0 : ℝ)) contMDiffOn_const hY hY hZ hx
  | insert i s hi ih =>
    have hXs (j : α) (hj : j ∈ s) := hX j (Finset.mem_insert_of_mem hj)
    have hS := ContMDiffOn.sum_section hXs
    have ha := d29 D hU
      (hX i (Finset.mem_insert_self i s)) hS hY hZ hx
    rw [ih hXs] at ha
    simpa only [Finset.sum_insert hi, Pi.add_def] using! ha
theorem uUs (D : aO g)
    {U : Set M} (hU : IsOpen U) {α : Type v} (s : Finset α)
    {X Y : (x : M) → Qd (𝓡 n) x}
    {Z : α → (x : M) → Qd (𝓡 n) x}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : ∀ i ∈ s, Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (Z i)) U) {x : M} (hx : x ∈ U) :
    D.abO X Y (fun y ↦ ∑ i ∈ s, Z i y) x =
      ∑ i ∈ s, D.abO X Y (Z i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.smul_def', zero_smul] using!
      glW D hU
      (f := fun _ ↦ (0 : ℝ)) contMDiffOn_const hX hY hX hx
  | insert i s hi ih =>
    have hZs (j : α) (hj : j ∈ s) := hZ j (Finset.mem_insert_of_mem hj)
    have hS := ContMDiffOn.sum_section hZs
    have ha := g77 D hU hX hY
      (hZ i (Finset.mem_insert_self i s)) hS hx
    rw [ih hZs] at ha
    simpa only [Finset.sum_insert hi, Pi.add_def] using! ha
theorem oJY (D : aO g)
    {U : Set M} (hU : IsOpen U) {X X' Y Z : (x : M) → Qd (𝓡 n) x}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hX' : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X') U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) (he : X x = X' x) :
    D.abO X Y Z x = D.abO X' Y Z x := by
  classical
  let : Qf (𝓡 n) 2 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let E := t.localFrame b
  let V : Fin 2 → (y : M) → Qd (𝓡 n) y := ![X, X']
  have hV (i : Fin 2) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (V i)) O := by
    fin_cases i
    · exact hX.mono Set.inter_subset_left
    · exact hX'.mono Set.inter_subset_left
  have hE (j : Fin n) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (E j)) O :=
    (t.contMDiffOn_localFrame_baseSet (n := ∞) b j).mono Set.inter_subset_right
  have hYO := hY.mono (t := O) Set.inter_subset_left
  have hZO := hZ.mono (t := O) Set.inter_subset_left
  let C (i : Fin 2) (j : Fin n) := fun y ↦ t.localFrameCoeff (𝓡 n) b j y (V i y)
  have hC (i : Fin 2) (j : Fin n) : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C i j) O :=
    contMDiffOn_localFrameCoeff b hO Set.inter_subset_right (hV i) j
  have cti (i : Fin 2) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (fun y ↦ ∑ j, C i j y • E j y)) O :=
    ContMDiffOn.sum_section fun j _ ↦ (hC i j).smul_section (hE j)
  have hR (i : Fin 2) : D.abO (V i) Y Z x =
      ∑ j, C i j x • D.abO (E j) Y Z x := by
    calc
      _ = D.abO (fun y ↦ ∑ j, C i j y • E j y) Y Z x := by
        apply lh1 D hO (hV i) hYO hZO (cti i) hYO hZO
          ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) xQ
        intro y hy
        exact t.eq_sum_localFrameCoeff_smul (b := b) hy.2
      _ = ∑ j, D.abO (fun y ↦ C i j y • E j y) Y Z x :=
        uUr D hO Finset.univ
          (fun j _ ↦ (hC i j).smul_section (hE j)) hYO hZO xQ
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact dMv D hO (hC i j) (hE j) hYO hZO xQ
  change D.abO (V 0) Y Z x = D.abO (V 1) Y Z x
  rw [hR 0, hR 1]
  apply Finset.sum_congr rfl
  intro j _
  change t.localFrameCoeff (𝓡 n) b j x (X x) • _ =
    t.localFrameCoeff (𝓡 n) b j x (X' x) • _
  rw [he]
theorem uUt (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z Z' : (x : M) → Qd (𝓡 n) x}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U)
    (hZ' : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z') U) {x : M} (hx : x ∈ U) (he : Z x = Z' x) :
    D.abO X Y Z x = D.abO X Y Z' x := by
  classical
  let : Qf (𝓡 n) 2 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let E := t.localFrame b
  let V : Fin 2 → (y : M) → Qd (𝓡 n) y := ![Z, Z']
  have hV (i : Fin 2) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (V i)) O := by
    fin_cases i
    · exact hZ.mono Set.inter_subset_left
    · exact hZ'.mono Set.inter_subset_left
  have hE (j : Fin n) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (E j)) O :=
    (t.contMDiffOn_localFrame_baseSet (n := ∞) b j).mono Set.inter_subset_right
  have hXO := hX.mono (t := O) Set.inter_subset_left
  have hYO := hY.mono (t := O) Set.inter_subset_left
  let C (i : Fin 2) (j : Fin n) := fun y ↦ t.localFrameCoeff (𝓡 n) b j y (V i y)
  have hC (i : Fin 2) (j : Fin n) : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ (C i j) O :=
    contMDiffOn_localFrameCoeff b hO Set.inter_subset_right (hV i) j
  have cti (i : Fin 2) :
      Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (fun y ↦ ∑ j, C i j y • E j y)) O :=
    ContMDiffOn.sum_section fun j _ ↦ (hC i j).smul_section (hE j)
  have hR (i : Fin 2) : D.abO X Y (V i) x =
      ∑ j, C i j x • D.abO X Y (E j) x := by
    calc
      _ = D.abO X Y (fun y ↦ ∑ j, C i j y • E j y) x := by
        apply lh1 D hO hXO hYO (hV i) hXO hYO (cti i)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ xQ
        intro y hy
        exact t.eq_sum_localFrameCoeff_smul (b := b) hy.2
      _ = ∑ j, D.abO X Y (fun y ↦ C i j y • E j y) x :=
        uUs D hO Finset.univ hXO hYO
          (fun j _ ↦ (hC i j).smul_section (hE j)) xQ
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact glW D hO (hC i j) hXO hYO (hE j) xQ
  change D.abO X Y (V 0) x = D.abO X Y (V 1) x
  rw [hR 0, hR 1]
  apply Finset.sum_congr rfl
  intro j _
  change t.localFrameCoeff (𝓡 n) b j x (Z x) • _ =
    t.localFrameCoeff (𝓡 n) b j x (Z' x) • _
  rw [he]
theorem bOc (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z : (x : M) → Qd (𝓡 n) x}
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    D.abO X Y Z x = D.curvature x (X x) (Y x) (Z x) := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) x
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have xQ : x ∈ O := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hXO := hX.mono (t := O) Set.inter_subset_left
  have hYO := hY.mono (t := O) Set.inter_subset_left
  have hZO := hZ.mono (t := O) Set.inter_subset_left
  let A := FiberBundle.extend (Qa ℝ (Fin n)) (X x)
  let B := FiberBundle.extend (Qa ℝ (Fin n)) (Y x)
  let C := FiberBundle.extend (Qa ℝ (Fin n)) (Z x)
  have hA := (avC (X x)).mono (t := O) Set.inter_subset_right
  have hB := (avC (Y x)).mono (t := O) Set.inter_subset_right
  have hC := (avC (Z x)).mono (t := O) Set.inter_subset_right
  calc
    _ = D.abO A Y Z x :=
      oJY D hO hXO hA hYO hZO xQ
        (FiberBundle.extend_apply_self _ _).symm
    _ = -D.abO Y A Z x := bLa D Y A Z x
    _ = -D.abO B A Z x := congrArg Neg.neg
      (oJY D hO hYO hB hA hZO xQ
        (FiberBundle.extend_apply_self _ _).symm)
    _ = D.abO A B Z x := by rw [bLa D A B Z x, neg_neg]
    _ = D.abO A B C x :=
      uUt D hO hA hB hZO hC xQ
        (FiberBundle.extend_apply_self _ _).symm
    _ = _ := rfl
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private def ibF (q : M → ℝ) : r6 n M 0 := fun x _ ↦ q x
private theorem oJ9 {q : M → ℝ}
    (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) :
    vX (ibF (n := n) (M := M) q) := by
  constructor
  · intro x
    exact ⟨MultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ Qd (𝓡 n) x) (q x),
      fun _ ↦ rfl⟩
  · intro U hU X hX
    exact hq.contMDiffOn
private theorem oKa (D : aO g) (q : M → ℝ) (x : M)
    (v : Fin 1 → Qd (𝓡 n) x) :
    D.j7 (ibF (n := n) (M := M) q) x v =
      mvfderiv (𝓡 n) q x (v 0) := by
  simp [aO.j7, ibF]
private theorem oKb (D : aO g) (q : M → ℝ)
    (x : M) (v : Fin 2 → Qd (𝓡 n) x) :
    D.j7
      (D.j7 (ibF (n := n) (M := M) q)) x v =
      D.k8 q x (v 0) (v 1) := by
  have h01 : (Fin.succ 0 : Fin 2) = 1 := by decide
  rw [aO.j7]
  simp only [oKa, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Function.update_self, aO.k8, aO.axg,
    FiberBundle.extend_apply_self, add_zero, h01]
theorem cG3 (D : aO g) {q : M → ℝ}
    (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q) :
    vX (k := 2) (fun x v ↦ D.k8 q x (v 0) (v 1)) := by
  have hs := aBA D
    (aBA D
      (oJ9 (n := n) (M := M) hq))
  have heq : D.j7
      (D.j7 (ibF (n := n) (M := M) q)) =
      (fun x v ↦ D.k8 q x (v 0) (v 1)) :=
    funext fun x ↦ funext fun v ↦ oKb D q x v
  rwa [heq] at hs
set_option backward.isDefEq.respectTransparency false in
private theorem oKc (D : aO g)
    {q : M → ℝ} (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    {U : Set M} {X Y : (y : M) → Qd (𝓡 n) y}
    (hU : IsOpen U)
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    {x : M} (hx : x ∈ U) :
    D.axg q X Y x = D.k8 q x (X x) (Y x) := by
  have hs := aBA D
    (oJ9 (n := n) (M := M) hq)
  have he := bWh D hs hU (X := ![X, Y])
    (by
      intro i
      fin_cases i
      · exact hX
      · exact hY) hx
  have h01 : (Fin.succ 0 : Fin 2) = 1 := by decide
  simp only [aHm, oKa,
    oKb, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Function.update_self, add_zero, h01] at he
  simpa [aO.axg] using he
private theorem oKd (D : aO g) {q r : M → ℝ} {x : M}
    (h : q =ᶠ[𝓝 x] r) (X Y : (y : M) → Qd (𝓡 n) y) :
    D.axg q X Y x = D.axg r X Y x := by
  have he : (fun y ↦ mvfderiv (𝓡 n) q y (Y y)) =ᶠ[𝓝 x]
      (fun y ↦ mvfderiv (𝓡 n) r y (Y y)) := by
    filter_upwards [h.eventually_nhds] with y hy
    have hd : mvfderiv (𝓡 n) q y = mvfderiv (𝓡 n) r y :=
      Filter.EventuallyEq.mfderiv_eq hy
    exact congrArg (fun A ↦ A (Y y)) hd
  have hd : mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) q y (Y y)) x =
      mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) r y (Y y)) x := he.mfderiv_eq
  have hx : mvfderiv (𝓡 n) q x = mvfderiv (𝓡 n) r x := h.mfderiv_eq
  simp only [aO.axg, hd, hx]
private theorem oKe (D : aO g) {q r : M → ℝ} {x : M}
    (h : q =ᶠ[𝓝 x] r) (a b : Qd (𝓡 n) x) :
    D.k8 q x a b = D.k8 r x a b :=
  oKd D h _ _
private theorem oKf [T2Space M]
    {U : Set M} {q : M → ℝ} {x : M} (hU : IsOpen U)
    (hq : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) (hx : x ∈ U) :
    ∃ q0 : M → ℝ, Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q0 ∧ q0 =ᶠ[𝓝 x] q := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hU.mem_nhds hx)
  refine ⟨fun y ↦ b y • q y, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hyU : y ∈ U := hb (tsupport_smul_subset_left (fun y ↦ b y) q hy)
    exact b.contMDiffAt.smul ((hq y hyU).contMDiffAt (hU.mem_nhds hyU))
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    rw [hy, one_smul]
theorem jyV [T2Space M] (D : aO g)
    {U : Set M} {q : M → ℝ} {X Y : (y : M) → Qd (𝓡 n) y}
    (hU : IsOpen U) (hq : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U)
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    {x : M} (hx : x ∈ U) :
    D.axg q X Y x = D.k8 q x (X x) (Y x) := by
  obtain ⟨q0, hq0, heq⟩ := oKf hU hq hx
  calc
    _ = D.axg q0 X Y x := oKd D heq.symm X Y
    _ = D.k8 q0 x (X x) (Y x) := oKc D hq0 hU hX hY hx
    _ = _ := oKe D heq (X x) (Y x)
theorem jyU [T2Space M] (D : aO g)
    {U : Set M} {q : M → ℝ} {x : M} (hU : IsOpen U)
    (hq : Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U) (hx : x ∈ U) :
    ∃ A : MultilinearMap ℝ (fun _ : Fin 2 ↦ Qd (𝓡 n) x) ℝ,
      ∀ v, D.k8 q x (v 0) (v 1) = A v := by
  obtain ⟨q0, hq0, heq⟩ := oKf hU hq hx
  obtain ⟨A, hA⟩ := (cG3 D hq0).1 x
  exact ⟨A, fun v ↦ (oKe D heq.symm (v 0) (v 1)).trans (hA v)⟩
theorem hessianOnFields_eq_hessian_of_contMDiff (D : aO g)
    {q : M → ℝ} (hq : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    {U : Set M} {X Y : (y : M) → Qd (𝓡 n) y}
    (hU : IsOpen U)
    (hX : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    {x : M} (hx : x ∈ U) :
    D.axg q X Y x = D.k8 q x (X x) (Y x) :=
  oKc D hq hU hX hY hx
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
abbrev bvE : Prop :=
  ∀ (n k : ℕ) (K α r : ℝ), 0 < K → 0 < α → 0 < r →
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [Qb M]
        [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
        [T2Space M] [SecondCountableTopology M],
      ∀ (T : ℝ), 0 < T → T ≤ α / K →
      ∀ (F : bY n M (Set.Icc 0 T)) (p : M),
        Qm (closure ((F.metric 0).ball p r)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x ∈ (F.metric 0).ball p r,
          (F.connection t).iQ x ≤ K) →
        ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ (F.metric 0).ball p (r / 2),
          (F.connection t).aah k x ≤ C / t ^ ((k : ℝ) / 2)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Filter Function Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem k63 (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (hmin : IsLocalMin f x)
    (v : Qd (𝓡 n) x) : 0 ≤ D.k8 f x v v := by
  exact D.kKH
    (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) hmin v
theorem eIN (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (hmin : IsLocalMin f x) :
    0 ≤ D.laplacian f x := by
  exact D.nSE
    (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)) hmin
theorem ibx (D : aO g) (x : M) :
    (D.aF x) ^ 2 ≤ (n : ℝ) * D.z6 x := by
  let b := g.orthonormalBasis x
  have hdim : Module.finrank ℝ (Qd (𝓡 n) x) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    exact finrank_euclideanSpace_fin
  have htrace := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := fun i ↦ D.e4 x (b i) (b i))
  have hdiag : (∑ i, (D.e4 x (b i) (b i)) ^ 2) ≤
      ∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2 := by
    exact Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (D.e4 x (b i) (b j)))
        (Finset.mem_univ i)
  calc
    (D.aF x) ^ 2 ≤ (n : ℝ) * ∑ i, (D.e4 x (b i) (b i)) ^ 2 := by
      simpa only [aF, Finset.card_univ, Fintype.card_fin, hdim] using htrace
    _ ≤ (n : ℝ) * D.z6 x := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg n)
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma oJC (D : aO g) (x : M)
    (a b c d : Qd (𝓡 n) x) :
    D.aua x a b c d = D.aua x c d a b := by
  unfold aua
  simp only [mul_comm]
lemma oJD (D : aO g)
    (hD : D.adt) (x : M)
    (a b c d : Qd (𝓡 n) x) :
    D.aua x a b c d = D.aua x b a d c := by
  unfold aua
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hD.2.2.2.1 x a _ b _).2.1, (hD.2.2.2.1 x c _ d _).2.1]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
universe u
namespace PoincareMT.bY
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {J : Set ℝ}
private lemma dSo
    {E G : Type*} [Qg E] [Qn ℝ E]
    [Qg G] [Qn ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {S : Set ℝ} {t : ℝ}
    (hf : ∀ v, DifferentiableWithinAt ℝ (fun s => f s v) S t) :
    DifferentiableWithinAt ℝ f S t := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp_differentiableWithinAt t
    (differentiableWithinAt_pi.mpr fun i => hf _)
private lemma eSF
    {E : Type*} [Qg E] [Qn ℝ E]
    [FiniteDimensional ℝ E] {S : Set ℝ} {t : ℝ}
    (ht : UniqueDiffWithinAt ℝ S t) (L : ℝ → E →L[ℝ] ℝ)
    (hL : ∀ a, DifferentiableWithinAt ℝ (fun s => L s a) S t)
    {v : ℝ → E} {v' : E} {d : ℝ}
    (hv : Ql v v' S t)
    (hd : Ql (fun s => L s (v t)) d S t) :
    Ql (fun s => L s (v s)) (d + L t v') S t := by
  have h := (dSo hL).hasDerivWithinAt
  have nT := h.clm_apply (hasDerivWithinAt_const t S (v t))
  have he := hd.derivWithin ht
  have he' := nT.derivWithin ht
  have hval : d = (derivWithin L S t) (v t) := by
    calc
      d = derivWithin (fun s => L s (v t)) S t := he.symm
      _ = (derivWithin L S t) (v t) := by simpa only [map_zero, add_zero] using he'
  have hh := h.clm_apply hv
  simpa only [hval, add_comm] using hh
private lemma lGn
    {E : Type*} [Qg E] [Qn ℝ E]
    [FiniteDimensional ℝ E] {S : Set ℝ} {t : ℝ}
    (ht : UniqueDiffWithinAt ℝ S t)
    (A : ℝ → MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (dA : (Fin 4 → E) → ℝ)
    (hA : ∀ q, Ql (fun s => A s q) (dA q) S t)
    {u v w z : ℝ → E} {u' v' w' z' : E}
    (hu : Ql u u' S t) (hv : Ql v v' S t)
    (hw : Ql w w' S t) (hz : Ql z z' S t) :
    Ql (fun s => A s ![u s, v s, w s, z s])
      (dA ![u t, v t, w t, z t] + A t ![u', v t, w t, z t] +
        A t ![u t, v', w t, z t] + A t ![u t, v t, w', z t] +
        A t ![u t, v t, w t, z']) S t := by
  classical
  let L (s : ℝ) (q : Fin 4 → E) (i : Fin 4) :=
    ((A s).toLinearMap q i).toContinuousLinearMap
  have hL (s : ℝ) (q : Fin 4 → E) (i : Fin 4) (a : E) :
      L s q i a = A s (Function.update q i a) := rfl
  have e0 (a b c d r : E) : Function.update ![a, b, c, d] 0 r = ![r, b, c, d] := by
    ext i; fin_cases i <;> simp
  have e1 (a b c d r : E) : Function.update ![a, b, c, d] 1 r = ![a, r, c, d] := by
    ext i; fin_cases i <;> simp
  have e2 (a b c d r : E) : Function.update ![a, b, c, d] 2 r = ![a, b, r, d] := by
    ext i; fin_cases i <;> simp
  have e3 (a b c d r : E) : Function.update ![a, b, c, d] 3 r = ![a, b, c, r] := by
    ext i; fin_cases i <;> simp
  have h1 (b c d : E) : Ql (fun s => A s ![u s, b, c, d])
      (dA ![u t, b, c, d] + A t ![u', b, c, d]) S t := by
    simpa only [hL, e0] using eSF ht
      (fun s => L s ![0, b, c, d] 0)
      (fun a => by simpa only [hL, e0] using (hA ![a, b, c, d]).differentiableWithinAt)
      hu (by simpa only [hL, e0] using hA ![u t, b, c, d])
  have h2 (c d : E) : Ql (fun s => A s ![u s, v s, c, d])
      (dA ![u t, v t, c, d] + A t ![u', v t, c, d] +
        A t ![u t, v', c, d]) S t := by
    simpa only [hL, e1] using eSF ht
      (fun s => L s ![u s, 0, c, d] 1)
      (fun b => by simpa only [hL, e1] using (h1 b c d).differentiableWithinAt)
      hv (by simpa only [hL, e1] using h1 (v t) c d)
  have h3 (d : E) : Ql (fun s => A s ![u s, v s, w s, d])
      (dA ![u t, v t, w t, d] + A t ![u', v t, w t, d] +
        A t ![u t, v', w t, d] + A t ![u t, v t, w', d]) S t := by
    simpa only [hL, e2] using eSF ht
      (fun s => L s ![u s, v s, 0, d] 2)
      (fun c => by simpa only [hL, e2] using (h2 c d).differentiableWithinAt)
      hw (by simpa only [hL, e2] using h2 (w t) d)
  simpa only [hL, e3] using eSF ht
    (fun s => L s ![u s, v s, w s, 0] 3)
    (fun d => by simpa only [hL, e3] using (h3 d).differentiableWithinAt)
    hz (by simpa only [hL, e3] using h3 (z t))
noncomputable def bEC (D : aO g) (x : M)
    (v : Qd (𝓡 n) x) : Qd (𝓡 n) x :=
  let b := g.orthonormalBasis x
  ∑ i, D.e4 x v (b i) • b i
private lemma pgF
    (D : aO g) (hD : D.adt) (x : M)
    (u v w z : Qd (𝓡 n) x) :
    D.aMV x u v w z +
      D.jW x (bEC D x u) v w z +
      D.jW x u (bEC D x v) w z +
      D.jW x u v (bEC D x w) z +
      D.jW x u v w (bEC D x z) =
        2 * (D.aua x u v w z - D.aua x u v z w -
          D.aua x u z v w + D.aua x u w v z) := by
  classical
  obtain ⟨A, hA⟩ := hD.1.1 x
  have aFt (q : Fin 4 → Qd (𝓡 n) x) (i : Fin 4) :
      D.wX x (Function.update q i (bEC D x (q i))) =
        ∑ j, D.e4 x (q i) (g.orthonormalBasis x j) *
          D.wX x (Function.update q i (g.orthonormalBasis x j)) := by
    simp_rw [hA, bEC, A.map_update_sum, A.map_update_smul, smul_eq_mul]
  have h0 := aFt ![u, v, w, z] 0
  have h1 := aFt ![u, v, w, z] 1
  have h2 := aFt ![u, v, w, z] 2
  have h3 := aFt ![u, v, w, z] 3
  simp [aO.wX, Function.update] at h0 h1 h2 h3
  rw [h0, h1, h2, h3, aO.aMV]
  simp only [Finset.sum_add_distrib]
  ring
theorem nP1
    (D : aO g) (hD : D.adt) (x : M)
    (u v w z : Qd (𝓡 n) x) :
    D.aMV x u v w z +
      D.jW x (bEC D x u) v w z +
      D.jW x u (bEC D x v) w z +
      D.jW x u v (bEC D x w) z +
      D.jW x u v w (bEC D x z) =
        2 * (D.aua x u v w z - D.aua x u v z w -
          D.aua x u z v w + D.aua x u w v z) := by
  exact pgF D hD x u v w z
theorem wkR
    (hC : kD.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (u v w z : ℝ → Qd (𝓡 n) x)
    (hu : Ql u (bEC (F.connection t) x (u t)) J t)
    (hv : Ql v (bEC (F.connection t) x (v t)) J t)
    (hw : Ql w (bEC (F.connection t) x (w t)) J t)
    (hz : Ql z (bEC (F.connection t) x (z t)) J t) :
    Ql
      (fun s => (F.connection s).jW x (u s) (v s) (w s) (z s))
      ((F.connection t).agS (F.connection t).wX x
          ![u t, v t, w t, z t] +
        2 * ((F.connection t).aua x (u t) (v t) (w t) (z t) -
          (F.connection t).aua x (u t) (v t) (z t) (w t) -
          (F.connection t).aua x (u t) (z t) (v t) (w t) +
          (F.connection t).aua x (u t) (w t) (v t) (z t))) J t := by
  classical
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qd (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) x
  choose A hA using fun s =>
    (hC.acO n M (F.metric s) (F.connection s)).1.1 x
  let dA (q : Fin 4 → Qd (𝓡 n) x) :=
    (F.connection t).agS (F.connection t).wX x
        ![q 0, q 1, q 2, q 3] +
      (F.connection t).aMV x (q 0) (q 1) (q 2) (q 3)
  have nT (q : Fin 4 → Qd (𝓡 n) x) :
      Ql (fun s => A s q) (dA q) J t := by
    simpa only [← hA, aO.wX] using
      hC.bSP n M J F t (interior_subset ht) x (q 0) (q 1) (q 2) (q 3)
  have fRc := lGn
    (uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht))
    A dA nT hu hv hw hz
  simp [← hA, aO.wX, dA] at fRc
  apply fRc.congr_deriv
  have hcancel := pgF (F.connection t)
    (hC.acO n M (F.metric t) (F.connection t)) x (u t) (v t) (w t) (z t)
  linear_combination hcancel
end PoincareMT.bY
end
section
open Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def esK
    (F : uO.{u})
    (epsilon C t : ℝ) (x : (F.slice t).carrier) : Prop :=
  ∀ s, s ∈ F.interval → s ≤ t →
    ∀ y : (F.slice s).carrier,
      4 * F.scalar ⟨t, x⟩ ≤ F.scalar ⟨s, y⟩ →
        Nonempty (aRg (F := F) s y epsilon C)
def icZ
    (F : uO.{u}) (t : ℝ) : Prop :=
  t ∈ F.interval ∧ 0 ≤ t ∧
    (∀ x : (F.slice t).carrier,
      -6 / (1 + 4 * t) ≤ F.scalar ⟨t, x⟩) ∧
    (∀ x : (F.slice t).carrier,
      0 < (F.connection t).agn x →
        F.scalar ⟨t, x⟩ ≥
          2 * (F.connection t).agn x *
            (Real.log ((F.connection t).agn x) +
              Real.log (1 + t) - 3))
def eOJ
    (F : uO.{u}) : Prop :=
  ∀ t, t ∈ F.interval → icZ F t
def dnj
    (F : uO.{u}) : Prop :=
  ∀ t ∈ F.interval, ∀ x : (F.slice t).carrier,
    -6 ≤ F.scalar ⟨t, x⟩ ∧
      (0 < (F.connection t).agn x →
        F.scalar ⟨t, x⟩ ≥
          2 * (F.connection t).agn x *
            (Real.log ((F.connection t).agn x) - 3))
theorem eOJ.weak
    {F : uO.{u}} (h : eOJ F) :
    dnj F := by
  intro t ht x
  obtain ⟨_, ht0, hscalar, ab5⟩ := h t ht
  constructor
  · have hden : 0 < 1 + 4 * t := by positivity
    have jG : (-6 : ℝ) ≤ -6 / (1 + 4 * t) :=
      (le_div_iff₀ hden).mpr (by nlinarith)
    exact jG.trans (hscalar x)
  · intro hv
    have hlog : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hmul := mul_nonneg (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hv)) hlog
    have kL := ab5 x hv
    nlinarith
def lkt
    (F : uO.{u}) : Prop :=
  (∀ t ∈ F.interval, ∀ x : (F.slice t).carrier,
      0 ≤ F.scalar ⟨t, x⟩ ∧
        (F.connection t).agn x = 0) ∧
  dnj F
def da2
    (F : uO.{u}) : Prop :=
  (F.interval ⊆ Set.Ici 0 ∧ eOJ F) ∨
    lkt F
def esL
    (F : uO.{u}) (A D t : ℝ)
    (x : (F.slice t).carrier) : Prop :=
  ∀ y : (F.slice t).carrier,
    y ∈ (F.metric t).ball x
      (A * F.scalar ⟨t, x⟩ ^ (-1 / 2 : ℝ)) →
      F.scalar ⟨t, y⟩ ≤ D * F.scalar ⟨t, x⟩
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (jAX)
end PoincareMT.Proofs.M09
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
structure b08 (F : ald n X time I)
    (D : a83) where
  index : Type u
  interval : index → mO
  wA : index → TopologicalSpace.Opens (Qa ℝ (Fin n))
  cylinder : ∀ b, auf F (D.interval (interval b)) (wA b)
  metric : ∀ b, aPa (cylinder b)
  aHq : ∀ b,
    IsLocalDiffeomorph (gI n) (gI n) ∞ (cylinder b).tol9
  covers : ∀ p : F.Point, ∃ b, ∃ q, (cylinder b).tol9 q = p
noncomputable def GeneralizedFlowCarrierConclusion.jN
    {A : apE n X} (R : GeneralizedFlowCarrierConclusion A) :
    b08 R.e9 R.oZ where
  index := A.alS
  interval b := (A.box b).interval
  wA b := (A.box b).wA
  cylinder := R.cga
  metric := R.dnp
  aHq := R.ic5
  covers p := by
    obtain ⟨b, q, h⟩ := A.bIK p
    exact ⟨b, q, (R.ic6 b q).trans h⟩
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.aun
  (mje dd7)
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (aBA)
end PoincareMT.M04
end
