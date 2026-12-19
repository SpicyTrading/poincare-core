/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Order.Zorn
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import PoincareCore.Part053
import PoincareCore.Part055
import PoincareCore.Part054
import PoincareCore.Part056
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => ContMDiffAt
local notation:max "Qh" => MDifferentiableAt
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => OpenPartialHomeomorph
local notation:max "Qk" => OrthonormalBasis
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => HasDerivAt
local notation:max "Qp" => ContinuousAt
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => IsContinuousRiemannianBundle
local notation:max "Qs" => DifferentiableAt
local notation:max "Qt" => TangentBundle
local notation:max "Qu" => ContMDiffWithinAt
local notation:max "Qv" => ContDiff
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => Diffeomorph
local notation:max "Qy" => BorelSpace
local notation:max "Qz" => LipschitzOnWith
local notation:max "Ja" => IsCompact
local notation:max "Jb" => MultilinearMap
local notation:max "Jc" => ContDiffOn
local notation:max "Jd" => InnerProductSpace
local notation:max "Je" => Continuous
local notation:max "Jf" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ} {U : Set M}
set_option backward.isDefEq.respectTransparency false in
private theorem dA7
    {E G : Type} [Qi E] [Ql ℝ E]
    [FiniteDimensional ℝ E] [Qi G] [Ql ℝ G]
    {L : ℝ × M → E →L[ℝ] G} {V : Set (ℝ × M)} {p : ℝ × M}
    (hL : ∀ v : E, Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞
      (fun q ↦ L q v) V p) :
    Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] G) ∞ L V p := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e1 := ContinuousLinearEquiv.ofFinrankEq hd
  let e2 := (e1.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have hc : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, Fin d → G) ∞
      (fun q ↦ e2 (L q)) V p := by
    apply contMDiffWithinAt_pi_space.mpr
    intro i
    exact hL _
  have h := e2.symm.toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p hc
  have heq : (fun q ↦ e2.symm (e2 (L q))) = L := by
    funext q
    exact e2.symm_apply_apply (L q)
  have h' : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] G) ∞
      (fun q ↦ e2.symm (e2 (L q))) V p := by
    simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! h
  rwa [heq] at h'
set_option backward.isDefEq.respectTransparency false in
private theorem fMq (F : bY n M J)
    {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.metric p.1).inner p.2 (X p.2) (Y p.2)) (J ×ˢ U) := by
  have hX' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.2))
      (J ×ˢ U) := hX.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  have hY' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Y p.2))
      (J ×ˢ U) := hY.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  intro p hp
  have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
    (show J ×ˢ U ⊆ J ×ˢ univ from fun q hq ↦ ⟨hq.1, mem_univ q.2⟩)
  have he : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
        ((F.metric q.1).inner q.2 (X q.2) (Y q.2))) (J ×ˢ U) p :=
    hm.clm_bundle_apply₂ (hX' p hp) (hY' p hp)
  simp only [Bundle.contMDiffWithinAt_totalSpace] at he
  exact he.2
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem lhT (F : bY n M J) (hU : IsOpen U)
    (L : (p : ℝ × M) → Qb (𝓡 n) p.2 →L[ℝ] ℝ)
    (hL : ∀ (V : Set M), IsOpen V → V ⊆ U →
      ∀ (Z : (y : M) → Qb (𝓡 n) y),
        Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) V →
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ L p (Z p.2)) (J ×ˢ V))
    {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ L p ((F.connection p.1).connection Y p.2 (X p.2))) (J ×ˢ U) := by
  intro p0 hp0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric p0.1).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) p0.2
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have hxT : p0.2 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' p0.2
  have hpO : p0 ∈ J ×ˢ O := ⟨hp0.1, hp0.2, hxT⟩
  let S := fun y ↦ t.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ t.baseSet) :
      FiberBundle.extend E (S p0.2 v) y = S y v := by
    change t.symm y (t ⟨p0.2, t.symmL ℝ p0.2 v⟩).2 = t.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hxT,
      t.continuousLinearMapAt_symmL hxT, t.symmL_apply hy]
  have hS (v : E) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ S y v)) O := by
    apply ((avC (S p0.2 v)).mono inter_subset_right).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy.2).symm
  let Z := fun p : ℝ × M ↦ (F.connection p.1).connection Y p.2 (X p.2)
  let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  let P : ℝ × M → E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2 (Z p)).comp (S p.2)
  let D : ℝ × M → E →L[ℝ] ℝ := fun p ↦ (L p).comp (S p.2)
  have hB : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      B (J ×ˢ O) := by
    intro p hp
    apply dA7
    intro v
    apply dA7
    intro w
    exact fMq F (hS v) (hS w) p hp
  have hP : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ P (J ×ˢ O) := by
    intro p hp
    apply dA7
    intro v
    exact fMo F hO
      (hX.mono inter_subset_left) (hY.mono inter_subset_left) (hS v) p hp
  have hD : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ D (J ×ˢ O) := by
    intro p hp
    apply dA7
    intro v
    exact hL O hO inter_subset_left (fun y ↦ S y v) (hS v) p hp
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (B p)
  have hA : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] E) ∞ A (J ×ˢ O) :=
    contMDiffOn_const.clm_comp hB
  have hInv {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : (A p).IsInvertible := by
    have hz (v : E) (hv : A p v = 0) : v = 0 := by
      have hBv : B p v = 0 := Q.injective (by simpa [A] using hv)
      have hi : (F.metric p.1).inner p.2 (S p.2 v) (S p.2 v) = 0 := by
        simpa [B] using congrArg (fun K : E →L[ℝ] ℝ ↦ K v) hBv
      have hSv : S p.2 v = 0 := by
        by_contra hne
        exact (ne_of_gt ((F.metric p.1).pos p.2 _ hne)) hi
      have hv' := congrArg (t.continuousLinearMapAt ℝ p.2) hSv
      simpa only [S, t.continuousLinearMapAt_symmL hp, map_zero] using hv'
    have hinj : Function.Injective (A p) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (A p) := (LinearMap.injective_iff_surjective).mp hinj
    exact ⟨(LinearEquiv.ofBijective (A p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  have hAi : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun p ↦ (A p).inverse) (J ×ˢ O) p0 :=
    (hInv hxT).contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt p0 (hA p0 hpO)
  have hrec : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E) ∞
      (fun p ↦ (A p).inverse (Q (P p))) (J ×ˢ O) p0 :=
    hAi.clm_apply (Q.toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p0 (hP p0 hpO))
  have hvalue : Qu (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ L p (Z p)) (J ×ˢ O) p0 := by
    apply ((hD p0 hpO).clm_apply hrec).congr_of_eventuallyEq_of_mem ?_ hpO
    filter_upwards [self_mem_nhdsWithin] with p hp
    have he : (A p).inverse (Q (P p)) = t.continuousLinearMapAt ℝ p.2 (Z p) := by
      apply (hInv hp.2.2).inverse_apply_eq.mpr
      change Q (P p) = Q (B p (t.continuousLinearMapAt ℝ p.2 (Z p)))
      apply congrArg Q
      ext v
      change (F.metric p.1).inner p.2 (Z p) (S p.2 v) =
        (F.metric p.1).inner p.2 (S p.2 (t.continuousLinearMapAt ℝ p.2 (Z p))) (S p.2 v)
      rw [t.symmL_continuousLinearMapAt hp.2.2]
    change L p (Z p) = D p ((A p).inverse (Q (P p)))
    rw [he]
    change L p (Z p) = L p (S p.2 (t.continuousLinearMapAt ℝ p.2 (Z p)))
    rw [t.symmL_continuousLinearMapAt hp.2.2]
  apply hvalue.mono_of_mem_nhdsWithin
  have hn : (Prod.snd ⁻¹' t.baseSet : Set (ℝ × M)) ∈ 𝓝 p0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hxT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hpt
  exact ⟨hp.1, hp.2, hpt⟩
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem fHR (F : bY n M J) {k : ℕ}
    {T : ℝ → r6 n M k}
    (hT : ∀ s, vX (T s))
    (aLS : ∀ (V : Set M), IsOpen V →
      ∀ (Y : Fin k → (y : M) → Qb (𝓡 n) y),
        (∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Y i)) V) →
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ Y i p.2)) (J ×ˢ V))
    (hU : IsOpen U) {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).j7 (T p.1) p.2
        (fun i ↦ X i p.2)) (J ×ˢ U) := by
  classical
  have fO := cf2 hU
    (aLS U hU (fun i ↦ X i.succ) (fun i ↦ hX i.succ)) (hX 0)
  choose A hA using fun p : ℝ × M ↦ (hT p.1).1 p.2
  have bHJ (i : Fin k) :
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ T p.1 p.2 (Function.update (fun j ↦ X j.succ p.2) i
          ((F.connection p.1).connection (X i.succ) p.2 (X 0 p.2)))) (J ×ˢ U) := by
    let L : (p : ℝ × M) → Qb (𝓡 n) p.2 →L[ℝ] ℝ := fun p ↦
      letI : FiniteDimensional ℝ (Qb (𝓡 n) p.2) :=
        VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
          (Qb (𝓡 n) : M → Type _) p.2
      ((A p).toLinearMap (fun j ↦ X j.succ p.2) i).toContinuousLinearMap
    have oJO (p : ℝ × M) (v : Qb (𝓡 n) p.2) :
        L p v = T p.1 p.2 (Function.update (fun j ↦ X j.succ p.2) i v) :=
      (hA p _).symm
    have hL : ∀ (V : Set M), IsOpen V → V ⊆ U →
        ∀ (Z : (y : M) → Qb (𝓡 n) y),
          Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) V →
          Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M ↦ L p (Z p.2)) (J ×ˢ V) := by
      intro V hV hVU Z hZ
      have hY (j : Fin k) :
          Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
            ∞ (T% (Function.update (fun l ↦ X l.succ) i Z j)) V := by
        by_cases hj : j = i
        · subst j
          simpa only [Function.update_self] using hZ
        · simpa only [Function.update_of_ne hj] using (hX j.succ).mono hVU
      apply (aLS V hV (Function.update (fun j ↦ X j.succ) i Z) hY).congr
      intro p hp
      rw [oJO]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    apply (lhT F hU L hL (hX 0) (hX i.succ)).congr
    intro p hp
    exact (oJO p _).symm
  have hsum := contMDiffOn_finsetSum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) ↦ bHJ i)
  apply (fO.sub hsum).congr
  intro p hp
  exact (bWh (F.connection p.1) (hT p.1) hU hX hp.2).symm
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem dzv (F : bY n M J) {k : ℕ}
    {T : ℝ → r6 n M k}
    (hT : ∀ s, vX (T s))
    (aLS : ∀ (V : Set M), IsOpen V →
      ∀ (Y : Fin k → (y : M) → Qb (𝓡 n) y),
        (∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
          ∞ (T% (Y i)) V) →
        Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M ↦ T p.1 p.2 (fun i ↦ Y i p.2)) (J ×ˢ V))
    (m : ℕ) (hU : IsOpen U) {X : Fin (k + m) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).aaC (T p.1) m p.2
        (fun i ↦ X i p.2)) (J ×ˢ U) := by
  have hsmooth (m : ℕ) (s : ℝ) :
      vX ((F.connection s).aaC (T s) m) := by
    induction m with
    | zero => exact hT s
    | succ m ih => exact aBA (F.connection s) ih
  induction m generalizing U with
  | zero => exact aLS U hU X hX
  | succ m ih =>
    exact fHR F (hsmooth m)
      (fun V hV Y hY ↦ ih hV hY) hU hX
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uTY (F : bY n M J)
    {f : ℝ × M → ℝ}
    (hf : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ U)) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p ↦ derivWithin (fun τ ↦ f (τ, p.2)) J p.1) (J ×ˢ U) := by
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let V := J ×ˢ U
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex F.interval.convex
    (F.interval.convex.nontrivial_iff_nonempty_interior.mp F.nontrivial)
  intro p hp
  have hmap : Qm (I.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) :=
    contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hc : Qu (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × ℝ ↦ f (q.2, q.1.2)) (V ×ˢ J) (p, p.1) :=
    (hf p hp).comp (p, p.1) (hmap (p, p.1)).contMDiffWithinAt
      (show MapsTo (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) (V ×ˢ J) V from
        fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
  have hd := ContMDiffWithinAt.mfderivWithin
    (f := fun (q : ℝ × M) (τ : ℝ) ↦ f (τ, q.2)) (g := Prod.fst)
    hc contMDiffWithinAt_fst hp (fun q hq ↦ hq.1) (m := ∞) (by simp)
    hJ.uniqueMDiffOn
  have ha := hd.clm_apply (contMDiffWithinAt_const (c := (1 : ℝ)))
  simpa only [inTangentCoordinates_model_space, mfderivWithin_eq_fderivWithin,
    derivWithin] using! ha
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem contMDiffOn_flow_ricciEvaluation (F : bY n M J) (hU : IsOpen U)
    {X : Fin 2 → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (X i)) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).v9 p.2 (fun i ↦ X i p.2))
      (J ×ˢ U) := by
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex F.interval.convex
    (F.interval.convex.nontrivial_iff_nonempty_interior.mp F.nontrivial)
  have d7 := fMq F (hX 0) (hX 1)
  have hpartial := uTY F d7
  apply (hpartial.mul (contMDiffOn_const (c := (-1 / 2 : ℝ)))).congr
  intro p hp
  have he := (F.equation p.1 hp.1 p.2 (X 0 p.2) (X 1 p.2)).derivWithin (hJ p.1 hp.1)
  change (F.connection p.1).e4 p.2 (X 0 p.2) (X 1 p.2) =
    derivWithin (fun τ ↦ (F.metric τ).inner p.2 (X 0 p.2) (X 1 p.2)) J p.1 * (-1 / 2)
  rw [he]
  ring
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Function
universe u
namespace PoincareMT.aaH
section Algebra
variable {E : Type*} [Qi E] [Jd ℝ E]
local notation "Four" => MultilinearMap ℝ (fun _ : Fin 4 ↦ E) ℝ
local notation "Bilin" => LinearMap.BilinForm ℝ E
private noncomputable def eOp
    (A : Jb ℝ (fun _ : Fin 2 ↦ E) ℝ) : Bilin :=
  (MultilinearMap.ofSubsingleton ℝ E (E →ₗ[ℝ] ℝ) (0 : Fin 1)).symm A.curryRight
private theorem fMQ (A : Jb ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (a b : E) : eOp A a b = A ![a, b] := by
  apply congrArg A
  funext i
  fin_cases i <;> rfl
private theorem esm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Bilin) (b : Qk ι ℝ E) (c : Qk κ ℝ E) :
    (∑ i, B (b i) (b i)) = ∑ j, B (c j) (c j) := by
  classical
  calc
    _ = ∑ i, ∑ j, inner ℝ (c j) (b i) * B (b i) (c j) := by
      apply Finset.sum_congr rfl
      intro i hi
      conv_lhs => arg 2; rw [← c.sum_repr' (b i)]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j, ∑ i, inner ℝ (c j) (b i) * B (b i) (c j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := congrArg (fun a : E ↦ B a (c j)) (b.sum_repr' (c j))
      simp only [map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_comm (c j) (b i)]
private theorem ljv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C B : Bilin) (b : Qk ι ℝ E) (c : Qk κ ℝ E) :
    (∑ i, ∑ j, C (b i) (b j) * B (b i) (b j)) =
      ∑ i, ∑ j, C (c i) (c j) * B (c i) (c j) := by
  classical
  calc
    _ = ∑ j, ∑ i, C (b i) (b j) * B (b i) (b j) := Finset.sum_comm
    _ = ∑ j, ∑ i, C (c i) (b j) * B (c i) (b j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact esm
        (LinearMap.BilinForm.linMulLin (C.flip (b j)) (B.flip (b j))) b c
    _ = ∑ i, ∑ j, C (c i) (b j) * B (c i) (b j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact esm (LinearMap.BilinForm.linMulLin (C (c i)) (B (c i))) b c
private noncomputable def icd (T : Four) (a c : E) : Bilin :=
  eOp ((T.curryMid 2 c).curryLeft a)
private theorem jzt (T : Four) (a b c d : E) :
    icd T a c b d = T ![a, b, c, d] := by
  rw [icd, fMQ]
  apply congrArg T
  funext i
  fin_cases i <;> rfl
private noncomputable def ice (T : Four) (b d : E) : Bilin :=
  eOp ((T.curryMid 3 d).curryMid 1 b)
private theorem icf (T : Four) (a b c d : E) :
    ice T b d a c = T ![a, b, c, d] := by
  rw [ice, fMQ]
  apply congrArg T
  funext i
  fin_cases i <;> rfl
private noncomputable def icg (B C : Bilin) : Four :=
  MultilinearMap.mk' (fun v ↦ B (v 0) (v 1) * C (v 2) (v 3))
    (by
      intro v i a b
      fin_cases i <;>
        simp [Function.update, map_add, LinearMap.add_apply, add_mul, mul_add])
    (by
      intro v i s a
      fin_cases i <;>
        simp [Function.update, map_smul, LinearMap.smul_apply, smul_eq_mul] <;> ring)
private def ich : Equiv.Perm (Fin 4) :=
  (Equiv.swap 2 3).trans (Equiv.swap 1 3)
private noncomputable def dBj (B C : Bilin) : Four :=
  (icg B C).domDomCongr (Equiv.swap 1 2) -
    (icg B C).domDomCongr ich
private theorem ffY (B C : Bilin) (a b c d : E) :
    dBj B C ![a, b, c, d] = B a c * C b d - B a d * C b c := by
  simp [dBj, icg, ich, Equiv.swap_apply_def]
private noncomputable def cHY {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) : Four :=
  ∑ i, ∑ j, icg (ice T (b i) (b j)) (ice T (b i) (b j))
private theorem fMT {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (a c d f : E) :
    cHY b T ![a, c, d, f] =
      ∑ i, ∑ j, T ![a, b i, c, b j] * T ![d, b i, f, b j] := by
  simp only [cHY, sum_apply, icg,
    MultilinearMap.mk'_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, icf]
private noncomputable def b5Q {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (B : Bilin) : E →ₗ[ℝ] E :=
  ∑ i, (B.flip (b i)).smulRight (b i)
private theorem uZt {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (B : Bilin) (a c : E) :
    inner ℝ c (b5Q b B a) = B a c := by
  classical
  have h := congrArg (B a) (b.sum_repr' c)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [← h]
  simp only [b5Q, LinearMap.sum_apply, LinearMap.smulRight_apply,
    inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_comm c (b i)]
  change B a (b i) * inner ℝ c (b i) = inner ℝ c (b i) * B a (b i)
  ring
private noncomputable def jzu (T : Four) (L : E →ₗ[ℝ] E) (i : Fin 4) : Four :=
  T.compLinearMap fun j ↦ if j = i then L else LinearMap.id
private theorem oLR (T : Four) (L : E →ₗ[ℝ] E)
    (i : Fin 4) (v : Fin 4 → E) :
    jzu T L i v = T (Function.update v i (L (v i))) := by
  classical
  apply congrArg T
  funext j
  by_cases h : j = i <;> simp [Function.update, h]
private theorem oLS (T : Four) (L : E →ₗ[ℝ] E) (a c d f : E) :
    (∑ i, jzu T L i ![a, c, d, f]) =
      T ![L a, c, d, f] + T ![a, L c, d, f] + T ![a, c, L d, f] + T ![a, c, d, L f] := by
  have hv (i : Fin 4) : Function.update ![a, c, d, f] i (L (![a, c, d, f] i)) =
      ![if i = 0 then L a else a, if i = 1 then L c else c,
        if i = 2 then L d else d, if i = 3 then L f else f] := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [Function.update]
  simp only [oLR, Fin.sum_univ_succ, hv]
  norm_num [Fin.ext_iff]
  ring
private theorem uZu {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin)
    (k : Fin 4) (v : Fin 4 → E) :
    jzu T (b5Q b B) k v =
      ∑ i, B (v k) (b i) * T (Function.update v k (b i)) := by
  have aD3 (a : E) : b5Q b B a = ∑ i, B a (b i) • b i := by
    simp only [b5Q, LinearMap.sum_apply, LinearMap.smulRight_apply]
    rfl
  rw [oLR, aD3]
  change (T.toLinearMap v k) (∑ i, B (v k) (b i) • b i) = _
  simp only [map_sum, map_smul, smul_eq_mul, MultilinearMap.toLinearMap_apply]
private theorem uZv {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin) (a c d f : E) :
    T ![b5Q b B a, c, d, f] + T ![a, b5Q b B c, d, f] +
      T ![a, c, b5Q b B d, f] + T ![a, c, d, b5Q b B f] =
      ∑ i, (B a (b i) * T ![b i, c, d, f] + B c (b i) * T ![a, b i, d, f] +
        B d (b i) * T ![a, c, b i, f] + B f (b i) * T ![a, c, d, b i]) := by
  rw [← oLS]
  simp only [uZu]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hv (k : Fin 4) : Function.update ![a, c, d, f] k (b i) =
      ![if k = 0 then b i else a, if k = 1 then b i else c,
        if k = 2 then b i else d, if k = 3 then b i else f] := by
    funext j
    fin_cases k <;> fin_cases j <;> simp [Function.update]
  simp only [Fin.sum_univ_succ, hv]
  norm_num [Fin.ext_iff, Matrix.cons_val]
  rw [show (![a, c, d, f] : Fin 4 → E) 2 = d from rfl,
    show (![c, d, f] : Fin 3 → E) 2 = f from rfl]
  ring
private noncomputable def dBk {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin) : Four :=
  let K := cHY b T
  (2 : ℝ) • (K - K.domDomCongr (Equiv.swap 2 3) - K.domDomCongr ich +
    K.domDomCongr (Equiv.swap 1 2)) - ∑ i, jzu T (b5Q b B) i
private theorem gwQ {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin) (a c d f : E) :
    dBk b T B ![a, c, d, f] =
      2 * (cHY b T ![a, c, d, f] - cHY b T ![a, c, f, d] -
        cHY b T ![a, f, c, d] + cHY b T ![a, d, c, f]) -
      (T ![b5Q b B a, c, d, f] + T ![a, b5Q b B c, d, f] +
        T ![a, c, b5Q b B d, f] + T ![a, c, d, b5Q b B f]) := by
  classical
  have h23 : (fun i : Fin 4 ↦ (![a, c, d, f] : Fin 4 → E) ((Equiv.swap 2 3) i)) =
      ![a, c, f, d] := by funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hcyc : (fun i : Fin 4 ↦ (![a, c, d, f] : Fin 4 → E) (ich i)) =
      ![a, f, c, d] := by funext i; fin_cases i <;> simp [ich, Equiv.swap_apply_def]
  have h12 : (fun i : Fin 4 ↦ (![a, c, d, f] : Fin 4 → E) ((Equiv.swap 1 2) i)) =
      ![a, d, c, f] := by funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simp only [dBk, sub_apply, add_apply,
    smul_apply, sum_apply,
    MultilinearMap.domDomCongr_apply, smul_eq_mul]
  rw [h23, hcyc, h12, oLS]
private theorem oLT {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (a c d f : E) :
    cHY b T ![a, c, d, f] = cHY b T ![d, f, a, c] := by
  simp only [fMT]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
private theorem oLU {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four)
    (hpair : ∀ a c d f, T ![a, c, d, f] = T ![d, f, a, c]) (a c d f : E) :
    cHY b T ![c, a, d, f] = cHY b T ![a, c, f, d] := by
  rw [fMT, fMT, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hpair c (b j) a (b i), hpair d (b j) f (b i)]
private theorem uZw {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin)
    (fO : ∀ a c d f, T ![a, c, d, f] = -T ![c, a, d, f])
    (hpair : ∀ a c d f, T ![a, c, d, f] = T ![d, f, a, c]) (a c d f : E) :
    dBk b T B ![a, c, d, f] = -dBk b T B ![c, a, d, f] := by
  rw [gwQ, gwQ]
  rw [oLU b T hpair a c d f,
    oLU b T hpair a c f d,
    oLT b T c f a d, oLT b T c d a f]
  rw [fO (b5Q b B c) a d f, fO c (b5Q b B a) d f,
    fO c a (b5Q b B d) f, fO c a d (b5Q b B f)]
  ring
private theorem uZx {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin)
    (hlast : ∀ a c d f, T ![a, c, d, f] = -T ![a, c, f, d]) (a c d f : E) :
    dBk b T B ![a, c, d, f] = -dBk b T B ![a, c, f, d] := by
  rw [gwQ, gwQ]
  rw [hlast (b5Q b B a) c f d, hlast a (b5Q b B c) f d,
    hlast a c (b5Q b B f) d, hlast a c f (b5Q b B d)]
  ring
private theorem oLV (B : Bilin) (a b c d : E) :
    dBj B B ![a, b, c, d] = -dBj B B ![b, a, c, d] := by
  rw [ffY, ffY]
  ring
private theorem jzv (B C : Bilin) (a b c d : E) :
    dBj B C ![a, b, c, d] = -dBj B C ![a, b, d, c] := by
  rw [ffY, ffY]
  ring
private theorem uZy (B C : Bilin) (a b c d : E) :
    (dBj B C + dBj C B) ![a, b, c, d] =
      -(dBj B C + dBj C B) ![b, a, c, d] := by
  simp only [add_apply, ffY]
  ring
private theorem icj (T : Four)
    (fO : ∀ a b c d, T ![a, b, c, d] = -T ![b, a, c, d])
    (hlast : ∀ a b c d, T ![a, b, c, d] = -T ![a, b, d, c])
    (a c : E) (r s beta : ℝ) :
    T ![r • a, beta • a + s • c, r • a, beta • a + s • c] =
      r ^ 2 * s ^ 2 * T ![a, c, a, c] := by
  have hf (p q z : E) : T ![p, p, q, z] = 0 := by
    linarith only [fO p p q z]
  have hl (p q z : E) : T ![p, q, z, z] = 0 := by
    linarith only [hlast p q z z]
  calc
    _ = r ^ 2 * T ![a, beta • a + s • c, a, beta • a + s • c] := by
      rw [← icf, ← icf]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [← jzt]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, jzt, hf, hl]
      ring
set_option maxHeartbeats 800000 in
private theorem uZz [FiniteDimensional ℝ E]
    (S W : Four) (hdim : Module.finrank ℝ E = 3)
    (ick : ∀ a b c d, S ![a, b, c, d] = -S ![b, a, c, d])
    (icl : ∀ a b c d, S ![a, b, c, d] = -S ![a, b, d, c])
    (jzw : ∀ a b c d, W ![a, b, c, d] = -W ![b, a, c, d])
    (jzx : ∀ a b c d, W ![a, b, c, d] = -W ![a, b, d, c])
    (hframe : ∀ e : Qk (Fin 3) ℝ E,
      S ![e 0, e 1, e 0, e 1] = 0 → 0 ≤ W ![e 0, e 1, e 0, e 1])
    (u v : E) (aag : S ![u, v, u, v] = 0) : 0 ≤ W ![u, v, u, v] := by
  classical
  by_cases hu : u = 0
  · subst u
    rw [← icf]
    simp
  let r := ‖u‖
  let a : E := r⁻¹ • u
  have ha : ‖a‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hus : u = r • a := by
    simp [a, r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let beta := inner ℝ a v
  let w : E := v - beta • a
  have hv : v = beta • a + w := by dsimp only [w]; abel
  have haw : inner ℝ a w = 0 := by
    simp [w, beta, inner_sub_right, inner_smul_right, ha]
  by_cases hw : w = 0
  · have hvs : v = beta • a + (0 : ℝ) • (0 : E) := by simpa [hw] using hv
    have h := icj W jzw jzx a 0 r 0 beta
    have heval := congrArg₂ (fun p q ↦ W ![p, q, p, q]) hus hvs
    rw [heval, h]
    simp
  let s := ‖w‖
  let c : E := s⁻¹ • w
  have hc : ‖c‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hac : inner ℝ a c = 0 := by simp [c, inner_smul_right, haw]
  have hca : inner ℝ c a = 0 := by rw [real_inner_comm, hac]
  let f : Fin 3 → E := ![a, c, 0]
  have hon : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, f, ha, hc, hac, hca]
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := E) (ι := Fin 3) (v := f) (s := {0, 1})
    (by simpa only [Fintype.card_fin] using hdim) hon
  have he0 : e 0 = a := by simpa [f] using he 0 (by simp)
  have he1 : e 1 = c := by simpa [f] using he 1 (by simp)
  have huw : u = r • e 0 := by rw [he0]; exact hus
  have hws : w = s • e 1 := by
    rw [he1]
    simp [c, s, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hvw : v = beta • e 0 + s • e 1 := by rw [he0, ← hws]; exact hv
  have jg (A : Four)
      (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
      (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c]) :
      A ![u, v, u, v] = r ^ 2 * s ^ 2 * A ![e 0, e 1, e 0, e 1] := by
    rw [congrArg₂ (fun p q ↦ A ![p, q, p, q]) huw hvw]
    exact icj A fO hlast (e 0) (e 1) r s beta
  have hpos : 0 < r ^ 2 * s ^ 2 := mul_pos
    (sq_pos_of_pos (norm_pos_iff.mpr hu)) (sq_pos_of_pos (norm_pos_iff.mpr hw))
  have fMU : S ![e 0, e 1, e 0, e 1] = 0 :=
    (mul_eq_zero.mp ((jg S ick icl).symm.trans aag)).resolve_left (ne_of_gt hpos)
  rw [jg W jzw jzx]
  exact mul_nonneg (le_of_lt hpos) (hframe e fMU)
private noncomputable def cRa (B : Bilin) : Four :=
  (-2 : ℝ) • (dBj B (innerₗ E) + dBj (innerₗ E) B)
private theorem uZA (B : Bilin) (a b c d : E) :
    cRa B ![a, b, c, d] = -cRa B ![b, a, c, d] := by
  simp only [cRa, smul_apply]
  rw [uZy]
  ring
private theorem uZB (B : Bilin) (a b c d : E) :
    cRa B ![a, b, c, d] = -cRa B ![a, b, d, c] := by
  simp only [cRa, smul_apply, add_apply]
  rw [jzv B (innerₗ E) a b c d, jzv (innerₗ E) B a b c d]
  ring
private theorem uZC (B : Bilin)
    (hsymm : ∀ a b, B a b = B b a) (a b : E) :
    cRa B ![a, b, a, b] =
      -2 * B a a * inner ℝ b b - 2 * inner ℝ a a * B b b +
        4 * B a b * inner ℝ a b := by
  simp only [cRa, smul_apply, add_apply, ffY]
  change -2 * (B a a * inner ℝ b b - B a b * inner ℝ b a +
    (inner ℝ a a * B b b - inner ℝ a b * B b a)) = _
  rw [hsymm b a, real_inner_comm b a]
  ring
private noncomputable def fMV (T : Four) (epsilon : ℝ) (p : E) : Bilin :=
  ice T p p + epsilon • (innerₗ E -
    LinearMap.BilinForm.linMulLin ((innerₗ E) p) ((innerₗ E) p))
private theorem gwR (T : Four) (epsilon : ℝ) (p a c : E) :
    fMV T epsilon p a c = T ![a, p, c, p] + epsilon *
      (inner ℝ a c - inner ℝ p a * inner ℝ p c) := by
  simp only [fMV, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.BilinForm.linMulLin_apply, icf]
  rfl
private theorem oLW (T : Four) (epsilon : ℝ) (p : E)
    (hpair : ∀ a b c d, T ![a, b, c, d] = T ![c, d, a, b]) :
    (fMV T epsilon p).IsSymm := by
  refine ⟨fun a c ↦ ?_⟩
  rw [gwR, gwR, hpair a p c p, real_inner_comm a c]
  ring
private theorem oLX (T : Four) (epsilon : ℝ) (p : E)
    (hshift : ∀ a b, 0 ≤ T ![a, b, a, b] + epsilon *
      (inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2))
    (hp : inner ℝ p p = 1) (a : E) : 0 ≤ fMV T epsilon p a a := by
  rw [gwR]
  have h := hshift a p
  rw [hp, mul_one, real_inner_comm p a, pow_two] at h
  exact h
private theorem oLY (T : Four) (epsilon : ℝ) (p q : E)
    (hpair : ∀ a b c d, T ![a, b, c, d] = T ![c, d, a, b])
    (hshift : ∀ a b, 0 ≤ T ![a, b, a, b] + epsilon *
      (inner ℝ a a * inner ℝ b b - (inner ℝ a b) ^ 2))
    (hp : inner ℝ p p = 1) (hq : inner ℝ q q = 1) (hpq : inner ℝ p q = 0)
    (aag : T ![q, p, q, p] = -epsilon) (z : E) :
    T ![q, p, z, p] = -epsilon * inner ℝ q z := by
  let C := fMV T epsilon p
  have uZD : C q q = 0 := by
    rw [gwR, aag, hq, hpq]
    ring
  have hk : C q = 0 := LinearMap.mem_ker.mp
    ((C.apply_apply_same_eq_zero_iff (oLX T epsilon p hshift hp)
      (LinearMap.BilinForm.isSymm_iff.mp (oLW T epsilon p hpair))).mp uZD)
  have h := congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L z) hk
  change fMV T epsilon p q z = 0 at h
  rw [gwR, hpq, zero_mul, sub_zero] at h
  linarith only [h]
private theorem uZE {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Qk ι ℝ E) (e : Qk κ ℝ E) (T : Four)
    (a c d f : E) : cHY b T ![a, c, d, f] =
      cHY e T ![a, c, d, f] := by
  rw [fMT, fMT]
  simpa only [jzt] using
    ljv (icd T a c) (icd T d f) b e
set_option maxHeartbeats 800000 in
private theorem uZF
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (epsilon : ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (aag : R 0 1 0 1 = -epsilon) (ljJ : R 0 1 0 2 = 0)
    (ljK : R 0 1 1 2 = 0) :
    2 * ((∑ i, ∑ j, R 0 i 1 j * R 0 i 1 j) -
      (∑ i, ∑ j, R 0 i 1 j * R 1 i 0 j) -
      (∑ i, ∑ j, R 0 i 1 j * R 1 i 0 j) +
      (∑ i, ∑ j, R 0 i 0 j * R 1 i 1 j)) +
      epsilon * ((∑ i, ∑ j, R i j i j) + 2 * epsilon) =
      2 * ((R 0 2 0 2 + epsilon) * (R 1 2 1 2 + epsilon) - (R 0 2 1 2) ^ 2) := by
  have hf (i k l) : R i i k l = 0 := by linarith only [fO i i k l]
  have hl (i j k) : R i j k k = 0 := by linarith only [hlast i j k k]
  have hrev (i j) : R j i j i = R i j i j := by
    rw [fO j i j i, hlast i j j i, neg_neg]
  have uZG : R 0 1 1 0 = -R 0 1 0 1 := hlast 0 1 1 0
  have uZH : R 0 2 1 0 = 0 := by
    rw [hlast 0 2 1 0, hpair 0 2 0 1, ljJ, neg_zero]
  have uZI : R 1 2 0 2 = R 0 2 1 2 := hpair 1 2 0 2
  norm_num [Fin.sum_univ_succ, hf, hl, uZG, ljK, uZH, uZI,
    hrev 0 1, hrev 0 2, hrev 1 2, aag]
  ring
set_option maxHeartbeats 1000000 in
private theorem uZJ {ι : Type*} [Fintype ι]
    (b : Qk ι ℝ E) (T : Four) (B : Bilin)
    (e : Qk (Fin 3) ℝ E)
    (fO : ∀ a c d f, T ![a, c, d, f] = -T ![c, a, d, f])
    (hlast : ∀ a c d f, T ![a, c, d, f] = -T ![a, c, f, d])
    (hpair : ∀ a c d f, T ![a, c, d, f] = T ![d, f, a, c])
    (htrace : ∀ a c, B a c = ∑ i, T ![a, b i, c, b i])
    (epsilon : ℝ) (hshift : ∀ a c, 0 ≤ T ![a, c, a, c] + epsilon *
      (inner ℝ a a * inner ℝ c c - (inner ℝ a c) ^ 2))
    (aag : T ![e 0, e 1, e 0, e 1] = -epsilon) :
    0 ≤ dBk b T B ![e 0, e 1, e 0, e 1] +
      epsilon * cRa B ![e 0, e 1, e 0, e 1] +
      epsilon * ((∑ i, B (b i) (b i)) + 2 * epsilon) := by
  classical
  have hunit (i : Fin 3) : inner ℝ (e i) (e i) = 1 := by simp
  have h1 (z : E) : T ![e 0, e 1, z, e 1] = -epsilon * inner ℝ (e 0) z :=
    oLY T epsilon (e 1) (e 0) hpair hshift (hunit 1) (hunit 0)
      (by simp [e.inner_eq_ite]) aag z
  have d7D : T ![e 1, e 0, e 1, e 0] = -epsilon := by
    rw [fO (e 1) (e 0) (e 1) (e 0), hlast (e 0) (e 1) (e 1) (e 0),
      neg_neg, aag]
  have h0 (z : E) : T ![e 0, e 1, e 0, z] = -epsilon * inner ℝ (e 1) z := by
    rw [fO (e 0) (e 1) (e 0) z, hlast (e 1) (e 0) (e 0) z, neg_neg]
    exact oLY T epsilon (e 0) (e 1) hpair hshift (hunit 0) (hunit 1)
      (by simp [e.inner_eq_ite]) d7D z
  have ljJ : T ![e 0, e 1, e 0, e 2] = 0 := by
    simpa [e.inner_eq_ite] using h0 (e 2)
  have ljK : T ![e 0, e 1, e 1, e 2] = 0 := by
    rw [hlast (e 0) (e 1) (e 1) (e 2), h1]
    simp [e.inner_eq_ite]
  have ljy (a c : E) : B a c = ∑ i, T ![a, e i, c, e i] := by
    rw [htrace]
    simpa only [jzt] using esm (icd T a c) b e
  have hscalar : (∑ i, B (b i) (b i)) = ∑ i, ∑ j, T ![e i, e j, e i, e j] := by
    rw [esm B b e]
    exact Finset.sum_congr rfl fun i hi ↦ ljy (e i) (e i)
  have aRK : cRa B ![e 0, e 1, e 0, e 1] =
      -2 * (B (e 0) (e 0) + B (e 1) (e 1)) := by
    simp only [cRa, smul_apply, add_apply, ffY]
    change -2 * (B (e 0) (e 0) * inner ℝ (e 1) (e 1) -
      B (e 0) (e 1) * inner ℝ (e 1) (e 0) +
      (inner ℝ (e 0) (e 0) * B (e 1) (e 1) -
        inner ℝ (e 0) (e 1) * B (e 1) (e 0))) = _
    simp [e.inner_eq_ite]
  have hframe := uZF
    (fun i j k l ↦ T ![e i, e j, e k, e l]) epsilon
    (fun i j k l ↦ fO (e i) (e j) (e k) (e l))
    (fun i j k l ↦ hlast (e i) (e j) (e k) (e l))
    (fun i j k l ↦ hpair (e i) (e j) (e k) (e l)) aag ljJ ljK
  have hcs := (fMV T epsilon (e 2)).apply_sq_le_of_symm
    (oLX T epsilon (e 2) hshift (hunit 2))
    (LinearMap.BilinForm.isSymm_iff.mp (oLW T epsilon (e 2) hpair))
    (e 0) (e 1)
  simp only [gwR] at hcs
  norm_num [e.inner_eq_ite, Fin.ext_iff] at hcs
  rw [gwQ, hpair (b5Q b B (e 0)) (e 1) (e 0) (e 1),
    hpair (e 0) (b5Q b B (e 1)) (e 0) (e 1)]
  simp only [h1, h0, uZt, aRK, hscalar,
    uZE b e T, fMT]
  have hcancel :
      2 * ((∑ i, ∑ j, T ![e 0, e i, e 1, e j] * T ![e 0, e i, e 1, e j]) -
        (∑ i, ∑ j, T ![e 0, e i, e 1, e j] * T ![e 1, e i, e 0, e j]) -
        (∑ i, ∑ j, T ![e 0, e i, e 1, e j] * T ![e 1, e i, e 0, e j]) +
        (∑ i, ∑ j, T ![e 0, e i, e 0, e j] * T ![e 1, e i, e 1, e j])) +
        epsilon * ((∑ i, ∑ j, T ![e i, e j, e i, e j]) + 2 * epsilon) ≥ 0 := by
    rw [hframe]
    linarith only [hcs]
  nlinarith only [hcancel]
set_option maxHeartbeats 1000000 in
private theorem uZK [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (b : Qk ι ℝ E) (T : Four) (B : Bilin)
    (hdim : Module.finrank ℝ E = 3)
    (fO : ∀ a c d f, T ![a, c, d, f] = -T ![c, a, d, f])
    (hlast : ∀ a c d f, T ![a, c, d, f] = -T ![a, c, f, d])
    (hpair : ∀ a c d f, T ![a, c, d, f] = T ![d, f, a, c])
    (htrace : ∀ a c, B a c = ∑ i, T ![a, b i, c, b i])
    (epsilon : ℝ) (hshift : ∀ a c, 0 ≤ T ![a, c, a, c] + epsilon *
      (inner ℝ a a * inner ℝ c c - (inner ℝ a c) ^ 2))
    (u v : E) (aag : T ![u, v, u, v] + epsilon *
      (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) = 0) :
    -epsilon * ((∑ i, B (b i) (b i)) + 2 * epsilon) *
      (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) ≤
      dBk b T B ![u, v, u, v] + epsilon * cRa B ![u, v, u, v] := by
  let G := dBj (innerₗ E) (innerₗ E)
  let S := T + epsilon • G
  let W := dBk b T B + epsilon • cRa B +
    (epsilon * ((∑ i, B (b i) (b i)) + 2 * epsilon)) • G
  have ick (a c d f : E) : S ![a, c, d, f] = -S ![c, a, d, f] := by
    simp only [S, add_apply, smul_apply]
    rw [fO a c d f, oLV (innerₗ E) a c d f]
    ring
  have icl (a c d f : E) : S ![a, c, d, f] = -S ![a, c, f, d] := by
    simp only [S, add_apply, smul_apply]
    rw [hlast a c d f, jzv (innerₗ E) (innerₗ E) a c d f]
    ring
  have jzw (a c d f : E) : W ![a, c, d, f] = -W ![c, a, d, f] := by
    simp only [W, add_apply, smul_apply]
    rw [uZw b T B fO hpair a c d f,
      uZA B a c d f, oLV (innerₗ E) a c d f]
    ring
  have jzx (a c d f : E) : W ![a, c, d, f] = -W ![a, c, f, d] := by
    simp only [W, add_apply, smul_apply]
    rw [uZx b T B hlast a c d f,
      uZB B a c d f, jzv (innerₗ E) (innerₗ E) a c d f]
    ring
  have hG (a c : E) : G ![a, c, a, c] =
      inner ℝ a a * inner ℝ c c - (inner ℝ a c) ^ 2 := by
    rw [ffY]
    change inner ℝ a a * inner ℝ c c - inner ℝ a c * inner ℝ c a = _
    rw [real_inner_comm c a, pow_two]
  have fMU : S ![u, v, u, v] = 0 := by
    simpa only [S, add_apply, smul_apply, smul_eq_mul, hG] using aag
  have hn := uZz S W hdim ick icl jzw jzx
    (fun e hs ↦ by
      have hg : G ![e 0, e 1, e 0, e 1] = 1 := by rw [hG]; simp [e.inner_eq_ite]
      have he : T ![e 0, e 1, e 0, e 1] = -epsilon := by
        change T ![e 0, e 1, e 0, e 1] + epsilon * G ![e 0, e 1, e 0, e 1] = 0 at hs
        rw [hg, mul_one] at hs
        linarith only [hs]
      change 0 ≤ dBk b T B ![e 0, e 1, e 0, e 1] +
        epsilon * cRa B ![e 0, e 1, e 0, e 1] +
        (epsilon * ((∑ i, B (b i) (b i)) + 2 * epsilon)) * G ![e 0, e 1, e 0, e 1]
      rw [hg, mul_one]
      exact uZJ b T B e fO hlast hpair htrace epsilon hshift he)
    u v fMU
  change 0 ≤ dBk b T B ![u, v, u, v] + epsilon * cRa B ![u, v, u, v] +
    (epsilon * ((∑ i, B (b i) (b i)) + 2 * epsilon)) * G ![u, v, u, v] at hn
  rw [hG] at hn
  linarith only [hn]
end Algebra
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem icc
    (D : aO g) (x : M) (epsilon : ℝ)
    (hshift : ∀ a b : Qb (𝓡 3) x,
      0 ≤ D.jW x a b a b + epsilon *
        (g.inner x a a * g.inner x b b - (g.inner x a b) ^ 2))
    (u v : Qb (𝓡 3) x)
    (aag : D.jW x u v u v + epsilon *
      (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) = 0) :
    -epsilon * (D.aF x + 2 * epsilon) *
      (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) ≤
      D.aMV x u v u v + epsilon *
        (-2 * D.e4 x u u * g.inner x v v - 2 * g.inner x u u * D.e4 x v v +
          4 * D.e4 x u v * g.inner x u v) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qb (𝓡 3) x
  let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
    (Qa ℝ (Fin 3)) (Qb (𝓡 3) : M → Type _) x
  let b := g.orthonormalBasis x
  obtain ⟨T, hT⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  obtain ⟨A, hA⟩ := (isSmoothCovariantTensor_ricciEvaluation D).1 x
  let B : LinearMap.BilinForm ℝ E := eOp A
  have hR (a b c d : E) : T ![a, b, c, d] = D.jW x a b c d :=
    (hT ![a, b, c, d]).symm
  have hB (a c : E) : B a c = D.e4 x a c :=
    (fMQ A a c).trans (hA ![a, c]).symm
  have hinner (a c : E) : inner ℝ a c = g.inner x a c := rfl
  have hdim : Module.finrank ℝ E = 3 := by
    change Module.finrank ℝ (Qa ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  have fO (a b c d : E) : T ![a, b, c, d] = -T ![b, a, c, d] := by
    simpa only [hR] using awa D x b a c d
  have hlast (a b c d : E) : T ![a, b, c, d] = -T ![a, b, d, c] := by
    simpa only [hR] using ayW D x a b c d
  have hpair (a b c d : E) : T ![a, b, c, d] = T ![c, d, a, b] := by
    simpa only [hR] using cf3 D x a b c d
  have hsymm (a c : E) : B a c = B c a := by simpa only [hB] using ricci_symm D x a c
  have htrace (a c : E) : B a c = ∑ i, T ![a, b i, c, b i] := by
    simp only [hB, hR]
    rfl
  have hK (a c d f : E) : cHY b T ![a, c, d, f] = D.aua x a c d f := by
    rw [fMT]
    change (∑ i, ∑ j, T ![a, b i, c, b j] * T ![d, b i, f, b j]) =
      ∑ i, ∑ j, D.jW x a (b i) c (b j) * D.jW x d (b i) f (b j)
    simp only [hR]
  have hQ : dBk b T B ![u, v, u, v] = D.aMV x u v u v := by
    rw [gwQ, uZv]
    change 2 * (cHY b T ![u, v, u, v] - cHY b T ![u, v, v, u] -
      cHY b T ![u, v, v, u] + cHY b T ![u, u, v, v]) -
      (∑ i, (B u (b i) * T ![b i, v, u, v] + B v (b i) * T ![u, b i, u, v] +
        B u (b i) * T ![u, v, b i, v] + B v (b i) * T ![u, v, u, b i])) =
      2 * (D.aua x u v u v - D.aua x u v v u - D.aua x u v v u +
        D.aua x u u v v) -
        ∑ i, (D.e4 x u (b i) * D.jW x (b i) v u v +
          D.e4 x v (b i) * D.jW x u (b i) u v +
          D.e4 x u (b i) * D.jW x u v (b i) v +
          D.e4 x v (b i) * D.jW x u v u (b i))
    apply congrArg₂ (fun a c : ℝ ↦ 2 * a - c)
    · simp only [hK]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hB u (b i), hB v (b i), hR (b i) v u v, hR u (b i) u v,
        hR u v (b i) v, hR u v u (b i)]
  have hV : cRa B ![u, v, u, v] =
      -2 * D.e4 x u u * g.inner x v v - 2 * g.inner x u u * D.e4 x v v +
        4 * D.e4 x u v * g.inner x u v := by
    rw [uZC B hsymm]
    simp only [hB, hinner]
  have hscalar : (∑ i, B (b i) (b i)) = D.aF x := by
    simp only [hB]
    rfl
  have h := uZK b T B hdim fO hlast hpair htrace epsilon
    (fun a c ↦ by rw [hR, hinner, hinner, hinner]; exact hshift a c) u v
    (by rw [hR, hinner, hinner, hinner]; exact aag)
  calc
    _ = -epsilon * ((∑ i, B (b i) (b i)) + 2 * epsilon) *
        (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) := by
      rw [hscalar, hinner u u, hinner v v, hinner u v]
    _ ≤ dBk b T B ![u, v, u, v] + epsilon * cRa B ![u, v, u, v] := h
    _ = _ := by rw [hQ, hV]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def chd (S : l5.{u}) : Prop :=
  ¬ ∃ f : aSh × Set.Ioo (-1 : ℝ) 1 → S.carrier,
    Topology.IsOpenEmbedding f
structure aEX where
  epsilon : ℝ
  C : ℝ
  epsilon_pos : 0 < epsilon
  a3g : epsilon ≤ 1 / 200
  C_pos : 0 < C
  r : ℝ → ℝ
  delta : ℝ → ℝ
  h : ℝ → ℝ
  kappa : ℝ → ℝ
  r_pos : ∀ t, 0 ≤ t → 0 < r t
  avI : ∀ t, 0 ≤ t → 0 < delta t
  h_pos : ∀ t, 0 ≤ t → 0 < h t
  aqS : ∀ t, 0 ≤ t → 0 < kappa t
  che : AntitoneOn r (Set.Ici 0)
  fT2 : AntitoneOn delta (Set.Ici 0)
  jMW : AntitoneOn h (Set.Ici 0)
  c2n : AntitoneOn kappa (Set.Ici 0)
  bd5 : ∀ t, 0 ≤ t → r t ≤ epsilon
  h_le : ∀ t, 0 ≤ t → h t ≤ delta t ^ 2 * r t
structure ak4 (A B : l5.{u})
    (U : Set A.carrier) (V : Set B.carrier) where
  map : A.carrier → B.carrier
  inverse : B.carrier → A.carrier
  aoi : map '' U = V
  axZ : inverse '' V = U
  tA : Set.LeftInvOn inverse map U
  z7 : Set.LeftInvOn map inverse V
  agA : Qd (𝓡 3) (𝓡 3) ∞ map U
  yF : Qd (𝓡 3) (𝓡 3) ∞ inverse V
structure cm6 (g₀ : k5)
    (S : l5.{u}) (g : RiemannianMetric 3 S.carrier)
    (h : ℝ) where
  radius : ℝ
  chf : radius = g₀.s9.radius + 4
  tip : S.carrier
  map : cZ → S.carrier
  inverse : S.carrier → cZ
  domain : Set cZ
  domain_eq : domain = {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal radius}
  carrier : Set S.carrier
  image : map '' domain = carrier
  cBG : Ja carrier
  homeomorph : domain ≃ₜ carrier
  eaP : ∀ x : domain, (homeomorph x).1 = map x.1
  cuI : map 0 = tip
  tA : Set.LeftInvOn inverse map domain
  z7 : Set.LeftInvOn map inverse carrier
  agA : Qd (𝓡 3) (𝓡 3) ∞ map domain
  yF : Qd (𝓡 3) (𝓡 3) ∞ inverse carrier
  eaQ : g.ball tip (h * (g₀.s9.radius + 3)) ⊆ carrier
  bTI : carrier ⊆ {x | g.edist tip x ≤
    ENNReal.ofReal (h * (g₀.s9.radius + 5))}
structure az4 (slice : ℝ → l5.{u})
    (metric : ∀ t, RiemannianMetric 3 (slice t).carrier) (a b : ℝ) where
  ordered : a < b
  flow : bY 3 (slice a).carrier (Set.Icc a b)
  identify : ∀ t : Set.Icc a b,
    Qx (𝓡 3) (𝓡 3) (slice a).carrier (slice t.1).carrier ∞
  bqI : ∀ x, identify ⟨a, ⟨le_rfl, ordered.le⟩⟩ x = x
  amg : ∀ t x v w,
    (metric t.1).inner (identify t x)
      (mfderiv (𝓡 3) (𝓡 3) (identify t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (identify t) x w) = (flow.metric t.1).inner x v w
noncomputable def az4.transport
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {a b : ℝ}
    (S : az4 slice metric a b) (s t : Set.Icc a b) :
    (slice s.1).carrier → (slice t.1).carrier :=
  fun x => S.identify t ((S.identify s).symm x)
structure jMX (S : l5.{u})
    {J : Set ℝ} (F : bY 3 S.carrier J) (t epsilon : ℝ) where
  b9 : d9 (F.metric t)
  aaX : b9.epsilon = epsilon
  a9U : b9.connection = F.connection t
  jMY : Set.Ioc (t - b9.scale ^ 2) t ⊆ J
  comparison : aiP epsilon (Set.Ioc (-1 : ℝ) 0)
    (fun s z v w => b9.scale⁻¹ ^ 2 *
      oP (F.metric (t + s * b9.scale ^ 2))
        b9.cO z v w)
def a6T (A B : l5.{u})
    (g : ℝ → RiemannianMetric 3 A.carrier)
    (gT : RiemannianMetric 3 B.carrier) (f : A.carrier → B.carrier)
    (U : Set A.carrier) (T : ℝ) : Prop :=
  ∀ q : A.carrier, q ∈ U → ∀ K : Set (Qa ℝ (Fin 3)),
    Ja K → K ⊆ (extChartAt (𝓡 3) q).target →
    (extChartAt (𝓡 3) q).symm '' K ⊆ U →
    ∀ k : ℕ, ∀ a b : Fin 3, ∀ eta : ℝ, 0 < eta →
      ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, T - d < t → t < T → ∀ p ∈ K,
        ‖iteratedFDeriv ℝ k (bmZ (g t) q a b) p -
          iteratedFDeriv ℝ k (bd6 gT
            (fun z => f ((extChartAt (𝓡 3) q).symm z)) a b) p‖ < eta
structure amG (g₀ : k5)
    (K : agd) (P : aEX)
    (slice : ℝ → l5.{u})
    (metric : ∀ t, RiemannianMetric 3 (slice t).carrier) (T : ℝ) where
  kQ : ℝ
  ayz : 0 ≤ kQ
  ag9 : kQ < T
  pnk_close : T - (P.h T) ^ 2 < kQ
  aiO : bY 3 (slice kQ).carrier (Set.Ico kQ T)
  abr : ∀ t : Set.Ico kQ T,
    Qx (𝓡 3) (𝓡 3) (slice kQ).carrier (slice t.1).carrier ∞
  clU : ∀ x, abr ⟨kQ, ⟨le_rfl, ag9⟩⟩ x = x
  bhk : ∀ t x v w,
    (metric t.1).inner (abr t x)
      (mfderiv (𝓡 3) (𝓡 3) (abr t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (abr t) x w) =
        (aiO.metric t.1).inner x v w
  aBF : Set (slice kQ).carrier
  aBF_eq : aBF = {x | ∃ B : ℝ,
    ∀ t₀ : ℝ, t₀ < T →
      ∃ t ∈ Set.Ico kQ T, t₀ < t ∧
        (aiO.connection t).aF x ≤ B}
  aBF_open : IsOpen aBF
  terminal : l5.{u}
  aaA : ak4 (slice kQ) terminal
    aBF Set.univ
  ani : RiemannianMetric 3 terminal.carrier
  aZZ : aO ani
  cm7 : a6T (slice kQ) terminal aiO.metric
    ani aaA.map aBF T
  acu : Set (slice kQ).carrier
  bq8 : Ja acu
  bjp : acu ⊆ aBF
  eTa :
    {x | aZZ.aF x ≤ (P.delta T * P.r T)⁻¹ ^ 2} ⊆
      aaA.map '' acu
  at5 : Set (slice T).carrier
  eaR : Ja at5
  abT : ak4 (slice kQ) (slice T)
    acu at5
  bTJ : ∀ x ∈ acu, ∀ v w : Qb (𝓡 3) x,
    (metric T).inner (abT.map x)
      (mfderiv (𝓡 3) (𝓡 3) abT.map x v)
      (mfderiv (𝓡 3) (𝓡 3) abT.map x w) =
        ani.inner (aaA.map x)
          (mfderiv (𝓡 3) (𝓡 3) aaA.map x v)
          (mfderiv (𝓡 3) (𝓡 3) aaA.map x w)
  w6 : ℕ
  caps : Fin w6 → cm6 g₀ (slice T) (metric T) (P.h T)
  dTJ : ∀ i j, i ≠ j → Disjoint (caps i).carrier (caps j).carrier
  b13 : at5 ∪ (⋃ i, (caps i).carrier) = Set.univ
  bTK : ∀ i, at5 ∩ (caps i).carrier = frontier (caps i).carrier
  vP : Fin w6 → aPV K ani
  dD0 : ∀ i j, i ≠ j →
    Disjoint (vP i).b9.carrier (vP j).b9.carrier
  eTb : ∀ i, (vP i).time = T
  bTL : ∀ i, (vP i).b9.epsilon = P.delta T
  chg : ∀ i, (vP i).b9.scale = P.h T
  bm0 : frontier acu =
    ⋃ i, aaA.inverse '' (vP i).b9.lK
  cJp : ∀ i,
    abT.map '' (aaA.inverse '' (vP i).b9.lK) =
      frontier (caps i).carrier
  cSM : ∀ i,
    (vP i).b9.region (-(vP i).b9.epsilon⁻¹) 0 ⊆
      aaA.map '' acu
  dD1 : ∀ i,
    Disjoint ((vP i).b9.region 0 (vP i).b9.epsilon⁻¹)
      (aaA.map '' acu)
  ah7 : ∀ i, aCQ g₀ (vP i)
  atJ : ∀ i, (ah7 i).output.carrier → (slice T).carrier
  bJh : ∀ i, Qm (𝓡 3) (𝓡 3) ∞ (atJ i)
  cJq : ∀ i, Function.Injective (atJ i)
  chj : ∀ i x v w,
    (metric T).inner (atJ i x)
      (mfderiv (𝓡 3) (𝓡 3) (atJ i) x v)
      (mfderiv (𝓡 3) (𝓡 3) (atJ i) x w) =
        (ah7 i).metric.inner x v w
  cSN : ∀ i, atJ i (ah7 i).tip = (caps i).tip
  b6F : ∀ i, atJ i ''
    closure ((ah7 i).at6 ''
      g₀.metric.ball 0 (g₀.s9.radius + 4)) = (caps i).carrier
  cJr : ∀ i x,
    x ∈ (vP i).b9.region (-(vP i).b9.epsilon⁻¹) 0 →
      atJ i ((ah7 i).collapse x) =
        abT.map (aaA.inverse x)
  aRp : ℝ
  bF7 : kQ < aRp ∧ aRp < T
  cm8 : ∀ L : ℝ, L < (P.delta T * P.r T)⁻¹ ^ 2 →
    ∃ s : ℝ, kQ ≤ s ∧ s < T ∧ ∀ t ∈ Set.Ico s T,
      ∀ x : (slice kQ).carrier, x ∉ interior acu →
        L < (aiO.connection t).aF x
  b14 : ∀ t ∈ Set.Ico aRp T,
    ∀ x : (slice kQ).carrier, x ∉ interior acu →
      (∃ N : d9 (aiO.metric t),
        N.center = x ∧ N.epsilon = P.epsilon) ∨
      (∃ N : nJ (aiO.metric t),
        x ∈ N.core ∧ N.epsilon = P.epsilon ∧ N.aan ≤ P.C) ∨
      (∃ U : Set (slice kQ).carrier, x ∈ U ∧ U = connectedComponent x ∧
        ∀ y ∈ U, ∀ v w : Qb (𝓡 3) y,
          aO.afl (aiO.metric t) y v w →
            0 < (aiO.connection t).oH y v w)
structure aTG (P : aEX)
    (slice : ℝ → l5.{u})
    (metric : ∀ t, RiemannianMetric 3 (slice t).carrier) (T : ℝ) where
  kQ : ℝ
  ayz : 0 ≤ kQ
  ag9 : kQ < T
  dTK : Nonempty (slice kQ).carrier
  aiO : bY 3 (slice kQ).carrier (Set.Ico kQ T)
  abr : ∀ t : Set.Ico kQ T,
    Qx (𝓡 3) (𝓡 3) (slice kQ).carrier (slice t.1).carrier ∞
  clU : ∀ x, abr ⟨kQ, ⟨le_rfl, ag9⟩⟩ x = x
  bhk : ∀ t x v w,
    (metric t.1).inner (abr t x)
      (mfderiv (𝓡 3) (𝓡 3) (abr t) x v)
      (mfderiv (𝓡 3) (𝓡 3) (abr t) x w) =
        (aiO.metric t.1).inner x v w
  bJi : ℝ≥0∞
  dcG :
    Filter.Tendsto (fun t : ℝ => m7 (metric t) Set.univ)
      (nhdsWithin T (Set.Iio T)) (𝓝 bJi)
  aRp : ℝ
  bF7 : kQ < aRp ∧ aRp < T
  cm8 : ∀ L : ℝ, L < (P.delta T * P.r T)⁻¹ ^ 2 →
    ∃ s : ℝ, kQ ≤ s ∧ s < T ∧ ∀ t ∈ Set.Ico s T,
      ∀ x : (slice kQ).carrier, L < (aiO.connection t).aF x
  b14 : ∀ t ∈ Set.Ico aRp T,
    ∀ x : (slice kQ).carrier,
      (∃ N : d9 (aiO.metric t),
        N.center = x ∧ N.epsilon = P.epsilon) ∨
      (∃ N : nJ (aiO.metric t),
        x ∈ N.core ∧ N.epsilon = P.epsilon ∧ N.aan ≤ P.C) ∨
      (∃ U : Set (slice kQ).carrier, x ∈ U ∧ U = connectedComponent x ∧
        ∀ y ∈ U, ∀ v w : Qb (𝓡 3) y,
          aO.afl (aiO.metric t) y v w →
            0 < (aiO.connection t).oH y v w)
structure kW where
  n5 : k5
  aj5 : agd
  parameters : aEX
  vO : Set ℝ
  aJc : vO.OrdConnected
  ao7 : vO ⊆ Set.Ici 0
  zero_mem : 0 ∈ vO
  slice : ℝ → l5.{u}
  metric : ∀ t, RiemannianMetric 3 (slice t).carrier
  connection : ∀ t, aO (metric t)
  aLV : ∀ t ∈ vO, Ja (Set.univ : Set (slice t).carrier)
  cJs : ∀ t ∈ vO,
    chd (slice t)
  daV : Nonempty (slice 0).carrier
  cJt : ∀ x : (slice 0).carrier,
    (connection 0).iQ x ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
          m7 (metric 0) ((metric 0).ball x r)
  lG : Set ℝ
  aiI : lG ⊆ vO
  cAv : 0 ∉ lG
  eTc : ∀ t ∈ vO, ∃ d : ℝ, 0 < d ∧
    (lG ∩ Set.Ioo (t - d) (t + d)).Finite
  am3 : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ vO →
    Disjoint lG (Set.Ioc a b) →
      az4 slice metric a b
  clT : ∀ a b c d hab hJ habs hcd hK wAV,
    ∀ s t : ℝ, ∀ hs : s ∈ Set.Icc a b, ∀ ht : t ∈ Set.Icc a b,
    ∀ hs' : s ∈ Set.Icc c d, ∀ ht' : t ∈ Set.Icc c d, ∀ x,
      (am3 a b hab hJ habs).transport ⟨s, hs⟩ ⟨t, ht⟩ x =
        (am3 c d hcd hK wAV).transport ⟨s, hs'⟩ ⟨t, ht'⟩ x
  event : ∀ (T : ℝ) (_hT : T ∈ lG) [Nonempty (slice T).carrier],
    amG n5 aj5 parameters slice metric T
  aPe : ∀ (T : ℝ) (_hT : T ∈ lG) [IsEmpty (slice T).carrier],
    aTG parameters slice metric T
  cH5 : ∀ T hT [Nonempty (slice T).carrier] a b hab hJ habs,
    ∀ s t : ℝ, ∀ hs : s ∈ Set.Icc a b, ∀ ht : t ∈ Set.Icc a b,
    ∀ hs' : s ∈ Set.Ico (event T hT).kQ T,
    ∀ ht' : t ∈ Set.Ico (event T hT).kQ T, ∀ x,
      (am3 a b hab hJ habs).transport ⟨s, hs⟩ ⟨t, ht⟩
        ((event T hT).abr ⟨s, hs'⟩ x) =
          (event T hT).abr ⟨t, ht'⟩ x
  eTd : ∀ T hT [IsEmpty (slice T).carrier] a b hab hJ habs,
    ∀ s t : ℝ, ∀ hs : s ∈ Set.Icc a b, ∀ ht : t ∈ Set.Icc a b,
    ∀ hs' : s ∈ Set.Ico (aPe T hT).kQ T,
    ∀ ht' : t ∈ Set.Ico (aPe T hT).kQ T, ∀ x,
      (am3 a b hab hJ habs).transport ⟨s, hs⟩ ⟨t, ht⟩
        ((aPe T hT).abr ⟨s, hs'⟩ x) =
          (aPe T hT).abr ⟨t, ht'⟩ x
  cSO : ∀ a b : ℝ, a ∈ vO →
    (a = 0 ∨ a ∈ lG) → a < b → Set.Ico a b ⊆ vO →
    Disjoint lG (Set.Ioo a b) →
    [Nonempty (slice a).carrier] →
    (b ∈ lG ∨ b ∉ vO) →
    ∀ L : ℝ, ∀ s : ℝ, s < b → ∃ t ∈ Set.Ioo (max a s) b,
      ∃ x : (slice t).carrier, L < (connection t).iQ x
  bMs : ∀ s t : ℝ, s ∈ vO → t ∈ vO → s ≤ t →
    IsEmpty (slice s).carrier → IsEmpty (slice t).carrier
structure rJ (F : kW.{u})
    (C : l5.{u}) (origin scale : ℝ)
    (I : Set ℝ) (U : Set C.carrier) where
  iO : 0 < scale
  aJd : I.OrdConnected
  afN : (fun s => origin + s / scale) '' I ⊆ F.vO
  forward : ∀ s : ℝ, s ∈ I → C.carrier → (F.slice (origin + s / scale)).carrier
  inverse : ∀ s : ℝ, s ∈ I → (F.slice (origin + s / scale)).carrier → C.carrier
  aa6 : ∀ s hs, Qd (𝓡 3) (𝓡 3) ∞ (forward s hs) U
  yF : ∀ s hs,
    Qd (𝓡 3) (𝓡 3) ∞ (inverse s hs) (forward s hs '' U)
  tA : ∀ s hs, Set.LeftInvOn (inverse s hs) (forward s hs) U
  z7 : ∀ s hs,
    Set.LeftInvOn (forward s hs) (inverse s hs) (forward s hs '' U)
  aNd : ∀ a b hab hJ habs,
    ∀ s hs t ht, ∀ hs' : origin + s / scale ∈ Set.Icc a b,
    ∀ ht' : origin + t / scale ∈ Set.Icc a b, ∀ x ∈ U,
      (F.am3 a b hab hJ habs).transport
        ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩ (forward s hs x) =
          forward t ht x
  bcA : ∀ s hs,
    ∀ (hT : origin + s / scale ∈ F.lG)
      [Nonempty (F.slice (origin + s / scale)).carrier],
      (∃ s' ∈ I, s' < s) →
      forward s hs '' U ⊆ interior (F.event (origin + s / scale) hT).at5
  aVR : ∀ s (_hs : s ∈ I),
    ∀ (hT : origin + s / scale ∈ F.lG)
      [Nonempty (F.slice (origin + s / scale)).carrier],
    ∀ t ht, ∀ ht' : origin + t / scale ∈
      Set.Ico (F.event (origin + s / scale) hT).kQ (origin + s / scale),
    ∀ x ∈ U,
      ((F.event (origin + s / scale) hT).abr
        ⟨origin + t / scale, ht'⟩).symm (forward t ht x) ∈
          interior (F.event (origin + s / scale) hT).acu
  aY5 : ∀ s hs,
    ∀ (hT : origin + s / scale ∈ F.lG)
      [Nonempty (F.slice (origin + s / scale)).carrier],
    ∀ t ht, ∀ ht' : origin + t / scale ∈
      Set.Ico (F.event (origin + s / scale) hT).kQ (origin + s / scale),
    ∀ x ∈ U,
      (F.event (origin + s / scale) hT).abT.map
        (((F.event (origin + s / scale) hT).abr
          ⟨origin + t / scale, ht'⟩).symm (forward t ht x)) = forward s hs x
noncomputable def rJ.abL
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (x : C.carrier)
    (v w : Qb (𝓡 3) x) : ℝ :=
  scale * (F.metric (origin + s / scale)).inner (e.forward s hs x)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
    (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x w)
noncomputable def azP
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U)
    (coordinate : e8 → C.carrier) : ℝ → abl := by
  classical
  exact fun s => if hs : s ∈ I then fun z v w =>
    e.abL s hs (coordinate z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)
    else ada s
structure bfY (F : kW.{u}) (t epsilon : ℝ) where
  b9 : d9 (F.metric t)
  aaX : b9.epsilon = epsilon
  a9U : b9.connection = F.connection t
  cylinder : rJ F (F.slice t) t (b9.scale⁻¹ ^ 2)
    (Set.Ioc (-1 : ℝ) 0) b9.carrier
  dpx : ∀ h x, x ∈ b9.carrier → HEq (cylinder.forward 0 h x) x
  aj0 : aiP epsilon (Set.Ioc (-1 : ℝ) 0)
    (azP cylinder b9.cO)
inductive ajR (F : kW.{u})
    (t : ℝ) (x : (F.slice t).carrier) (epsilon C : ℝ) : Prop
  | b9 (N : bfY F t epsilon) (bfG : N.b9.center = x)
  | cap (N : nJ (F.metric t)) (aaX : N.epsilon = epsilon)
      (eOI : N.aan ≤ C) (a9U : N.connection = F.connection t)
      (lks : x ∈ N.core)
  | component (N : aBD (F.metric t) (F.connection t) C)
      (contains : x ∈ N.carrier)
  | round (N : amn (F.metric t) epsilon) (contains : x ∈ N.carrier)
def evO (F : kW.{u}) : Prop :=
  ∀ t ∈ F.vO, ∀ x : (F.slice t).carrier,
    (F.parameters.r t)⁻¹ ^ 2 ≤ (F.connection t).aF x →
      ajR F t x F.parameters.epsilon F.parameters.C
def auT (F : kW.{u})
    (t : ℝ) (x : (F.slice t).carrier) : Prop :=
  ∀ y ∈ connectedComponent x, ∀ v w : Qb (𝓡 3) y,
    aO.afl (F.metric t) y v w →
      0 < (F.connection t).oH y v w
def evP (F : kW.{u}) : Prop :=
  ∀ t ∈ F.vO, ∀ x : (F.slice t).carrier,
    ¬ auT F t x →
    ∀ r : ℝ, 0 < r → r ≤ F.parameters.epsilon →
    ∀ e : rJ F (F.slice t) t 1 (Set.Icc (-r ^ 2) 0)
      ((F.metric t).ball x r),
      (∀ h y, y ∈ (F.metric t).ball x r → HEq (e.forward 0 h y) y) →
      (∀ s hs y, y ∈ (F.metric t).ball x r →
        (F.connection (t + s / 1)).iQ (e.forward s hs y) ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (F.parameters.kappa t * r ^ 3) ≤
        m7 (F.metric t) ((F.metric t).ball x r)
def ai7 (F : kW.{u}) : Prop :=
  ∀ t ∈ F.vO, aUJ (F.connection t) t
structure bPS (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (i : Fin (F.event T hT).w6) where
  cylinder : rJ F (F.event T hT).terminal T
    (((F.event T hT).vP i).b9.scale⁻¹ ^ 2)
    (Set.Ioo (-1 : ℝ) 0) ((F.event T hT).vP i).b9.carrier
  gEc : ∀ s hs,
    ∀ ht : T + s / ((F.event T hT).vP i).b9.scale⁻¹ ^ 2 ∈
      Set.Ico (F.event T hT).kQ T,
    ∀ x ∈ ((F.event T hT).vP i).b9.carrier,
      cylinder.forward s hs x =
        (F.event T hT).abr
          ⟨T + s / ((F.event T hT).vP i).b9.scale⁻¹ ^ 2, ht⟩
          ((F.event T hT).aaA.inverse x)
  comparison : aiP (F.parameters.delta T)
    (Set.Ioc (-1 : ℝ) 0)
    (fun s => if s = 0 then
      fun z v w => ((F.event T hT).vP i).b9.scale⁻¹ ^ 2 *
        oP (F.event T hT).ani
          ((F.event T hT).vP i).b9.cO z v w
      else azP cylinder
        ((F.event T hT).vP i).b9.cO s)
structure ayj (F : kW.{u}) : Prop where
  eTe : ∀ T hT [Nonempty (F.slice T).carrier] i,
    Nonempty (bPS F T hT i)
  eTf : ∀ T hT [Nonempty (F.slice T).carrier],
    ∀ t : Set.Ico (F.event T hT).kQ T,
    (F.event T hT).aRp ≤ t.1 →
    ∀ x : (F.slice (F.event T hT).kQ).carrier,
    x ∉ interior (F.event T hT).acu →
      ajR F t.1 ((F.event T hT).abr t x)
        F.parameters.epsilon F.parameters.C
  fT3 : ∀ T hT [IsEmpty (F.slice T).carrier],
    ∀ t : Set.Ico (F.aPe T hT).kQ T,
    (F.aPe T hT).aRp ≤ t.1 →
    ∀ x : (F.slice (F.aPe T hT).kQ).carrier,
      ajR F t.1 ((F.aPe T hT).abr t x)
        F.parameters.epsilon F.parameters.C
end PoincareMT
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
variable {ι E F G : Type*} [Qi E] [Ql ℝ E]
  [Qi F] [Ql ℝ F]
  [Qi G] [Ql ℝ G]
def blq (m : ℕ) (f : ι → E → F) (x : ι → E) (l : Filter ι) : Prop :=
  ∀ j ≤ m, l.IsBoundedUnder (· ≤ ·) (fun i => ‖iteratedFDeriv ℝ j (f i) (x i)‖)
namespace blq
variable {m n : ℕ} {f : ι → E → F} {x : ι → E} {l : Filter ι}
theorem b4F (h : blq n f x l) (hmn : m ≤ n) :
    blq m f x l := fun j hj => h j (hj.trans hmn)
theorem bp8 (h : blq m f x l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (f i) (x i)‖ ≤ C := by
  classical
  choose c hc using fun j : Fin (m + 1) => (h j (by omega)).eventually_le
  let C : ℝ := ∑ j : Fin (m + 1), max (c j) 0
  refine ⟨C, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  filter_upwards [eventually_all.mpr hc] with i hi j hj
  let k : Fin (m + 1) := ⟨j, by omega⟩
  exact (hi k).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun q _ => le_max_right (c q) 0) (Finset.mem_univ k)))
theorem zero (h : l.IsBoundedUnder (· ≤ ·) (fun i => ‖f i (x i)‖)) :
    blq 0 f x l := by
  intro j hj
  have : j = 0 := by omega
  subst j
  simpa only [norm_iteratedFDeriv_zero] using h
theorem c71
    (hzero : l.IsBoundedUnder (· ≤ ·) (fun i => ‖f i (x i)‖))
    (hderiv : blq m (fun i => fderiv ℝ (f i)) x l) :
    blq (m + 1) f x l := by
  intro j hj
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hzero
  | succ j => simpa only [norm_iteratedFDeriv_fderiv] using hderiv j (by omega)
theorem fderiv (h : blq (m + 1) f x l) :
    blq m (fun i => _root_.fderiv ℝ (f i)) x l := by
  intro j hj
  simpa only [norm_iteratedFDeriv_fderiv] using h (j + 1) (by omega)
theorem congr {g : ι → E → F} (h : blq m f x l)
    (heq : ∀ i, f i =ᶠ[𝓝 (x i)] g i) : blq m g x l := by
  intro j hj
  have hh : (fun i => ‖iteratedFDeriv ℝ j (f i) (x i)‖) =
      fun i => ‖iteratedFDeriv ℝ j (g i) (x i)‖ := by
    funext i
    rw [((heq i).iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  rw [← hh]
  exact h j hj
theorem prodMk {g : ι → E → G}
    (hf : blq m f x l) (hg : blq m g x l)
    (hfs : ∀ i, Qw ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qw ℝ ∞ (g i) (x i)) :
    blq m (fun i y => (f i y, g i y)) x l := by
  intro j hj
  obtain ⟨A, hA⟩ := (hf j hj).eventually_le
  obtain ⟨B, hB⟩ := (hg j hj).eventually_le
  refine ⟨max A B, ?_⟩
  change ∀ᶠ i in l, ‖iteratedFDeriv ℝ j (fun y => (f i y, g i y)) (x i)‖ ≤ max A B
  filter_upwards [hA, hB] with i hiA hiB
  rw [iteratedFDeriv_prodMk (hfs i) (hgs i) (by exact_mod_cast le_top),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max hiA hiB
theorem comp {g : ι → F → G}
    (hf : blq m f x l)
    (hg : blq m g (fun i => f i (x i)) l)
    (hfs : ∀ i, Qw ℝ ∞ (f i) (x i))
    (hgs : ∀ i, Qw ℝ ∞ (g i) (f i (x i))) :
    blq m (fun i => g i ∘ f i) x l := by
  obtain ⟨A, _, hA⟩ := hf.bp8
  obtain ⟨B, _, hB⟩ := hg.bp8
  intro j hj
  refine ⟨j.factorial * B * (max A 1) ^ j, ?_⟩
  change ∀ᶠ i in l, ‖iteratedFDeriv ℝ j (g i ∘ f i) (x i)‖ ≤
    j.factorial * B * (max A 1) ^ j
  filter_upwards [hA, hB] with i hiA hiB
  apply Poincare.Analysis.Calculus.cyN
    (hfs i) (hgs i) j
  · intro k hk
    exact hiB k (hk.trans hj)
  · intro k hk hk'
    exact (hiA k (hk'.trans hj)).trans
      ((le_max_left A 1).trans (le_self_pow₀ (le_max_right A 1) (by omega)))
theorem jYW [FiniteDimensional ℝ F] {g : F → G}
    (hf : blq m f x l)
    (hfs : ∀ i, Qw ℝ ∞ (f i) (x i)) (hg : Qv ℝ ∞ g) :
    blq m (fun i => g ∘ f i) x l := by
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨A, hA⟩ := (hf 0 (Nat.zero_le _)).eventually_le
  have hout : blq m (fun _ : ι => g) (fun i => f i (x i)) l := by
    intro j _
    have hc : Qq (iteratedFDeriv ℝ j g) (Metric.closedBall (0 : F) A) :=
      (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : F) A).exists_bound_of_continuousOn hc
    refine ⟨B, ?_⟩
    change ∀ᶠ i in l, ‖iteratedFDeriv ℝ j g (f i (x i))‖ ≤ B
    filter_upwards [hA] with i hi
    apply hB
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_zero] using hi
  exact hf.comp hout hfs (fun _ => hg.contDiffAt)
end blq
theorem a9m.p02 {f : ι → E → F} {x : ι → E}
    {f0 : E → F} {x0 : E} {l : Filter ι}
    (h : a9m f x f0 x0 l) (m : ℕ) : blq m f x l :=
  fun j _ => h.bounded j
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem pBJ (v : E₃) :
    |ahr v| ≤ ‖v‖ := by
  have h := lTW v
  nlinarith only [h, sq_abs (ahr v),
    abs_nonneg (ahr v), norm_nonneg v]
theorem xfw : ‖ahr‖ ≤ 1 := by
  apply ahr.opNorm_le_bound zero_le_one
  intro v
  simpa only [Real.norm_eq_abs, one_mul] using pBJ v
theorem xfW (u : E₃) :
    asv 0 u (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      ahr u := by
  have hP : aDs (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 0 := by
    change (aqK (EuclideanSpace.basisFun (Fin 3) ℝ 2)).1 = 0
    rw [b1T]
    rfl
  have hd : ahr (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 1 := by
    rw [bXy]
    rfl
  rw [gER]
  change 2 * inner ℝ (aDs u)
      (aDs (EuclideanSpace.basisFun (Fin 3) ℝ 2)) +
    ahr u * ahr (EuclideanSpace.basisFun (Fin 3) ℝ 2) = _
  rw [hP, hd, inner_zero_right, mul_zero, zero_add, mul_one]
theorem pBz
    (A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ) {rho : ℝ} (cQ : rho ≤ 1 / 2)
    (hA : ‖A - asv 0‖ ≤ rho) (v : E₃) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ A v v := by
  have he : |A v v - asv 0 v v| ≤ rho * ‖v‖ * ‖v‖ := by
    exact ((A - asv 0).le_opNorm₂ v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
        (norm_nonneg v))
  have h := (abs_le.mp he).1
  have oq := fTf v
  have hr := mul_le_mul_of_nonneg_right cQ (sq_nonneg ‖v‖)
  nlinarith only [h, oq, hr]
theorem xfg
    (A : E₃ →L[ℝ] E₃ →L[ℝ] ℝ) {rho : ℝ} (jD : 0 ≤ rho)
    (cQ : rho ≤ 1 / 2) (hA : ‖A - asv 0‖ ≤ rho)
    (U : E₃) (hU : ∀ v : E₃, A U v = ahr v) :
    ‖U‖ ≤ 2 ∧ |A U U - 1| ≤ 2 * rho := by
  have hlo := pBz A cQ hA U
  rw [hU U] at hlo
  have hu := (abs_le.mp (pBJ U)).2
  have hn : ‖U‖ ≤ 2 := by nlinarith only [hlo, hu, norm_nonneg U]
  refine ⟨hn, ?_⟩
  let e := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  have hd : ahr e = 1 := by
    rw [bXy]
    rfl
  have hbound : |A U e - asv 0 U e| ≤ rho * ‖U‖ := by
    have h := ((A - asv 0).le_opNorm₂ U e).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (norm_nonneg U))
        (norm_nonneg e))
    simpa only [sub_apply, Real.norm_eq_abs, he, mul_one] using h
  rw [hU e, hd, xfW] at hbound
  rw [hU U, abs_sub_comm]
  exact hbound.trans (by nlinarith only [mul_le_mul_of_nonneg_left hn jD])
end PoincareMT.adY
end
section
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "C" => n6
set_option backward.isDefEq.respectTransparency false in
theorem gEU (theta : aZ) :
    mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm (chartAt E₂ theta theta) =
      ContinuousLinearMap.id ℝ E₂ := by
  convert! (mfderivWithin_range_extChartAt_symm (I := 𝓡 2) (x := theta)) using 1
  simp
set_option backward.isDefEq.respectTransparency false in
theorem pDS (B : abl)
    (z : e8) (a b : Fin 3) :
    vh B (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2) a b =
      B z (oK a) (oK b) := by
  unfold vh
  rw [gEU]
  change B ((chartAt E₂ z.1).symm (chartAt E₂ z.1 z.1), z.2)
    (oK a) (oK b) = _
  congr 1
  exact Prod.ext ((chartAt E₂ z.1).left_inv (mem_chart_source E₂ z.1)) rfl
set_option backward.isDefEq.respectTransparency false in
theorem e9Z (theta : aZ) (v w : E₂) :
    inner ℝ (E := Qa ℝ (Fin 3))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) theta v)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) theta w) = inner ℝ v w := by
  have h := pBG theta v w
  have hzero : (chartAt E₂ theta).symm 0 = theta := by
    rw [← aVm theta]
    exact (chartAt E₂ theta).left_inv (mem_chart_source E₂ theta)
  have hderiv : mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ theta).symm 0 =
      ContinuousLinearMap.id ℝ E₂ := by
    convert! gEU theta using 1
    rw [aVm]
  rw [hderiv] at h
  change inner ℝ (E := Qa ℝ (Fin 3))
    (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
      ((chartAt E₂ theta).symm 0) v)
    (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
      ((chartAt E₂ theta).symm 0) w) = inner ℝ v w at h
  convert! h using 1
  rw [hzero]
set_option backward.isDefEq.respectTransparency false in
theorem pDT (z : e8) (v : C) :
    (ada 0) z v v = 2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2 := by
  change 2 * (1 - (0 : ℝ)) * inner ℝ (E := Qa ℝ (Fin 3))
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) z.1 v.1)
      (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1) z.1 v.1) + v.2 * v.2 = _
  rw [e9Z]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, sub_zero, mul_one, pow_two]
def c2L (v : C) : Fin 3 → ℝ := ![v.1 0, v.1 1, v.2]
theorem xj7 (v : C) :
    ∑ i : Fin 3, c2L v i • oK i = v := by
  apply Prod.ext
  · ext i
    fin_cases i <;>
      simp [Fin.sum_univ_three, c2L, oK,
        EuclideanSpace.basisFun, LinearIsometryEquiv.symm, LinearIsometryEquiv.refl]
  · simp [Fin.sum_univ_three, c2L, oK]
theorem pDU (B : C →L[ℝ] C →L[ℝ] ℝ) (v : C) :
    B v v = ∑ i : Fin 3, ∑ j : Fin 3,
      c2L v i * c2L v j *
        B (oK i) (oK j) := by
  calc
    B v v = B (∑ i : Fin 3, c2L v i • oK i)
        (∑ j : Fin 3, c2L v j • oK j) := by
      rw [xj7]
    _ = _ := by
      simp only [Fin.sum_univ_three, map_add, map_smul,
        add_apply, smul_apply, smul_eq_mul]
      ring
theorem pDV (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : ∀ i j, |A i j| ≤ 2 * epsilon)
    (v : Fin 3 → ℝ) :
    |∑ i : Fin 3, ∑ j : Fin 3, v i * v j * A i j| ≤
      6 * epsilon * ∑ i : Fin 3, v i ^ 2 := by
  have hCS : (∑ i : Fin 3, |v i|) ^ 2 ≤ 3 * ∑ i : Fin 3, v i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i => |v i|) (fun _ => (1 : ℝ))
    norm_num only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    nlinarith [h]
  calc
    |∑ i : Fin 3, ∑ j : Fin 3, v i * v j * A i j| ≤
        ∑ i : Fin 3, ∑ j : Fin 3, |v i| * |v j| * |A i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun j : Fin 3 => v i * v j * A i j) Finset.univ)
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |v i| * |v j| * (2 * epsilon) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hA i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (2 * epsilon) * (∑ i : Fin 3, |v i|) ^ 2 := by
      simp only [Fin.sum_univ_three]
      ring
    _ ≤ (2 * epsilon) * (3 * ∑ i : Fin 3, v i ^ 2) :=
      mul_le_mul_of_nonneg_left hCS (mul_nonneg (by norm_num) hepsilon)
    _ = _ := by ring
theorem xj8 (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (B : C →L[ℝ] C →L[ℝ] ℝ)
    (hB : ∀ i j, |B (oK i) (oK j) -
      Matrix.diagonal ![(2 : ℝ), 2, 1] i j| ≤ 2 * epsilon) (v : C) :
    (1 - 6 * epsilon) * (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) ≤ B v v := by
  have h := pDV epsilon hepsilon
    (fun i j => B (oK i) (oK j) -
      Matrix.diagonal ![(2 : ℝ), 2, 1] i j) hB (c2L v)
  have heq : (∑ i : Fin 3, ∑ j : Fin 3, c2L v i * c2L v j *
      (B (oK i) (oK j) -
        Matrix.diagonal ![(2 : ℝ), 2, 1] i j)) =
      B v v - (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) := by
    rw [pDU]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp [Fin.sum_univ_three, c2L, Matrix.diagonal]
    ring
  rw [heq] at h
  have hs : (∑ i : Fin 3, c2L v i ^ 2) ≤
      2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2 := by
    rw [Fin.sum_univ_three]
    change (v.1 0) ^ 2 + (v.1 1) ^ 2 + v.2 ^ 2 ≤
      2 * ((v.1 0) ^ 2 + (v.1 1) ^ 2) + v.2 ^ 2
    nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 6 * epsilon by positivity)
  have hlo := (abs_le.mp h).1
  nlinarith
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem lU7 (N : d9 g) :
    N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
  rw [N.aye, inv_pow,
    ← Real.rpow_mul_natCast N.aiy.le (-1 / 2) 2]
  norm_num [Real.rpow_neg_one]
noncomputable def byE (N : d9 g) (z : e8) :
    C →L[ℝ] C →L[ℝ] ℝ :=
  let D := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z
  N.scale⁻¹ ^ 2 • (D.precomp ℝ).comp ((g.inner (N.cO z)).comp D)
theorem iqN (N : d9 g) (z : e8) (v w : C) :
    byE N z v w = N.connection.aF N.center *
      oP g N.cO z v w := by
  change N.scale⁻¹ ^ 2 * oP g N.cO z v w = _
  rw [lU7]
theorem lLG (N : d9 g) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : C) :
    (1 - 6 * N.epsilon) * (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) ≤
      byE N z v v := by
  apply xj8 N.epsilon N.epsilon_pos.le
  intro i j
  have h := lTV N.epsilon_pos N.aj0.close z hz i j
  rw [pDS, fWh] at h
  exact h
set_option backward.isDefEq.respectTransparency false in
theorem xhO (N : d9 g) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : aiK z) :
    (1 - 6 * N.epsilon) * (ada 0) z v v ≤
      N.connection.aF N.center * oP g N.cO z v v := by
  calc
    _ = (1 - 6 * N.epsilon) * (2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + v.2 ^ 2) := by
      congr 1
      exact pDT z v
    _ ≤ byE N z v v := lLG N z hz v
    _ = _ := iqN N z v v
theorem b6T (N : d9 g)
    (cQ : N.epsilon < 1 / 200) : 0 < 1 - 6 * N.epsilon := by
  linarith
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.adY
theorem lUZ (i : Fin 3) : ahs i ≠ 0 := by
  simp [ahs]
theorem pDs (v : cZ) :
    v 0 • ahs 0 + v 1 • ahs 1 + v 2 • ahs 2 = v := by
  ext i
  fin_cases i <;> simp [ahs]
theorem cTj (r : ℝ) : at7 r = r • ahs 0 := by
  ext i
  fin_cases i <;> simp [at7, ahs]
theorem lU0 : Qv ℝ ∞ at7 := by
  simp_rw [show at7 = fun r => r • ahs 0 from funext cTj]
  exact contDiff_id.smul contDiff_const
theorem pDt (g : RiemannianMetric 3 cZ)
    (v w : cZ) :
    Qv ℝ ∞ (fun x : cZ => g.inner x v w) := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 3) : cZ → Type _) := ⟨g.toRiemannianMetric⟩
  have hv : Qm (𝓡 3) (𝓡 3).tangent ∞
      (fun x : cZ => (⟨x, v⟩ : Qt (𝓡 3) cZ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hw : Qm (𝓡 3) (𝓡 3).tangent ∞
      (fun x : cZ => (⟨x, w⟩ : Qt (𝓡 3) cZ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  exact (hv.inner_bundle hw).contDiff
noncomputable def ai8 (g₀ : k5) (r : ℝ) : ℝ :=
  g₀.metric.inner (at7 r) (ahs 0) (ahs 0)
noncomputable def anU (g₀ : k5) (r : ℝ) : ℝ :=
  g₀.metric.inner (at7 r) (ahs 1) (ahs 1)
theorem az8 (g₀ : k5) (r : ℝ) :
    0 < ai8 g₀ r :=
  g₀.metric.pos _ _ (lUZ 0)
theorem brm (g₀ : k5) (r : ℝ) :
    0 < anU g₀ r :=
  g₀.metric.pos _ _ (lUZ 1)
theorem b2l (g₀ : k5) :
    Qv ℝ ∞ (ai8 g₀) :=
  (pDt g₀.metric (ahs 0) (ahs 0)).comp lU0
theorem ddm (g₀ : k5) :
    Qv ℝ ∞ (anU g₀) :=
  (pDt g₀.metric (ahs 1) (ahs 1)).comp lU0
theorem lUM (g₀ : k5) (r : ℝ)
    (v w : cZ) :
    g₀.metric.inner (at7 r) v w =
      ai8 g₀ r * v 0 * w 0 +
        anU g₀ r * (v 1 * w 1 + v 2 * w 2) := by
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    g₀.metric.inner (at7 r)
  have h01 : B (ahs 0) (ahs 1) = 0 := gG1 g₀ r
  have h02 : B (ahs 0) (ahs 2) = 0 := xi6 g₀ r
  have h12 : B (ahs 1) (ahs 2) = 0 := jSu g₀ r
  have h10 : B (ahs 1) (ahs 0) = 0 := by
    exact (g₀.metric.symm _ _ _).trans h01
  have h20 : B (ahs 2) (ahs 0) = 0 := by
    exact (g₀.metric.symm _ _ _).trans h02
  have h21 : B (ahs 2) (ahs 1) = 0 := by
    exact (g₀.metric.symm _ _ _).trans h12
  have h22 : B (ahs 2) (ahs 2) = B (ahs 1) (ahs 1) :=
    (jSt g₀ r).symm
  change B v w = _
  calc
    B v w = B (v 0 • ahs 0 + v 1 • ahs 1 + v 2 • ahs 2)
        (w 0 • ahs 0 + w 1 • ahs 1 + w 2 • ahs 2) := by
      rw [pDs, pDs]
    _ = _ := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        h01, h02, h10, h12, h20, h21, h22]
      change _ = B (ahs 0) (ahs 0) * v 0 * w 0 +
        B (ahs 1) (ahs 1) * (v 1 * w 1 + v 2 * w 2)
      ring
end PoincareMT.adY
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M32
private theorem xTY (a : ℝ) : 0 ≤ a ^ (-1 / 2 : ℝ) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    Real.rpow_neg_eq_inv_rpow, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_nonneg _
private theorem xTZ {Q m R : ℝ}
    (hQ : 0 < Q) (hm : 0 < m) (hR : m * Q ≤ R) :
    Real.sqrt Q * R ^ (-1 / 2 : ℝ) ≤ m ^ (-1 / 2 : ℝ) := by
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hm hQ) hR
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  calc
    Real.sqrt Q * R ^ (-1 / 2 : ℝ) ≤ Real.sqrt Q * (m * Q) ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg Q)
    _ = m ^ (-1 / 2 : ℝ) * (Q ^ (1 / 2 : ℝ) * Q ^ (-1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hm.le hQ.le]
      ring
    _ = m ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hQ]
      norm_num
theorem xT0
    {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g} {C B Q m : ℝ}
    (N : aBD g D C) (hQ : 0 < Q) (hm : 0 < m)
    (hB : C ≤ B) {o : M} (ho : o ∈ N.carrier)
    (hscalar : m ≤ D.aF o / Q) :
    N.carrier ⊆ (ac3 g Q hQ).ball o (B * m ^ (-1 / 2 : ℝ)) := by
  have am1 := N.an2.trans_le hB
  have hmQ : m * Q ≤ D.aF o := (le_div_iff₀ hQ).mp hscalar
  have aja : 0 < D.aF o := (mul_pos hm hQ).trans_le hmQ
  have hbdd : BddBelow (range (fun z : N.carrier => D.aF z.val ^ (-1 / 2 : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact xTY _
  have hinf : sInf (range (fun z : N.carrier => D.aF z.val ^ (-1 / 2 : ℝ))) ≤
      D.aF o ^ (-1 / 2 : ℝ) := csInf_le hbdd ⟨⟨o, ho⟩, rfl⟩
  have hdiam : aog g N.carrier <
      ENNReal.ofReal (B * D.aF o ^ (-1 / 2 : ℝ)) := by
    apply N.bvH.trans_le
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hinf N.an2.le).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg aja.le _))
  intro y hy
  have cHh : adk g N.carrier o y ≤ aog g N.carrier :=
    le_sSup ⟨(⟨o, ho⟩, ⟨y, hy⟩), rfl⟩
  have hdist : g.edist o y < ENNReal.ofReal (B * D.aF o ^ (-1 / 2 : ℝ)) :=
    ((g.bqQ N.carrier o y).trans cHh).trans_lt hdiam
  change (ac3 g Q hQ).edist o y < ENNReal.ofReal _
  rw [beT]
  have hmul := ENNReal.mul_lt_mul_right
    (show ENNReal.ofReal (Real.sqrt Q) ≠ 0 from
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne') ENNReal.ofReal_ne_top hdist
  apply hmul.trans_le
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (xTZ hQ hm hmQ) am1.le
  nlinarith only [h]
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
section Slice
variable {F : uO.{u}} {C : l5.{u}}
  {origin q : ℝ} {I : Set ℝ} {W : Set C.carrier}
  (e : abI F C origin q I W)
private noncomputable def pQt (hW : IsOpen W) (a : ℝ) (ha : a ∈ I) :
    Qj C.carrier (F.slice (origin + a / q)).carrier where
  toFun := e.forward a ha
  invFun := e.inverse a ha
  source := W
  target := e.forward a ha '' W
  map_source' := fun x hx => mem_image_of_mem (e.forward a ha) hx
  map_target' := by
    rintro x ⟨y, hy, rfl⟩
    rw [e.tA a ha hy]
    exact hy
  left_inv' := e.tA a ha
  right_inv' := e.z7 a ha
  open_source := hW
  open_target := dU5 e hW a ha
  continuousOn_toFun := (e.aa6 a ha).continuousOn
  continuousOn_invFun := (e.yF a ha).continuousOn
private noncomputable def fYX (hW : IsOpen W) (a : ℝ) (ha : a ∈ I)
    {t : ℝ} (ht : origin + a / q = t) :
    Qj C.carrier (F.slice t).carrier :=
  ht ▸ pQt e hW a ha
private theorem xVp (hW : IsOpen W) (a : ℝ) (ha : a ∈ I)
    {t : ℝ} (ht : origin + a / q = t) :
    (fYX e hW a ha ht).source = W := by
  cases ht
  rfl
private theorem xVq (hW : IsOpen W) (a : ℝ) (ha : a ∈ I)
    {t : ℝ} (ht : origin + a / q = t) :
    Qd (𝓡 3) (𝓡 3) ∞ (fYX e hW a ha ht) W := by
  cases ht
  exact e.aa6 a ha
private theorem xVr (hW : IsOpen W) (a : ℝ) (ha : a ∈ I)
    {t : ℝ} (ht : origin + a / q = t) :
    Qd (𝓡 3) (𝓡 3) ∞ (fYX e hW a ha ht).symm
      (fYX e hW a ha ht).target := by
  cases ht
  exact e.yF a ha
private theorem xVs (hW : IsOpen W) (a : ℝ) (ha : a ∈ I)
    {t : ℝ} (ht : origin + a / q = t) (x : C.carrier) :
    e.aaF a ha x = (⟨t, fYX e hW a ha ht x⟩ : F.point) := by
  cases ht
  rfl
private theorem xVt (a : ℝ) (ha : a ∈ I) :
    Topology.IsEmbedding (fun x : W => e.forward a ha x.1) := by
  apply (F.dBs (origin + a / q)).of_comp_iff.mp
  exact e.embedding.comp (isEmbedding_prodMkRight (⟨a, ha⟩ : I))
end Slice
section Patch
variable {F : uO.{u}} {C : l5.{u}}
  {origin q a epsilon : ℝ} {I J : Set ℝ} {W : Set C.carrier}
  (e : abI F C origin q I W) (hW : IsOpen W) (ha : a ∈ I)
  (N : zS F (origin + a / q) epsilon)
  (hJ : ∀ s ∈ J, (s - a) * (N.scale⁻¹ ^ 2) / q ∈ Ioc (-1) 0)
include e in
private theorem pQu (s : ℝ) :
    (origin + a / q) + ((s - a) * (N.scale⁻¹ ^ 2) / q) / (N.scale⁻¹ ^ 2) =
      origin + s / q := by
  field_simp [e.iO.ne', N.iO.ne']
  ring
private noncomputable def ecX (s : ℝ) (hs : s ∈ J) :
    Qj C.carrier (F.slice (origin + s / q)).carrier :=
  (pQt e hW a ha).trans
    (fYX N.alC N.rO
      ((s - a) * (N.scale⁻¹ ^ 2) / q) (hJ s hs) (pQu e N s))
private theorem l3G (s : ℝ) (hs : s ∈ J) :
    (ecX e hW ha N hJ s hs).source =
      W ∩ (e.forward a ha) ⁻¹' N.carrier := by
  change W ∩ (e.forward a ha) ⁻¹'
    (fYX N.alC N.rO _ _ _).source = _
  rw [xVp]
private theorem xVu (s : ℝ) (hs : s ∈ J) :
    Qd (𝓡 3) (𝓡 3) ∞ (ecX e hW ha N hJ s hs)
      (W ∩ (e.forward a ha) ⁻¹' N.carrier) := by
  exact (xVq N.alC N.rO _ _ _).comp
    ((e.aa6 a ha).mono inter_subset_left) (fun _ hx => hx.2)
private theorem xVv (s : ℝ) (hs : s ∈ J) :
    Qd (𝓡 3) (𝓡 3) ∞ (ecX e hW ha N hJ s hs).symm
      (ecX e hW ha N hJ s hs).target := by
  exact (e.yF a ha).comp
    ((xVr N.alC N.rO _ _ _).mono
      inter_subset_left) (fun _ hx => hx.2)
private theorem l3H (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (⟨origin + s / q, ecX e hW ha N hJ s hs x⟩ : F.point) =
      N.alC.aaF ((s - a) * (N.scale⁻¹ ^ 2) / q) (hJ s hs)
        (e.forward a ha x) :=
  (xVs N.alC N.rO _ _ _ (e.forward a ha x)).symm
private theorem xVw :
    Topology.IsEmbedding (fun p : J × ↥(W ∩ (e.forward a ha) ⁻¹' N.carrier) =>
      (⟨origin + p.1.1 / q,
        ecX e hW ha N hJ p.1.1 p.1.2 p.2.1⟩ : F.point)) := by
  let R := N.scale⁻¹ ^ 2
  have hR : 0 < R := sq_pos_of_pos (inv_pos.mpr N.iO)
  let H : ℝ ≃ₜ ℝ := {
    toFun := fun s => (s - a) * R / q
    invFun := fun r => a + r * q / R
    left_inv := by
      intro s
      field_simp [hR.ne', e.iO.ne']
      ring
    right_inv := by
      intro r
      field_simp [hR.ne', e.iO.ne']
      ring
    continuous_toFun := (continuous_id.sub continuous_const).mul_const R |>.div_const q
    continuous_invFun := continuous_const.add ((continuous_id.mul_const q).div_const R) }
  let ft : J → Ioc (-1 : ℝ) 0 := fun s => ⟨H s.1, hJ s.1 s.2⟩
  have ht : Topology.IsEmbedding ft :=
    (H.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ (fun s => hJ s.1 s.2)
  let xVx := W ∩ (e.forward a ha) ⁻¹' N.carrier
  let fx : xVx → N.carrier := fun x => ⟨e.forward a ha x.1, x.2.2⟩
  have hx : Topology.IsEmbedding fx :=
    ((xVt e a ha).comp
      (Topology.IsEmbedding.inclusion inter_subset_left)).codRestrict _ (fun x => x.2.2)
  have hcomp := N.alC.embedding.comp (ht.prodMap hx)
  convert hcomp using 1
  funext p
  exact l3H e hW ha N hJ p.1.1 p.1.2 p.2.1
private theorem xVy
    (b : F.alS) (y : (F.box b).carrier.carrier)
    {t t' : ℝ} (ht' : t' ∈ (F.box b).interval) (lB : t' = t)
    {x : (F.slice t).carrier}
    (h : (⟨t, x⟩ : F.point) = ⟨t', (F.box b).forward t' ht' y⟩) :
    x = (F.box b).forward t (lB ▸ ht') y := by
  cases lB
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
private theorem xVz (s : ℝ) (hs : s ∈ J) (x : C.carrier)
    (hx : x ∈ W ∩ (e.forward a ha) ⁻¹' N.carrier) :
    ∃ b, ∃ y : (F.box b).carrier.carrier, ∃ delta : ℝ, 0 < delta ∧
      ∀ s' (hs' : s' ∈ J), |s' - s| < delta →
        ∃ hb : origin + s' / q ∈ (F.box b).interval,
          ecX e hW ha N hJ s' hs' x =
            (F.box b).forward (origin + s' / q) hb y := by
  let R := N.scale⁻¹ ^ 2
  have hR : 0 < R := sq_pos_of_pos (inv_pos.mpr N.iO)
  obtain ⟨b, y, delta, hdelta, agg⟩ := N.alC.aAZ
    ((s - a) * R / q) (hJ s hs) (e.forward a ha x) hx.2
  refine ⟨b, y, delta * q / R, div_pos (mul_pos hdelta e.iO) hR, ?_⟩
  intro s' hs' iJ
  have hdist : |(s' - a) * R / q - (s - a) * R / q| < delta := by
    rw [show (s' - a) * R / q - (s - a) * R / q = (s' - s) * R / q by ring,
      abs_div, abs_mul, abs_of_pos hR, abs_of_pos e.iO]
    exact (div_lt_iff₀ e.iO).mpr ((lt_div_iff₀ hR).mp iJ)
  obtain ⟨hb, hv⟩ := agg ((s' - a) * R / q) (hJ s' hs') hdist
  have hc := pQu e N s'
  refine ⟨hc ▸ hb, xVy b y hb hc ?_⟩
  exact (l3H e hW ha N hJ s' hs' x).trans
    (congrArg (fun z => (⟨(origin + a / q) + ((s' - a) * R / q) / R, z⟩ : F.point)) hv)
noncomputable def jVY :
    abI F C origin q J (W ∩ (e.forward a ha) ⁻¹' N.carrier) where
  iO := e.iO
  forward s hs := ecX e hW ha N hJ s hs
  inverse s hs := (ecX e hW ha N hJ s hs).symm
  aa6 := xVu e hW ha N hJ
  yF s hs := by
    apply (xVv e hW ha N hJ s hs).mono
    rw [← l3G e hW ha N hJ s hs,
      OpenPartialHomeomorph.image_source_eq_target]
  tA s hs x hx := (ecX e hW ha N hJ s hs).left_inv
    ((l3G e hW ha N hJ s hs).symm ▸ hx)
  z7 s hs x hx := by
    apply (ecX e hW ha N hJ s hs).right_inv
    rw [← OpenPartialHomeomorph.image_source_eq_target,
      l3G e hW ha N hJ s hs]
    exact hx
  embedding := xVw e hW ha N hJ
  aAZ := xVz e hW ha N hJ
theorem eVH (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (jVY e hW ha N hJ).aaF s hs x =
      N.alC.aaF ((s - a) * (N.scale⁻¹ ^ 2) / q) (hJ s hs)
        (e.forward a ha x) :=
  l3H e hW ha N hJ s hs x
end Patch
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
section Single
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qn M] [Qy M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] {F : uO.{u}} {T : ℝ}
theorem xU4
    (H : zX F T M) : H.chU.Countable := by
  have xU5 : IsDiscrete H.chU := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro s hs
    obtain ⟨delta, hdelta, hsep⟩ := H.jVw s hs
    refine ⟨Metric.ball s delta, Metric.isOpen_ball, ?_⟩
    ext t
    constructor
    · rintro ⟨ht, hts⟩
      apply mem_singleton_iff.mpr
      by_contra hne
      have hlt : |t - s| < delta := by
        simpa only [Metric.mem_ball, Real.dist_eq] using ht
      exact (not_le_of_gt hlt) (hsep t hts hne)
    · rintro rfl
      exact ⟨Metric.mem_ball_self hdelta, hs⟩
  exact (HereditarilyLindelofSpace.isLindelof H.chU).countable_of_isDiscrete
    xU5
end Single
section Sequence
variable {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qe (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qf (𝓡 3) ∞ (M k)] [∀ k, Qn (M k)]
  [∀ k, Qy (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  {F : ℕ → uO.{u}} {T : ℕ → ℝ}
theorem xU6
    (H : ∀ k, zX (F k) (T k) (M k))
    (q : ℕ → ℝ) (hq : ∀ k, 0 < q k) {a b : ℝ} (hab : a < b) :
    ∃ t : ℝ, t ∈ Ioo a b ∧ ∀ k, T k + t / q k ∉ (H k).chU := by
  apply xU7
    (fun k => (H k).chU)
    (fun k => xU4 (H k))
    (fun k t => T k + t / q k) _ hab
  intro k s t h
  exact (div_left_inj' (hq k).ne').mp (add_left_cancel h)
end Sequence
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}}
  {C C' : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
noncomputable def jVU
    (d : abI F C a q J U)
    (e : Qj C'.carrier C.carrier) (heU : e.target ⊆ U)
    (he : Qd (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    abI F C' a q J e.source := by
  have hmaps : MapsTo e e.source U := fun _ hx => heU (e.map_source hx)
  refine {
    iO := d.iO
    forward := fun s hs => d.forward s hs ∘ e
    inverse := fun s hs => e.symm ∘ d.inverse s hs
    aa6 := fun s hs => (d.aa6 s hs).comp he hmaps
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := d.embedding.comp (Topology.IsEmbedding.id.prodMap
      ((Topology.IsEmbedding.inclusion heU).comp e.toHomeomorphSourceTarget.isEmbedding))
    aAZ := fun s hs x hx =>
      d.aAZ s hs (e x) (hmaps hx) }
  · intro s hs
    apply hei.comp ((d.yF s hs).mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_image_of_mem (d.forward s hs) (hmaps hx)
    · rintro _ ⟨x, hx, rfl⟩
      change d.inverse s hs (d.forward s hs (e x)) ∈ e.target
      rw [d.tA s hs (hmaps hx)]
      exact e.map_source hx
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [d.tA s hs (hmaps hx), e.left_inv hx]
  · intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [d.tA s hs (hmaps hx), e.left_inv hx]
theorem xUx
    (d : abI F C a q J U)
    (e : Qj C'.carrier C.carrier) (heU : e.target ⊆ U)
    (he : Qd (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qd (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ J) (x : C'.carrier) (hx : x ∈ e.source)
    (v w : Qb (𝓡 3) x) :
    (jVU d e heU he hei).abL s hs x v w =
      d.abL s hs (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
        (mfderiv (𝓡 3) (𝓡 3) e x w) := by
  have hd := ((d.aa6 s hs).contMDiffAt
    (hU.mem_nhds (heU (e.map_source hx)))).mdifferentiableAt (by simp)
  have hef := (he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  dsimp only [abI.abL, jVU]
  rw [mfderiv_comp x hd hef]
  rfl
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {T epsilon delta rho : ℝ}
  {E : awo F T}
theorem xYA (horn : apt E epsilon)
    (N : aIR E delta) (hdelta : delta < 1 / 2)
    (hN : N.carrier ⊆ horn.carrier) (p : (E.extended.slice T).carrier)
    (hp : p ∈ horn.carrier \ N.lK) :
    N.lK ⊆
      closure (connectedComponentIn (horn.carrier \ N.lK) p) := by
  let P := atU N hdelta
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  let : ConnectedSpace (Ico (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ico (by norm_num : (0 : ℝ) < 1))
  let : ConnectedSpace horn.carrier :=
    horn.coordinate.surjective.connectedSpace horn.coordinate.continuous
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  let : LocallyPathConnectedSpace (Ico (0 : ℝ) 1) :=
    (convex_Ico (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyConnectedSpace horn.carrier := horn.coordinate.symm.locallyConnectedSpace
  let S : Set horn.carrier := {x | (x : (E.extended.slice T).carrier) ∈ N.lK}
  let pH : horn.carrier := ⟨p, hp.1⟩
  have hpH : pH ∈ Sᶜ := hp.2
  let V := connectedComponentIn Sᶜ pH
  let U := connectedComponentIn (horn.carrier \ N.lK) p
  have aNE : IsClosed S := P.cl2.preimage continuous_subtype_val
  have hVo : IsOpen V := aNE.isOpen_compl.connectedComponentIn
  have hVne : V.Nonempty := ⟨pH, mem_connectedComponentIn hpH⟩
  have xYB : V ≠ univ := by
    intro heq
    let c : horn.carrier := ⟨N.center, hN (N.abQ N.aay)⟩
    have hc : c ∈ V := heq.symm ▸ mem_univ c
    exact (connectedComponentIn_subset Sᶜ pH hc) N.aay
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.mpr ⟨hVne, xYB⟩
  have hyS : y ∈ S := by
    by_contra hyS
    have hymem : (⟨y, hyS⟩ : ↥(Sᶜ)) ∈ connectedComponent (⟨pH, hpH⟩ : ↥(Sᶜ)) := by
      rw [← (isClosed_connectedComponent (x := (⟨pH, hpH⟩ : ↥(Sᶜ)))).closure_eq]
      apply closure_subtype.mpr
      rw [← connectedComponentIn_eq_image hpH]
      exact hy.1
    have hyV : y ∈ V := by
      change y ∈ connectedComponentIn Sᶜ pH
      rw [connectedComponentIn_eq_image hpH]
      exact ⟨⟨y, hyS⟩, hymem, rfl⟩
    exact hy.2 (hVo.interior_eq.symm ▸ hyV)
  have hUsub : U ⊆ horn.carrier := fun x hx =>
    (connectedComponentIn_subset (horn.carrier \ N.lK) p hx).1
  have himage : (Subtype.val : horn.carrier → (E.extended.slice T).carrier) '' V = U := by
    apply Subset.antisymm
    · have hconn : IsPreconnected
          ((Subtype.val : horn.carrier → (E.extended.slice T).carrier) '' V) :=
        (show IsPreconnected V from isPreconnected_connectedComponentIn).image _
          continuous_subtype_val.continuousOn
      apply hconn.subset_connectedComponentIn
        (show p ∈ (Subtype.val : horn.carrier → (E.extended.slice T).carrier) '' V from
          ⟨pH, mem_connectedComponentIn hpH, rfl⟩)
      rintro x ⟨z, hz, rfl⟩
      exact ⟨z.property, connectedComponentIn_subset Sᶜ pH hz⟩
    · let W : Set horn.carrier := Subtype.val ⁻¹' U
      have cCD : (Subtype.val : horn.carrier → (E.extended.slice T).carrier) '' W = U := by
        dsimp only [W]
        rw [Subtype.image_preimage_coe, inter_eq_right.mpr hUsub]
      have exO : IsPreconnected W := by
        apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        rw [cCD]
        exact isPreconnected_connectedComponentIn
      have hWV : W ⊆ V := by
        apply exO.subset_connectedComponentIn (show pH ∈ W from mem_connectedComponentIn hp)
        intro z hz
        exact (connectedComponentIn_subset (horn.carrier \ N.lK) p hz).2
      intro x hx
      exact ⟨⟨x, hUsub hx⟩, hWV hx, rfl⟩
  have cl5 : (y : (E.extended.slice T).carrier) ∈ closure U := by
    rw [← himage]
    exact closure_subtype.mp hy.1
  obtain ⟨z, hzN, hzU⟩ := mem_closure_iff.mp cl5 N.carrier N.rO
    (N.abQ hyS)
  have hi := inv_pos.mpr N.epsilon_pos
  have l4b : N.lK ⊆ closure (P.region (-P.epsilon⁻¹) 0) := by
    change P.lK ⊆ _
    rw [← P.fkp, ← P.gDr]
    rintro x ⟨q, rfl⟩
    exact Poincare.Topology.gx0 hi P.coordinate q
  have aAO : N.lK ⊆ closure (P.region 0 P.epsilon⁻¹) := by
    change P.lK ⊆ _
    rw [← P.fkp, ← P.gDs]
    rintro x ⟨q, rfl⟩
    exact Poincare.Topology.gx1 hi P.coordinate q
  have kF (a b : ℝ) (hc : IsPreconnected (P.region a b))
      (kO : Disjoint N.lK (P.region a b)) (hz : z ∈ P.region a b) :
      P.region a b ⊆ U := by
    have hsub : P.region a b ⊆ horn.carrier \ N.lK := by
      intro x hx
      exact ⟨hN hx.1, fun hs => disjoint_left.mp kO hs hx⟩
    have hcomp := hc.subset_connectedComponentIn hz hsub
    have heq : connectedComponentIn (horn.carrier \ N.lK) z = U :=
      (connectedComponentIn_eq hzU).symm
    exact heq ▸ hcomp
  rcases P.c01 hzN with (bLR | hzS) | hzpos
  · exact l4b.trans (closure_mono (kF _ _
      (P.aXh le_rfl hi.le (neg_lt_zero.mpr hi)).isPreconnected
      (P.ca3 _ _ (Or.inl le_rfl)) bLR))
  · exact False.elim ((connectedComponentIn_subset _ _ hzU).2 hzS)
  · exact aAO.trans (closure_mono (kF _ _
      (P.aXh (neg_nonpos.mpr hi.le) le_rfl hi).isPreconnected
      (P.ca3 _ _ (Or.inr le_rfl)) hzpos))
theorem xYC (horn : apt E epsilon)
    (N : aIR E delta) (cut : bcK horn N rho)
    (hdelta : delta < 1 / 2) (hN : N.carrier ⊆ horn.carrier) :
    N.lK ⊆ closure cut.carrier := by
  rw [cut.arX]
  exact xYA horn N hdelta hN cut.point cut.bTh
theorem xXc (horn : apt E epsilon)
    (N : aIR E delta) (cut : bcK horn N rho)
    (hdelta : delta < 1 / 2) (hN : N.carrier ⊆ horn.carrier) :
    N.center ∈ closure cut.carrier :=
  xYC horn N cut hdelta hN N.aay
end PoincareMT.M32
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem l4f (horn : apt E epsilon) : IsClosed horn.carrier := by
  let f : aZ × Ico (0 : ℝ) 1 → (E.extended.slice T).carrier :=
    fun z => horn.coordinate z
  have hf : Je f := continuous_subtype_val.comp horn.coordinate.continuous
  have hp : IsProperMap f := isProperMap_iff_isCompact_preimage.mpr ⟨hf, by
    intro K hK
    change Ja {z | (horn.coordinate z : (E.extended.slice T).carrier) ∈ K}
    simpa only [horn.aLn] using horn.proper K hK⟩
  have hrange : range f = horn.carrier := by
    apply Subset.antisymm
    · rintro x ⟨z, rfl⟩
      exact (horn.coordinate z).property
    · intro x hx
      exact ⟨horn.coordinate.symm ⟨x, hx⟩,
        congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨x, hx⟩)⟩
  rw [← hrange]
  exact hp.isClosed_range
theorem l2X (horn : apt E epsilon) :
    horn.carrier \ horn.aa4 =
      horn.parameterization '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
  apply Subset.antisymm
  · intro x hx
    let z := horn.coordinate.symm ⟨x, hx.1⟩
    have hz : horn.parameterization (z.1, (z.2 : ℝ)) = x := by
      rw [← horn.aLn]
      exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨x, hx.1⟩)
    have hpos : 0 < (z.2 : ℝ) := by
      apply lt_of_le_of_ne z.2.property.1
      intro hzero
      apply hx.2
      rw [horn.cKb]
      refine ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      simpa only [hzero] using hz
    exact ⟨(z.1, (z.2 : ℝ)), ⟨mem_univ _, hpos, z.2.property.2⟩, hz⟩
  · rintro x ⟨⟨s, t⟩, ⟨_, ht0, ht1⟩, rfl⟩
    have hmem := (horn.coordinate (s, ⟨t, ht0.le, ht1⟩)).property
    rw [horn.aLn] at hmem
    refine ⟨hmem, ?_⟩
    rw [horn.cKb]
    rintro ⟨⟨s', t'⟩, ⟨_, ht'⟩, heq⟩
    have xRL : t' = 0 := ht'
    subst t'
    have heq' : horn.coordinate (s', ⟨0, le_rfl, by norm_num⟩) =
        horn.coordinate (s, ⟨t, ht0.le, ht1⟩) := by
      apply Subtype.ext
      simpa only [horn.aLn] using heq
    have hzero := congrArg (fun z : aZ × Ico (0 : ℝ) 1 => (z.2 : ℝ))
      (horn.coordinate.injective heq')
    exact (ne_of_gt ht0) hzero.symm
theorem l2Y (horn : apt E epsilon) :
    IsOpen (horn.carrier \ horn.aa4) := by
  let : Qe (Qa ℝ (Fin 2) × ℝ) e8 :=
    prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
  rw [l2X]
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨z, hz, rfl⟩
  have iyx : z ∈ univ ×ˢ Ioo (-horn.collar) 1 :=
    ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans hz.2.1, hz.2.2⟩
  have hsmooth := horn.chV.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds iyx)
  have eKz : Qg 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) ∞
      horn.parameterization z := by
    simpa only [modelWithCornersSelf_prod] using hsmooth
  have hderiv : (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3)
      horn.parameterization z :
      (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)) =
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) horn.parameterization z :
      (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)) :=
    congrArg (β := (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3))
      (fun I : ModelWithCorners ℝ (Qa ℝ (Fin 2) × ℝ)
        (Qa ℝ (Fin 2) × ℝ) =>
        (mfderiv I (𝓡 3) horn.parameterization z :
          (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)))
      modelWithCornersSelf_prod
  have hbij : Function.Bijective
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) horn.parameterization z) := by
    rw [hderiv]
    exact horn.ecQ z ⟨hz.2.1.le, hz.2.2⟩
  rw [← Poincare.Geometry.Manifold.fCp
    eKz hbij]
  change horn.parameterization ⁻¹' (horn.parameterization '' (univ ×ˢ Ioo (0 : ℝ) 1)) ∈ 𝓝 z
  exact mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
    (fun y hy => ⟨y, hy, rfl⟩)
theorem jV7 (horn : apt E epsilon)
    {S : Set (E.extended.slice T).carrier} (hS : IsPreconnected S)
    (nZ : (S ∩ horn.carrier).Nonempty) (kO : Disjoint S horn.aa4) :
    S ⊆ horn.carrier := by
  have hsub : S ⊆ (horn.carrier \ horn.aa4) ∪ horn.carrierᶜ := by
    intro x hx
    by_cases hxc : x ∈ horn.carrier
    · exact Or.inl ⟨hxc, fun hxb => disjoint_left.mp kO hx hxb⟩
    · exact Or.inr hxc
  have ddL : (S ∩ (horn.carrier \ horn.aa4)).Nonempty := by
    obtain ⟨x, hx, hxc⟩ := nZ
    exact ⟨x, hx, hxc, fun hxb => disjoint_left.mp kO hx hxb⟩
  have hd : Disjoint (horn.carrier \ horn.aa4) horn.carrierᶜ :=
    disjoint_left.mpr (fun x hx hxc => hxc hx.1)
  have lU := hS.subset_left_of_subset_union (l2Y horn)
    (l4f horn).isOpen_compl hd hsub ddL
  exact fun x hx => (lU hx).1
end PoincareMT.M32
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.M32
variable {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem xSM
    {F : ℝ × aZ → M}
    (hF : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ F)
    (aQ8 : ∀ t, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => F (t, q)))
    {U : Set M} (hU : IsOpen U) (hFU : ∀ t, range (fun q => F (t, q)) ⊆ U)
    (s : ℝ) (q₀ : aZ) :
    ∃ (W : Set (ℝ × M)) (X : ℝ → (x : M) → Qb (𝓡 3) x),
      IsOpen W ∧ (s, F (s, q₀)) ∈ W ∧ W ⊆ univ ×ˢ U ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
        (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : Qt (𝓡 3) M)) W ∧
      ∀ t q, (t, F (t, q)) ∈ W →
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => F (τ, q)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (F (t, q)))) := by
  obtain ⟨W₀, r, hW₀, jVN, xSR, hr, aMW⟩ :=
    xSS hF aQ8 hU hFU s q₀
  let IZ := 𝓘(ℝ, ℝ).prod (𝓡 2)
  let IP := 𝓘(ℝ, ℝ).prod (𝓡 3)
  let E := Qa ℝ (Fin 3)
  let p := F (s, q₀)
  let c := extChartAt (𝓡 3) p
  have hcs : IsOpen c.source := isOpen_extChartAt_source p
  have hct : IsOpen c.target := isOpen_extChartAt_target p
  have hc : Qd (𝓡 3) (𝓡 3) ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 3) (x := p) (n := ∞))
  have hci : Qd (𝓡 3) (𝓡 3) ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p
  let v : (z : ℝ × aZ) → Qb (𝓡 3) (F z) :=
    fun z => mfderiv IZ (𝓡 3) F z (1, 0)
  have htime : Qm IZ 𝓘(ℝ, ℝ).tangent ∞
      (fun z : ℝ × aZ => (⟨z.1, (1 : ℝ)⟩ : Qt 𝓘(ℝ, ℝ) ℝ)) := by
    intro z
    exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mpr
      (contDiffAt_const (c := (1 : ℝ)))).comp z contMDiffAt_fst
  have hzero : Qm IZ (𝓡 2).tangent ∞
      (fun z : ℝ × aZ => (⟨z.2, 0⟩ : Qt (𝓡 2) aZ)) :=
    (Bundle.contMDiff_zeroSection ℝ (Qb (𝓡 2) : aZ → Type)).comp
      contMDiff_snd
  have xST : Qm IZ IZ.tangent ∞
      (fun z : ℝ × aZ =>
        (⟨z, (1, 0)⟩ : Qt IZ (ℝ × aZ))) :=
    (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 2) (M' := aZ)).comp
      (htime.prodMk hzero)
  have hv : Qm IZ (𝓡 3).tangent ∞
      (fun z => (⟨F z, v z⟩ : Qt (𝓡 3) M)) :=
    (hF.contMDiff_tangentMap (m := ∞) (by simp)).comp xST
  have hdc : Qd (𝓡 3).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓡 3) (𝓡 3) c)
      {z : Qt (𝓡 3) M | z.proj ∈ c.source} := by
    apply (hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hcs.uniqueMDiffOn).congr
    intro z hz
    simp only [tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hcs hz]
  have xSU : Qd (𝓡 3).tangent (𝓡 3).tangent ∞
      (tangentMap (𝓡 3) (𝓡 3) c.symm)
      {z : Qt (𝓡 3) E | z.proj ∈ c.target} := by
    apply (hci.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hct.uniqueMDiffOn).congr
    intro z hz
    simp only [tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hct hz]
  let A := F ⁻¹' c.source
  have hA : IsOpen A := hcs.preimage hF.continuous
  let w : ℝ × aZ → E := fun z => mfderiv (𝓡 3) (𝓡 3) c (F z) (v z)
  have hw : Qd IZ (𝓡 3) ∞ w A :=
    (contMDiff_snd_tangentBundle_modelSpace E (𝓡 3)).comp_contMDiffOn
      (hdc.comp hv.contMDiffOn (fun z hz => hz))
  let κ : ℝ × M → ℝ × aZ := fun z => (z.1, r z)
  have hκ : Qd IP IZ ∞ κ W₀ := contMDiff_fst.contMDiffOn.prodMk hr
  let W₁ := W₀ ∩ (univ ×ˢ c.source)
  have hW₁ : IsOpen W₁ := hW₀.inter (isOpen_univ.prod hcs)
  let W := W₁ ∩ κ ⁻¹' A
  have hW : IsOpen W := (hκ.mono inter_subset_left).continuousOn.isOpen_inter_preimage hW₁ hA
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hsW : (s, F (s, q₀)) ∈ W := by
    refine ⟨⟨jVN, ⟨mem_univ _, hp⟩⟩, ?_⟩
    change F (s, r (s, F (s, q₀))) ∈ c.source
    rw [aMW s q₀ jVN]
    exact hp
  let X : ℝ → (x : M) → Qb (𝓡 3) x :=
    fun t x => mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (w (κ (t, x)))
  have hcx : Qd IP (𝓡 3) ∞ (fun z : ℝ × M => c z.2) W :=
    hc.comp contMDiff_snd.contMDiffOn (fun z hz => hz.1.2.2)
  have hwκ : Qd IP (𝓡 3) ∞ (w ∘ κ) W :=
    hw.comp (hκ.mono (fun z hz => hz.1.1)) (fun z hz => hz.2)
  have hB : Qd IP (𝓡 3).tangent ∞
      (fun z : ℝ × M => (⟨c z.2, w (κ z)⟩ : Qt (𝓡 3) E)) W := by
    have hprod : Qd IP ((𝓡 3).prod (𝓡 3)) ∞
        (fun z : ℝ × M => (c z.2, w (κ z))) W := hcx.prodMk hwκ
    rw [chartedSpaceSelf_prod] at hprod
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3)).comp_contMDiffOn hprod
  have hX : Qd IP (𝓡 3).tangent ∞
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : Qt (𝓡 3) M)) W := by
    apply (xSU.comp hB (fun z hz => c.map_source hz.1.2.2)).congr
    intro z hz
    change (⟨z.2, X z.1 z.2⟩ : Qt (𝓡 3) M) =
      ⟨c.symm (c z.2), mfderiv (𝓡 3) (𝓡 3) c.symm (c z.2) (w (κ z))⟩
    rw [c.left_inv hz.1.2.2]
    rfl
  have hpush (x : M) (hx : x ∈ c.source) (a : Qb (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) c.symm (c x) (mfderiv (𝓡 3) (𝓡 3) c x a) = a := by
    have hh := congrArg (fun L => L a)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) hx)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply] at hh
    exact hh
  refine ⟨W, X, hW, hsW, fun z hz => xSR hz.1.1, hX, ?_⟩
  intro t q htq
  have heq : X t (F (t, q)) = v (t, q) := by
    change mfderiv (𝓡 3) (𝓡 3) c.symm (c (F (t, q)))
      (w (t, r (t, F (t, q)))) = v (t, q)
    rw [aMW t q htq.1.1]
    exact hpush (F (t, q)) htq.1.2.2 (v (t, q))
  have aak := ((hF.mdifferentiable (by simp) (t, q)).hasMFDerivAt).comp t
    ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) q t))
  apply aak.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  change mfderiv IZ (𝓡 3) F (t, q) (a, 0) = a • X t (F (t, q))
  rw [heq]
  have hpair : (a, (0 : Qa ℝ (Fin 2))) =
      a • ((1 : ℝ), (0 : Qa ℝ (Fin 2))) := by
    ext <;> simp
  rw [hpair, map_smul]
end PoincareMT.M32
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
variable {F : uO.{u}}
  {C C' : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
theorem gIY
    (d : abI F C a q J U) (hC : Nonempty C.carrier)
    (s : ℝ) (hs : s ∈ J) : a + s / q ∈ F.interval :=
  (F.aXf _).mp (hC.map (d.forward s hs))
noncomputable def l34 (d : abI F C a q J U)
    (f : Qx (𝓡 3) (𝓡 3) C'.carrier C.carrier ∞) :
    abI F C' a q J (f ⁻¹' U) := by
  have hmaps : MapsTo f (f ⁻¹' U) U := fun _ hx => hx
  have himage (s : ℝ) (hs : s ∈ J) :
      (d.forward s hs ∘ f) '' (f ⁻¹' U) ⊆ d.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hx, rfl⟩
  refine {
    iO := d.iO
    forward := fun s hs => d.forward s hs ∘ f
    inverse := fun s hs => f.symm ∘ d.inverse s hs
    aa6 := fun s hs => (d.aa6 s hs).comp f.contMDiff.contMDiffOn hmaps
    yF := fun s hs =>
      f.symm.contMDiff.comp_contMDiffOn ((d.yF s hs).mono (himage s hs))
    tA := ?_
    z7 := ?_
    embedding := d.embedding.comp
      (Topology.IsEmbedding.id.prodMap (f.toHomeomorph.isEmbedding.restrict hmaps))
    aAZ := fun s hs x hx => d.aAZ s hs (f x) hx }
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, f.symm_apply_apply]
  · intro s hs y hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, f.apply_symm_apply]
theorem xXS
    (d : abI F C a q J U)
    (f : Qx (𝓡 3) (𝓡 3) C'.carrier C.carrier ∞)
    (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C'.carrier) (hx : f x ∈ U) (v w : Qb (𝓡 3) x) :
    (l34 d f).abL s hs x v w =
      d.abL s hs (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) x
  dsimp only [abI.abL, l34]
  rw [mfderiv_comp x hd hf]
  rfl
variable {T : ℝ} (E : awo F T)
noncomputable def fn3 (t : ℝ) (ht : t ∈ F.interval) :
    Qx (𝓡 3) (𝓡 3) (F.slice t).carrier (E.extended.slice t).carrier ∞ where
  toFun := E.forward t ht
  invFun := E.inverse t ht
  left_inv := E.tA t ht
  right_inv := E.z7 t ht
  contMDiff_toFun := E.aa6 t ht
  contMDiff_invFun := E.yF t ht
noncomputable def l33 (d : abI F C a q J U)
    (hC : Nonempty C.carrier) : abI E.extended C a q J U := by
  let f (s : ℝ) (hs : s ∈ J) := fn3 E (a + s / q)
    (gIY d hC s hs)
  refine {
    iO := d.iO
    forward := fun s hs => f s hs ∘ d.forward s hs
    inverse := fun s hs => d.inverse s hs ∘ (f s hs).symm
    aa6 := fun s hs => (f s hs).contMDiff.comp_contMDiffOn (d.aa6 s hs)
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := ?_ }
  · intro s hs
    apply (d.yF s hs).comp (f s hs).symm.contMDiff.contMDiffOn
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · intro s hs x hx
    simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using d.tA s hs hx
  · intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [Diffeomorph.symm_apply_apply, d.tA s hs hx]
  · have heq : (fun p : J × U =>
        (⟨a + p.1.1 / q, f p.1.1 p.1.2 (d.forward p.1.1 p.1.2 p.2.1)⟩ : E.extended.point)) =
        E.btZ ∘ (fun p : J × U =>
          (⟨a + p.1.1 / q, d.forward p.1.1 p.1.2 p.2.1⟩ : F.point)) := by
      funext p
      exact (E.cKa _ (gIY d hC p.1.1 p.1.2) _).symm
    change Topology.IsEmbedding (fun p : J × U =>
      (⟨a + p.1.1 / q, f p.1.1 p.1.2 (d.forward p.1.1 p.1.2 p.2.1)⟩ : E.extended.point))
    rw [heq]
    exact E.iyo.isEmbedding.comp d.embedding
  · intro s hs x hx
    obtain ⟨b, y, r, hr, bMD⟩ := d.aAZ s hs x hx
    obtain ⟨hb, _⟩ := bMD s hs (by simpa using hr)
    obtain ⟨c, z, r', hr', l35⟩ := E.aAZ b (a + s / q) hb y
    refine ⟨c, z, min r (r' * q), lt_min hr (mul_pos hr' d.iO), ?_⟩
    intro s' hs' hdist
    obtain ⟨hb', jWa⟩ := bMD s' hs' (hdist.trans_le (min_le_left _ _))
    have aar : |(a + s' / q) - (a + s / q)| < r' := by
      rw [show (a + s' / q) - (a + s / q) = (s' - s) / q by ring,
        abs_div, abs_of_pos d.iO]
      exact (div_lt_iff₀ d.iO).mpr (hdist.trans_le (min_le_right _ _))
    obtain ⟨hc, hcz⟩ := l35 (a + s' / q) hb' aar
    refine ⟨hc, ?_⟩
    rw [E.cKa _ (gIY d hC s' hs') _] at hcz
    change E.forward (a + s' / q) _ (d.forward s' hs' x) = _
    rw [jWa]
    exact eq_of_heq (Sigma.mk.inj hcz).2
theorem xXR (d : abI F C a q J U)
    (hC : Nonempty C.carrier) (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (l33 E d hC).aaF s hs x =
      E.btZ (d.aaF s hs x) :=
  (E.cKa _ (gIY d hC s hs) _).symm
theorem xXT (d : abI F C a q J U)
    (hC : Nonempty C.carrier) (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C.carrier) (hx : x ∈ U) (v w : Qb (𝓡 3) x) :
    (l33 E d hC).abL s hs x v w =
      d.abL s hs x v w := by
  let f := fn3 E (a + s / q)
    (gIY d hC s hs)
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) (d.forward s hs x)
  change q * (E.extended.metric (a + s / q)).inner (f (d.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ d.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ d.forward s hs) x w) = _
  rw [mfderiv_comp x hf hd]
  change q * (E.extended.metric (a + s / q)).inner (E.forward _ _ (d.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) (E.forward _ _) (d.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x v))
      (mfderiv (𝓡 3) (𝓡 3) (E.forward _ _) (d.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x w)) = _
  rw [E.amg]
  rfl
end PoincareMT.M32
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] [Qn M] [Qy M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem xXs (H : zX F T M)
    {s : ℝ} (hs : s ∈ F.interval) (a : ℝ) (has : a < s) :
    ∃ u, u ∈ F.interval ∧ a < u ∧ u ≤ s ∧ (u = 0 ∨ u ∉ H.chU) := by
  classical
  by_cases hzero : s = 0
  · subst s
    exact ⟨0, hs, has, le_rfl, Or.inl rfl⟩
  have agR : 0 < s := lt_of_le_of_ne (H.dU2 hs) (Ne.symm hzero)
  let m : ℝ := (max a 0 + s) / 2
  have hmax : max a 0 < s := max_lt has agR
  have ham : a < m := by dsimp [m]; linarith [le_max_left a 0]
  have a2D : 0 < m := by dsimp [m]; linarith [le_max_right a 0]
  have hms : m < s := by dsimp [m]; linarith
  by_cases hm : m ∈ H.chU
  · obtain ⟨delta, hdelta, hsep⟩ := H.jVw m hm
    let d : ℝ := min (delta / 2) ((s - m) / 2)
    have akF : 0 < d := lt_min (by linarith) (by linarith)
    have cNY : d ≤ delta / 2 := min_le_left _ _
    have cqI : d ≤ (s - m) / 2 := min_le_right _ _
    have hus : m + d < s := by linarith
    have hu : m + d ∈ F.interval :=
      H.dFq ⟨by linarith, hus.trans (H.dFp hs).2⟩
    refine ⟨m + d, hu, by linarith, hus.le, Or.inr ?_⟩
    intro fVR
    have hdist := hsep (m + d) fVR (by linarith)
    have habs : |m + d - m| = d := by
      rw [show m + d - m = d by ring, abs_of_pos akF]
    rw [habs] at hdist
    linarith
  · exact ⟨m, H.dFq
      ⟨a2D.le, hms.trans (H.dFp hs).2⟩, ham, hms.le, Or.inr hm⟩
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
theorem aoL (horn : apt E epsilon) : IsClosed horn.carrier := by
  let f : aZ × Ico (0 : ℝ) 1 → (E.extended.slice T).carrier :=
    fun z => horn.coordinate z
  have hf : Je f := continuous_subtype_val.comp horn.coordinate.continuous
  have hp : IsProperMap f := isProperMap_iff_isCompact_preimage.mpr ⟨hf, by
    intro K hK
    change Ja {z | (horn.coordinate z : (E.extended.slice T).carrier) ∈ K}
    simpa only [horn.aLn] using horn.proper K hK⟩
  have hrange : range f = horn.carrier := by
    apply Subset.antisymm
    · rintro x ⟨z, rfl⟩
      exact (horn.coordinate z).property
    · intro x hx
      exact ⟨horn.coordinate.symm ⟨x, hx⟩,
        congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨x, hx⟩)⟩
  rw [← hrange]
  exact hp.isClosed_range
theorem gIU (horn : apt E epsilon) :
    horn.carrier \ horn.aa4 =
      horn.parameterization '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
  apply Subset.antisymm
  · intro x hx
    let z := horn.coordinate.symm ⟨x, hx.1⟩
    have hz : horn.parameterization (z.1, (z.2 : ℝ)) = x := by
      rw [← horn.aLn]
      exact congrArg Subtype.val (horn.coordinate.apply_symm_apply ⟨x, hx.1⟩)
    have hpos : 0 < (z.2 : ℝ) := by
      apply lt_of_le_of_ne z.2.property.1
      intro hzero
      apply hx.2
      rw [horn.cKb]
      refine ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      simpa only [hzero] using hz
    exact ⟨(z.1, (z.2 : ℝ)), ⟨mem_univ _, hpos, z.2.property.2⟩, hz⟩
  · rintro x ⟨⟨s, t⟩, ⟨_, ht0, ht1⟩, rfl⟩
    have hmem := (horn.coordinate (s, ⟨t, ht0.le, ht1⟩)).property
    rw [horn.aLn] at hmem
    refine ⟨hmem, ?_⟩
    rw [horn.cKb]
    rintro ⟨⟨s', t'⟩, ⟨_, ht'⟩, heq⟩
    have xRL : t' = 0 := ht'
    subst t'
    have heq' : horn.coordinate (s', ⟨0, le_rfl, by norm_num⟩) =
        horn.coordinate (s, ⟨t, ht0.le, ht1⟩) := by
      apply Subtype.ext
      simpa only [horn.aLn] using heq
    have hzero := congrArg (fun z : aZ × Ico (0 : ℝ) 1 => (z.2 : ℝ))
      (horn.coordinate.injective heq')
    exact (ne_of_gt ht0) hzero.symm
theorem l2Q (horn : apt E epsilon) :
    IsOpen (horn.carrier \ horn.aa4) := by
  let : Qe (Qa ℝ (Fin 2) × ℝ) e8 :=
    prodChartedSpace (Qa ℝ (Fin 2)) aZ ℝ ℝ
  rw [horn.gIU]
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨z, hz, rfl⟩
  have iyx : z ∈ univ ×ˢ Ioo (-horn.collar) 1 :=
    ⟨hz.1, (neg_lt_zero.mpr horn.bm3).trans hz.2.1, hz.2.2⟩
  have hsmooth := horn.chV.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds iyx)
  have eKz : Qg 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) ∞
      horn.parameterization z := by
    simpa only [modelWithCornersSelf_prod] using hsmooth
  have hderiv : (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3)
      horn.parameterization z :
      (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)) =
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) horn.parameterization z :
      (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)) :=
    congrArg (β := (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3))
      (fun I : ModelWithCorners ℝ (Qa ℝ (Fin 2) × ℝ)
        (Qa ℝ (Fin 2) × ℝ) =>
        (mfderiv I (𝓡 3) horn.parameterization z :
          (Qa ℝ (Fin 2) × ℝ) →L[ℝ] Qa ℝ (Fin 3)))
      modelWithCornersSelf_prod
  have hbij : Function.Bijective
      (mfderiv 𝓘(ℝ, Qa ℝ (Fin 2) × ℝ) (𝓡 3) horn.parameterization z) := by
    rw [hderiv]
    exact horn.ecQ z ⟨hz.2.1.le, hz.2.2⟩
  rw [← Poincare.Geometry.Manifold.fCp
    eKz hbij]
  change horn.parameterization ⁻¹' (horn.parameterization '' (univ ×ˢ Ioo (0 : ℝ) 1)) ∈ 𝓝 z
  exact mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
    (fun y hy => ⟨y, hy, rfl⟩)
theorem pO0 (horn : apt E epsilon)
    {S : Set (E.extended.slice T).carrier} (hS : IsPreconnected S)
    (nZ : (S ∩ horn.carrier).Nonempty) (kO : Disjoint S horn.aa4) :
    S ⊆ horn.carrier := by
  have hsub : S ⊆ (horn.carrier \ horn.aa4) ∪ horn.carrierᶜ := by
    intro x hx
    by_cases hxc : x ∈ horn.carrier
    · exact Or.inl ⟨hxc, fun hxb => disjoint_left.mp kO hx hxb⟩
    · exact Or.inr hxc
  have ddL : (S ∩ (horn.carrier \ horn.aa4)).Nonempty := by
    obtain ⟨x, hx, hxc⟩ := nZ
    exact ⟨x, hx, hxc, fun hxb => disjoint_left.mp kO hx hxb⟩
  have hd : Disjoint (horn.carrier \ horn.aa4) horn.carrierᶜ :=
    disjoint_left.mpr (fun x hx hxc => hxc hx.1)
  have lU := hS.subset_left_of_subset_union horn.l2Q
    horn.aoL.isOpen_compl hd hsub ddL
  exact fun x hx => (lU hx).1
end PoincareMT.apt
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem abI.fY8
    {F : uO.{u}} {C : l5.{u}}
    {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
    (d : abI F C a q J U) (hC : Nonempty C.carrier)
    (s : ℝ) (hs : s ∈ J) : a + s / q ∈ F.interval :=
  (F.aXf _).mp (hC.map (d.forward s hs))
namespace awo
variable {F : uO.{u}} {T : ℝ} (E : awo F T)
noncomputable def l4q (t : ℝ) (ht : t ∈ F.interval) :
    Qx (𝓡 3) (𝓡 3) (F.slice t).carrier (E.extended.slice t).carrier ∞ where
  toFun := E.forward t ht
  invFun := E.inverse t ht
  left_inv := E.tA t ht
  right_inv := E.z7 t ht
  contMDiff_toFun := E.aa6 t ht
  contMDiff_invFun := E.yF t ht
variable {C : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
noncomputable def c2r (d : abI F C a q J U)
    (hC : Nonempty C.carrier) : abI E.extended C a q J U := by
  let f (s : ℝ) (hs : s ∈ J) := E.l4q (a + s / q) (d.fY8 hC s hs)
  refine {
    iO := d.iO
    forward := fun s hs => f s hs ∘ d.forward s hs
    inverse := fun s hs => d.inverse s hs ∘ (f s hs).symm
    aa6 := fun s hs => (f s hs).contMDiff.comp_contMDiffOn (d.aa6 s hs)
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := ?_ }
  · intro s hs
    apply (d.yF s hs).comp (f s hs).symm.contMDiff.contMDiffOn
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · intro s hs x hx
    simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using d.tA s hs hx
  · intro s hs y hy
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [Diffeomorph.symm_apply_apply, d.tA s hs hx]
  · have heq : (fun p : J × U =>
        (⟨a + p.1.1 / q, f p.1.1 p.1.2 (d.forward p.1.1 p.1.2 p.2.1)⟩ : E.extended.point)) =
        E.btZ ∘ (fun p : J × U =>
          (⟨a + p.1.1 / q, d.forward p.1.1 p.1.2 p.2.1⟩ : F.point)) := by
      funext p
      exact (E.cKa _ (d.fY8 hC p.1.1 p.1.2) _).symm
    change Topology.IsEmbedding (fun p : J × U =>
      (⟨a + p.1.1 / q, f p.1.1 p.1.2 (d.forward p.1.1 p.1.2 p.2.1)⟩ : E.extended.point))
    rw [heq]
    exact E.iyo.isEmbedding.comp d.embedding
  · intro s hs x hx
    obtain ⟨b, y, r, hr, bMD⟩ := d.aAZ s hs x hx
    obtain ⟨hb, hby⟩ := bMD s hs (by simpa using hr)
    obtain ⟨c, z, r', hr', l35⟩ := E.aAZ b (a + s / q) hb y
    refine ⟨c, z, min r (r' * q), lt_min hr (mul_pos hr' d.iO), ?_⟩
    intro s' hs' hdist
    obtain ⟨hb', jWa⟩ := bMD s' hs' (hdist.trans_le (min_le_left _ _))
    have aar : |(a + s' / q) - (a + s / q)| < r' := by
      rw [show (a + s' / q) - (a + s / q) = (s' - s) / q by ring,
        abs_div, abs_of_pos d.iO]
      exact (div_lt_iff₀ d.iO).mpr (hdist.trans_le (min_le_right _ _))
    obtain ⟨hc, hcz⟩ := l35 (a + s' / q) hb' aar
    refine ⟨hc, ?_⟩
    rw [E.cKa _ (d.fY8 hC s' hs') _] at hcz
    change E.forward (a + s' / q) _ (d.forward s' hs' x) = _
    rw [jWa]
    exact eq_of_heq (Sigma.mk.inj hcz).2
theorem l4r (d : abI F C a q J U)
    (hC : Nonempty C.carrier) (s : ℝ) (hs : s ∈ J) (x : C.carrier) :
    (E.c2r d hC).aaF s hs x = E.btZ (d.aaF s hs x) :=
  (E.cKa _ (d.fY8 hC s hs) _).symm
theorem eaX (d : abI F C a q J U)
    (hC : Nonempty C.carrier) (hU : IsOpen U) (s : ℝ) (hs : s ∈ J)
    (x : C.carrier) (hx : x ∈ U) (v w : Qb (𝓡 3) x) :
    (E.c2r d hC).abL s hs x v w = d.abL s hs x v w := by
  let f := E.l4q (a + s / q) (d.fY8 hC s hs)
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hf := f.contMDiff.mdifferentiable (by simp) (d.forward s hs x)
  change q * (E.extended.metric (a + s / q)).inner (f (d.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ d.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ d.forward s hs) x w) = _
  rw [mfderiv_comp x hf hd]
  change q * (E.extended.metric (a + s / q)).inner (E.forward _ _ (d.forward s hs x))
      (mfderiv (𝓡 3) (𝓡 3) (E.forward _ _) (d.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x v))
      (mfderiv (𝓡 3) (𝓡 3) (E.forward _ _) (d.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x w)) = _
  rw [E.amg]
  rfl
noncomputable def dS7 (t : ℝ) (ht : t ∈ F.interval) {epsilon : ℝ}
    (N : zS F t epsilon) : zS E.extended t epsilon := by
  let f := E.l4q t ht
  let V := f.symm ⁻¹' N.carrier
  let coordinate : e8 → (E.extended.slice t).carrier :=
    f ∘ N.cO
  let inverse := N.dD ∘ f.symm
  let fV : V ≃ₜ N.carrier := f.symm.toHomeomorph.sets rfl
  let d := E.c2r N.alC ⟨N.center⟩
  let c := d.dU8 f.symm
  have jU (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
      N.cO z ∈ N.carrier := by
    have h := N.cO_eq (z.1, ⟨z.2, hz⟩)
    exact h ▸ (N.coordinate (z.1, ⟨z.2, hz⟩)).property
  have bVx : Qd ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    f.contMDiff.comp_contMDiffOn N.acz
  have hscalar : (E.extended.connection t).aF (f N.center) =
      (F.connection t).aF N.center := E.aBH t ht N.center
  have hzero : ∀ h x, x ∈ V → c.aaF 0 h x = (⟨t, x⟩ : E.extended.point) := by
    intro h x hx
    calc
      c.aaF 0 h x = d.aaF 0 h (f.symm x) := rfl
      _ = E.btZ (N.alC.aaF 0 h (f.symm x)) :=
        E.l4r N.alC ⟨N.center⟩ 0 h (f.symm x)
      _ = E.btZ (⟨t, f.symm x⟩ : F.point) := by
        rw [N.bWY h (f.symm x) hx]
      _ = (⟨t, E.forward t ht (f.symm x)⟩ : E.extended.point) := E.cKa t ht _
      _ = (⟨t, x⟩ : E.extended.point) := by
        change (⟨t, f (f.symm x)⟩ : E.extended.point) = _
        rw [f.apply_symm_apply]
  have mK : aiP epsilon (Ioc (-1 : ℝ) 0)
      (avJ c coordinate) := by
    apply aiP.congr
      (B' := avJ N.alC N.cO) ?_
      N.aj0
    intro s hs z hz v w
    have hmem : f.symm (coordinate z) ∈ N.carrier := by
      simpa only [coordinate, Function.comp_apply, f.symm_apply_apply] using jU z hz
    have hdiff := (bVx.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hcomp : f.symm ∘ coordinate = N.cO := by
      funext z
      exact f.symm_apply_apply _
    have hderiv : (mfderiv (𝓡 3) (𝓡 3) f.symm (coordinate z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z := by
      rw [← mfderiv_comp z (f.symm.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
    have hv (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) f.symm (coordinate z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v :=
      congrArg (fun A => A v) hderiv
    simp only [avJ, dif_pos hs]
    rw [d.iy5 f.symm N.rO s hs (coordinate z) hmem,
      hv v, hv w]
    change d.abL s hs (f.symm (f (N.cO z))) _ _ = _
    rw [f.symm_apply_apply]
    exact E.eaX N.alC ⟨N.center⟩ N.rO
      s hs (N.cO z) (jU z hz) _ _
  exact {
    epsilon_pos := N.epsilon_pos
    center := f N.center
    aiy := hscalar.symm ▸ N.aiy
    scale := N.scale
    iO := N.iO
    bII := by rw [hscalar]; exact N.bII
    carrier := V
    rO := N.rO.preimage f.symm.continuous
    coordinate := N.coordinate.trans fV.symm
    cO := coordinate
    cO_eq := by
      intro z
      change f (N.coordinate z) = f (N.cO (z.1, (z.2 : ℝ)))
      rw [N.cO_eq]
    acz := bVx
    dD := inverse
    aa3 := fun x hx => N.aa3 (f.symm x) hx
    dD_left := by
      intro z
      change N.dD (f.symm (f (N.coordinate z))) = _
      rw [f.symm_apply_apply]
      exact N.dD_left z
    dD_right := by
      intro x hx
      change f (N.cO (N.dD (f.symm x))) = x
      rw [N.dD_right (f.symm x) hx, f.apply_symm_apply]
    afX := N.afX.comp
      f.symm.contMDiff.contMDiffOn (fun _ hx => hx)
    lK := f.symm ⁻¹' N.lK
    amF := by
      ext x
      change (f.symm x ∈ N.lK) ↔ x ∈ coordinate '' (univ ×ˢ {0})
      rw [N.amF]
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, hz, by dsimp only [coordinate, Function.comp_apply]; rw [hzx, f.apply_symm_apply]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (f.symm_apply_apply _).symm⟩
    aay := by
      change f.symm (f N.center) ∈ N.lK
      rw [f.symm_apply_apply]
      exact N.aay
    abQ := fun _ hx => N.abQ hx
    alC := c
    bWY := hzero
    aj0 := mK }
@[simp] theorem lCL (t : ℝ) (ht : t ∈ F.interval) {epsilon : ℝ}
    (N : zS F t epsilon) :
    (E.dS7 t ht N).center = E.forward t ht N.center := rfl
@[simp] theorem v61 (t : ℝ) (ht : t ∈ F.interval) {epsilon : ℝ}
    (N : zS F t epsilon) : (E.dS7 t ht N).scale = N.scale := rfl
end awo
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  [Qn M] [Qy M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem x2O (N : nJ g)
    {y : M} (hy : y ∈ N.core) :
    N.connection.aF y ≤ (N.ajj y)⁻¹ ^ 2 := by
  have hball : g.ball y (N.ajj y) ⊆ N.carrier :=
    fun z hz => N.aZP y hy (subset_closure hz)
  have hbdd : BddAbove (range (fun z : g.ball y (N.ajj y) =>
      N.connection.aF z.val)) := by
    apply N.jWE.mono
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨z, hball z.property⟩, rfl⟩
  have azk : y ∈ g.ball y (N.ajj y) := by
    change g.edist y y < ENNReal.ofReal (N.ajj y)
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr (N.aOC y hy)
  rw [← N.a28 y hy]
  exact le_csSup hbdd ⟨⟨y, azk⟩, rfl⟩
theorem l5i (N : nJ g)
    {C m L : ℝ} (hC : N.aan ≤ C) (hm : 0 < m) (hL : 0 < L)
    (jg : C ≤ m * L ^ 2) {p y : M} (hp : p ∈ N.carrier)
    (hscalar : m ≤ N.connection.aF p) (hy : y ∈ N.core) :
    N.ajj y < L := by
  have hr := N.aOC y hy
  have hCpos := N.axN.trans_le hC
  have hratio := N.cSp (N.aWy hy) hp
  have hbound : m < C * (N.ajj y)⁻¹ ^ 2 :=
    hscalar.trans_lt (hratio.trans_le
      ((mul_le_mul_of_nonneg_right hC
        (N.ahx y (N.aWy hy)).le).trans
        (mul_le_mul_of_nonneg_left (N.x2O hy) hCpos.le)))
  have aek : m * (N.ajj y) ^ 2 < C := by
    have hh := mul_lt_mul_of_pos_right hbound (sq_pos_of_pos hr)
    have heq : C * (N.ajj y)⁻¹ ^ 2 * (N.ajj y) ^ 2 = C := by
      field_simp
    rwa [heq] at hh
  have hsq : (N.ajj y) ^ 2 < L ^ 2 :=
    (mul_lt_mul_iff_right₀ hm).mp (by simpa only [mul_comm m] using aek.trans_le jg)
  nlinarith
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.a5T
variable {F : uO.{u}} {T : ℝ}
  {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem fog (R : a5T F T M)
    (t : Set.Ico R.kQ T) (y : M) :
    R.btZ (t, y) = (⟨t, R.forward t t.property y⟩ : F.point) := by
  exact Sigma.ext (R.fnO (t, y)) (R.l2z (t, y))
theorem pTL (R : a5T F T M)
    (b : F.alS) (x : (F.box b).carrier.carrier) (y : M)
    {t : ℝ} (ht : t ∈ Set.Ico R.kQ T) (hbt : t ∈ (F.box b).interval)
    (heq : R.forward t ht y = (F.box b).forward t hbt x)
    {s : ℝ} (hs : s ∈ Set.Ico R.kQ T) (hbs : s ∈ (F.box b).interval) :
    R.forward s hs y = (F.box b).forward s hbs x := by
  let I : Set ℝ := (F.box b).interval ∩ Set.Ico R.kQ T
  let : T2Space F.point := F.dni
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
    ((F.box b).flow.interval.inter Set.ordConnected_Ico).isPreconnected
  let r : I → F.point := fun a => R.btZ (⟨a, a.property.2⟩, y)
  let c : I → F.point := fun a =>
    ⟨a, (F.box b).forward a a.property.1 x⟩
  have hr : Je r := R.jVv.continuous.comp
    ((continuous_subtype_val.subtype_mk (fun a => a.property.2)).prodMk continuous_const)
  have hc : Je c := (F.ctu b).continuous.comp
    ((continuous_subtype_val.subtype_mk (fun a => a.property.1)).prodMk continuous_const)
  have hclosed : IsClosed {a : I | r a = c a} := isClosed_eq hr hc
  have hopen : IsOpen {a : I | r a = c a} := by
    rw [Metric.isOpen_iff]
    intro a ha
    obtain ⟨d, z, δ, hδ, hloc⟩ := R.aAZ a a.property.2 y
    obtain ⟨hda, x7x⟩ := hloc a a.property.2 (by simpa using hδ)
    have hbase : R.forward a a.property.2 y = (F.box b).forward a a.property.1 x := by
      have hsig := ha
      change R.btZ (⟨a, a.property.2⟩, y) = _ at hsig
      rw [R.fog] at hsig
      exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    refine ⟨δ, hδ, ?_⟩
    intro v hv
    have hvδ : |(v : ℝ) - (a : ℝ)| < δ := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hv
    obtain ⟨hdv, x7y⟩ := hloc v v.property.2 hvδ
    change R.btZ (⟨v, v.property.2⟩, y) = _
    rw [R.fog]
    apply congrArg (Sigma.mk (v : ℝ))
    exact x7y.trans
      (F.aAZ d b a hda a.property.1 z x
        (x7x.symm.trans hbase) v hdv v.property.1)
  have hall : {a : I | r a = c a} = Set.univ :=
    (show IsClopen {a : I | r a = c a} from ⟨hclosed, hopen⟩).eq_univ
      ⟨⟨t, hbt, ht⟩, by
        change R.btZ (⟨t, ht⟩, y) = _
        rw [R.fog]
        exact congrArg (Sigma.mk t) heq⟩
  have hsig : r ⟨s, hbs, hs⟩ = c ⟨s, hbs, hs⟩ := by
    exact Set.eq_univ_iff_forall.mp hall ⟨s, hbs, hs⟩
  change R.btZ (⟨s, hs⟩, y) = _ at hsig
  rw [R.fog] at hsig
  exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
end PoincareMT.a5T
end
section
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.a5T
variable {F : uO.{u}} {T : ℝ}
  {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
def jWX (R : a5T F T M)
    (p : Ioo R.kQ T × M) : F.point :=
  R.btZ (⟨p.1, ⟨p.1.property.1.le, p.1.property.2⟩⟩, p.2)
@[simp] theorem pT8 (R : a5T F T M)
    (p : Ioo R.kQ T × M) :
    (R.jWX p).1 = (p.1 : ℝ) :=
  R.fnO _
theorem x7t (R : a5T F T M) :
    range R.jWX = {p : F.point | p.1 ∈ Ioo R.kQ T} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    simpa only [mem_ofPred_eq, pT8] using q.1.property
  · intro hp
    have hp' : p ∈ range R.btZ := by
      rw [R.iyn]
      exact ⟨hp.1.le, hp.2⟩
    obtain ⟨⟨t, x⟩, htx⟩ := hp'
    have ht : (t : ℝ) = p.1 := (R.fnO (t, x)).symm.trans (congrArg Sigma.fst htx)
    refine ⟨(⟨t, ht.symm ▸ hp⟩, x), ?_⟩
    exact htx
theorem x7u (R : a5T F T M) :
    IsOpenEmbedding R.jWX := by
  refine ⟨?_, ?_⟩
  · exact R.jVv.comp
      ((IsEmbedding.inclusion (show Ioo R.kQ T ⊆ Ico R.kQ T from
        fun _ ht => ⟨ht.1.le, ht.2⟩)).prodMap IsEmbedding.id)
  · rw [R.x7t]
    exact isOpen_Ioo.preimage F.cf8
def eV0 (R : a5T F T M) (U : Opens M)
    (p : Ioo R.kQ T × U) : F.point :=
  R.jWX (p.1, p.2)
@[simp] theorem afkQ (R : a5T F T M)
    (U : Opens M) (p : Ioo R.kQ T × U) :
    (R.eV0 U p).1 = (p.1 : ℝ) :=
  R.pT8 _
theorem x7v (R : a5T F T M)
    (U : Opens M) (p : Ioo R.kQ T × U) :
    R.eV0 U p =
      (⟨p.1, R.forward p.1 ⟨p.1.property.1.le, p.1.property.2⟩ p.2⟩ : F.point) :=
  Sigma.ext (R.fnO _) (R.l2z _)
theorem pT9 (R : a5T F T M)
    (U : Opens M) : IsOpenEmbedding (R.eV0 U) :=
  R.x7u.comp (IsOpenEmbedding.id.prodMap U.isOpenEmbedding')
end PoincareMT.a5T
end
section
open Set
namespace Real
noncomputable def eT9 (c B t : ℝ) : ℝ := B / (1 - c * B * t)
theorem wXY (c B : ℝ) : eT9 c B 0 = B := by
  simp [eT9]
theorem wXZ (c B t : ℝ) (ht : 1 - c * B * t ≠ 0) :
    Qo (eT9 c B)
      (c * eT9 c B t ^ 2) t := by
  have hd := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (c * B))
  have h := (hasDerivAt_const t B).div hd ht
  convert! h using 1
  dsimp [eT9]
  field_simp
  ring
theorem wX0 {c B t : ℝ} (hB : 0 ≤ B)
    (ht : c * B * t ≤ 1 / 2) : eT9 c B t ≤ 2 * B := by
  have hden : 0 < 1 - c * B * t := by linarith
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_le_mul_of_nonneg_left ht hB]
end Real
theorem wX1
    {X : Type*} [Qc X] [CompactSpace X] {T B c : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hc : 0 ≤ c) (hden : c * B * T < 1)
    (N V : ℝ → X → ℝ)
    (hcont : Qq (Function.uncurry N) (Icc 0 T ×ˢ (univ : Set X)))
    (hN : ∀ t ∈ Icc 0 T, ∀ x : X, 0 ≤ N t x)
    (hderiv : ∀ t ∈ Icc 0 T, ∀ x : X,
      HasDerivWithinAt (fun s => N s x ^ 2) (V t x) (Icc 0 T) t)
    (hmax : ∀ t ∈ Ioc 0 T, ∀ x : X,
      (∀ z : X, N t z ^ 2 ≤ N t x ^ 2) → V t x ≤ c * N t x ^ 3)
    (oC : ∀ x : X, N 0 x ≤ B) :
    ∀ t ∈ Icc 0 T, ∀ x : X, N t x ≤ Real.eT9 c B t := by
  let y := Real.eT9 c B
  have akF (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < 1 - c * B * t := by
    have hb := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hc hB.le)
    linarith
  have hypos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < y t :=
    div_pos hB (akF t ht)
  have hyd (t : ℝ) (ht : t ∈ Icc 0 T) : Qo y (c * y t ^ 2) t :=
    Real.wXZ c B t (ne_of_gt (akF t ht))
  have kSM : Qq y (Icc 0 T) :=
    fun t ht => (hyd t ht).continuousAt.continuousWithinAt
  have hyp : Qq (fun p : ℝ × X => y p.1) (Icc 0 T ×ˢ univ) :=
    kSM.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  let f : ℝ → X → ℝ := fun t x => y t ^ 2 - N t x ^ 2
  let v : ℝ → X → ℝ := fun t x => 2 * c * y t ^ 3 - V t x
  have hf : Qq (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set X)) :=
    (hyp.pow 2).sub (hcont.pow 2)
  have hv : ∀ t ∈ Icc 0 T, ∀ x : X,
      HasDerivWithinAt (fun s => f s x) (v t x) (Icc 0 T) t := by
    intro t ht x
    have hy2 : Qo (fun s => y s ^ 2) (2 * c * y t ^ 3) t := by
      convert! (hyd t ht).pow 2 using 1
      ring
    exact hy2.hasDerivWithinAt.sub (hderiv t ht x)
  have hcoef : Qq (fun p : ℝ × X => c * (y p.1 + N p.1 p.2))
      (Icc 0 T ×ˢ univ) := continuousOn_const.mul (hyp.add hcont)
  obtain ⟨A, hA⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hcoef).bddAbove
  have ai4 : ∀ t ∈ Ioc 0 T, ∀ x : X,
      (∀ z : X, f t x ≤ f t z) → f t x ≤ 0 → -(-A) * f t x ≤ v t x := by
    intro t ht x hmin hfneg
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have wX2 : ∀ z : X, N t z ^ 2 ≤ N t x ^ 2 := by
      intro z
      have hm := hmin z
      dsimp [f] at hm
      linarith
    have abx := hmax t ht x wX2
    have hy := (hypos t ht').le
    have hn := hN t ht' x
    have hyN : y t ≤ N t x := by
      dsimp [f] at hfneg
      nlinarith
    have am5 : (y t + N t x) * (y t ^ 2 - N t x ^ 2) ≤
        y t ^ 3 - N t x ^ 3 := by
      nlinarith only [mul_nonneg (mul_nonneg hy hn) (sub_nonneg.mpr hyN)]
    have hax : c * (y t + N t x) ≤ A :=
      hA (mem_image_of_mem _ (show (t, x) ∈ Icc 0 T ×ˢ univ from ⟨ht', mem_univ x⟩))
    have hmul := mul_le_mul_of_nonpos_right hax hfneg
    have pv7 := mul_le_mul_of_nonneg_left am5 hc
    have afcG := mul_nonneg hc (pow_nonneg hy 3)
    dsimp [f, v] at hmul ⊢
    nlinarith
  have z5 : ∀ x : X, 0 ≤ f 0 x := by
    intro x
    have hn := hN 0 ⟨le_rfl, hT.le⟩ x
    have hb := oC x
    dsimp [f, y]
    rw [Real.wXY]
    nlinarith
  have hbound := PoincareMT.M04.fMP
    (K := -A) hT f v hf hv ai4 z5
  intro t ht x
  have hb := hbound t ht x
  have hn := hN t ht x
  have hy := (hypos t ht).le
  dsimp [f] at hb
  change N t x ≤ y t
  nlinarith
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
noncomputable def cS8 (s : ℝ) (B : abl) :
    abl := fun z v w => B (bk9 s z) v w
theorem lOx (s : ℝ) (B : abl)
    (c : Qj aZ E₂) (p : n6)
    (a b : Fin 3) :
    vh (cS8 s B) c p a b =
      vh B c (p + (0, s)) a b := by
  rw [show p + (0, s) = (p.1, p.2 + s) from Prod.ext (add_zero _) rfl]
  rfl
theorem eSD (s u : ℝ)
    (c : Qj aZ E₂) (p : n6) :
    ab6 u c (p + (0, s)) = ab6 u c p := by
  rw [show p + (0, s) = (p.1, p.2 + s) from Prod.ext (add_zero _) rfl]
  rfl
theorem fTl (s u : ℝ)
    (c : Qj aZ E₂) (p : n6)
    (a b d : Fin 3) :
    akc u c (p + (0, s)) a b d =
      akc u c p a b d := by
  have heq (i j : Fin 3) : (fun x => ab6 u c (x + (0, s)) i j) =
      fun x => ab6 u c x i j :=
    funext fun x => congrFun (congrFun (eSD s u c x) i) j
  have hd (i j : Fin 3) :
      fderiv ℝ (fun x => ab6 u c x i j) (p + (0, s)) =
        fderiv ℝ (fun x => ab6 u c x i j) p := by
    rw [← fderiv_comp_add_right (0, s), heq]
  simp only [akc, eSD, hd]
theorem wVC (s u : ℝ)
    (c : Qj aZ E₂) (B : abl)
    (k : ℕ) (p : n6) (a : Fin (2 + k) → Fin 3) :
    abt u c (cS8 s B) k p a =
      abt u c B k (p + (0, s)) a := by
  induction k generalizing p with
  | zero =>
    simp only [abt, lOx,
      eSD]
  | succ k ih =>
    simp only [abt, awk]
    simp_rw [ih]
    congr 1
    · convert! congrArg (fun L => L (oK (a 0)))
        (fderiv_comp_add_right (𝕜 := ℝ) (x := p)
          (f := fun y => abt u c B k y (fun i => a i.succ))
          (0, s))
    · simp_rw [fTl]
theorem wVD (s u : ℝ)
    (c : Qj aZ E₂) (p : n6)
    {r : ℕ} (B : (Fin r → Fin 3) → ℝ) :
    akP u c (p + (0, s)) B =
      akP u c p B := by
  simp only [akP, eSD]
theorem wVp (s u : ℝ) (B : abl)
    (m : ℕ) (z : e8) :
    ah1 u (cS8 s B) m z =
      ah1 u B m (bk9 s z) := by
  have hp : ((chartAt E₂ z.1) z.1, z.2 + s) =
      ((chartAt E₂ z.1) z.1, z.2) + (0, s) := by simp
  simp only [ah1, bk9, hp]
  apply Finset.sum_congr rfl
  intro k _
  have aaL : abt u (chartAt E₂ z.1) (cS8 s B)
      k ((chartAt E₂ z.1) z.1, z.2) =
      abt u (chartAt E₂ z.1) B
        k (((chartAt E₂ z.1) z.1, z.2) + (0, s)) :=
    funext fun a => wVC s u _ B k _ a
  rw [aaL, wVD]
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
def ebE (e : ahQ g) (H : ℝ) :
    amy → cZ := e.coordinate ∘ bk9 H
def jP4 (e : ahQ g) (H : ℝ) :
    cZ → amy := bk9 (-H) ∘ e.inverse
theorem pu9 (e : ahQ g) (H : ℝ)
    {z : amy} (hz : 0 < z.2 + H) :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (ebE e H) z :=
  (dp6 e hz).comp z
    (flL H).contMDiffAt
def wU1 (e : ahQ g)
    {L H : ℝ} (hL : 0 < L) (hH : L < H) (q : aZ) :
    ah5 L (e.coordinate (q, H)) := by
  let V : Set amy := univ ×ˢ Ioo (H - L) (H + L)
  have hpos (z : amy) (hz : z ∈ V) : 0 < z.2 := by
    have hz0 := hz.2.1
    linarith
  have hshift (z : amy) (hz : z ∈ univ ×ˢ Ioo (-L) L) :
      0 < z.2 + H := by
    have hz0 := hz.2.1
    linarith
  refine {
    length_pos := hL
    carrier := e.coordinate '' V
    rO := ebD e (isOpen_univ.prod isOpen_Ioo) hpos
    coordinate := ebE e H
    inverse := jP4 e H
    baW := ?_
    aZ1 := ?_
    aZ2 := ?_
    inverse_domain := ?_
    av5 := ?_
    yF := ?_
    brd := ⟨q, ?_⟩ }
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨bk9 H z, ⟨mem_univ _, ?_⟩, rfl⟩
      change H - L < z.2 + H ∧ z.2 + H < H + L
      constructor <;> linarith [hz.2.1, hz.2.2]
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(z.1, z.2 - H), ⟨mem_univ _, ?_⟩, ?_⟩
      · change -L < z.2 - H ∧ z.2 - H < L
        constructor <;> linarith [hz.2.1, hz.2.2]
      · simp [ebE, bk9]
  · intro z hz
    have hi := e.aZ1
      (show bk9 H z ∈ univ ×ˢ Ici (0 : ℝ) from
        ⟨mem_univ _, (hshift z hz).le⟩)
    simp only [ebE, jP4, Function.comp_apply, hi]
    simp [bk9]
  · rintro _ ⟨z, hz, rfl⟩
    have hi := e.aZ1 ⟨mem_univ _, (hpos z hz).le⟩
    simp only [ebE, jP4, Function.comp_apply, hi]
    simp [bk9]
  · rintro _ ⟨z, hz, rfl⟩
    have hi := e.aZ1 ⟨mem_univ _, (hpos z hz).le⟩
    simp only [jP4, Function.comp_apply, hi, bk9]
    change -L < z.2 + -H ∧ z.2 + -H < L
    constructor <;> linarith [hz.2.1, hz.2.2]
  · intro z hz
    exact (pu9 e H (hshift z hz)).contMDiffWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    exact ((flL (-H)).contMDiffAt.comp (e.coordinate z)
      (fVO e (hpos z hz))).contMDiffWithinAt
  · simp [ebE, bk9]
end PoincareMT.nD
end
section
open Set
namespace PoincareMT.nD
theorem w0P
    {g0 : k5} (F0 : ao0 g0)
    {B : ℝ} (hB : ∀ F : ao0 g0, F.lifetime ≤ B) :
    Nonempty (anL g0) := by
  let : Nonempty (ao0 g0) := ⟨F0⟩
  have fjW : ∀ c : Set (ao0 g0), IsChain eUd c →
      c.Nonempty → ∃ G, ∀ F ∈ c, eUd F G := by
    intro c hc hne
    have hbdd : BddAbove ((fun F : ao0 g0 => F.lifetime) '' c) := by
      refine ⟨B, ?_⟩
      rintro T ⟨F, _hF, rfl⟩
      exact hB F
    obtain ⟨G, _hGtime, hG⟩ := w0l hc hne hbdd
    exact ⟨G, hG⟩
  obtain ⟨F, hF⟩ := exists_maximal_of_nonempty_chains_bounded fjW
    (fun hFG hGH => wZR hFG hGH)
  refine ⟨⟨F, ?_⟩⟩
  intro T ⟨E⟩
  have wL := hF (pwM E) (wZT E)
  exact (not_lt_of_ge wL.1) E.iqd
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
def cbX (e : ahQ g) (L : ℝ) : Set cZ :=
  e.coordinate '' (univ ×ˢ Ioo (L - 1) (L + 1))
theorem lQy (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : IsOpen (cbX e L) := by
  apply ebD e (isOpen_univ.prod isOpen_Ioo)
  intro z hz
  have hh := hz.2.1
  linarith
theorem lQu (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : cbX e L ⊆ bjs e (L + 1) := by
  rintro _ ⟨z, hz, rfl⟩
  have hzpos : 0 ≤ z.2 := by linarith [hz.2.1]
  exact (fVN e (by linarith) hzpos).mpr hz.2.2
theorem jQA (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    MapsTo (cB3 e (2 * L)) (cbX e L) (cbX e L) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [fV3 e (2 * L) (by linarith [hz.2.1])]
  refine ⟨(z.1, 2 * L - z.2), ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;>
    dsimp only <;> linarith [hz.2.1, hz.2.2]
theorem pwZ (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    LeftInvOn (cB3 e (2 * L)) (cB3 e (2 * L))
      (cbX e L) := by
  rintro _ ⟨z, hz, rfl⟩
  exact w0z e (2 * L)
    (by linarith [hz.2.1]) (by linarith [hz.2.2])
theorem jQz (e : ahQ g)
    {L : ℝ} (hL : 1 < L) :
    Qd (𝓡 3) (𝓡 3) ∞ (cB3 e (2 * L)) (cbX e L) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (w0A e (2 * L)
    (by linarith [hz.2.1]) (by linarith [hz.2.2])).contMDiffWithinAt
def fV2 (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Qj cZ cZ where
  toFun := cB3 e (2 * L)
  invFun := cB3 e (2 * L)
  source := cbX e L
  target := cbX e L
  map_source' := jQA e hL
  map_target' := jQA e hL
  left_inv' := pwZ e hL
  right_inv' := pwZ e hL
  open_source := lQy e hL
  open_target := lQy e hL
  continuousOn_toFun := (jQz e hL).continuousOn
  continuousOn_invFun := (jQz e hL).continuousOn
theorem w0B (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : (fV2 e hL).symm =
      fV2 e hL := rfl
def lQz (e : ahQ g) (L : ℝ) :
    Set (cZ × cZ) :=
  (fun z : amy =>
    (e.coordinate z, e.coordinate (bf3 (2 * L) z))) ''
      (univ ×ˢ Icc (L - 1) (L + 1))
theorem w0C (e : ahQ g)
    {L : ℝ} (hL : 1 < L) : Ja (lQz e L) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply ContinuousOn.prodMk
  · apply e.av5.continuousOn.mono
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change -e.collar < z.2
    linarith [hz.2.1, e.bm3]
  · apply e.av5.continuousOn.comp
      (lQA (2 * L)).continuous.continuousOn
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change -e.collar < 2 * L - z.2
    linarith [hz.2.2, e.bm3]
theorem w0D (e : ahQ g)
    {L : ℝ} (hL : 1 < L) {x y : cZ}
    (hx : x ∈ bjs e (L + 1)) (hy : y ∈ bjs e (L + 1)) :
    (x, y) ∈ lQz e L ↔
      x ∈ cbX e L ∧ cB3 e (2 * L) x = y := by
  constructor
  · rintro ⟨z, hz, heq⟩
    have hxz : e.coordinate z = x := congrArg Prod.fst heq
    have hyz : e.coordinate (z.1, 2 * L - z.2) = y := congrArg Prod.snd heq
    have hzpos : 0 ≤ z.2 := by linarith [hz.2.1]
    have jQB : 0 ≤ 2 * L - z.2 := by linarith [hz.2.2]
    have j4 : z.2 < L + 1 := (fVN e (by linarith) hzpos).mp
      (by rw [hxz]; exact hx)
    have erX : 2 * L - z.2 < L + 1 :=
      (fVN e (L := L + 1) (by linarith)
        (z := (z.1, 2 * L - z.2)) jQB).mp (by rw [hyz]; exact hy)
    refine ⟨⟨z, ⟨mem_univ _, by linarith, j4⟩, hxz⟩, ?_⟩
    rw [← hxz, fV3 e (2 * L) hzpos]
    exact hyz
  · rintro ⟨⟨z, hz, rfl⟩, hyz⟩
    have hzpos : 0 ≤ z.2 := by linarith [hz.2.1]
    refine ⟨z, ⟨mem_univ _, hz.2.1.le, hz.2.2.le⟩, ?_⟩
    apply Prod.ext
    · rfl
    · exact (fV3 e (2 * L) hzpos).symm.trans hyz
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem fVW (P : kD.{0})
    {g0 : k5} (F : ao0 g0)
    {S B : ℝ} (hSF : S ≤ F.lifetime) (hB : 0 ≤ B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Ja K) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ t ∈ Ico 0 S, ∀ x ∈ K,
      ∀ e : cZ → cZ,
      (∀ u v : Qb (𝓡 3) x, g0.metric.inner x u v =
        g0.metric.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v)) →
      ∀ v : cZ,
        a * ‖v‖ ^ 2 ≤ (F.flow.metric t).c7 e x v v ∧
          (F.flow.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2 := by
  have hcont : Qq g0.metric.jd K :=
    fun x _ => (g0.metric.afL x).continuousAt.continuousWithinAt
  obtain ⟨a, ha, jG⟩ := b4G hK hcont
    (fun x _ v hv => g0.metric.pos x v hv)
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn
    (f := g0.metric.jd) hcont
  have j4 (x : cZ) (hx : x ∈ K) (v : cZ) :
      g0.metric.inner x v v ≤ max b 0 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖g0.metric.jd x v v‖ := le_abs_self _
      _ ≤ ‖g0.metric.jd x‖ * ‖v‖ * ‖v‖ :=
        (g0.metric.jd x).le_opNorm₂ v v
      _ = ‖g0.metric.jd x‖ * ‖v‖ ^ 2 := by ring
      _ ≤ max b 0 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((hb x hx).trans (le_max_left _ _)) (sq_nonneg _)
  refine ⟨Real.exp (-6 * B * S) * a, Real.exp (6 * B * S) * max b 0,
    mul_pos (Real.exp_pos _) ha, by positivity, ?_⟩
  intro t ht x hx e he v
  have mK := iss F P ⟨ht.1, ht.2.trans_le hSF⟩ hB
    (fun s hs y => kL s ⟨hs.1, hs.2.trans_lt ht.2⟩ y)
    (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
  rw [← he v v] at mK
  change Real.exp (-6 * B * t) * g0.metric.inner x v v ≤
      (F.flow.metric t).c7 e x v v ∧
    (F.flow.metric t).c7 e x v v ≤
      Real.exp (6 * B * t) * g0.metric.inner x v v at mK
  have hnonneg : 0 ≤ g0.metric.inner x v v :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (jG x hx v)
  have htime := mul_le_mul_of_nonneg_left ht.2.le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hB)
  constructor
  · calc
      _ = Real.exp (-6 * B * S) * (a * ‖v‖ ^ 2) := by ring
      _ ≤ Real.exp (-6 * B * S) * g0.metric.inner x v v :=
        mul_le_mul_of_nonneg_left (jG x hx v) (Real.exp_pos _).le
      _ ≤ Real.exp (-6 * B * t) * g0.metric.inner x v v :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hnonneg
      _ ≤ _ := mK.1
  · calc
      _ ≤ Real.exp (6 * B * t) * g0.metric.inner x v v := mK.2
      _ ≤ Real.exp (6 * B * S) * g0.metric.inner x v v :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htime) hnonneg
      _ ≤ Real.exp (6 * B * S) * (max b 0 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (j4 x hx v) (Real.exp_pos _).le
      _ = _ := by ring
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.nD
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {S : ald n X time I}
  {D : ayA K} {M : Type v} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem pua (e : auf S D M)
    (g : aPa e) (t : D.Point) (x : M) (a : ℝ)
    (v : Qb (𝓡 n) x) :
    mfderiv (gI n) (gI n) e.tol9 (t, x)
      (a • D.apD t, v) =
      a • S.ajt (e.tol9 (t, x)) + (g.abS t x v).val := by
  let : Qi (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qi (Qa ℝ (Fin 1)))
  let : Ql ℝ (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Ql ℝ (Qa ℝ (Fin 1)))
  let : Qi (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi (Qa ℝ (Fin n)))
  let : Ql ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Ql ℝ (Qa ℝ (Fin n)))
  let : Qi (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi (ahC n))
  let : Ql ℝ (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Ql ℝ (ahC n))
  have hprod := mfderiv_prod_eq_add_apply (p := (t, x))
    (e.smooth.mdifferentiableAt (by simp)) (v := (a • D.apD t, v))
  dsimp only at hprod
  rw [map_smul, e.bqJ, ← g.abS_eq] at hprod
  exact hprod
end
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.abI
theorem wSk
    {F : uO.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI F C origin scale I U)
    (hU : IsOpen U) (h0 : 0 ∈ I) (jg : 0 < scale)
    (g : RiemannianMetric 3 C.carrier) (o : C.carrier)
    {p : F.point} (hp : e.aaF 0 h0 o = p) {a : ℝ}
    {V : Set C.carrier} (hV : IsOpen V) (hVU : V ⊆ U)
    (hAV : g.ball o (2 * a) ⊆ V)
    (hlocal : ∀ x ∈ (F.metric p.1).ball p.2 (a / Real.sqrt scale),
      ∃ y ∈ g.ball o (2 * a) ∩ U,
        e.aaF 0 h0 y = (⟨p.1, x⟩ : F.point))
    (hbound : ∀ x ∈ V, ∀ v : Qb (𝓡 3) x,
      e.abL 0 h0 x v v ≤ 2 * g.inner x v v) :
    m7 (F.metric p.1) ((F.metric p.1).ball p.2 (a / Real.sqrt scale)) ≤
      ENNReal.ofReal (2 / Real.sqrt scale) ^ 3 * m7 g (g.ball o (2 * a)) := by
  subst p
  let : T3Space C.carrier := C.t3Space
  let : SecondCountableTopology C.carrier := C.abd
  let : PseudoEMetricSpace C.carrier := g.btQ
  let f := e.fVa hU 0 h0
  let fV := f.restrOpen V hV
  let h := F.metric (origin + 0 / scale)
  have hA : MeasurableSet (g.ball o (2 * a)) :=
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
  have hsource : g.ball o (2 * a) ⊆ fV.source := fun x hx =>
    ⟨hVU (hAV hx), hAV hx⟩
  have hf : Qd (𝓡 3) (𝓡 3) 1 fV fV.source :=
    ((e.aa6 0 h0).of_le (by simp)).mono inter_subset_left
  have z9 := nD.dEt g h fV hf
    (div_pos two_pos (Real.sqrt_pos.mpr jg)) (fun x hx v => by
      apply g.pt3 h v _ jg
      exact hbound x hx.2 v) hA hsource
  apply le_trans _ z9
  apply measure_mono
  intro x hx
  obtain ⟨y, hy, he⟩ := hlocal x hx
  have he' : e.forward 0 h0 y = x := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  exact ⟨y, hy.1, he'⟩
end PoincareMT.abI
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.ab9
variable {S : aew.{u}} {J : Set ℝ}
  (C : ab9 S J)
local instance : Qc C.limit.carrier.carrier := C.limit.carrier.topologicalSpace
local instance : Qe (Qa ℝ (Fin 3)) C.limit.carrier.carrier :=
  C.limit.carrier.chartedSpace
local instance : Qf (𝓡 3) ∞ C.limit.carrier.carrier := C.limit.carrier.isManifold
theorem pt7 (a : ℝ) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ S.aj2 (C.subsequence k) a,
      ∃ y ∈ (C.limit.flow.metric 0).ball C.limit.base (2 * a) ∩ C.exhaustion.space k,
        ∃ h0, (C.embedding k).aaF 0 h0 y =
          (⟨(S.base (C.subsequence k)).1, x⟩ : (S.flow (C.subsequence k)).point) := by
  let : T3Space C.limit.carrier.carrier := C.limit.carrier.t3Space
  let : ConnectedSpace C.limit.carrier.carrier := C.limit.connectedSpace
  let g := C.limit.flow.metric 0
  let K := closure (g.ball C.limit.base (2 * a + 1))
  have hK : Ja K := Proofs.M09.bri g
    (C.limit.complete 0 C.limit.zero_mem) C.limit.base (2 * a + 1)
  have hsub : {x | g.edist C.limit.base x ≤ ENNReal.ofReal (2 * a)} ⊆ K := by
    intro x hx
    apply subset_closure
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  let h0 : ∀ k, 0 ∈ Icc (-C.exhaustion.time k) 0 :=
    fun k => ⟨neg_nonpos.mpr (C.exhaustion.af7 k).le, le_rfl⟩
  filter_upwards [C.jPe hK,
    C.ebA a ha] with k hk hcover
  have hlocal := (C.embedding k).wR9
    (C.exhaustion.ak0 k) (h0 k) (S.aez (C.subsequence k)) g
    (C.exhaustion.aKG k) (C.ay7 k (h0 k)) (a := a)
    (fun x hx => by
      obtain ⟨y, hy, hy0, he⟩ := hcover x hx
      exact ⟨y, hy, he⟩)
    (fun x _ hd v => (hk.2 x (hsub hd) v).1)
  intro x hx
  obtain ⟨y, hy, he⟩ := hlocal x hx
  exact ⟨y, hy, h0 k, he⟩
end PoincareMT.ab9
end
section
open Set Bundle
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
variable {n : ℕ}
theorem wR1 (alpha : ℝ → Qa ℝ (Fin n)) (s : ℝ) :
    jV (n := n) alpha s = deriv alpha s := by
  simp only [jV, mfderiv_eq_fderiv, deriv]
  rfl
theorem lOh {alpha : ℝ → Qa ℝ (Fin n)}
    {O : Set ℝ} (hO : IsOpen O) (ha : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha O) :
    Jc ℝ ∞ (jV (n := n) alpha) O := by
  have hv : jV (n := n) alpha = deriv alpha :=
    funext (wR1 alpha)
  rw [hv]
  exact ha.contDiffOn.deriv_of_isOpen hO (m := ∞) (by simp)
set_option backward.isDefEq.respectTransparency false in
noncomputable def ptZ
    (alpha : ℝ → Qa ℝ (Fin n)) (K O : Set ℝ)
    (hO : IsOpen O) (hKO : K ⊆ O) (hK : UniqueDiffOn ℝ K)
    (ha : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ alpha O) :
    agB (n := n) K alpha
      (acy (n := n) alpha K) where
  extension := fun r _ => jV (n := n) alpha r
  domain := O ×ˢ univ
  acq := hO.prod isOpen_univ
  arY := fun s hs => ⟨hKO hs, mem_univ _⟩
  smooth := by
    have hv := (lOh hO ha).contMDiffOn
    exact (pt0 (𝓡 n) ∞).comp_contMDiffOn
      (contMDiffOn_snd.prodMk (hv.comp contMDiffOn_fst (fun _ hs => hs.1)))
  agrees := by
    intro s hs
    exact (PoincareMT.Proofs.M09.cnv alpha K s
      (hK s hs) ((ha.contMDiffAt (hO.mem_nhds (hKO hs))).mdifferentiableAt (by simp))).symm
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
theorem ir7
    {n m : ℕ} {M X : Type*} [Qc M] [Qc X]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) X]
    [Qf (𝓡 n) ∞ M] [Qf (𝓡 m) ∞ X]
    (g : RiemannianMetric n M) (h : RiemannianMetric m X)
    (f : M → X) {U : Set M} (hU : IsOpen U)
    (hf : Qd (𝓡 n) (𝓡 m) 1 f U)
    {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 n) x,
      h.cV (f x) (mfderiv (𝓡 n) (𝓡 m) f x v) ≤ K * g.cV x v)
    {y : M} {r R : ℝ} (hsource : g.ball y r ⊆ U) (hrR : K * r ≤ R) :
    f '' g.ball y r ⊆ h.ball (f y) R := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, hball⟩ := g.cY5 y z hz
  have hγU : MapsTo γ (Icc (0 : ℝ) 1) U := fun t ht => hsource (hball ht)
  have hη : Qd 𝓘(ℝ) (𝓡 m) 1 (f ∘ γ) (Icc (0 : ℝ) 1) :=
    hf.comp hγ hγU
  have uj := g.ir8 h f
    (fun x hx => (hf x hx).contMDiffAt (hU.mem_nhds hx)) hK.le hbound
    γ 0 1 hγ hγU
  have hdist : h.edist (f y) (f z) ≤ h.pathELength (f ∘ γ) 0 1 := by
    simpa only [Function.comp_apply, hγ0, hγ1] using
      h.crT hη (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hstrict := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hK).ne'
    ENNReal.ofReal_ne_top hlen
  rw [← ENNReal.ofReal_mul hK.le] at hstrict
  exact ((hdist.trans uj).trans_lt hstrict).trans_le (ENNReal.ofReal_le_ofReal hrR)
end PoincareMT.RiemannianMetric
namespace PoincareMT.nD
variable {n : ℕ} {M X : Type*} [Qc M] [Qc X]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) X]
  [Qf (𝓡 n) ∞ M] [Qf (𝓡 n) ∞ X]
  [Qn M] [Qn X] [Qy M] [Qy X]
  [T3Space M] [T3Space X] [SecondCountableTopology X]
theorem wTp
    (g : RiemannianMetric n M) (h : RiemannianMetric n X)
    (e : Qj M X)
    (hf : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hi : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {K : ℝ} (hK : 0 < K)
    (hbound : ∀ x ∈ e.source, ∀ v : Qb (𝓡 n) x,
      g.cV x v ≤ K * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v))
    {y : M} {r R : ℝ} (hsource : g.ball y r ⊆ e.source)
    (himage : e '' g.ball y r ⊆ h.ball (e y) R) :
    m7 g (g.ball y r) ≤
      ENNReal.ofReal K ^ n * m7 h (h.ball (e y) R) := by
  let : EMetricSpace M := g.fVz
  have hopen : IsOpen (g.ball y r) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hvol := irX
    g h e hf hi hK hbound hopen.measurableSet hsource
  exact hvol.trans (mul_le_mul_right (measure_mono himage) (ENNReal.ofReal K ^ n))
theorem jPO
    (g : RiemannianMetric n M) (h : RiemannianMetric n X)
    (e : Qj M X)
    (hf : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hi : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (j4 : ∀ x ∈ e.source, ∀ v : Qb (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ K * g.cV x v)
    (jG : ∀ x ∈ e.source, ∀ v : Qb (𝓡 n) x,
      g.cV x v ≤ L * h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v))
    {y : M} {r R : ℝ} (hsource : g.ball y r ⊆ e.source) (hrR : K * r ≤ R) :
    m7 g (g.ball y r) ≤
      ENNReal.ofReal L ^ n * m7 h (h.ball (e y) R) :=
  wTp g h e hf hi hL jG hsource
    (g.ir7 h e e.open_source hf hK j4 hsource hrR)
end PoincareMT.nD
end
section
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem prU
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (r : ℕ) (x : Qa ℝ (Fin n)) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (h : ∀ a c : ι, Tendsto (fun i => iteratedFDeriv ℝ r
      (fun y => (aa1 i).inner y (b a) (b c)) x) l
      (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => iteratedFDeriv ℝ r (aa1 i).jd x) l
      (𝓝 (iteratedFDeriv ℝ r g.jd x)) := by
  let := Fintype.ofFinite ι
  apply ContinuousMultilinearMap.wUN (fun _ => b)
  intro v
  apply Poincare.Analysis.ceV b
  intro a
  apply Poincare.Analysis.ceV b
  intro c
  have hh := (ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin r => Qa ℝ (Fin n)) ℝ
      (fun i => b (v i))).continuous.continuousAt.tendsto.comp
      (h a c)
  simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
    eJF] using hh
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nD
theorem wOr
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T3Space M] [Qn M] [Qy M] [SecondCountableTopology M]
    {J I : Set ℝ} (F : bY n M J) (hI : Convex ℝ I) (hIJ : I ⊆ J)
    {U V : Set M} (hU : IsOpen U) (hV : MeasurableSet V) (hVU : V ⊆ U)
    {K L s t : ℝ} (hK : 0 ≤ K) (hs : s ∈ I) (ht : t ∈ I) (hL : |s - t| ≤ L)
    (m5 : ∀ tau ∈ I, ∀ x ∈ U, ∀ w : Qb (𝓡 n) x,
      |(F.connection tau).e4 x w w| ≤ K * (F.metric tau).inner x w w) :
    m7 (F.metric s) V ≤ ENNReal.ofReal (Real.exp (K * L)) ^ n *
      m7 (F.metric t) V := by
  let e := OpenPartialHomeomorph.ofSet U hU
  have hnorm (x : M) (hx : x ∈ U) (w : Qb (𝓡 n) x) :
      (F.metric s).cV x w ≤ Real.exp (K * L) * (F.metric t).cV x w := by
    calc
      _ ≤ Real.exp (K * |s - t|) * (F.metric t).cV x w :=
        F.cHS hI hIJ x w K
          (fun tau kB => m5 tau kB x hx w) ht hs
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hK)) (Real.sqrt_nonneg _)
  have hb := dEt
    (F.metric t) (F.metric s) e (show ContMDiffOn (𝓡 n) (𝓡 n) 1 e e.source from
      contMDiffOn_id) (Real.exp_pos (K * L)) (fun x hx w => by
        change (F.metric s).cV x (mfderiv (𝓡 n) (𝓡 n) id x w) ≤ _
        rw [mfderiv_id, ContinuousLinearMap.id_apply]
        exact hnorm x hx w) hV hVU
  change m7 (F.metric s) (id '' V) ≤ _ at hb
  simpa only [image_id] using hb
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ}
noncomputable def ax0 (e : ahQ g) (x : cZ) : ℝ := by
  classical
  exact if x ∈ e.carrier then
    1 + (e.inverse x).2 * Real.smoothTransition ((e.inverse x).2 - 1)
  else 1
theorem jO1 (e : ahQ g) (x : cZ) :
    1 ≤ ax0 e x := by
  by_cases hx : x ∈ e.carrier
  · simp only [ax0, if_pos hx, le_add_iff_nonneg_right]
    exact mul_nonneg (e.inverse_domain x hx) (Real.smoothTransition.nonneg _)
  · simp [ax0, hx]
theorem pu5 (e : ahQ g)
    {z : amy} (hz : 0 ≤ z.2) :
    ax0 e (e.coordinate z) = 1 + z.2 * Real.smoothTransition (z.2 - 1) := by
  simp only [ax0, if_pos (gFU e hz),
    e.aZ1 ⟨mem_univ _, hz⟩]
theorem wUW (e : ahQ g)
    {x : cZ} (hx : x ∈ bjs e 1) : ax0 e x = 1 := by
  by_cases eT3 : x ∈ e.carrier
  · have hh : (e.inverse x).2 < 1 := by
      apply (fVN e zero_le_one (e.inverse_domain x eT3)).mp
      simpa only [e.aZ2 eT3] using hx
    rw [ax0, if_pos eT3, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · simp [ax0, eT3]
theorem fVM (e : ahQ g)
    {z : amy} (hz : 2 ≤ z.2) :
    ax0 e (e.coordinate z) = 1 + z.2 := by
  rw [pu5 e (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]
theorem dpU (e : ahQ g) :
    Qm (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ax0 e) := by
  intro x
  by_cases hx : x ∈ isq e 1
  · obtain ⟨z, hz, rfl⟩ := hx
    have hzpos : 0 < z.2 := zero_lt_one.trans_le hz.2
    have hi := (fVO e hzpos).snd
    have hs : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun r : ℝ => 1 + r * Real.smoothTransition (r - 1)) :=
      (show ContDiff ℝ ∞ (fun r : ℝ => 1 + r * Real.smoothTransition (r - 1))
        from by fun_prop).contMDiff
    have hf := hs.contMDiffAt.comp (e.coordinate z) hi
    apply hf.congr_of_eventuallyEq
    have hU := ebD e (isOpen_univ.prod isOpen_Ioi)
      (fun w (hw : w ∈ univ ×ˢ Ioi (0 : ℝ)) => hw.2)
    filter_upwards [hU.mem_nhds ⟨z, ⟨mem_univ _, hzpos⟩, rfl⟩] with y hy
    obtain ⟨w, hw, rfl⟩ := hy
    simp only [Function.comp_apply, ax0,
      if_pos (gFU e hw.2.le)]
  · have hopen := bMA e (L := 1) zero_le_one
    have heq : ax0 e =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact wUW e hy
    exact contMDiffAt_const.congr_of_eventuallyEq heq
theorem dT2 (e : ahQ g) (R : ℝ) :
    Ja {x : cZ | ax0 e x ≤ R} := by
  have hpos : 0 ≤ max 2 R := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hcompact := jP2 e hpos
  apply hcompact.of_isClosed_subset
  · exact isClosed_le (dpU e).continuous continuous_const
  · intro x hx htail
    obtain ⟨z, hz, rfl⟩ := htail
    have htwo : 2 ≤ z.2 := (le_max_left _ _).trans hz.2.le
    change ax0 e (e.coordinate z) ≤ R at hx
    rw [fVM e htwo] at hx
    have hR : R < z.2 := (le_max_right _ _).trans_lt hz.2
    linarith
end PoincareMT.nD
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (asc)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (dbU)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (evZ)
end PoincareMT.M10
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (lNj)
end PoincareMT.M10
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nD
theorem w2h (n : ℕ) :
    aO1 n =
      (Measure.addHaarScalarFactor
        (volume : Measure (Qa ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)) : ℝ≥0∞) := by
  let H : Measure (Qa ℝ (Fin n)) := Measure.hausdorffMeasure (n : ℝ)
  let : Measure.IsAddHaarMeasure H := _root_.PoincareMT.abG.d7Z n
  have ePK := Measure.isAddLeftInvariant_eq_smul volume H
  have hball := congrArg
    (fun μ : Measure (Qa ℝ (Fin n)) => μ (Metric.ball 0 1)) ePK
  unfold aO1
  rw [hball]
  exact ENNReal.mul_div_cancel_right (_root_.PoincareMT.abG.fNM n).ne'
    (_root_.PoincareMT.abG.eO1 n).ne
theorem pt5 {n : ℕ} {M : Type u}
    [Qc M] [Qe (Qa ℝ (Fin n)) M]
    [Qf (𝓡 n) ∞ M] [Qn M] [Qy M] [T3Space M]
    (g : RiemannianMetric n M) :
    m7 g = g.e6 := by
  unfold m7 RiemannianMetric.e6
    Measure.euclideanHausdorffMeasure
  rw [w2h]
  rfl
theorem w2c (g₀ : k5) :
    ∃ C : ℝ, 0 < C ∧
      m7 g₀.metric g₀.s9.vQ ≤
        ENNReal.ofReal C := by
  have hfinite : m7 g₀.metric g₀.s9.vQ < ⊤ := by
    rw [pt5]
    exact g₀.metric.cy3 g₀.s9.b6I
  let V := m7 g₀.metric g₀.s9.vQ
  refine ⟨V.toReal + 1, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one, ?_⟩
  calc
    V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hfinite.ne).symm
    _ ≤ ENNReal.ofReal (V.toReal + 1) :=
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
end PoincareMT.nD
end
section
open Bundle Bornology
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
noncomputable def lPy (a : ℝ) (x : cZ) :
    Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ := aXt a x
theorem wWZ {a : ℝ} (ha : 0 ≤ a)
    (hapi : a ≤ Real.pi / 2) (x : cZ) :
    IsVonNBounded ℝ {v : cZ | aXt a x v v < 1} := by
  let c := blc a ‖x‖
  have hc : 0 < c := jQf ha hapi (norm_nonneg x)
  apply (NormedSpace.isVonNBounded_ball ℝ cZ (Real.sqrt (1 / c) + 1)).subset
  intro v hv
  have hnonneg := mul_nonneg (lPz ha hapi (norm_nonneg x))
    (mul_self_nonneg (inner ℝ x v))
  have hbound : c * ‖v‖ ^ 2 < 1 := by
    change aXt a x v v < 1 at hv
    rw [ebH, real_inner_self_eq_norm_sq] at hv
    linarith
  have hsq : ‖v‖ ^ 2 < 1 / c := (lt_div_iff₀ hc).mpr (by linarith)
  have hroot := Real.sq_sqrt (show 0 ≤ 1 / c by positivity)
  have afcE := Real.sqrt_nonneg (1 / c)
  rw [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg v]
theorem wW0 {a : ℝ} (ha : 0 < a) :
    Qm (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,
      cZ →L[ℝ] cZ →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (cZ →L[ℝ] cZ →L[ℝ] ℝ)
        x (E := fun x => Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ)
        (lPy a x)) := by
  intro x
  refine Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, ?_⟩
  have h := (contMDiff_iff_contDiff.mpr (pvU ha)).contMDiffAt (x := x)
  convert! h using 1
  ext y u v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply]
  have hy : y ∈ (trivializationAt (cZ →L[ℝ] ℝ)
      (fun z => Qb (𝓡 3) z →L[ℝ] ℝ) x).baseSet := by
    rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨Set.mem_univ y, Set.mem_univ y⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
  have ht : trivializationAt ℝ (Bundle.Trivial cZ ℝ) x =
      Bundle.Trivial.trivialization cZ ℝ :=
    Bundle.Trivial.eq_trivialization _ _ _
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, ht,
    Bundle.Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, lPy]
  rfl
noncomputable def bDk (a : ℝ) (ha : 0 < a) (hapi : a ≤ Real.pi / 2) :
    RiemannianMetric 3 cZ where
  inner := lPy a
  symm := wW1 a
  pos := pvV ha.le hapi
  isVonNBounded := wWZ ha.le hapi
  contMDiff := wW0 ha
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.nD
variable {g0 : k5} (F : ao0 g0)
theorem pxf (P : kD.{0})
    {T : ℝ} (hT : T ∈ Ico 0 F.lifetime) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ t ∈ Icc 0 T, ∀ x v : cZ,
      g0.metric.cV x v ≤ c * (F.flow.metric t).cV x v ∧
      (F.flow.metric t).cV x v ≤ c * g0.metric.cV x v := by
  obtain ⟨K, hK, kL⟩ := F.bf1 T hT.1 hT.2
  let c : ℝ := Real.exp (3 * K * T)
  have hc : 1 ≤ c := Real.one_le_exp (mul_nonneg (by positivity) hT.1)
  refine ⟨c, hc, ?_⟩
  intro t ht x v
  have htime : t ∈ Ico 0 F.lifetime := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have hbound : ∀ s ∈ Icc 0 t, ∀ y : cZ,
      (F.flow.connection s).iQ y ≤ K :=
    fun s hs y => (le_abs_self _).trans (kL s ⟨hs.1, hs.2.trans ht.2⟩ y)
  have hexp : Real.exp (3 * K * t) ≤ c := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  constructor
  · exact (pwT F P htime hK hbound x v).trans
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  · have h := Real.sqrt_le_sqrt (iss F P htime hK hbound x v).2
    have heq : Real.exp (6 * K * t) = Real.exp (3 * K * t) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
end PoincareMT.nD
end
section
namespace PoincareMT
namespace cuK
variable {g₀ : k5} {E : agj g₀}
  (U : cuK g₀ E)
include U
theorem wJh (G : anL g₀) : G.base.lifetime = 1 :=
  (U.pn8 G).symm.trans U.aNY
theorem poG (G : anL g₀)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : E.flow.metric t = G.metric t := by
  apply U.pn9 G t
  simpa only [U.aNY, U.wJh G, Set.inter_self] using ht
theorem wJi (G : ao0 g₀)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (hG : t < G.lifetime) :
    G.flow.metric t = E.flow.metric t := by
  symm
  apply U.poa G t
  exact ⟨by simpa only [U.aNY] using ht, ht.1, hG⟩
theorem wJf (G : ao0 g₀)
    (S : anL g₀) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hG : t < G.lifetime) :
    G.flow.metric t = S.metric t :=
  (U.wJi G ht hG).trans (U.poG S ht)
end cuK
end PoincareMT
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.rH
variable {E V : Type*} [Qi E] [Ql ℝ E]
  [Qi V] [Ql ℝ V]
theorem lMJ
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq f atTop U)
    {p : ℝ × E} (hp : p ∈ U) (m : ℕ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (fun x => fseq k (p.1, x)) p.2) atTop
      (𝓝 (iteratedFDeriv ℝ m (fun x => f (p.1, x)) p.2)) := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := V) (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)
  have kL := (h.aX1 m {p} isCompact_singleton
    (singleton_subset_iff.mpr hp)).tendsto_at (mem_singleton p)
  have abE := P.continuous.continuousAt.tendsto.comp kL
  have yA : iteratedFDeriv ℝ m (fun x => f (p.1, x)) p.2 =
      P (iteratedFDeriv ℝ m f p) := by
    ext v
    exact Poincare.Analysis.bPq f
      (h.smooth.contDiffAt (h.isOpen.mem_nhds hp)) m v
  rw [← yA] at abE
  apply abE.congr'
  filter_upwards [h.bMy {p} isCompact_singleton
    (singleton_subset_iff.mpr hp)] with k hk
  ext v
  exact (Poincare.Analysis.bPq (fseq k)
    (hk p (mem_singleton p)) m v).symm
noncomputable def ebo (b0 : E → V) (b : ℝ × E → V) :
    ℝ × E → V := by
  classical
  exact fun p => if p.1 = 0 then b0 p.2 else b p
omit [Qi E] [Ql ℝ E] [Qi V] [Ql ℝ V] in
theorem jOU (b0 : E → V) (b : ℝ × E → V) :
    (fun x => ebo b0 b (0, x)) = b0 := by
  funext x
  simp [ebo]
omit [Qi E] [Ql ℝ E] [Qi V] [Ql ℝ V] in
theorem prA (b0 : E → V) (b : ℝ × E → V) (T : ℝ) :
    EqOn (ebo b0 b) b (Ioo 0 T ×ˢ univ) := by
  intro p hp
  exact if_neg hp.1.1.ne'
theorem wM0
    {b0 : E → V} {b : ℝ × E → V} {T : ℝ}
    (hb0 : Qv ℝ ∞ b0) (hb : Jc ℝ ∞ b (Ioo 0 T ×ˢ univ)) :
    ∀ t ∈ Ico 0 T, Jc ℝ ∞
      (fun x => ebo b0 b (t, x)) univ := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hzero | hpos
  · subst t
    rw [jOU]
    exact hb0.contDiffOn
  · have sO : Jc ℝ ∞ (fun x : E => b (t, x)) univ :=
      hb.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x _ => (show (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E) from
        ⟨⟨hpos, ht.2⟩, mem_univ x⟩))
    simpa only [ebo, if_neg hpos.ne'] using sO
theorem wM1 [ProperSpace E]
    {fseq : ℕ → ℝ × E → V} {b : ℝ × E → V} {b0 : E → V}
    {T : ℝ} (hT : 0 < T) (hb0 : Qv ℝ ∞ b0)
    (hconv : aCh fseq b atTop (Ioo 0 T ×ˢ univ))
    (ahL : ∀ m : ℕ, ∀ x : E,
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x) atTop
        (𝓝 (iteratedFDeriv ℝ m b0 x)))
    (aYI : ∀ m : ℕ, ∀ K : Set E, Ja K → ∃ L : ℝ, 0 ≤ L ∧
      ∀ t ∈ Ioo 0 T, ∀ x ∈ K, ∀ᶠ k in atTop,
        ‖iteratedFDeriv ℝ m (fun y => fseq k (t, y)) x -
          iteratedFDeriv ℝ m (fun y => fseq k (0, y)) x‖ ≤ L * t) :
    ∀ m : ℕ, Qq
      (fun p => iteratedFDeriv ℝ m
        (fun x => ebo b0 b (p.1, x)) p.2) (Ico 0 T ×ˢ univ) := by
  have hsmooth : Jc ℝ ∞ (ebo b0 b) (Ioo 0 T ×ˢ univ) :=
    hconv.smooth.congr (prA b0 b T)
  intro m
  have hright (x : E) : ContinuousWithinAt
      (fun p : ℝ × E => iteratedFDeriv ℝ m
        (fun y => ebo b0 b (p.1, y)) p.2) (Ici 0 ×ˢ univ) (0, x) := by
    apply wNd hT isOpen_univ
      (fseq := fun k p => iteratedFDeriv ℝ m (fun y => fseq k (p.1, y)) p.2)
    · change Qq (iteratedFDeriv ℝ m
        (fun y => ebo b0 b (0, y))) univ
      rw [jOU]
      exact (hb0.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    · intro y _hy
      simpa only [jOU] using ahL m y
    · intro t ht y _hy
      simpa only [ebo, if_neg ht.1.ne'] using
        lMJ hconv
          (show (t, y) ∈ Ioo 0 T ×ˢ (univ : Set E) from ⟨ht, mem_univ y⟩) m
    · intro K hK _hKU
      exact aYI m K hK
    · exact mem_univ x
  have hinterior := (cSA hsmooth
    isOpen_Ioo.uniqueDiffOn isOpen_univ m).continuousOn
  rintro ⟨t, x⟩ ht
  rcases eq_or_lt_of_le ht.1.1 with hzero | hpos
  · change 0 = t at hzero
    subst t
    exact (hright x).mono (prod_mono (fun _ hs => hs.1) Subset.rfl)
  · exact (hinterior.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨hpos, ht.1.2⟩, ht.2⟩)).continuousWithinAt
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {X : Type u} [Qc X]
  [Qe (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
theorem wLa
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : r6 3 X 2) (k : ℕ) (x : X) :
    (g.acp (fun y v => B y v - g.inner y (v 0) (v 1)) x) ^ 2 ≤
      aYV g D B k x := by
  let f : ℕ → ℝ := fun j => (g.acp (D.aaC
    (fun y v => B y v - g.inner y (v 0) (v 1)) j) x) ^ 2
  have h : f 0 ≤ ∑ j ∈ Finset.range (k + 1), f j :=
    Finset.single_le_sum (f := f) (fun j _ => show 0 ≤ f j from sq_nonneg _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  exact h
theorem pqV
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : (x : X) → Qb (𝓡 3) x →L[ℝ] Qb (𝓡 3) x →L[ℝ] ℝ)
    {k : ℕ} {x : X} {eta : ℝ} (jh : 0 < eta)
    (nQ : aYV g D (fun y v => B y (v 0) (v 1)) k x <
      eta ^ 2) (v : Qb (𝓡 3) x) :
    (1 - eta) * g.inner x v v ≤ B x v v ∧
      B x v v ≤ (1 + eta) * g.inner x v v := by
  let H := B x - g.inner x
  let T : r6 3 X 2 :=
    fun y w => B y (w 0) (w 1) - g.inner y (w 0) (w 1)
  let A : Jb ℝ (fun _ : Fin 2 => Qb (𝓡 3) x) ℝ := {
    toFun := fun w => H (w 0) (w 1)
    map_update_add' := by
      intro _ w i a b
      fin_cases i <;> simp [map_add]
    map_update_smul' := by
      intro _ w i c a
      fin_cases i <;> simp [map_smul]
  }
  have hA (w : Fin 2 → Qb (𝓡 3) x) : T x w = A w := rfl
  have hnorm : g.acp T x < eta := by
    have hs := (wLa g D (fun y w => B y (w 0) (w 1)) k x).trans_lt
      nQ
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) jh.le).mp hs
  have heval := bSa g T x A hA ![v, v]
  have hv : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hprod : (∏ r : Fin 2, g.cV x (![v, v] r)) = g.inner x v v := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RiemannianMetric.cV, ← sq, Real.sq_sqrt hv]
  rw [hprod] at heval
  have habs : |B x v v - g.inner x v v| ≤ eta * g.inner x v v :=
    heval.trans (mul_le_mul_of_nonneg_right hnorm.le hv)
  have h := abs_le.mp habs
  constructor <;> nlinarith [h.1, h.2]
theorem azy.lMt
    {g₀ : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
    (Q : azy g₀ S g tip scale eta)
    {x : cZ} (hx : x ∈ g₀.metric.ball 0 eta⁻¹)
    (v : Qb (𝓡 3) x) :
    (1 - eta) * g₀.metric.inner x v v ≤
        scale⁻¹ ^ 2 * g.inner (Q.map x)
          (mfderiv (𝓡 3) (𝓡 3) Q.map x v) (mfderiv (𝓡 3) (𝓡 3) Q.map x v) ∧
      scale⁻¹ ^ 2 * g.inner (Q.map x)
          (mfderiv (𝓡 3) (𝓡 3) Q.map x v) (mfderiv (𝓡 3) (𝓡 3) Q.map x v) ≤
        (1 + eta) * g₀.metric.inner x v v := by
  obtain ⟨bound, hbound, qO⟩ := Q.aX1
  let B : cZ → cZ →L[ℝ] cZ →L[ℝ] ℝ :=
    fun y =>
      let L : cZ →L[ℝ] cZ := mfderiv (𝓡 3) (𝓡 3) Q.map y
      let H : cZ →L[ℝ] cZ →L[ℝ] ℝ := g.inner (Q.map y)
      scale⁻¹ ^ 2 • H.bilinearComp L L
  exact pqV g₀.metric g₀.connection B Q.aIP
    ((qO x hx).trans_lt hbound) v
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure eOw : Prop where
  estimates : ∀ g₀ : k5,
    ∀ E : agj g₀,
      Nonempty (cuK g₀ E)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
private lemma gqD {ι : Type} (x : M)
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    ∀ᶠ y in nhds x, ∃ c : Module.Basis ι ℝ (Qb (𝓡 n) y),
      ∀ i, c i = FiberBundle.extend (Qa ℝ (Fin n)) (b i) y := by
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  let L := (e.continuousLinearEquivAt ℝ x hx).trans
    (e.continuousLinearEquivAt ℝ y hy).symm
  refine ⟨b.map L.toLinearEquiv, fun i => ?_⟩
  change (e.continuousLinearEquivAt ℝ y hy).symm
    ((e.continuousLinearEquivAt ℝ x hx) (b i)) = _
  rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq,
    Bundle.Trivialization.symmL_apply _ hy]
  rfl
lemma zo2
    (F : bY n M J) {k : ℕ} {T : ℝ → r6 n M k}
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    (hT : ∀ s, vX (T s))
    (hreg : ∀ X : Fin k → (y : M) → Qb (𝓡 n) y,
      (∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) x) →
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, x))
    {X : Fin k → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (X i)) x)
    {U V : (y : M) → Qb (𝓡 n) y}
    (hU : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% U) x)
    (hV : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) x)
    (r : Fin k) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => T p.1 p.2 (Function.update (fun i => X i p.2) r
        ((F.connection p.1).connection V p.2 (U p.2)))) (t, x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let b := (F.metric t).orthonormalBasis x
  let e := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let G : ℝ × M → Matrix _ _ ℝ := fun p i j =>
    (F.metric p.1).inner p.2 (e i p.2) (e j p.2)
  have he (i) : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (e i)) x := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) _ (b i)
  have hG (i j) := F.cq7 ht (he i) (he j)
  have hGx : G (t, x) = 1 := by
    ext i j
    change (F.metric t).inner x (e i x) (e j x) = _
    simp only [e, FiberBundle.extend_apply_self]
    exact b.inner_eq_ite i j
  have hi := Poincare.Manifold.d2r G (t, x) hG (by simp [hGx])
  have hA (j) : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => T p.1 p.2 (Function.update (fun i => X i p.2) r (e j p.2)))
      (t, x) := by
    have h := hreg (Function.update X r (e j)) (fun a => by
      by_cases ha : a = r
      · subst a; simpa using he j
      · simpa [Function.update_of_ne ha] using hX a)
    convert h using 1
    funext p
    congr 1
    ext a
    by_cases ha : a = r <;> simp [ha]
  have hC (i) := F.fMn ht hU hV (he i)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ => (hi i j).mul ((hC i).mul (hA j))
  apply hsum.congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually (gqD x b.toBasis)] with p hp
  obtain ⟨c, hc⟩ := hp
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric p.1).toRiemannianMetric⟩
  obtain ⟨B, hB⟩ := (hT p.1).1 p.2
  have h := kKr (B.toLinearMap (fun i => X i p.2) r)
    ((F.connection p.1).connection V p.2 (U p.2)) c ((F.metric p.1).orthonormalBasis p.2)
  change B (Function.update (fun i => X i p.2) r
    ((F.connection p.1).connection V p.2 (U p.2))) =
    ∑ i, ∑ j, (Matrix.of (fun i j => (F.metric p.1).inner p.2 (c i) (c j)))⁻¹ i j *
      ((F.metric p.1).inner p.2 ((F.connection p.1).connection V p.2 (U p.2)) (c i) *
        B (Function.update (fun i => X i p.2) r (c j))) at h
  simp only [← hB, hc, OrthonormalBasis.coe_toBasis] at h
  convert h using 1
  rfl
lemma plO
    (F : bY n M J) {k : ℕ} {T : ℝ → r6 n M k}
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    (hT : ∀ s, vX (T s))
    (hreg : ∀ X : Fin k → (y : M) → Qb (𝓡 n) y,
      (∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) x) →
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, x))
    {X : Fin (k + 1) → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).j7 (T p.1) p.2
        (fun i => X i p.2)) (t, x) := by
  let Y := fun i : Fin k => X i.succ
  have hY (i : Fin k) := hX i.succ
  have z8 := Poincare.Manifold.emB (hreg Y hY) (hX 0)
  have aFt (i) := F.zo2 ht hT hreg hY (hX 0) (hY i) i
  have h := z8.sub (ContMDiffAt.sum (t := Finset.univ) fun i _ => aFt i)
  apply h.congr_of_eventuallyEq
  have iJ : ∀ᶠ y in 𝓝 x, ∀ i : Fin k, Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% (Y i)) y :=
    Filter.eventually_all.mpr fun i =>
      aO.bHI (hY i)
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually iJ] with p hp
  have aaL := (F.connection p.1).ceT
    (hT p.1) Y p.2 hp (X 0 p.2)
  have heq : Fin.cons (X 0 p.2) (fun i : Fin k => Y i p.2) = fun i => X i p.2 := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simpa only [heq, Pi.sub_apply] using aaL
lemma pmB
    (F : bY n M J) {k : ℕ} {T : ℝ → r6 n M (k + 2)}
    {t : ℝ} (ht : t ∈ interior J) {x : M}
    (hT : ∀ s, vX (T s))
    (hreg : ∀ X : Fin (k + 2) → (y : M) → Qb (𝓡 n) y,
      (∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) x) →
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, x))
    {X : Fin k → (y : M) → Qb (𝓡 n) y}
    (hX : ∀ i, Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.metric p.1).ak7 (T p.1) p.2
        (fun i => X i p.2)) (t, x) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let b := (F.metric t).orthonormalBasis x
  let e := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  let G : ℝ × M → Matrix _ _ ℝ := fun p i j =>
    (F.metric p.1).inner p.2 (e i p.2) (e j p.2)
  have he (i) : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (e i)) x := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) _ (b i)
  have hG (i j) := F.cq7 ht (he i) (he j)
  have hGx : G (t, x) = 1 := by
    ext i j
    change (F.metric t).inner x (e i x) (e j x) = _
    simp only [e, FiberBundle.extend_apply_self]
    exact b.inner_eq_ite i j
  have hi := Poincare.Manifold.d2r G (t, x) hG (by simp [hGx])
  have hA (i j) : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => T p.1 p.2
        (Fin.cons (e i p.2) (Fin.cons (e j p.2) (fun r => X r p.2)))) (t, x) := by
    have h := hreg (Fin.cons (e i) (Fin.cons (e j) X))
      (Fin.cases (he i) (Fin.cases (he j) hX))
    convert h using 1
    funext p
    congr 1
    ext r
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) r
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ => (hi i j).mul (hA i j)
  apply hsum.congr_of_eventuallyEq
  have hsnd : Tendsto (Prod.snd : ℝ × M → M) (𝓝 (t, x)) (𝓝 x) := continuousAt_snd
  filter_upwards [hsnd.eventually (gqD x b.toBasis)] with p hp
  obtain ⟨c, hc⟩ := hp
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric p.1).toRiemannianMetric⟩
  obtain ⟨B, hB⟩ := (hT p.1).1 p.2
  have h := cew (fck B (fun i => X i p.2))
    c ((F.metric p.1).orthonormalBasis p.2)
  change (∑ i, B (Fin.cons ((F.metric p.1).orthonormalBasis p.2 i)
    (Fin.cons ((F.metric p.1).orthonormalBasis p.2 i) (fun r => X r p.2)))) =
    ∑ i, ∑ j, (Matrix.of (fun i j => (F.metric p.1).inner p.2 (c i) (c j)))⁻¹ i j *
      B (Fin.cons (c i) (Fin.cons (c j) (fun r => X r p.2))) at h
  simp only [← hB, hc, OrthonormalBasis.coe_toBasis] at h
  exact h
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter Set
universe u
namespace PoincareMT.bY
private lemma zpi
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ℝ → Matrix ι ι ℝ) (G' : Matrix ι ι ℝ) {t : ℝ}
    (hG : ∀ i j, Qw ℝ ∞ (fun s => G s i j) t)
    (hd : ∀ i j, Qo (fun s => G s i j) (G' i j) t)
    (hx : G t = 1) (i j : ι) :
    Qo (fun s => (G s)⁻¹ i j) (-G' i j) t := by
  have hdet : (G t).det ≠ 0 := by simp [hx]
  have hs (a b : ι) := (Poincare.Manifold.d2r G t
    (fun a b => (hG a b).contMDiffAt) hdet a b).contDiffAt
  have hi (a b : ι) := ((hs a b).differentiableAt (by simp)).hasDerivAt
  have iJ : ∀ᶠ s in 𝓝 t, (G s).det ≠ 0 :=
    (Poincare.Manifold.dwW G t
      (fun a b => (hG a b).contMDiffAt)).continuousAt.eventually_ne hdet
  have heq : (fun s => ∑ a, (G s)⁻¹ i a * G s a j) =ᶠ[𝓝 t]
      (fun _ => (1 : Matrix ι ι ℝ) i j) := by
    filter_upwards [iJ] with s hs
    exact congrArg (fun A : Matrix ι ι ℝ => A i j)
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs))
  have hsum := HasDerivAt.sum (u := Finset.univ) fun a _ => (hi i a).mul (hd a j)
  have hz := hsum.unique ((hasDerivAt_const t ((1 : Matrix ι ι ℝ) i j)).congr_of_eventuallyEq
    (by
      convert heq using 1
      ext s
      simp only [Finset.sum_apply, Pi.mul_apply]))
  simp only [hx, inv_one, Matrix.one_apply, Finset.sum_add_distrib] at hz
  simp at hz
  exact (hi i j).congr_deriv (by linarith)
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma dQH
    (F : bY n M J) {k : ℕ} {T W : ℝ → r6 n M (k + 2)}
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (hT : ∀ s, vX (T s))
    (hW : ∀ z : Fin (k + 2) → Qb (𝓡 n) x,
      Qo (fun s => T s x z) (W t x z) t)
    (v : Fin k → Qb (𝓡 n) x) :
    let b := (F.metric t).orthonormalBasis x
    Qo (fun s => (F.metric s).ak7 (T s) x v)
      ((F.metric t).ak7 (W t) x v +
        2 * ∑ i, ∑ j, (F.connection t).e4 x (b i) (b j) *
          T t x (Fin.cons (b i) (Fin.cons (b j) v))) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let b := (F.metric t).orthonormalBasis x
  let c := b.toBasis
  let G : ℝ → Matrix _ _ ℝ := fun s i j => (F.metric s).inner x (b i) (b j)
  have hGx : G t = 1 := by ext i j; exact b.inner_eq_ite i j
  have hG (i j) := F.gDy ht x (b i) (b j)
  have hd (i j) := (F.equation t (interior_subset ht) x (b i) (b j)).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hi (i j) := zpi G
    (fun i j => -2 * (F.connection t).e4 x (b i) (b j)) hG hd hGx i j
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    HasDerivAt.sum (u := Finset.univ) fun j _ =>
      (hi i j).mul (hW (Fin.cons (b i) (Fin.cons (b j) v)))
  have heq (s : ℝ) : (F.metric s).ak7 (T s) x v =
      ∑ i, ∑ j, (G s)⁻¹ i j * T s x (Fin.cons (b i) (Fin.cons (b j) v)) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    obtain ⟨A, hA⟩ := (hT s).1 x
    have h := cew (fck A v)
      c ((F.metric s).orthonormalBasis x)
    change (∑ i, A (Fin.cons ((F.metric s).orthonormalBasis x i)
      (Fin.cons ((F.metric s).orthonormalBasis x i) v))) =
      ∑ i, ∑ j, (Matrix.of (fun i j => (F.metric s).inner x (b i) (b j)))⁻¹ i j *
        A (Fin.cons (b i) (Fin.cons (b j) v)) at h
    simp only [← hA] at h
    exact h
  have h := hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun s => by
      convert heq s using 1
      simp only [Finset.sum_apply, Pi.mul_apply])
  apply h.congr_deriv
  simp only [hGx, inv_one, Matrix.one_apply, Finset.sum_add_distrib,
    RiemannianMetric.ak7, neg_mul, neg_neg, ite_mul, one_mul, zero_mul]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact add_comm _ _
end PoincareMT.bY
end
section
open scoped BigOperators Matrix
namespace Matrix
set_option backward.isDefEq.respectTransparency false in
theorem yJ3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤
      Real.sqrt (∑ a : Fin 2 → ι, ∑ b : Fin 2 → ι,
        (∏ j : Fin 2, G⁻¹ (a j) (b j)) * A (a 0) (a 1) * A (b 0) (b 1)) *
        Real.sqrt (x ⬝ᵥ (G *ᵥ x)) * Real.sqrt (y ⬝ᵥ (G *ᵥ y)) := by
  let := G.toNormedAddCommGroup hG
  let := G.toSeminormedAddCommGroup hG.posSemidef
  let := G.toInnerProductSpace hG.posSemidef
  have hin (v w : ι → ℝ) : inner ℝ v w = v ⬝ᵥ (G *ᵥ w) := by
    change (G *ᵥ w) ⬝ᵥ star v = v ⬝ᵥ (G *ᵥ w)
    rw [star_trivial, dotProduct_comm]
  let T : Jb ℝ (fun _ : Fin 2 => ι → ℝ) ℝ :=
    { toFun := fun z => z 0 ⬝ᵥ (A *ᵥ z 1)
      map_update_add' := by
        intro _ z i a b
        fin_cases i <;> simp [add_dotProduct, mulVec_add, dotProduct_add]
      map_update_smul' := by
        intro _ z i r a
        fin_cases i <;> simp [smul_dotProduct, mulVec_smul, dotProduct_smul] }
  let b := Pi.basisFun ℝ ι
  let c := stdOrthonormalBasis ℝ (ι → ℝ)
  have acN : (Matrix.of (fun i j => inner ℝ (b i) (b j))) = G := by
    ext i j
    simp [b, hin, Pi.basisFun_apply, single_dotProduct]
  have hcoeff (a : Fin 2 → ι) : T (fun r => b (a r)) = A (a 0) (a 1) := by
    simp [T, b, Pi.basisFun_apply, single_dotProduct]
  have io4 := PoincareMT.e9h T T b c
  rw [acN] at io4
  simp_rw [hcoeff] at io4
  have hnorm (v : ι → ℝ) :
      @norm (ι → ℝ) (G.toNormedAddCommGroup hG).toNorm v =
        Real.sqrt (v ⬝ᵥ (G *ᵥ v)) := by
    change Real.sqrt ((G *ᵥ v) ⬝ᵥ star v) = Real.sqrt (v ⬝ᵥ (G *ᵥ v))
    rw [star_trivial, dotProduct_comm]
  have hbound := PoincareMT.fFe
    T c ![x, y]
  simp_rw [pow_two] at hbound
  rw [io4] at hbound
  simpa only [T, MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Fin.prod_univ_two, hnorm, mul_assoc] using hbound
end Matrix
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.ahq
theorem yKt
    {X : Type u} [Qc X]
    [Qe (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : r6 3 X 2) (k : ℕ) (x : X) :
    (g.acp (fun y v => B y v - g.inner y (v 0) (v 1)) x) ^ 2 ≤
      aYV g D B k x := by
  unfold aYV
  have h := Finset.single_le_sum (s := Finset.range (k + 1)) (a := 0)
    (f := fun j => (g.acp (D.aaC
      (fun y v => B y v - g.inner y (v 0) (v 1)) j) x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  exact h
theorem yKu
    {X : Type u} [Qc X]
    [Qe (Qa ℝ (Fin 3)) X] [Qf (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (D : aO g)
    (B : r6 3 X 2) (k : ℕ) (x : X)
    {eta : ℝ} (jh : 0 < eta)
    (h : aYV g D B k x < eta ^ 2) :
    g.acp (fun y v => B y v - g.inner y (v 0) (v 1)) x < eta := by
  have hsq := (yKt g D B k x).trans_lt h
  nlinarith
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {h eta : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem p7i (C : azy g₀ S g tip h eta)
    {p : cZ} (hp : p ∈ g₀.metric.ball 0 eta⁻¹)
    (v w : Qb (𝓡 3) p) :
    |h⁻¹ ^ 2 * g.inner (C.map p)
        (mfderiv (𝓡 3) (𝓡 3) C.map p v) (mfderiv (𝓡 3) (𝓡 3) C.map p w) -
      g₀.metric.inner p v w| ≤
      eta * g₀.metric.cV p v * g₀.metric.cV p w := by
  let B : r6 3 cZ 2 :=
    fun x z => h⁻¹ ^ 2 * dcU g C.map x z
  let T : r6 3 cZ 2 :=
    fun x z => B x z - g₀.metric.inner x (z 0) (z 1)
  let A : Jb ℝ (fun _ : Fin 2 => Qb (𝓡 3) p) ℝ :=
    { toFun := T p
      map_update_add' := by
        intro _ z i a b
        fin_cases i <;>
          simp [T, B, dcU, map_add, mul_add] <;> ring
      map_update_smul' := by
        intro _ z i r a
        fin_cases i <;>
          simp [T, B, dcU, map_smul, smul_eq_mul] <;> ring }
  obtain ⟨b, hb, hbound⟩ := C.aX1
  have hnorm : g₀.metric.acp T p < eta :=
    yKu g₀.metric g₀.connection B
      ⌊eta⁻¹⌋₊ p C.aIP ((hbound p hp).trans_lt hb)
  have heval := bSa g₀.metric T p A
    (fun _ => rfl) ![v, w]
  have hv : 0 ≤ g₀.metric.cV p v := Real.sqrt_nonneg _
  have hw : 0 ≤ g₀.metric.cV p w := Real.sqrt_nonneg _
  calc
    _ ≤ g₀.metric.acp T p *
        (g₀.metric.cV p v * g₀.metric.cV p w) := by
      simpa only [T, B, dcU, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using heval
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hnorm.le (mul_nonneg hv hw)]
set_option backward.isDefEq.respectTransparency false in
theorem yKv (C : azy g₀ S g tip h eta)
    {p : cZ} (hp : p ∈ g₀.metric.ball 0 eta⁻¹)
    (v : Qb (𝓡 3) p) :
    (1 - eta) * g₀.metric.inner p v v ≤
      h⁻¹ ^ 2 * g.inner (C.map p)
        (mfderiv (𝓡 3) (𝓡 3) C.map p v) (mfderiv (𝓡 3) (𝓡 3) C.map p v) ∧
      h⁻¹ ^ 2 * g.inner (C.map p)
        (mfderiv (𝓡 3) (𝓡 3) C.map p v) (mfderiv (𝓡 3) (𝓡 3) C.map p v) ≤
        (1 + eta) * g₀.metric.inner p v v := by
  have hnonneg : 0 ≤ g₀.metric.inner p v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g₀.metric.pos p v hv).le
  have he := p7i C hp v v
  have hnorm : g₀.metric.cV p v * g₀.metric.cV p v =
      g₀.metric.inner p v v := by
    exact (pow_two _).symm.trans (Real.sq_sqrt hnonneg)
  rw [mul_assoc, hnorm] at he
  have he' := abs_le.mp he
  constructor <;> nlinarith
set_option backward.isDefEq.respectTransparency false in
theorem yKq (C : azy g₀ S g tip h eta)
    (jh : eta < 1) {p : cZ} (hp : p ∈ g₀.metric.ball 0 eta⁻¹) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) C.map p) := by
  apply (mfderiv (𝓡 3) (𝓡 3) C.map p).toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hzero : mfderiv (𝓡 3) (𝓡 3) C.map p v = 0 := hv
  have he := (yKv C hp v).1
  rw [hzero, map_zero, mul_zero] at he
  have hnorm : g₀.metric.inner p v v ≤ 0 := by nlinarith
  have hv0 : v = 0 := by
    by_contra hne
    have hpos : 0 < g₀.metric.inner p v v := g₀.metric.pos p v hne
    exact (not_lt_of_ge hnorm) hpos
  simpa only [hv0] using (Submodule.zero_mem (⊥ : Submodule ℝ (TangentSpace (𝓡 3) p)))
end PoincareMT.ahq
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] {Y : Type*} [Qi Y] [Ql ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem me5 (g : RiemannianMetric n M)
    (e : Qj (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Y)
    (hL : ∀ v, ‖L v‖ = g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v))
    {r : ℝ≥0} (hr : (1 : ℝ) < r) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qr (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      Qz r (e ∘ L.symm) (L '' V) ∧
      Qz r (L ∘ e.symm) (e '' V) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have cAc := meM g
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (heD.mfderiv_bijective hx) hr
  obtain ⟨W, hWsub, amu, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) cAc)
  have cu3 : W ⊆ e.source := fun y hy ↦ (hWsub hy).1
  have c9I : ∀ y ∈ W, ∀ v,
      ‖L v‖ / (r : ℝ) ≤ g.cV (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) ∧
      g.cV (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) ≤ r * ‖L v‖ := by
    intro y hy v
    simpa only [hL] using (hWsub hy).2 v
  have me6 : IsOpen (e '' W) := e.isOpen_image_of_subset_source amu cu3
  have f0T : e '' W ⊆ e.target := image_mono cu3 |>.trans e.image_source_subset
  obtain ⟨ε, hε, b4e⟩ := EMetric.mem_nhds_iff.mp
    (me6.mem_nhds (mem_image_of_mem e hxW))
  obtain ⟨a, ha, haε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (3 : ℝ≥0∞)) (by norm_num) hε.ne'
  have me7 : (a : ℝ≥0∞) + a + a < ε := by
    convert haε using 1
    ring
  have hball : ∀ q, g.edist (e x) q < (a : ℝ≥0∞) + a + a → q ∈ e '' W := by
    intro q hq
    apply b4e
    change edist q (e x) < ε
    rw [edist_comm]
    exact hq.trans me7
  obtain ⟨b, hb, dyT⟩ := Metric.mem_nhds_iff.mp
    ((L.toHomeomorph.isOpenMap W amu).mem_nhds (mem_image_of_mem L hxW))
  change Metric.ball (L x) b ⊆ L '' W at dyT
  have f0U : MapsTo L.symm (Metric.ball (L x) b) W := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := dyT hy
    simpa only [L.symm_apply_apply] using hz
  have yI : Qz r (e ∘ L.symm) (Metric.ball (L x) b) := by
    intro y hy z hz
    apply me1 g
      (convex_ball _ _) Metric.isOpen_ball
      (he.comp L.symm.toContinuousLinearMap.contMDiff.contMDiffOn
        (fun w hw ↦ cu3 (f0U hw))) ?_ hy hz
    intro w hw v
    exact meO g L
      (heD.mdifferentiableAt (cu3 (f0U hw)))
      (fun u ↦ (c9I _ (f0U hw) u).2) v
  have dcX : Qq (L ∘ e.symm) (e '' W) :=
    L.continuous.comp_continuousOn (e.symm.continuousOn.mono f0T)
  have ikh : ∀ q ∈ e '' W,
      Qh (𝓡 n) 𝓘(ℝ, Y) (L ∘ e.symm) q := fun q hq ↦
    L.differentiableAt.mdifferentiableAt.comp q
      (heD.mdifferentiableAt_symm (f0T hq))
  have eS2 : ∀ q ∈ e '' W, ∀ v : Qb (𝓡 n) q,
      ‖mvfderiv (𝓡 n) (L ∘ e.symm) q v‖ ≤ r * g.cV q v := by
    intro q hq v
    have hqW : e.symm q ∈ W := by
      obtain ⟨y, hy, rfl⟩ := hq
      simpa only [e.left_inv (cu3 hy)] using hy
    exact meP g L e heD (f0T hq)
      (zero_lt_one.trans hr) (fun u ↦ (c9I _ hqW u).1) v
  let V := (W ∩ L ⁻¹' Metric.ball (L x) b) ∩
    (e.source ∩ e ⁻¹' Metric.eball (e x) (a : ℝ≥0∞))
  have hVopen : IsOpen V :=
    (amu.inter (Metric.isOpen_ball.preimage L.continuous)).inter
      (e.isOpen_inter_preimage Metric.isOpen_eball)
  have hxV : x ∈ V := by
    refine ⟨⟨hxW, Metric.mem_ball_self hb⟩, hx, ?_⟩
    exact Metric.mem_eball_self (by exact_mod_cast ha)
  refine ⟨V, hVopen, hxV, fun y hy ↦ hy.2.1, yI.mono ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hz.1.2
  intro q hq q' hq'
  apply edist_le_mul_riemannianEDist_of_vector_differential g dcX ikh
    eS2 hball
  · obtain ⟨y, hy, rfl⟩ := hq
    change edist (e x) (e y) < (a : ℝ≥0∞)
    simpa only [edist_comm] using
      (show edist (e y) (e x) < (a : ℝ≥0∞) from hy.2.2)
  · obtain ⟨y, hy, rfl⟩ := hq'
    change edist (e x) (e y) < (a : ℝ≥0∞)
    simpa only [edist_comm] using
      (show edist (e y) (e x) < (a : ℝ≥0∞) from hy.2.2)
end PoincareMT.ahq.Measure
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem j0x (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {y : Qa ℝ (Fin n)}
    (hD : (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible) :
    ∃ C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∀ v, mfderiv (𝓡 n) (𝓡 n) f y (C v) = apY g (f y) v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨L, hL⟩ := hD
  refine ⟨(apY g (f y)).toContinuousLinearEquiv.trans L.symm, ?_⟩
  intro v
  rw [← hL]
  exact L.apply_symm_apply _
end PoincareMT.ahq.Measure
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem gLm (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (C : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n)) :
    Real.sqrt (Matrix.det (fun i j : Fin n ↦ axQ g f x
      (C (EuclideanSpace.basisFun (Fin n) ℝ i))
      (C (EuclideanSpace.basisFun (Fin n) ℝ j)))) =
        asc g f x * C.normDet := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D : Qa ℝ (Fin n) →ₗ[ℝ] Qb (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  have hs := (D.comp C).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hs
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ (D.comp C)
      (EuclideanSpace.basisFun (Fin n) ℝ i))).det = _
  rw [← hs, Real.sqrt_sq (D.comp C).normDet_nonneg,
    LinearMap.normDet_comp_of_finrank_eq C D rfl,
    fpB]
theorem iCT
    (C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)) :
    0 < C.toLinearMap.normDet := by
  refine lt_of_le_of_ne C.toLinearMap.normDet_nonneg ?_
  exact Ne.symm (fun h ↦ LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr C.injective))
end PoincareMT.ahq.Measure
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qn M] [Qy M]
set_option backward.isDefEq.respectTransparency false in
theorem yKB
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {A : Set (Qa ℝ (Fin n))}
    (hf : MDifferentiableOn (𝓡 n) (𝓡 n) f A) (hA : volume A = 0) :
    m7 g (f '' A) = 0 := by
  apply measure_null_of_locally_null
  intro q _hq
  obtain ⟨r, hr, _hrtarget, C, lC⟩ := ahq.Measure.foV g q
  let e := extChartAt (𝓡 n) q
  let U := Metric.ball (e q) r
  let V := e.source ∩ e ⁻¹' U
  have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) q)
    ((continuousAt_extChartAt (I := 𝓡 n) q).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  let B := A ∩ f ⁻¹' V
  have jU : DifferentiableOn ℝ (e ∘ f) B := by
    intro x hx
    have he : Qh (𝓡 n) (𝓡 n) e (f x) :=
      mdifferentiableAt_extChartAt (by
        simpa only [← extChartAt_source (𝓡 n)] using hx.2.1)
    exact (he.comp_mdifferentiableWithinAt x
      ((hf x hx.1).mono inter_subset_left)).differentiableWithinAt
  have aag : volume ((e ∘ f) '' B) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume jU
      (measure_mono_null inter_subset_left hA)
  have himage : m7 g (e.symm '' ((e ∘ f) '' B)) = 0 :=
    ahq.Measure.f0e g
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2) aag lC
  refine ⟨V ∩ f '' A,
    inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  apply measure_mono_null _ himage
  rintro y ⟨hyV, x, hx, rfl⟩
  exact ⟨e (f x), ⟨x, ⟨hx, hyV⟩, rfl⟩, e.left_inv hyV.1⟩
end PoincareMT.ahq
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private def trU
    {n : ℕ}
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qv ℝ ∞ B)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (jG : ∀ x v, ‖v‖ ^ 2 / 4 ≤ B x v v) :
    RiemannianMetric n (Qa ℝ (Fin n)) where
  inner := B
  symm := hsymm
  pos x v hv := lt_of_lt_of_le (by positivity) (jG x v)
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : Qa ℝ (Fin n) | B x v v < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ (Qa ℝ (Fin n)) 2).subset
    intro v hv
    change B x v v < 1 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [jG x v, norm_nonneg v]
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_section]
    convert! hB.contDiffAt.contMDiffAt using 1
    ext y v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
theorem oaA
    {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Jc ℝ ∞ B (Metric.ball 0 R))
    (hsymm : ∀ x ∈ Metric.ball 0 R, ∀ v w, B x v w = B x w v)
    (hbound : ∀ x ∈ Metric.ball 0 R, ∀ v,
      ‖v‖ ^ 2 / 4 ≤ B x v v ∧ B x v v ≤ 9 * ‖v‖ ^ 2 / 4)
    (afr : ∀ x ∈ Metric.ball 0 R, ∀ v, B x x v = inner ℝ x v) :
    ∃ G : RiemannianMetric n (Qa ℝ (Fin n)),
      (∀ x ∈ Metric.closedBall 0 r, G.jd =ᶠ[𝓝 x] B) ∧
      (∀ x v : Qa ℝ (Fin n), ‖v‖ / 2 ≤ G.cV x v ∧
        G.cV x v ≤ 3 * ‖v‖ / 2) ∧
      (∀ x v, G.inner x x v = inner ℝ x v) ∧
      ∀ x, R ≤ ‖x‖ → G.jd x = innerSL ℝ := by
  let f : ContDiffBump (0 : Qa ℝ (Fin n)) :=
    ⟨(r + R) / 2, (r + 3 * R) / 4, by linarith, by linarith⟩
  have hf : tsupport f ⊆ Metric.ball 0 R := by
    rw [f.tsupport_eq]
    intro x hx
    have hx' : ‖x‖ ≤ (r + 3 * R) / 4 := by simpa [f] using hx
    simpa only [Metric.mem_ball, dist_zero_right] using
      hx'.trans_lt (by linarith : (r + 3 * R) / 4 < R)
  let δ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let C : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ :=
    fun x => f x • B x + (1 - f x) • δ
  have hCa (x v w : Qa ℝ (Fin n)) :
      C x v w = f x * B x v w + (1 - f x) * inner ℝ v w := rfl
  have hC : Qv ℝ ∞ C := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have fO : Qw ℝ ∞ (fun y => f y • B y) x := by
      by_cases hx : x ∈ tsupport f
      · exact f.contDiffAt.smul ((hB x (hf hx)).contDiffAt
          (Metric.isOpen_ball.mem_nhds (hf hx)))
      · apply (contDiffAt_const (c := (0 : Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ] ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
    exact fO.add ((contDiffAt_const.sub f.contDiffAt).smul contDiffAt_const)
  have hCs : ∀ x v w, C x v w = C x w v := by
    intro x v w
    rw [hCa, hCa]
    by_cases hx : f x = 0
    · simp [hx, real_inner_comm]
    · have hxR := hf (subset_tsupport f (Function.mem_support.mpr hx))
      rw [hsymm x hxR v w, real_inner_comm v w]
  have hCb (x v : Qa ℝ (Fin n)) :
      ‖v‖ ^ 2 / 4 ≤ C x v v ∧ C x v v ≤ 9 * ‖v‖ ^ 2 / 4 := by
    rw [hCa, real_inner_self_eq_norm_sq]
    have hf0 : 0 ≤ f x := f.nonneg
    have hf1 : f x ≤ 1 := f.le_one
    by_cases hx : f x = 0
    · simp only [hx, zero_mul, sub_zero, one_mul]
      constructor <;> nlinarith [sq_nonneg ‖v‖]
    · have hxR := hf (subset_tsupport f (Function.mem_support.mpr hx))
      have hl := mul_le_mul_of_nonneg_left (hbound x hxR v).1 hf0
      have hu := mul_le_mul_of_nonneg_left (hbound x hxR v).2 hf0
      have hs := mul_nonneg (sub_nonneg.mpr hf1) (sq_nonneg ‖v‖)
      constructor <;> nlinarith
  let G := trU C hC hCs (fun x v => (hCb x v).1)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxf : x ∈ Metric.ball 0 f.rIn := by
      have hx' : ‖x‖ ≤ r := by simpa using hx
      change dist x 0 < (r + R) / 2
      rw [dist_zero_right]
      linarith
    filter_upwards [f.eventuallyEq_one_of_mem_ball hxf] with y hy
    change C y = B y
    simp only [C, show f y = 1 from hy, one_smul, sub_self, zero_smul, add_zero]
  · intro x v
    change ‖v‖ / 2 ≤ Real.sqrt (C x v v) ∧ Real.sqrt (C x v v) ≤ 3 * ‖v‖ / 2
    have afR := hCb x v
    have hC0 : 0 ≤ C x v v := (by positivity : 0 ≤ ‖v‖ ^ 2 / 4).trans afR.1
    have hs := Real.sq_sqrt hC0
    constructor <;> nlinarith [Real.sqrt_nonneg (C x v v), norm_nonneg v]
  · intro x v
    change C x x v = inner ℝ x v
    rw [hCa]
    by_cases hx : f x = 0
    · simp [hx]
    · have hxR := hf (subset_tsupport f (Function.mem_support.mpr hx))
      rw [afr x hxR v]
      ring
  · intro x hx
    have hfx : f x = 0 := f.zero_of_le_dist (by
      change (r + 3 * R) / 4 ≤ dist x 0
      rw [dist_zero_right]
      linarith)
    change C x = innerSL ℝ
    simp only [C, hfx, zero_smul, zero_add, sub_zero, one_smul]
    rfl
theorem trV
    {n : ℕ} {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hbound : ∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ∧
        g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ 3 * ‖v‖ / 2)
    (afr : ∀ x ∈ Metric.ball 0 R, ∀ v,
      g.c7 e x x v = inner ℝ x v) :
    ∃ G : RiemannianMetric n (Qa ℝ (Fin n)),
      (∀ x ∈ Metric.closedBall 0 r,
        G.jd =ᶠ[𝓝 x] g.c7 e) ∧
      (∀ x v : Qa ℝ (Fin n), ‖v‖ / 2 ≤ G.cV x v ∧
        G.cV x v ≤ 3 * ‖v‖ / 2) ∧
      (∀ x v, G.inner x x v = inner ℝ x v) ∧
      ∀ x, R ≤ ‖x‖ → G.jd x = innerSL ℝ := by
  apply oaA hr hrR (g.c7 e)
  · intro x hx
    exact (g.aii
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx))).contDiffWithinAt
  · intro x _ v w
    exact g.symm (e x) _ _
  · intro x hx v
    let w := mfderiv (𝓡 n) (𝓡 n) e x v
    have hnonneg : 0 ≤ g.inner (e x) w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (g.pos (e x) w hw).le
    have aek : g.cV (e x) w ^ 2 = g.inner (e x) w w :=
      Real.sq_sqrt hnonneg
    have hb := hbound x hx v
    change ‖v‖ ^ 2 / 4 ≤ g.inner (e x) w w ∧
      g.inner (e x) w w ≤ 9 * ‖v‖ ^ 2 / 4
    change ‖v‖ / 2 ≤ g.cV (e x) w ∧
      g.cV (e x) w ≤ 3 * ‖v‖ / 2 at hb
    constructor <;> nlinarith [Real.sqrt_nonneg (g.inner (e x) w w), norm_nonneg v]
  · exact afr
end PoincareMT.RiemannianMetric
end
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField TopologicalSpace
namespace PoincareMT.RiemannianMetric
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
variable {n : ℕ} (U : Opens (E n))
private lemma chart_eq (x y : U) : chartAt (E n) x = chartAt (E n) y := by
  simp [Opens.chartAt_eq]
private lemma jkH (x y : U) :
    (trivializationAt (E n) (Qb (𝓡 n)) x).symmL ℝ y =
      ContinuousLinearMap.id ℝ (E n) := by
  have hy : y ∈ (chartAt (E n) x).source := by
    rw [chart_eq U x y]
    exact mem_chart_source _ y
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  have lC : achart (E n) x = achart (E n) y := Subtype.ext (chart_eq U x y)
  rw [lC]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore (𝓡 n) U).coordChange_self
    (achart (E n) y) y (mem_chart_source _ y) v
private lemma kPW (x y : U) (v : Qb (𝓡 n) y) :
    (trivializationAt (E n) (Qb (𝓡 n)) x) ⟨y, v⟩ = ⟨y, v⟩ := by
  have hy : y ∈ (trivializationAt (E n) (Qb (𝓡 n)) x).baseSet := by
    simp [Opens.chartAt_eq]
  have h := (trivializationAt (E n) (Qb (𝓡 n)) x).apply_mk_symm hy v
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hy, jkH] at h
  exact h
private lemma hm4
    (Y : (x : U) → Qb (𝓡 n) x) (x : U) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x ↔
      Qh (𝓡 n) (𝓡 n) (fun y => Y y) x := by
  rw [mdifferentiableAt_totalSpace]
  simp only [kPW]
  exact and_iff_right mdifferentiableAt_id
private lemma s5y
    (Y : (x : U) → Qb (𝓡 n) x) (x : U) :
    Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) x ↔
      Qg (𝓡 n) (𝓡 n) ∞ (fun y => Y y) x := by
  rw [Bundle.contMDiffAt_section]
  simp only [kPW]
private lemma s5z (x y : U)
    (B : E n →L[ℝ] E n →L[ℝ] ℝ) :
    ContinuousLinearMap.inCoordinates (E n) (Qb (𝓡 n))
      (E n →L[ℝ] ℝ) (fun z : U => Qb (𝓡 n) z →L[ℝ] ℝ)
      x y x y B = B := by
  have hy : y ∈ (trivializationAt (E n →L[ℝ] ℝ)
      (fun z : U => Qb (𝓡 n) z →L[ℝ] ℝ) x).baseSet := by
    simp [Opens.chartAt_eq]
  ext v w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, jkH]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
  simp +instances [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    jkH]
  rfl
private lemma n1W (g : RiemannianMetric n U) (x : U) :
    Qg (𝓡 n) 𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] ℝ) ∞
      (show U → E n →L[ℝ] E n →L[ℝ] ℝ from g.inner) x := by
  have h := g.contMDiff x
  rw [Bundle.contMDiffAt_section] at h
  simpa only [hom_trivializationAt_apply, s5z] using h
private lemma s5A
    {F : Type*} [Qi F] [Ql ℝ F]
    (f : U → F) (A : U → E n →L[ℝ] F) (x y : U) :
    inTangentCoordinates (𝓡 n) 𝓘(ℝ, F) id f A x y = A y := by
  rw [inTangentCoordinates_eq]
  · have lC : achart (E n) x = achart (E n) y := Subtype.ext (chart_eq U x y)
    simp only [id_eq, lC]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [(tangentBundleCore (𝓡 n) U).coordChange_self
      (achart (E n) y) y (mem_chart_source _ y)]
    simp +instances
  · simp [Opens.chartAt_eq]
  · simp
private lemma n1X
    {F : Type*} [Qi F] [Ql ℝ F]
    {f : U → F} {x : U} (hf : Qg (𝓡 n) 𝓘(ℝ, F) ∞ f x) :
    Qg (𝓡 n) 𝓘(ℝ, E n →L[ℝ] F) ∞
      (show U → E n →L[ℝ] F from mvfderiv (𝓡 n) f) x := by
  have h := hf.mfderiv_const (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)
  convert! h using 1
  funext y
  exact (s5A U f _ x y).symm
private noncomputable def eJG
    (B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :
    E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ :=
  let flipL := (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toContinuousLinearMap
  (2⁻¹ : ℝ) • (B + (flipL.comp B).flip - flipL.comp B.flip)
private theorem kPX
    (B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) (u v : E n) :
    eJG B u v = asL B u v := by
  ext w
  rfl
private theorem kPY : Qv ℝ ∞ (eJG (n := n)) := by
  unfold eJG
  have hf : Qv ℝ ∞ (fun B : E n →L[ℝ] E n →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) ℝ).toContinuousLinearMap.contDiff
  have hf' : Qv ℝ ∞
      (fun B : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n →L[ℝ] ℝ)).toContinuousLinearMap.contDiff
  fun_prop
private def coefficients (g : RiemannianMetric n U) :
    U → E n →L[ℝ] E n →L[ℝ] ℝ := g.inner
private noncomputable def eoy (g : RiemannianMetric n U) :
    U → E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ :=
  mvfderiv (𝓡 n) (coefficients U g)
private noncomputable def bgU (g : RiemannianMetric n U) (x : U) :
    E n →L[ℝ] E n →L[ℝ] E n :=
  (ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℝ) (E n)
    (coefficients U g x).inverse).comp (eJG (eoy U g x))
private theorem kPZ (g : RiemannianMetric n U) (x : U) (u v : E n) :
    bgU U g x u v = (coefficients U g x).inverse
      (asL (eoy U g x) u v) := by
  simp only [bgU, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, kPX]
private theorem s5B (g : RiemannianMetric n U) (x : U) :
    Qg (𝓡 n) 𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] E n) ∞
      (bgU U g) x := by
  have hG := n1W U g x
  have hginv : (coefficients U g x).IsInvertible := by
    convert! g.akx x
  have hi : Qg (𝓡 n) 𝓘(ℝ, (E n →L[ℝ] ℝ) →L[ℝ] E n) ∞
      (fun y => (coefficients U g y).inverse) x :=
    hginv.contDiffAt_map_inverse.contMDiffAt.comp x hG
  have hd := n1X U hG
  have hk := kPY.contMDiff.contMDiffAt.comp x hd
  unfold bgU
  exact (ContMDiffAt.clm_apply contMDiffAt_const hi).clm_comp hk
private theorem kP0 (g : RiemannianMetric n U)
    (x : U) (a b c : E n) :
    mvfderiv (𝓡 n) (fun y => g.inner y a b) x c =
      eoy U g x c a b := by
  let L : (E n →L[ℝ] E n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) a)
  have hG : Qh (𝓡 n) 𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] ℝ)
      (coefficients U g) x :=
    (n1W U g x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x (L.differentiableAt.mdifferentiableAt) hG
  have hL : mfderiv 𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] ℝ) 𝓘(ℝ, ℝ)
      L (coefficients U g x) = L := by
    simpa only [mfderiv_eq_fderiv] using L.fderiv
  rw [hL] at h
  exact congrArg (fun A => A c) h
private theorem goO (g : RiemannianMetric n U)
    (x : U) (a b c : E n) :
    eoy U g x c a b = eoy U g x c b a := by
  rw [← kP0, ← kP0]
  congr 2
  ext y
  exact g.symm y a b
private theorem eJH (g : RiemannianMetric n U)
    (x : U) (u v w : E n) :
    g.inner x (bgU U g x u v) w =
      (2⁻¹ : ℝ) * (eoy U g x u v w +
        eoy U g x v w u - eoy U g x w u v) := by
  rw [kPZ]
  have hginv : (coefficients U g x).IsInvertible := by
    convert! g.akx x
  have hi := hginv.self_apply_inverse
    (asL (eoy U g x) u v)
  have h := congrArg (fun L => L w) hi
  simp only [asL, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul] at h
  exact h
private theorem kP1 (g : RiemannianMetric n U)
    (x : U) (u v : E n) :
    bgU U g x u v = bgU U g x v u := by
  have hginv : (coefficients U g x).IsInvertible := by
    convert! g.akx x
  apply hginv.injective
  ext w
  change g.inner x (bgU U g x u v) w = g.inner x (bgU U g x v u) w
  rw [eJH, eJH]
  rw [goO U g x v w u,
    goO U g x w u v, goO U g x u v w]
  ring
private theorem kP2 (g : RiemannianMetric n U)
    (x : U) (u v w : E n) :
    g.inner x (bgU U g x u v) w + g.inner x v (bgU U g x u w) =
      eoy U g x u v w := by
  rw [g.symm x v, eJH, eJH]
  rw [goO U g x w v u,
    goO U g x v u w, goO U g x u w v]
  ring
private noncomputable def eoz {F : Type*}
    [Qi F] [Ql ℝ F] (Y : U → F) : U → E n →L[ℝ] F :=
  mvfderiv (𝓡 n) Y
private noncomputable def dNz (g : RiemannianMetric n U) :
    CovariantDerivative (𝓡 n) (E n) (Qb (𝓡 n) : U → Type _) where
  toFun Y x := eoz U Y x + (bgU U g x).flip (Y x)
  isCovariantDerivativeOnUniv := {
    add := by
      intro Y Z x hY hZ hx
      have hY' := (hm4 U Y x).mp hY
      have hZ' := (hm4 U Z x).mp hZ
      change eoz U (Y + Z) x + (bgU U g x).flip (Y x + Z x) =
        (eoz U Y x + (bgU U g x).flip (Y x)) +
        (eoz U Z x + (bgU U g x).flip (Z x))
      unfold eoz
      simp only [mvfderiv_add hY' hZ', map_add]
      abel
    leibniz := by
      intro Y f x hY hf hx
      have hY' := (hm4 U Y x).mp hY
      let S : U → E n := Y
      change eoz U (f • S) x + (bgU U g x).flip (f x • S x) =
        f x • (eoz U S x + (bgU U g x).flip (S x)) +
          (eoz U f x).smulRight (S x)
      unfold eoz
      rw [mvfderiv_smul hf hY', map_smul, smul_add]
      abel }
private theorem jkI (g : RiemannianMetric n U)
    (x : U) (u v : E n) :
    dNz U g (fun _ : U => v) x u = bgU U g x u v := by
  simp [dNz, eoz, mvfderiv_const]
  rfl
private theorem s5C (x : U) :
    mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → E n) x =
      ContinuousLinearMap.id ℝ (E n) := by
  have hc : (extChartAt (𝓡 n) x : U → E n) = Subtype.val := by
    ext y
    simp [extChartAt, Opens.chartAt_eq]
  rw [← hc]
  exact mfderiv_extChartAt_self
private theorem s5D (x : U) (u v : E n) :
    mlieBracket (𝓡 n) (fun _ : U => u) (fun _ : U => v) x = 0 := by
  have hp (w : E n) : mpullback (𝓡 n) (𝓡 n) (Subtype.val : U → E n)
      (fun _ : E n => w) = fun _ : U => w := by
    funext y
    simp only [mpullback, s5C]
    change (ContinuousLinearMap.id ℝ (E n)).inverse w = w
    rw [ContinuousLinearMap.inverse_id]
    rfl
  have hd (w : E n) : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y : E n => TotalSpace.mk' (E n) y (E := Qb (𝓡 n)) w) x.val := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id, by simpa using
      (mdifferentiableAt_const       (I := 𝓡 n) (I' := 𝓡 n) (c := w) (x := x.val))⟩
  have h := mpullback_mlieBracket (hd u) (hd v)
    (contMDiff_subtype_val (I := 𝓡 n) (U := U) (n := ∞) x)
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  rw [hp u, hp v] at h
  rw [← h]
  have he : mlieBracket (𝓡 n) (fun _ : E n => u) (fun _ : E n => v) = 0 := by
    funext z
    simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
      lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
    simp +instances
  rw [he]
  simp [mpullback]
private theorem s5E (g : RiemannianMetric n U) :
    (dNz U g).torsion = 0 := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hd (w : E n) := (hm4 U (fun _ => w) x).mpr
    mdifferentiableAt_const
  have h := (dNz U g).torsion_apply (hd u) (hd v)
  change (dNz U g).torsion x u v = 0
  rw [h, jkI, jkI, kP1 U g x u v]
  simp [s5D]
private theorem s5F (g : RiemannianMetric n U) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
      ⟨g.toRiemannianMetric⟩
    (dNz U g).IsMetricCompatible := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold CovariantDerivative.IsMetricCompatible
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro u
  have hd (a : E n) := (hm4 U (fun _ => a) x).mpr
    mdifferentiableAt_const
  have h := (dNz U g).derivMetricTensor_apply (X := fun _ => u) x (hd v) (hd w)
  change (dNz U g).derivMetricTensor x v w u = 0
  rw [h]
  change (mvfderiv (𝓡 n) (fun y => g.inner y v w) x) u -
    g.inner x (dNz U g (fun _ => v) x u) w -
    g.inner x v (dNz U g (fun _ => w) x u) = 0
  rw [jkI, jkI, kP0]
  linarith [kP2 U g x u v w]
private theorem s5G (g : RiemannianMetric n U) :
    CovariantDerivative.ContMDiffCovariantDerivative (dNz U g) ∞ := by
  constructor
  constructor
  intro Y hY
  have hY' (x : U) : Qg (𝓡 n) (𝓡 n) ∞ (fun y => Y y) x :=
    (s5y U Y x).mp ((contMDiffOn_univ.mp hY) x)
  apply contMDiffOn_univ.mpr
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hd := n1X U (hY' x)
  have hc := s5B U g x
  have hf : Qm 𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] E n)
      𝓘(ℝ, E n →L[ℝ] E n →L[ℝ] E n) ∞
      (fun B : E n →L[ℝ] E n →L[ℝ] E n => B.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ (E n) (E n) (E n)).toContinuousLinearMap.contDiff.contMDiff
  have hh := hd.add ((hf.contMDiffAt.comp x hc).clm_apply (hY' x))
  convert! hh using 1
  funext y
  apply ContinuousLinearMap.ext
  intro u
  have hy : y ∈ (trivializationAt (E n) (Qb (𝓡 n)) x).baseSet := by
    simp [Opens.chartAt_eq]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    jkH]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
  rw [kPW]
  rfl
noncomputable def fFD (g : RiemannianMetric n U) :
    aO g where
  connection := dNz U g
  smooth := s5G U g
  aTg := s5E U g
  a7t := s5F U g
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
universe u v
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
  {f : M → N} {x : M}
private lemma s5H
    {A B : (y : N) → Qb (𝓡 n) y} {z : N}
    (hA : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) z)
    (hB : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% B) z) :
    Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ h.inner y (A y) (B y)) z := by
  have hA' := ((h.contMDiff z).mdifferentiableAt (by simp)).clm_bundle_apply hA
  have hAB := hA'.clm_bundle_apply hB
  simpa using (mdifferentiableAt_totalSpace (𝓡 n) _).mp hAB |>.2
private lemma n1Y
    (hinv : (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible)
    (d7 : ∀ a b : Qb (𝓡 n) x,
      g.inner x a b = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x a) (mfderiv (𝓡 n) (𝓡 n) f x b))
    (A B : (y : N) → Qb (𝓡 n) y) :
    g.inner x (mpullback (𝓡 n) (𝓡 n) f A x) (mpullback (𝓡 n) (𝓡 n) f B x) =
      h.inner (f x) (A (f x)) (B (f x)) := by
  rw [d7]
  simp only [mpullback, hinv.self_apply_inverse]
private lemma s5I
    (hf : Qh (𝓡 n) (𝓡 n) f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    {A B : (y : N) → Qb (𝓡 n) y}
    (hA : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) (f x))
    (hB : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% B) (f x))
    (C : (y : N) → Qb (𝓡 n) y) :
    mvfderiv (𝓡 n) (fun y ↦ g.inner y
        (mpullback (𝓡 n) (𝓡 n) f A y) (mpullback (𝓡 n) (𝓡 n) f B y)) x
        (mpullback (𝓡 n) (𝓡 n) f C x) =
      mvfderiv (𝓡 n) (fun y ↦ h.inner y (A y) (B y)) (f x) (C (f x)) := by
  have heq : (fun y ↦ g.inner y (mpullback (𝓡 n) (𝓡 n) f A y)
      (mpullback (𝓡 n) (𝓡 n) f B y)) =ᶠ[𝓝 x]
      (fun y ↦ h.inner (f y) (A (f y)) (B (f y))) := by
    filter_upwards [hinv, d7] with y hi hm
    exact n1Y hi hm A B
  have hd := heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))
  change mvfderiv (𝓡 n) (fun y ↦ g.inner y
      (mpullback (𝓡 n) (𝓡 n) f A y) (mpullback (𝓡 n) (𝓡 n) f B y)) x =
    mvfderiv (𝓡 n) ((fun y ↦ h.inner y (A y) (B y)) ∘ f) x at hd
  rw [hd, mvfderiv_comp x (s5H (h := h) hA hB) hf]
  simp only [ContinuousLinearMap.comp_apply, mpullback,
    hinv.self_of_nhds.self_apply_inverse]
theorem nQb
    (D : aO g) (D' : aO h)
    (hf : Qg (𝓡 n) (𝓡 n) 2 f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    {Y : (y : N) → Qb (𝓡 n) y}
    (hY : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) (f x))
    (v : Qb (𝓡 n) x) :
    D.connection (mpullback (𝓡 n) (𝓡 n) f Y) x v =
      (mfderiv (𝓡 n) (𝓡 n) f x).inverse
        (D'.connection Y (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)) := by
  have : Qf (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qf (𝓡 n) 2 M)
  have : Qf (𝓡 n) (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qf (𝓡 n) 2 N)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change g.inner x _ w = g.inner x _ w
  let X := FiberBundle.extend (Qa ℝ (Fin n))
    (mfderiv (𝓡 n) (𝓡 n) f x v)
  let Z := FiberBundle.extend (Qa ℝ (Fin n))
    (mfderiv (𝓡 n) (𝓡 n) f x w)
  have hX := FiberBundle.mdifferentiableAt_extend (𝓡 n)
    (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x v)
  have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n)
    (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x w)
  have hi := hinv.self_of_nhds
  have hpX := hX.mpullback_vectorField hf hi le_rfl
  have hpY := hY.mpullback_vectorField hf hi le_rfl
  have hpZ := hZ.mpullback_vectorField hf hi le_rfl
  have hk := D.djU hpX hpY hpZ
  have hk' := D'.djU hX hY hZ
  have hv : mpullback (𝓡 n) (𝓡 n) f X x = v := by
    simp only [X, mpullback, FiberBundle.extend_apply_self, hi.inverse_apply_self]
  have hw : mpullback (𝓡 n) (𝓡 n) f Z x = w := by
    simp only [Z, mpullback, FiberBundle.extend_apply_self, hi.inverse_apply_self]
  have hd (A B C : (y : N) → Qb (𝓡 n) y)
      (hA : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) (f x))
      (hB : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% B) (f x)) :=
    s5I (g := g) (h := h)
      (hf.mdifferentiableAt (by simp)) hinv d7 hA hB C
  have hb (A B C : (y : N) → Qb (𝓡 n) y)
      (hA : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) (f x))
      (hB : Qh (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% B) (f x)) :
      g.inner x (mlieBracket (𝓡 n) (mpullback (𝓡 n) (𝓡 n) f A)
        (mpullback (𝓡 n) (𝓡 n) f B) x) (mpullback (𝓡 n) (𝓡 n) f C x) =
      h.inner (f x) (mlieBracket (𝓡 n) A B (f x)) (C (f x)) := by
    rw [← mpullback_mlieBracket hA hB hf (by simp only [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)]
    exact n1Y hi d7.self_of_nhds _ _
  rw [hd Y Z X hY hZ, hd Z X Y hZ hX, hd X Y Z hX hY,
    hb X Y Z hX hY, hb Y Z X hY hZ, hb Z X Y hZ hX] at hk
  have heq : g.inner x (D.connection (mpullback (𝓡 n) (𝓡 n) f Y) x v) w =
      h.inner (f x) (D'.connection Y (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))
        (mfderiv (𝓡 n) (𝓡 n) f x w) := by
    dsimp [X] at hv
    dsimp [Z] at hw
    simp only [aiR, hv, hw, X, Z,
      FiberBundle.extend_apply_self] at hk
    simp only [aiR, FiberBundle.extend_apply_self] at hk'
    linarith
  rw [heq, d7.self_of_nhds, hi.self_apply_inverse]
theorem bZP
    (D : aO g) (D' : aO h)
    (hf : Qg (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    {Y : (y : N) → Qb (𝓡 n) y}
    (hY : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) (f x))
    (v : Qb (𝓡 n) x) :
    D.connection (mpullback (𝓡 n) (𝓡 n) f Y) x v =
      (mfderiv (𝓡 n) (𝓡 n) f x).inverse
        (D'.connection Y (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)) :=
  D.nQb D'
    (hf.of_le (by norm_cast)) hinv d7 hY v
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT
variable {E : Type*} [Qi E] [Ql ℝ E]
private theorem dya
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : Qs ℝ B x) (u v w : E) :
    fderiv ℝ (fun y => B y u v) x w = fderiv ℝ B x w u v := by
  have h := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
    (hasFDerivAt_const v x)
  simpa using congrArg (fun L => L w) h.fderiv
private theorem kON
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qs ℝ B x) (hC : Qs ℝ C (f x))
    (hf : Qw ℝ ∞ f x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (a u v : E) :
    fderiv ℝ B x a u v =
      fderiv ℝ C (f x) (fderiv ℝ f x a) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        C (f x) (fderiv ℝ (fderiv ℝ f) x a u) (fderiv ℝ f x v) +
        C (f x) (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x a v) := by
  have hD := (hf.fderiv_right
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hc := hC.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have hd := (hc.clm_apply
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const u x))).clm_apply
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have heq : (fun y => B y u v) =ᶠ[𝓝 x]
      (fun y => C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) :=
    d7.mono fun y hy => hy u v
  rw [← dya hB u v a, heq.fderiv_eq]
  simpa [add_comm, add_left_comm, add_assoc] using congrArg (fun L => L a) hd.fderiv
private theorem nZw
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hinv : (B x).IsInvertible) (u v w : E) :
    B x (ajp B x u v) w =
      (2⁻¹ : ℝ) * (fderiv ℝ B x u v w + fderiv ℝ B x v w u -
        fderiv ℝ B x w u v) := by
  have h := congrArg (fun L : E →L[ℝ] ℝ => L w)
    (hinv.self_apply_inverse (asL (fderiv ℝ B x) u v))
  simpa [ajp, asL] using h
theorem nZx
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {x : E}
    (hB : Qs ℝ B x) (hC : Qs ℝ C (f x))
    (aVs : (B x).IsInvertible) (aHi : (C (f x)).IsInvertible)
    (bB9 : ∀ u v, C (f x) u v = C (f x) v u)
    (hf : Qw ℝ ∞ f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (d7 : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (u : E) :
    fderiv ℝ f x (ajp B x u u) =
      fderiv ℝ (fderiv ℝ f) x u u +
        ajp C (f x) (fderiv ℝ f x u) (fderiv ℝ f x u) := by
  apply aHi.injective
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  rw [← d7.self_of_nhds, nZw aVs]
  simp only [map_add, add_apply]
  rw [nZw aHi]
  rw [kON hB hC hf d7,
    kON hB hC hf d7,
    kON hB hC hf d7]
  have kJ := (hf.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    norm_cast)).eq u w
  rw [kJ]
  rw [bB9 (fderiv ℝ f x w), bB9 (fderiv ℝ f x u)]
  ring
theorem jfM
    {B C : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → E} {q w : ℝ → E} {t : ℝ}
    (hB : Qs ℝ B (q t)) (hC : Qs ℝ C (f (q t)))
    (aVs : (B (q t)).IsInvertible) (aHi : (C (f (q t))).IsInvertible)
    (bB9 : ∀ u v, C (f (q t)) u v = C (f (q t)) v u)
    (hf : Qw ℝ ∞ f (q t))
    (hsurj : Function.Surjective (fderiv ℝ f (q t)))
    (d7 : ∀ᶠ y in 𝓝 (q t), ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (hq : Qo q (w t) t)
    (hw : Qo w (-ajp B (q t) (w t) (w t)) t) :
    Qo (fun s => f (q s)) (fderiv ℝ f (q t) (w t)) t ∧
      Qo (fun s => fderiv ℝ f (q s) (w s))
        (-ajp C (f (q t)) (fderiv ℝ f (q t) (w t))
          (fderiv ℝ f (q t) (w t))) t := by
  refine ⟨(hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hq, ?_⟩
  have hD := (hf.fderiv_right
    (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hd := (hD.hasFDerivAt.comp_hasDerivAt t hq).clm_apply hw
  convert! hd using 1
  simp only [Function.comp_apply, map_neg]
  rw [nZx hB hC aVs aHi bB9 hf hsurj d7]
  abel
end PoincareMT
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
private theorem nZy (p r : M) {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hr : (extChartAt (𝓡 n) p).symm x ∈ (extChartAt (𝓡 n) r).source) :
    Qw ℝ ∞ (fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hr)).comp x
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx))
private theorem sZQ (g : RiemannianMetric n M) (p r : M)
    {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hr : (extChartAt (𝓡 n) p).symm x ∈ (extChartAt (𝓡 n) r).source)
    (u v : Qa ℝ (Fin n)) :
    g.c7 (extChartAt (𝓡 n) p).symm x u v =
      g.c7 (extChartAt (𝓡 n) r).symm
        (extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm x))
        (fderiv ℝ (fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)) x u)
        (fderiv ℝ (fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)) x v) := by
  let f := fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)
  have hp := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx)
  have hf := nZy p r hx hr
  have hfr := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) r).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) r).mem_nhds
      ((extChartAt (𝓡 n) r).map_source hr))
  have heq : ((extChartAt (𝓡 n) r).symm ∘ f) =ᶠ[𝓝 x]
      (extChartAt (𝓡 n) p).symm := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source r).mem_nhds hr)] with y hy
    exact (extChartAt (𝓡 n) r).left_inv hy
  have hderiv := mfderiv_comp x (hfr.mdifferentiableAt (by simp))
    (hf.differentiableAt (by simp)).mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at hderiv
  change g.inner ((extChartAt (𝓡 n) p).symm x)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x u)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x v) =
    g.inner ((extChartAt (𝓡 n) r).symm (f x))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) r).symm (f x) (fderiv ℝ f x u))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) r).symm (f x) (fderiv ℝ f x v))
  have hd (v : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x v =
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) r).symm (f x)
          (fderiv ℝ f x v) :=
    congrArg (fun L => L v) hderiv
  rw [hd u, hd v]
  have hpoint : (extChartAt (𝓡 n) r).symm (f x) = (extChartAt (𝓡 n) p).symm x :=
    heq.self_of_nhds
  exact congrArg (fun z : M => g.inner z
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) r).symm (f x) (fderiv ℝ f x u))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) r).symm (f x) (fderiv ℝ f x v)))
    hpoint.symm
set_option maxHeartbeats 2000000 in
theorem sZR (g : RiemannianMetric n M) (p r : M)
    {q w : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (htp : q t ∈ (extChartAt (𝓡 n) p).target)
    (htr : (extChartAt (𝓡 n) p).symm (q t) ∈ (extChartAt (𝓡 n) r).source)
    (hq : Qo q (w t) t)
    (hw : Qo w
      (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
        (q t) (w t) (w t)) t) :
    let f := fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)
    Qo (fun s => f (q s)) (fderiv ℝ f (q t) (w t)) t ∧
      Qo (fun s => fderiv ℝ f (q s) (w s))
        (-ajp (g.c7 (extChartAt (𝓡 n) r).symm)
          (f (q t)) (fderiv ℝ f (q t) (w t)) (fderiv ℝ f (q t) (w t))) t := by
  let f := fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)
  have hp := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htp)
  have d7 : ∀ᶠ y in 𝓝 (q t), ∀ u v,
      g.c7 (extChartAt (𝓡 n) p).symm y u v =
        g.c7 (extChartAt (𝓡 n) r).symm (f y)
          (fderiv ℝ f y u) (fderiv ℝ f y v) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htp,
      hp.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source r).mem_nhds htr)]
      with y hyp hyr u v
    exact sZQ g p r hyp hyr u v
  have hinv := g.aDh p htp
  have hsurj : Function.Surjective (fderiv ℝ f (q t)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    intro u v huv
    apply hinv.injective
    ext z
    change fderiv ℝ f (q t) u = fderiv ℝ f (q t) v at huv
    rw [d7.self_of_nhds u z, d7.self_of_nhds v z, huv]
  have fDg := (extChartAt (𝓡 n) r).map_source htr
  exact jfM
    (((g.apf p _ htp).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds htp)).differentiableAt (by simp))
    (((g.apf r _ fDg).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) r).mem_nhds fDg)).differentiableAt (by simp))
    hinv (g.aDh r fDg) (fun u v => g.symm _ _ _)
    (nZy p r htp htr) hsurj d7 hq hw
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
def og (g : RiemannianMetric n M) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ p : M, ∃ q w : ℝ → Qa ℝ (Fin n),
    ∀ᶠ u in 𝓝 t,
      γ u = (extChartAt (𝓡 n) p).symm (q u) ∧
      q u ∈ (extChartAt (𝓡 n) p).target ∧
      Qo q (w u) u ∧
      Qo w
        (-ajp
          (g.c7 (extChartAt (𝓡 n) p).symm)
          (q u) (w u) (w u)) u
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ}
section Differential
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
lemma jjY
    {M : Type*} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)}
    (hpos : ∀ v, v ≠ 0 → 0 < g.c7 e x v v) :
    (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := by
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e x
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    by_contra hne
    have hp := hpos v hne
    change 0 < g.inner (e x) (A v) (A v) at hp
    rw [hv, map_zero] at hp
    exact (lt_irrefl 0) hp
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
end Differential
private def s0r
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qv ℝ ∞ B)
    (hsymm : ∀ x v w, B x v w = B x w v)
    {a : ℝ} (ha : 0 < a) (jG : ∀ x v, a * ‖v‖ ^ 2 ≤ B x v v) :
    RiemannianMetric n (Qa ℝ (Fin n)) where
  inner := B
  symm := hsymm
  pos x v hv := (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (jG x v)
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : Qa ℝ (Fin n) | B x v v < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ (Qa ℝ (Fin n)) (a⁻¹ + 1)).subset
    intro v hv
    change B x v v < 1 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 < a⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ ha]
      nlinarith [jG x v]
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_section]
    convert! hB.contDiffAt.contMDiffAt using 1
    ext y v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
lemma s0s
    {r R a b : ℝ} (hr : 0 < r) (hrR : r < R)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Jc ℝ ∞ B (Metric.ball 0 R))
    (hsymm : ∀ x ∈ Metric.ball 0 R, ∀ v w, B x v w = B x w v)
    (hbound : ∀ x ∈ Metric.ball 0 R, ∀ v,
      a * ‖v‖ ^ 2 ≤ B x v v ∧ B x v v ≤ b * ‖v‖ ^ 2) :
    ∃ h : RiemannianMetric n (Qa ℝ (Fin n)),
      (∀ x ∈ Metric.ball 0 r, h.jd x = B x) ∧
      ∀ x v, a * ‖v‖ ^ 2 ≤ h.jd x v v ∧
        h.jd x v v ≤ b * ‖v‖ ^ 2 := by
  let f : ContDiffBump (0 : Qa ℝ (Fin n)) :=
    ⟨r, (r + R) / 2, hr, by linarith⟩
  let δ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let A : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ := fun x => f x • B x + (1 - f x) • δ
  have hh6 (x v w : Qa ℝ (Fin n)) :
      A x v w = f x * B x v w + (1 - f x) * inner ℝ v w := rfl
  have hsupport : tsupport f ⊆ Metric.ball 0 R := by
    rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [f]; linarith)
  have hA : Qv ℝ ∞ A := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have fO : Qw ℝ ∞ (fun y => f y • B y) x := by
      by_cases hx : x ∈ tsupport f
      · exact f.contDiff.contDiffAt.smul
          (hB.contDiffAt (Metric.isOpen_ball.mem_nhds (hsupport hx)))
      · apply (contDiffAt_const (c := (0 : Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ] ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
    exact fO.add ((contDiffAt_const.sub f.contDiff.contDiffAt).smul contDiffAt_const)
  have hAsymm : ∀ x v w, A x v w = A x w v := by
    intro x v w
    rw [hh6, hh6]
    by_cases hx : f x = 0
    · simp [hx, real_inner_comm]
    · rw [hsymm x (hsupport (subset_tsupport f (Function.mem_support.mpr hx))) v w,
        real_inner_comm v w]
  have aUl : ∀ x v, a * ‖v‖ ^ 2 ≤ A x v v ∧ A x v v ≤ b * ‖v‖ ^ 2 := by
    intro x v
    rw [hh6, real_inner_self_eq_norm_sq]
    have hfl : 0 ≤ f x := f.nonneg
    have hfu : 0 ≤ 1 - f x := sub_nonneg.mpr f.le_one
    have hal := mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖v‖)
    have hbu := mul_le_mul_of_nonneg_right hb1 (sq_nonneg ‖v‖)
    by_cases hx : f x = 0
    · simpa [hx] using And.intro hal hbu
    · obtain ⟨hl, hu⟩ := hbound x (hsupport (subset_tsupport f (Function.mem_support.mpr hx))) v
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hl hfl,
          mul_le_mul_of_nonneg_left hal hfu]
      · nlinarith [mul_le_mul_of_nonneg_left hu hfl,
          mul_le_mul_of_nonneg_left hbu hfu]
  let h := s0r A hA hAsymm ha (fun x v => (aUl x v).1)
  refine ⟨h, ?_, aUl⟩
  intro x hx
  have hf : f x = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  change A x = B x
  simp only [A, hf, one_smul, sub_self, zero_smul, add_zero]
end PoincareMT.RiemannianMetric
end
end
section
set_option maxSynthPendingDepth 5
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set VectorField
namespace PoincareMT
private theorem kII {n : ℕ}
    {Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hY : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (Y y)) x) :
    Qs ℝ Y x := by
  rw [mdifferentiableAt_totalSpace] at hY
  simpa using mdifferentiableAt_iff_differentiableAt.mp hY.2
set_option backward.isDefEq.respectTransparency false in
private theorem nP5 (n : ℕ) :
    IsCovariantDerivativeOn (Qa ℝ (Fin n))
      (I := 𝓡 n) (V := Qb (𝓡 n))
      (fun Y x => fderiv ℝ Y x) univ := by
  constructor
  · intro Y Z x hY hZ hx
    exact fderiv_add (kII hY) (kII hZ)
  · intro Y f x hY hf hx
    have h := fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hf)
      (kII hY)
    ext v
    have hh := congrArg (fun L => L v) h
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply] at hh
    simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    convert! hh using 1
private theorem sCj {n : ℕ} (x v y : Qa ℝ (Fin n)) :
    FiberBundle.extend (Qa ℝ (Fin n))
      (E := Qb (𝓡 n)) (x := x) v y = v := by
  simp only [FiberBundle.extend, trivializationAt_model_space_apply]
  have h := (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).symmL_apply
    (R := ℝ) (b := y) (by change y ∈ univ; trivial) (y := v)
  simp only [TangentBundle.symmL_model_space] at h
  exact h.symm
namespace aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem buP (D : aO g)
    {Y : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)} (hY : Qs ℝ Y x)
    (v : Qa ℝ (Fin n)) :
    D.connection Y x v = fderiv ℝ Y x v + D.aeZ v (Y x) x := by
  have hy : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (Y y)) x := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id, by simpa using mdifferentiableAt_iff_differentiableAt.mpr hY⟩
  have hc : Qh (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
        (E := Qb (𝓡 n)) (Y x)) x := by
    rw [mdifferentiableAt_totalSpace]
    exact ⟨mdifferentiableAt_id, by simpa using mdifferentiableAt_const (c := Y x)⟩
  have h₁ := D.connection.isCovariantDerivativeOnUniv.difference_apply
    (nP5 n) (by simp) hy
  have h₂ := D.connection.isCovariantDerivativeOnUniv.difference_apply
    (nP5 n) (by simp) hc
  have h := congrArg (fun L => L v) (h₁.symm.trans h₂)
  let a : Qa ℝ (Fin n) := D.connection Y x v
  let b : Qa ℝ (Fin n) := D.aeZ v (Y x) x
  change a - fderiv ℝ Y x v = b - fderiv ℝ (fun _ => Y x) x v at h
  simp only [fderiv_const_apply, zero_apply, sub_zero] at h
  convert! (sub_eq_iff_eq_add.mp h).trans (add_comm _ _) using 1
theorem bZO (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    Qw ℝ ∞ (D.aeZ u v) x := by
  have hc (w : Qa ℝ (Fin n)) :
      Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
        (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) y
          (E := Qb (𝓡 n)) w) x := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := w)⟩
  have h := D.aPr (hc u) (hc v)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp at hh
  convert! contMDiffAt_iff_contDiffAt.mp hh using 1
set_option backward.isDefEq.respectTransparency false in
theorem bZJ (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    D.curvature x u v w =
      fderiv ℝ (D.aeZ v w) x u +
        D.aeZ u (D.aeZ v w x) x -
      (fderiv ℝ (D.aeZ u w) x v +
        D.aeZ v (D.aeZ u w x) x) := by
  have he (a : Qa ℝ (Fin n)) :
      FiberBundle.extend (Qa ℝ (Fin n))
        (E := Qb (𝓡 n)) (x := x) a = fun _ => a :=
    funext (sCj x a)
  unfold curvature
  rw [he, he, he]
  unfold abO
  have hb : mlieBracket (𝓡 n) (fun _ : Qa ℝ (Fin n) => u)
      (fun _ => v) x = 0 := by
    simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
      lieBracketWithin, fderivWithin_univ, fderiv_const_apply, zero_apply, sub_self]
  rw [hb, map_zero, sub_zero]
  change D.connection (D.aeZ v w) x u -
      D.connection (D.aeZ u w) x v = _
  rw [D.buP
      ((D.bZO x v w).differentiableAt (by simp)),
    D.buP
      ((D.bZO x u w).differentiableAt (by simp))]
private theorem sCk
    {ι : Type*} {l : Filter ι}
    {aa1 : ι → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x u : Qa ℝ (Fin n))
    {ckj : ι → Qa ℝ (Fin n)} {v : Qa ℝ (Fin n)}
    (hzero : Tendsto (fun i => (aa1 i).jd x) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd x) l
      (𝓝 (fderiv ℝ g.jd x)))
    (hv : Tendsto ckj l (𝓝 v)) :
    Tendsto (fun i => (aiq i).aeZ u (ckj i) x) l
      (𝓝 (D.aeZ u v x)) := by
  let V := Qa ℝ (Fin n)
  have hginv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have hi := (hginv.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hzero
  have hk : Je (fun p : (V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) × V =>
      asL p.1 u p.2) := by
    have hf : Je (fun B : V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous
    have hf' : Je (fun B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ => B.flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V (V →L[ℝ] ℝ)).continuous
    unfold asL
    fun_prop
  have hK := hk.continuousAt.tendsto.comp (hone.prodMk_nhds hv)
  simp_rw [aeZ, bbL]
  convert!
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (hi.prodMk_nhds hK) using 1
theorem sCl
    {ι : Type*} {l : Filter ι}
    {aa1 : ι → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x u v w : Qa ℝ (Fin n))
    (hzero : Tendsto (fun i => (aa1 i).jd x) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd x) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun i => (aiq i).curvature x u v w) l (𝓝 (D.curvature x u v w)) := by
  have hc a b := sCm aiq D x a b hzero hone
  have hd a b (c : Qa ℝ (Fin n)) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      ((sCn aiq D x a b
        hzero hone htwo).prodMk_nhds (tendsto_const_nhds (x := c)))
  have hn a b c := sCk aiq D x a
    hzero hone (hc b c)
  simp_rw [bZJ]
  convert! ((hd v w u).add (hn u v w)).sub ((hd u w v).add (hn v u w)) using 1
theorem fDi
    {ι : Type*} {l : Filter ι}
    {aa1 : ι → RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x u v w z : Qa ℝ (Fin n))
    (hzero : Tendsto (fun i => (aa1 i).jd x) l
      (𝓝 (g.jd x)))
    (hone : Tendsto (fun i => fderiv ℝ (aa1 i).jd x) l
      (𝓝 (fderiv ℝ g.jd x)))
    (htwo : Tendsto (fun i => fderiv ℝ (fderiv ℝ (aa1 i).jd) x) l
      (𝓝 (fderiv ℝ (fderiv ℝ g.jd) x))) :
    Tendsto (fun i => (aiq i).jW x u v w z) l
      (𝓝 (D.jW x u v w z)) := by
  have hc := sCl aiq D x u v z hzero hone htwo
  have hp := (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hzero.prodMk_nhds hc)
  convert! (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hp.prodMk_nhds (tendsto_const_nhds (x := w))) using 1
end aO
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private def kIQ
    {E : Type*} [Qi E] [Jd ℝ E]
    (A : Jb ℝ (fun _ : Fin 4 ↦ E) ℝ) (a c : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  have hu1 (q r s : E) : Function.update ![a, q, c, r] 1 s = ![a, s, c, r] := by
    ext i; fin_cases i <;> simp
  have hu3 (q r s : E) : Function.update ![a, q, c, r] 3 s = ![a, q, c, s] := by
    ext i; fin_cases i <;> simp
  exact LinearMap.mk₂ ℝ (fun q r ↦ A ![a, q, c, r])
    (fun q q' r ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu1] using
        (A.toLinearMap ![a, q, c, r] 1).map_add q q')
    (fun z q r ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu1] using
        (A.toLinearMap ![a, q, c, r] 1).map_smul z q)
    (fun q r r' ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu3] using
        (A.toLinearMap ![a, q, c, r] 3).map_add r r')
    (fun z q r ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu3] using
        (A.toLinearMap ![a, q, c, r] 3).map_smul z r)
@[simp] private lemma sCy
    {E : Type*} [Qi E] [Jd ℝ E]
    (A : Jb ℝ (fun _ : Fin 4 ↦ E) ℝ) (a c q r : E) :
    kIQ A a c q r = A ![a, q, c, r] := rfl
lemma fDj
    (D : aO g) (hD : D.adt) (x : M)
    (u a c : Qb (𝓡 n) x) :
    D.j7 D.v9 x ![u, a, c] =
      ∑ p, D.j7 D.wX x
        ![u, a, g.orthonormalBasis x p, c, g.orthonormalBasis x p] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let X := fun z : Qb (𝓡 n) x ↦
    FiberBundle.extend (Qa ℝ (Fin n)) z
  let T : r6 n M 2 := fun y w ↦
    D.jW y (X a y) (w 0) (X c y) (w 1)
  have hlin : ∀ᶠ y in 𝓝 x, ∃ A : Qb (𝓡 n) y →ₗ[ℝ]
      Qb (𝓡 n) y →ₗ[ℝ] ℝ, ∀ q r, T y ![q, r] = A q r := by
    filter_upwards [] with y
    obtain ⟨A, hA⟩ := hD.1.1 y
    refine ⟨kIQ A (X a y) (X c y), ?_⟩
    intro q r
    exact hA ![X a y, q, X c y, r]
  have hT (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      Qh (𝓡 n) (𝓘(ℝ, ℝ))
        (fun y ↦ T y ![X (b i) y, X (b j) y]) x := by
    convert (hD.1.contMDiffAt_extend x
      ![a, b i, c, b j]).mdifferentiableAt (by simp) using 1
    ext y
    rfl
  have htrace := kIR
    (g := g) T x hlin hT u
  dsimp [T] at htrace
  have e9m : mvfderiv (𝓡 n)
      (fun y ↦ ∑ i, D.jW y
        (FiberBundle.extend (Qa ℝ (Fin n)) a y)
        (g.orthonormalBasis y i)
        (FiberBundle.extend (Qa ℝ (Fin n)) c y)
        (g.orthonormalBasis y i)) x u =
      mvfderiv (𝓡 n)
        (fun y ↦ ∑ i, D.jW y (X a y)
          (FiberBundle.extend (Qa ℝ (Fin n)) (b i) y)
          (X c y) (FiberBundle.extend (Qa ℝ (Fin n)) (b i) y)) x u -
        ∑ i, ∑ j, mvfderiv (𝓡 n)
          (fun y ↦ g.inner y
            (FiberBundle.extend (Qa ℝ (Fin n)) (b i) y)
            (FiberBundle.extend (Qa ℝ (Fin n)) (b j) y)) x u *
          D.jW x (X a x) (b i) (X c x) (b j) := by
    simpa [X, b] using htrace
  have hleft : D.j7 D.v9 x ![u, a, c] =
      mvfderiv (𝓡 n) (fun y ↦ D.e4 y (X a y) (X c y)) x u -
        (D.e4 x (D.connection (X a) x u) c +
          D.e4 x a (D.connection (X c) x u)) := by
    simp [j7, v9, X]
  have asQ : (fun y ↦ D.e4 y (X a y) (X c y)) =
      (fun y ↦ ∑ i, D.jW y (X a y)
        (g.orthonormalBasis y i) (X c y) (g.orthonormalBasis y i)) := by
    funext y
    rfl
  have bxs : D.j7 D.v9 x ![u, a, c] =
      mvfderiv (𝓡 n) (fun y ↦ ∑ i, D.jW y (X a y)
        (g.orthonormalBasis y i) (X c y) (g.orthonormalBasis y i)) x u -
        (D.e4 x (D.connection (X a) x u) c +
          D.e4 x a (D.connection (X c) x u)) := by
    rw [hleft, asQ]
  have hp (p : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      D.j7 D.wX x
          ![u, a, b p, c, b p] =
        mvfderiv (𝓡 n) (fun y ↦ D.jW y
          (X a y) (X (b p) y) (X c y) (X (b p) y)) x u -
          (D.jW x (D.connection (X a) x u) (b p) c (b p) +
           D.jW x a (D.connection (X (b p)) x u) c (b p) +
           D.jW x a (b p) (D.connection (X c) x u) (b p) +
           D.jW x a (b p) c (D.connection (X (b p)) x u)) := by
    simpa [X] using D.e9f x u a (b p) c (b p)
  have d7 (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      mvfderiv (𝓡 n) (fun y ↦ g.inner y
        (FiberBundle.extend (Qa ℝ (Fin n)) (b i) y)
        (FiberBundle.extend (Qa ℝ (Fin n)) (b j) y)) x u =
        inner ℝ (D.connection (X (b i)) x u) (b j) +
          inner ℝ (b i) (D.connection (X (b j)) x u) := by
    exact D.g7O x u (b i) (b j)
  obtain ⟨AR, hAR⟩ := hD.1.1 x
  have bn1 := kIS
    (kIQ AR a c) b (fun i ↦ D.connection (X (b i)) x u)
  simp only [sCy, ← hAR] at bn1
  simp [wX] at bn1
  have hsum := dMx
    (fun p y ↦ D.jW y (X a y) (X (b p) y) (X c y) (X (b p) y))
    x u (fun p ↦ hT p p)
  have hright := congrArg (fun f : _ → ℝ => ∑ p, f p) (funext fun p ↦ hp p)
  rw [bxs, hright, e9m]
  simp only [X, FiberBundle.extend_apply_self] at d7 bn1 hsum ⊢
  simp_rw [d7]
  rw [← bn1, hsum]
  simp only [e4, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring!
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T2Space M] {g : RiemannianMetric n M}
theorem nQg
    (D : aO g) (x : M)
    (m5 : ∀ v : Qb (𝓡 n) x, 0 ≤ D.e4 x v v)
    (v : Qb (𝓡 n) x) :
    D.e4 x v v ≤ D.aF x * g.inner x v v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let Ric := fun i j => D.e4 x (b i) (b j)
  have afR : ∀ w : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) → ℝ,
      0 ≤ ∑ i, ∑ j, Ric i j * w i * w j := by
    intro w
    let z := b.repr.symm (WithLp.toLp 2 w)
    have h := m5 z
    rw [D.emT] at h
    have jU (i) : g.inner x (b i) z = w i := by
      change inner ℝ (b i) (b.repr.symm (WithLp.toLp 2 w)) = w i
      rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
    simpa only [jU, Ric, b] using h
  have h := Poincare.LinearAlgebra.jft Ric afR
    (fun i => inner ℝ (b i) v)
  have hnorm : (∑ i, (inner ℝ (b i) v) ^ 2) = g.inner x v v := by
    rw [b.sum_sq_inner_right]
    exact (real_inner_self_eq_norm_sq v).symm
  have jU := D.emT x v v
  change D.e4 x v v = ∑ i, ∑ j, Ric i j * inner ℝ (b i) v *
    inner ℝ (b j) v at jU
  rw [← jU, hnorm] at h
  exact h
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma n7M (D : aO g)
    {f : M → ℝ} {x : M} {z : Qa ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) x).target)
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) f ((extChartAt (𝓡 n) x).symm z)) :
    let y := (extChartAt (𝓡 n) x).symm z
    let d := fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) z
    let B := g.c7 (extChartAt (𝓡 n) x).symm z
    g.inner y (D.gradient f y) (D.gradient f y) = d (B.inverse d) := by
  let e := extChartAt (𝓡 n) x
  let y := e.symm z
  let A := mfderiv (𝓡 n) (𝓡 n) e.symm z
  let d := fderiv ℝ (f ∘ e.symm) z
  let B := g.c7 e.symm z
  have hA : A.IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz
  have hB : B.IsInvertible := g.aDh x hz
  have hd : d = (mvfderiv (𝓡 n) f y).comp A := by
    have hi := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) hz)
    simp only [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hi
    have hh := mfderiv_comp z hf hi
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hBA : B (A.inverse (D.gradient f y)) = d := by
    ext v
    change g.inner (e.symm z) (A (A.inverse (D.gradient f y))) (A v) = d v
    rw [hA.self_apply_inverse, D.aha, hd]
    rfl
  change g.inner y (D.gradient f y) (D.gradient f y) = d (B.inverse d)
  rw [hB.inverse_apply_eq.mpr hBA.symm, hd]
  simp only [ContinuousLinearMap.comp_apply, D.aha]
  exact congrArg (mvfderiv (𝓡 n) f y) (hA.self_apply_inverse (D.gradient f y)).symm
theorem tiz (D : aO g)
    {F : ℝ × M → ℝ} {f : M → ℝ} {x : M}
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (htrace : Tendsto
      (fun p : ℝ × M => fderiv ℝ
        (fun z => F (p.1, (extChartAt (𝓡 n) x).symm z))
        (extChartAt (𝓡 n) x p.2))
      (𝓝[Ioi 0 ×ˢ univ] (0, x))
      (𝓝 (fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x x)))) :
    Tendsto
      (fun p : ℝ × M => g.inner p.2 (D.gradient (fun y => F (p.1, y)) p.2)
        (D.gradient (fun y => F (p.1, y)) p.2))
      (𝓝[Ioi 0 ×ˢ univ] (0, x))
      (𝓝 (g.inner x (D.gradient f x) (D.gradient f x))) := by
  let e := extChartAt (𝓡 n) x
  let B := g.c7 e.symm
  let d := fun p : ℝ × M => fderiv ℝ (fun z => F (p.1, e.symm z)) (e p.2)
  let d₀ := fderiv ℝ (f ∘ e.symm) (e x)
  have hB : Qp B (e x) :=
    (g.apf x).continuousOn.continuousAt
      ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds (mem_extChartAt_target x))
  have hi := (g.aDh x (mem_extChartAt_target x)).contDiffAt_map_inverse
    (n := ∞)
  have hc : Qp (fun p : ℝ × M => e p.2) (0, x) :=
    (continuousAt_extChartAt (I := 𝓡 n) x).comp continuousAt_snd
  have hBp : Qp (fun p : ℝ × M => B (e p.2)) (0, x) :=
    hB.tendsto.comp hc.tendsto
  have hBc : Qp (fun p : ℝ × M => (B (e p.2)).inverse) (0, x) :=
    hi.continuousAt.tendsto.comp hBp.tendsto
  have hBi : Tendsto (fun p : ℝ × M => (B (e p.2)).inverse)
      (𝓝[Ioi 0 ×ˢ univ] (0, x)) (𝓝 (B (e x)).inverse) :=
    hBc.tendsto.mono_left nhdsWithin_le_nhds
  have hv := ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp
    (hBi.prodMk_nhds htrace)
  have hlim := ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp
    (htrace.prodMk_nhds hv)
  have hzero : g.inner x (D.gradient f x) (D.gradient f x) = d₀ ((B (e x)).inverse d₀) := by
    have hf' : Qh (𝓡 n) 𝓘(ℝ, ℝ) f (e.symm (e x)) := by
      simpa only [e, extChartAt_to_inv] using hf
    have hh := n7M D (mem_extChartAt_target x) hf'
    change g.inner (e.symm (e x)) (D.gradient f (e.symm (e x)))
      (D.gradient f (e.symm (e x))) = d₀ ((B (e x)).inverse d₀) at hh
    rwa [e.left_inv (mem_extChartAt_source x)] at hh
  rw [hzero]
  apply hlim.congr'
  have iJ : ∀ᶠ p : ℝ × M in 𝓝[Ioi 0 ×ˢ univ] (0, x), p.2 ∈ e.source :=
    (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (extChartAt_source_mem_nhds (I := 𝓡 n) x)
  filter_upwards [iJ, self_mem_nhdsWithin] with p hp ht
  have hFp := hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ht)
  have sO : Qh (𝓡 n) 𝓘(ℝ, ℝ) (fun y => F (p.1, y)) p.2 :=
    (hFp.comp p.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have tiA : Qh (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => F (p.1, y)) (e.symm (e p.2)) := by
    simpa only [e.left_inv hp] using sO
  have hh := n7M D (e.map_source hp) tiA
  change g.inner (e.symm (e p.2)) (D.gradient (fun y => F (p.1, y)) (e.symm (e p.2)))
    (D.gradient (fun y => F (p.1, y)) (e.symm (e p.2))) =
      d p ((B (e p.2)).inverse (d p)) at hh
  rw [e.left_inv hp] at hh
  exact hh.symm
theorem tig (D : aO g)
    {F : ℝ × M → ℝ} {f : M → ℝ}
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hzero : ∀ x, F (0, x) = f x)
    (htrace : ∀ x, Tendsto
      (fun p : ℝ × M => fderiv ℝ
        (fun z => F (p.1, (extChartAt (𝓡 n) x).symm z))
        (extChartAt (𝓡 n) x p.2))
      (𝓝[Ioi 0 ×ˢ univ] (0, x))
      (𝓝 (fderiv ℝ (f ∘ (extChartAt (𝓡 n) x).symm) (extChartAt (𝓡 n) x x)))) :
    Qq
      (fun p : ℝ × M => g.inner p.2 (D.gradient (fun y => F (p.1, y)) p.2)
        (D.gradient (fun y => F (p.1, y)) p.2)) (Ici 0 ×ˢ univ) := by
  have hzero' : (fun y => F (0, y)) = f := funext hzero
  rintro ⟨t, x⟩ hp
  by_cases ht : 0 < t
  · have hFp := hF.contMDiffAt (x := (t, x))
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    exact (D.jgR hFp).continuousAt.continuousWithinAt
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) hp.1
    subst t
    have hpos : ContinuousWithinAt
        (fun p : ℝ × M => g.inner p.2 (D.gradient (fun y => F (p.1, y)) p.2)
          (D.gradient (fun y => F (p.1, y)) p.2)) (Ioi 0 ×ˢ univ) (0, x) := by
      simpa only [ContinuousWithinAt, hzero'] using
        D.tiz hF
          ((hf x).mdifferentiableAt (by simp)) (htrace x)
    have hi := D.jgR
      ((hf x).comp (0, x) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ))))
    have fq : ContinuousWithinAt
        (fun p : ℝ × M => g.inner p.2 (D.gradient (fun y => F (p.1, y)) p.2)
          (D.gradient (fun y => F (p.1, y)) p.2)) ({0} ×ˢ univ) (0, x) := by
      apply hi.continuousAt.continuousWithinAt.congr
      · rintro ⟨s, y⟩ hs
        have hs0 : s = 0 := hs.1
        simp only [hs0, hzero', Function.comp_apply]
      · simp only [hzero', Function.comp_apply]
    have hs : (Ici (0 : ℝ) ×ˢ (univ : Set M)) =
        (Ioi 0 ×ˢ univ) ∪ ({0} ×ˢ univ) := by
      ext p
      simp only [mem_prod, mem_Ici, mem_univ, and_true, mem_union, mem_Ioi,
        mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (by rw [eq_comm])
    rw [hs]
    exact hpos.union fq
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [T2Space M] {g : RiemannianMetric n M}
noncomputable def fFI (D : aO g) (x : M)
    (w : Qb (𝓡 n) x) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x := by
  have hDZ : Qh (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)))
      (fun p ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun q : M ↦ Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q)
        p (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) w) p)) x := by
    obtain ⟨U, hU, hx, _, _, hw⟩ := jkR x 0 0 w
    exact ((hm6 g D U hU _ hw).contMDiffAt
      (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  exact TensorialAt.mkHom₂ (I := 𝓡 n) (F := Qa ℝ (Fin n))
    (F' := Qa ℝ (Fin n))
    (fun X Y ↦ D.abO X Y (FiberBundle.extend (Qa ℝ (Fin n)) w) x)
    x (fun Y _ ↦ dNC D Y _ x hDZ)
    (fun X _ ↦ goQ D X _ x hDZ)
theorem n2g (D : aO g) (x : M)
    (u u' v w : Qb (𝓡 n) x) :
    D.curvature x (u + u') v w = D.curvature x u v w + D.curvature x u' v w := by
  change fFI D x w (u + u') v =
    fFI D x w u v + fFI D x w u' v
  rw [map_add, add_apply]
theorem n2h (D : aO g) (x : M)
    (c : ℝ) (u v w : Qb (𝓡 n) x) :
    D.curvature x (c • u) v w = c • D.curvature x u v w := by
  change fFI D x w (c • u) v = c • fFI D x w u v
  rw [map_smul, smul_apply]
theorem n2i (D : aO g) (x : M)
    (u v v' w : Qb (𝓡 n) x) :
    D.curvature x u (v + v') w = D.curvature x u v w + D.curvature x u v' w := by
  exact (fFI D x w u).map_add v v'
theorem n2j (D : aO g) (x : M)
    (c : ℝ) (u v w : Qb (𝓡 n) x) :
    D.curvature x u (c • v) w = c • D.curvature x u v w := by
  exact (fFI D x w u).map_smul c v
theorem s6o (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  obtain ⟨U, hU, hx, hu, hv, hw⟩ := jkR x u v w
  exact d28 D U hU _ _ _ hu hv hw x hx
theorem hm7 (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w = -(D.curvature x v w u + D.curvature x w u v) := by
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using s6o D x u v w)
theorem s6p (D : aO g) (x : M)
    (u v w w' : Qb (𝓡 n) x) :
    D.curvature x u v (w + w') = D.curvature x u v w + D.curvature x u v w' := by
  rw [hm7 D x u v (w + w'), n2i, n2g,
    hm7 D x u v w, hm7 D x u v w']
  abel
theorem s6q (D : aO g) (x : M)
    (c : ℝ) (u v w : Qb (𝓡 n) x) :
    D.curvature x u v (c • w) = c • D.curvature x u v w := by
  rw [hm7 D x u v (c • w), n2j, n2h,
    hm7 D x u v w, smul_neg, smul_add]
noncomputable def crx (D : aO g) (x : M) :
    Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ]
      Qb (𝓡 n) x →ₗ[ℝ] Qb (𝓡 n) x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        { toFun := fun w ↦
            { toFun := fun z ↦ D.jW x u v w z
              map_add' := fun z z' ↦ by
                simp only [aO.jW, s6p, map_add,
                  add_apply]
              map_smul' := fun c z ↦ by
                simp only [aO.jW, s6q, map_smul,
                  smul_apply, smul_eq_mul, RingHom.id_apply] }
          map_add' := fun w w' ↦ by
            ext z
            exact (g.inner x (D.curvature x u v z)).map_add w w'
          map_smul' := fun c w ↦ by
            ext z
            exact (g.inner x (D.curvature x u v z)).map_smul c w }
      map_add' := fun v v' ↦ by
        ext w z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          aO.jW, n2i, map_add,
          add_apply]
      map_smul' := fun c v ↦ by
        ext w z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          aO.jW, n2j, map_smul,
          smul_apply, smul_eq_mul, RingHom.id_apply] }
  map_add' u u' := by
    ext v w z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      aO.jW, n2g, map_add,
      add_apply]
  map_smul' c u := by
    ext v w z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      aO.jW, n2h, map_smul,
      smul_apply, smul_eq_mul, RingHom.id_apply]
theorem eoA (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    crx D x u v w z = D.jW x u v w z := rfl
end PoincareMT.Homothety
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qf (𝓡 n) ∞ N]
theorem hnX (f : Qx (𝓡 n) (𝓡 n) M N ∞)
    (U : Set M) (V : (y : N) → Qb (𝓡 n) y)
    (hV : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% V) (f '' U)) :
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mpullback (𝓡 n) (𝓡 n) f V)) U := by
  apply (hV.mpullback_vectorField_preimage f.contMDiff
    (fun x _ ↦ dNE f x) (by decide)).mono
  intro p hp
  exact ⟨p, hp, rfl⟩
variable [T2Space M] [T2Space N]
theorem n2k
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h) (U : Set M) (hU : IsOpen U)
    (Y Z : (y : N) → Qb (𝓡 n) y)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% Y) (f '' U))
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% Z) (f '' U)) (x : M) (hx : x ∈ U) (u : Qb (𝓡 n) x) :
    D'.connection (fun y ↦ D'.connection Z y (Y y)) (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x u) =
        mfderiv (𝓡 n) (𝓡 n) f x
          (D.connection (fun p ↦ D.connection (VectorField.mpullback (𝓡 n) (𝓡 n) f Z) p
            (VectorField.mpullback (𝓡 n) (𝓡 n) f Y p)) x u) := by
  have hU' : IsOpen (f '' U) := f.toHomeomorph.isOpenMap U hU
  apply n19 g h f Q hf D D' U hU
    (fun p ↦ D.connection (VectorField.mpullback (𝓡 n) (𝓡 n) f Z) p
      (VectorField.mpullback (𝓡 n) (𝓡 n) f Y p))
    (fun y ↦ D'.connection Z y (Y y))
    (jkS g D U hU _ _
      (hnX f U Y hY) (hnX f U Z hZ))
    (jkS h D' (f '' U) hU' Y Z hY hZ) _ x hx u
  intro p hp
  have hZp := (hZ.contMDiffAt (hU'.mem_nhds ⟨p, hp, rfl⟩)).mdifferentiableAt (by simp)
  simpa only [fFJ] using
    kQd g h f Q hf D D' Z p hZp
      (VectorField.mpullback (𝓡 n) (𝓡 n) f Y p)
theorem s6s
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h) (U : Set M) (hU : IsOpen U)
    (X Y Z : (y : N) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% X) (f '' U))
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% Y) (f '' U))
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% Z) (f '' U)) (x : M) (hx : x ∈ U) :
    D'.abO X Y Z (f x) =
      mfderiv (𝓡 n) (𝓡 n) f x
        (D.abO (VectorField.mpullback (𝓡 n) (𝓡 n) f X)
          (VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
          (VectorField.mpullback (𝓡 n) (𝓡 n) f Z) x) := by
  have hU' : IsOpen (f '' U) := f.toHomeomorph.isOpenMap U hU
  have hXx := (hX.contMDiffAt (hU'.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have hYx := (hY.contMDiffAt (hU'.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have hZx := (hZ.contMDiffAt (hU'.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  unfold aO.abO
  rw [← fFJ f X x,
    n2k g h f Q hf D D' U hU Y Z hY hZ x hx,
    ← fFJ f Y x,
    n2k g h f Q hf D D' U hU X Z hX hZ x hx,
    ← fFJ f (VectorField.mlieBracket (𝓡 n) X Y) x,
    kQd g h f Q hf D D' Z x hZx,
    jkT f X Y x hXx hYx, map_sub, map_sub]
theorem n2a
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D'.curvature (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
        mfderiv (𝓡 n) (𝓡 n) f x (D.curvature x u v w) := by
  obtain ⟨V, hV, hxV, hX, hY, hZ⟩ := jkR (f x)
    (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v)
    (mfderiv (𝓡 n) (𝓡 n) f x w)
  let U := f ⁻¹' V
  have hU : IsOpen U := hV.preimage f.continuous
  have hUV : f '' U = V := Set.image_preimage_eq V f.surjective
  rw [← hUV] at hX hY hZ
  have HP := s6s g h f Q hf D D' U hU
    _ _ _ hX hY hZ x hxV
  have HC := bSd D U hU _ _ _
    (hnX f U _ hX) (hnX f U _ hY)
    (hnX f U _ hZ) x hxV
  have hpull (a : Qb (𝓡 n) x) :
      VectorField.mpullback (𝓡 n) (𝓡 n) f
        (FiberBundle.extend (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x a)) x = a := by
    change (mfderiv (𝓡 n) (𝓡 n) f x).inverse
      (FiberBundle.extend (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x a) (f x)) = a
    rw [FiberBundle.extend_apply_self]
    exact (dNE f x).inverse_apply_self a
  rw [hpull, hpull, hpull] at HC
  exact HP.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) f x) HC.symm)
theorem d4j
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    D'.jW (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
      (mfderiv (𝓡 n) (𝓡 n) f x z) = Q * D.jW x u v w z := by
  unfold aO.jW
  rw [n2a g h f Q hf D D', hf]
theorem dkO
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Qx (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (D : aO g) (D' : aO h) (x : M)
    (u v : Qb (𝓡 n) x) :
    D'.oH (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) = D.oH x u v / Q := by
  unfold aO.oH
  rw [d4j g h f Q hf D D', hf, hf, hf]
  rw [show (Q * g.inner x u u) * (Q * g.inner x v v) - (Q * g.inner x u v) ^ 2 =
    Q * (Q * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2)) by ring]
  rw [mul_div_mul_left _ _ hQ.ne', div_mul_eq_div_div, div_right_comm]
end PoincareMT.Homothety
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric
open scoped Manifold ContDiff Pointwise Bundle NNReal ENNReal
attribute [local instance] Classical.propDecidable
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M] [T2Space M]
theorem kJ7 (g : RiemannianMetric 3 M)
    {γ γ' : yW (M := M)} (D : aok g γ)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (H : aW → M)
    (σ : b4v)
    (hmatch : ∀ z : aW, ‖z‖ = r → D.map (r⁻¹ • z) = H z)
    (fq : ∀ z : q9, H z = γ' (σ.map z))
    {L : ℝ} (hL : 0 ≤ L)
    (sHp : ∀ x ∈ n7 ∩ {z | r ≤ ‖z‖},
      ∀ y ∈ n7 ∩ {z | r ≤ ‖z‖},
        g.edist (H x) (H y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖)
    (sHq : IntegrableOn (abV g H)
      ((closedBall (0 : aW) r)ᶜ ∩ n7) volume) :
    ∃ D' : aok g γ',
      D'.map = (closedBall (0 : aW) r).piecewise
        (fun z => D.map (r⁻¹ • z)) H ∧
      D'.area = D.area +
        ∫ z in (closedBall (0 : aW) r)ᶜ ∩ n7, abV g H z := by
  let : Jf M := ChartedSpace.locallyCompactSpace lQ M
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr lQ (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let F : aW → M := (closedBall (0 : aW) r).piecewise
    (fun z => D.map (r⁻¹ • z)) H
  have hin (z : aW) (hz : z ∈ closedBall (0 : aW) r) :
      r⁻¹ • z ∈ n7 := by
    rw [← kKc hr]
    exact smul_mem_smul_set hz
  let K : ℝ≥0 := NNReal.mk (D.axD * r⁻¹)
    (mul_nonneg D.aLK (inv_nonneg.mpr hr.le))
  let C : ℝ≥0 := max K (NNReal.mk L hL)
  have sHr : Qz K (fun z => D.map (r⁻¹ • z))
      (n7 ∩ {z : aW | ‖z‖ ≤ r}) := by
    intro x hx y hy
    have hx' : x ∈ closedBall (0 : aW) r := by
      simpa only [mem_closedBall, dist_zero_right, mem_ofPred_eq] using hx.2
    have hy' : y ∈ closedBall (0 : aW) r := by
      simpa only [mem_closedBall, dist_zero_right, mem_ofPred_eq] using hy.2
    have hb := D.bZR ⟨r⁻¹ • x, hin x hx'⟩ ⟨r⁻¹ • y, hin y hy'⟩
    change g.edist (D.map (r⁻¹ • x)) (D.map (r⁻¹ • y)) ≤ _
    rw [edist_dist, dist_eq_norm, ENNReal.coe_nnreal_eq]
    change _ ≤ ENNReal.ofReal (D.axD * r⁻¹) * ENNReal.ofReal ‖x - y‖
    simpa only [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
      ENNReal.ofReal_mul D.aLK, mul_assoc] using hb
  have sHs : Qz (NNReal.mk L hL) H
      (n7 ∩ {z : aW | r ≤ ‖z‖}) := by
    intro x hx y hy
    change g.edist (H x) (H y) ≤ _
    simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_eq_coe_nnreal hL] using sHp x hx y hy
  have zO : Qz C F n7 := by
    have hp := q6.g8q (convex_closedBall (0 : aW) 1)
      (fun z : aW => ‖z‖) continuous_norm.continuousOn r sHr sHs
      (fun z _ hz => hmatch z hz)
    have hball : closedBall (0 : aW) r = {z : aW | ‖z‖ ≤ r} := by
      ext z
      simp only [mem_closedBall, dist_zero_right, mem_ofPred_eq]
    change Qz C ((closedBall (0 : aW) r).piecewise
      (fun z => D.map (r⁻¹ • z)) H) n7
    rw [hball]
    exact hp
  have hdist : ∀ x y : c7y,
      g.edist (F x) (F y) ≤ ENNReal.ofReal (C : ℝ) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    change edist (F x) (F y) ≤ _
    simpa only [ENNReal.ofReal_coe_nnreal, edist_dist, dist_eq_norm] using
      zO x.property y.property
  have hsub : closedBall (0 : aW) r ⊆ n7 := closedBall_subset_closedBall hr1.le
  have sHt : IntegrableOn (abV g (fun z => D.map (r⁻¹ • z)))
      (closedBall (0 : aW) r) volume := by
    apply nRX g D.map (inv_ne_zero hr.ne')
    rw [kKc hr]
    exact D.a2y
  obtain ⟨hint, aeW⟩ := sFR g
    (fun z => D.map (r⁻¹ • z)) H r n7
    (by simpa only [inter_eq_left.mpr hsub] using sHt) sHq
  have kKg : dxr g F = D.area +
      ∫ z in (closedBall (0 : aW) r)ᶜ ∩ n7, abV g H z := by
    change (∫ z in n7, abV g F z) = _
    rw [aeW, inter_eq_left.mpr hsub, sHe g D.map hr]
    rfl
  let D' : aok g γ' := {
    map := F
    b4t := zO.continuousOn
    beY := nRZ g C.property hdist
    reparameterization := σ
    aBy := by
      intro z
      have hz : (z : aW) ∉ closedBall (0 : aW) r := by
        simpa only [mem_closedBall, dist_zero_right, z.property] using not_le.mpr hr1
      exact (piecewise_eq_of_notMem _ _ _ hz).trans (fq z)
    axD := C
    aLK := C.property
    bZR := hdist
    a2y := hint
    bKV := integral_nonneg (fun _ => Real.sqrt_nonneg _) }
  exact ⟨D', rfl, kKg⟩
end PoincareMT
end
section
open Set Filter Real
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT.LoopSpace
noncomputable def ay0 (r : ℝ) : ℝ := smoothTransition (2 - 4 * r ^ 2)
theorem eHX : Qv ℝ ∞ ay0 :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
theorem d3l (r : ℝ) : ay0 r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
theorem jgz {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ay0 r = 1 := by
  apply smoothTransition.one_of_one_le
  have hsq := (sq_le_sq₀ hr0 (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hr
  nlinarith
theorem jgA : ay0 1 = 0 := by
  apply smoothTransition.zero_of_nonpos
  norm_num
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
noncomputable def b85 (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M)) (z : aW) : M := by
  classical
  exact if z = 0 then p else C (ay0 ‖z‖, p, γ.extension (aCW z))
theorem sGH (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M))
    (h1 : ∀ z : q9, C (1, p, γ z) = p) :
    b85 C p γ =ᶠ[𝓝 0] (fun _ => p) := by
  classical
  filter_upwards [Metric.ball_mem_nhds (0 : aW)
    (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
  by_cases hw0 : w = 0
  · simp [b85, hw0]
  · have hw' : ‖w‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hw).le
    rw [b85, if_neg hw0, jgz (norm_nonneg w) hw']
    let z : q9 := ⟨aCW w, dj2 hw0⟩
    change C (1, p, γ.extension z.val) = p
    rw [γ.boundary]
    exact h1 z
theorem sGI (C : ℝ × (M × M) → M)
    (p : M) (γ : yW (M := M))
    (h1 : ∀ z : q9, C (1, p, γ z) = p)
    (hC : ∀ (t : I) (z : q9),
      Qg (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z)) :
    Qm (𝓡 2) (𝓡 3) 1 (b85 C p γ) := by
  classical
  intro w
  by_cases hw0 : w = 0
  · subst w
    exact contMDiffAt_const.congr_of_eventuallyEq
      (sGH C p γ h1)
  · let z : q9 := ⟨aCW w, dj2 hw0⟩
    let t : I := ⟨ay0 ‖w‖, d3l ‖w‖⟩
    have ht : Qg (𝓡 2) 𝓘(ℝ, ℝ) 1
        (fun v : aW => ay0 ‖v‖) w :=
      ((eHX.contDiffAt.comp w (contDiffAt_norm ℝ hw0)).of_le
        (by simp)).contMDiffAt
    have anc : Qg (𝓡 2) (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) 1
        (fun v => (ay0 ‖v‖, p, γ.extension (aCW v))) w :=
      ht.prodMk (contMDiffAt_const.prodMk (gl7 γ hw0))
    have hmain := (hC t z).comp_of_eq anc (by
      change (ay0 ‖w‖, p, γ.extension z.val) = ((t : ℝ), p, γ z)
      rw [γ.boundary])
    apply hmain.congr_of_eventuallyEq
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hw0] with v hv
    exact if_neg hv
theorem sGJ (C : ℝ × (M × M) → M)
    (h0 : ∀ p q, C (0, p, q) = q) (p : M) (γ : yW (M := M))
    (z : q9) : b85 C p γ z.val = γ z := by
  have hz0 : z.val ≠ 0 := by
    intro h
    simpa [h] using z.property
  rw [b85, if_neg hz0, z.property, jgA, h0,
    cYc z.property, γ.boundary]
end PoincareMT.LoopSpace
end
section
open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M] [T2Space M]
theorem sGV (g : RiemannianMetric n M)
    {f : aW → M} (p : aW) (R : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖) :
    IntegrableOn (abV g f) (closedBall p R) volume ∧
      (∫ z in closedBall p R, abV g f z) ≤
        (2 * L) ^ 2 * volume.real (closedBall p R) := by
  obtain ⟨hi, hb⟩ := g8m g isOpen_ball
    measure_ball_lt_top.ne hL (fun x hx y hy =>
      hf x (ball_subset_closedBall hx) y (ball_subset_closedBall hy))
  have heq := q6.cYd volume p R
  refine ⟨(integrableOn_congr_set_ae heq).mp hi, ?_⟩
  rwa [← setIntegral_congr_set heq, ← measureReal_congr heq]
theorem nRO (g : RiemannianMetric n M)
    {f : aW → M} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y : c7y,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖) :
    IntegrableOn (abV g f) n7 volume :=
  (sGV g 0 1 hL
    (fun x hx y hy => hf ⟨x, hx⟩ ⟨y, hy⟩)).1
theorem sGW (g : RiemannianMetric n M)
    {f : aW → M} (r : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ n7 ∩ {z | r ≤ ‖z‖},
      ∀ y ∈ n7 ∩ {z | r ≤ ‖z‖},
        g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖) :
    IntegrableOn (abV g f) ((closedBall (0 : aW) r)ᶜ ∩ n7) volume ∧
      (∫ z in (closedBall (0 : aW) r)ᶜ ∩ n7, abV g f z) ≤
        (2 * L) ^ 2 * volume.real ((closedBall (0 : aW) r)ᶜ ∩ n7) := by
  let U := (closedBall (0 : aW) r)ᶜ ∩ ball (0 : aW) 1
  have hU : IsOpen U := isClosed_closedBall.isOpen_compl.inter isOpen_ball
  have hsub : U ⊆ n7 ∩ {z | r ≤ ‖z‖} := by
    intro x hx
    refine ⟨ball_subset_closedBall hx.2, ?_⟩
    have h := hx.1
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at h
    exact h.le
  have hfinite : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  obtain ⟨hi, hb⟩ := g8m g hU hfinite hL
    (fun x hx y hy => hf x (hsub hx) y (hsub hy))
  have heq : U =ᵐ[volume] ((closedBall (0 : aW) r)ᶜ ∩ n7 : Set aW) := by
    filter_upwards [q6.cYd volume (0 : aW) 1] with z hz
    exact congrArg (fun b : Prop => z ∈ (closedBall (0 : aW) r)ᶜ ∧ b) hz
  refine ⟨(integrableOn_congr_set_ae heq).mp hi, ?_⟩
  rwa [← setIntegral_congr_set heq, ← measureReal_congr heq]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem nRP (g : RiemannianMetric n M)
    {F : aW → M} {ell : aW → ℝ} {z : aW} {K : ℝ≥0}
    (hell : Qs ℝ ell z)
    (hbound : ∀ᶠ y in 𝓝 z,
      g.edist (F y) (F z) ≤ K * ENNReal.ofReal |ell y - ell z|) :
    abV g F z = 0 := by
  let : Jf M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have hker : LinearMap.ker (fderiv ℝ ell z).toLinearMap ≤
      LinearMap.ker (mfderiv (𝓡 2) (𝓡 n) F z).toLinearMap := by
    intro v hv
    apply q6.sG0 hell (C := K) _ hv
    simpa +instances only [Real.norm_eq_abs] using! hbound
  have hdet : Matrix.det (xZ g F z) = 0 := by
    by_contra hne
    have hli := (jgH g F z).mp hne
    have hinj := LinearMap.injective_of_linearIndependent
      (f := (mfderiv (𝓡 2) (𝓡 n) F z).toLinearMap)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq hli
    have hzero := LinearMap.ker_eq_bot.mpr hinj
    have hnonzero := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (fderiv ℝ ell z).toLinearMap) (by simp [aW])
    exact hnonzero (le_bot_iff.mp (hker.trans_eq hzero))
  simp only [abV, hdet, max_self, Real.sqrt_zero]
theorem nRQ (g : RiemannianMetric n M)
    {F : aW → M} {ell : aW → ℝ} {S : Set aW}
    (hS : IsOpen S) {L K : ℝ≥0} (hell : Qz L ell S)
    (hbound : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (F x) (F y) ≤ K * ENNReal.ofReal |ell x - ell y|) :
    (∀ᵐ z ∂volume.restrict S, abV g F z = 0) ∧
      IntegrableOn (abV g F) S volume ∧
      (∫ z in S, abV g F z) = 0 := by
  have hzero : ∀ᵐ z ∂volume.restrict S, abV g F z = 0 := by
    filter_upwards [hell.ae_differentiableWithinAt (μ := volume) hS.measurableSet,
      ae_restrict_mem hS.measurableSet] with z hz hzS
    apply nRP g (K := K)
      (hz.differentiableAt (hS.mem_nhds hzS))
    filter_upwards [hS.mem_nhds hzS] with y hy
    exact hbound y hy z hzS
  have hi : Integrable (fun _ : aW => (0 : ℝ)) (volume.restrict S) :=
    integrable_zero aW ℝ (volume.restrict S)
  refine ⟨hzero, hi.congr (Filter.EventuallyEq.symm hzero), ?_⟩
  rw [integral_congr_ae hzero, integral_zero]
theorem sG1
    (g : RiemannianMetric n M) {F : aW → M} {S : Set aW}
    (hS : MeasurableSet S)
    (hlocal : ∀ z ∈ S, ∃ (ell : aW → ℝ) (U : Set aW) (L K : ℝ≥0),
      IsOpen U ∧ z ∈ U ∧ Qz L ell U ∧
      ∀ x ∈ U, ∀ y ∈ U, g.edist (F x) (F y) ≤ K * ENNReal.ofReal |ell x - ell y|) :
    (∀ᵐ z ∂volume.restrict S, abV g F z = 0) ∧
      IntegrableOn (abV g F) S volume ∧
      (∫ z in S, abV g F z) = 0 := by
  have hzero : ∀ᵐ z ∂volume, z ∈ S → abV g F z = 0 := by
    apply q6.nRR volume (HereditarilyLindelofSpace.isLindelof S)
    intro z hz
    obtain ⟨ell, U, L, K, hU, hzU, hell, hbound⟩ := hlocal z hz
    have heq := (nRQ g hU hell hbound).1
    exact ⟨U, hU.mem_nhds hzU, (ae_restrict_iff' hU.measurableSet).mp heq⟩
  have hz : ∀ᵐ z ∂volume.restrict S, abV g F z = 0 :=
    (ae_restrict_iff' hS).mpr hzero
  have hi : Integrable (fun _ : aW => (0 : ℝ)) (volume.restrict S) :=
    integrable_zero aW ℝ (volume.restrict S)
  refine ⟨hz, hi.congr (Filter.EventuallyEq.symm hz), ?_⟩
  rw [integral_congr_ae hz, integral_zero]
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology unitInterval
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M] [T2Space M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
theorem jgr (g : RiemannianMetric 3 M)
    (hcompact : Ja (univ : Set M)) (basepoint : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M basepoint)) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ source : beX (M := M),
      source.basepoint = basepoint →
      (∀ c, ayZ g (source.family c) < ζ) → source.cYb = 1 := by
  obtain ⟨ζ, hζ, ate⟩ := nRh g hcompact
  refine ⟨ζ, hζ, ?_⟩
  intro source hbase uj
  obtain ⟨H, h0, h1, nT⟩ :=
    ate ⟨source.family, source.continuous⟩ uj
  exact sFM source (by simpa only [hbase] using hpi)
    dME H h0 h1 (fun t c hc => nT t c source.basepoint hc)
theorem jgs (g : RiemannianMetric 3 M)
    (hcompact : Ja (univ : Set M)) (hconnected : IsConnected (univ : Set M))
    (basepoint : M) (hpi : Subsingleton (HomotopyGroup.Pi 2 M basepoint)) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ source : C(abk, yW (M := M)),
      (∀ c, ayZ g (source c) < ζ) →
        source.Homotopic (dxp basepoint) := by
  obtain ⟨ζ, hζ, ate⟩ := nRh g hcompact
  refine ⟨ζ, hζ, ?_⟩
  intro source uj
  obtain ⟨H, h0, h1, -⟩ := ate source uj
  apply sFN hconnected basepoint hpi
    dME source
  exact ⟨{ toFun := H
           continuous_toFun := H.continuous
           map_zero_left := h0
           map_one_left := h1 }⟩
end PoincareMT.LoopSpace
end
section
open Set MeasureTheory TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qn M] [Qy M] [T3Space M]
  [Qe (Qa ℝ (Fin (n + 1))) M]
  [Qf (𝓡 (n + 1)) ∞ M]
  (g : RiemannianMetric (n + 1) M)
  {f : M → ℝ} (hf : Qm (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
local instance aeZ7 :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
include hf hreg in
theorem kVx
    {h : M → ℝ} (hh : Je h) (hc : HasCompactSupport h)
    (hs : tsupport h ⊆ U) :
    (∫ x in (U : Set M), h x * g.cV x (g.gradient f x)
      ∂g.e6) =
    ∫ c : ℝ, ∫ z, h (aai f U c z)
      ∂g.awL hf U hreg c := by
  classical
  let : Jf M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin (n + 1))) M
  let eAt : ∀ p : M, p ∈ tsupport h →
      Qj (Qa ℝ (Fin (n + 1))) M := fun p hp =>
    Classical.choose (dLU hf U (hs hp) (hreg p (hs hp)))
  have kVA : ∀ (p : M) (hp : p ∈ tsupport h),
      p ∈ (eAt p hp).target := fun p hp =>
    (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).1
  have joj : ∀ (p : M) (hp : p ∈ tsupport h),
      (eAt p hp).target ⊆ U := fun p hp =>
    (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.1
  have jok : ∀ (p : M) (hp : p ∈ tsupport h),
      Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (eAt p hp) (eAt p hp).source :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.2.1
  have jol : ∀ (p : M) (hp : p ∈ tsupport h),
      Qd (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (eAt p hp).symm (eAt p hp).target :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.2.2.1
  have jom : ∀ (p : M) (hp : p ∈ tsupport h) (y : Qa ℝ (Fin (n + 1))),
      y ∈ (eAt p hp).source → f ((eAt p hp) y) = y 0 :=
    fun p hp => (Classical.choose_spec (dLU hf U (hs hp)
      (hreg p (hs hp)))).2.2.2.2
  have hcover : tsupport h ⊆ ⋃ p : tsupport h, (eAt p p.2).target := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x, hx⟩ (kVA x hx)
  obtain ⟨s, H, biK, cZe, eKW, e94⟩ :=
    Poincare.bRN.ocJ
      (fun p : tsupport h => (eAt p p.2).target)
      (fun p => (eAt p p.2).open_target)
      hh hc hcover
  have hlocal : ∀ i : s,
      (∫ x, H i x * g.cV x (g.gradient f x) ∂g.e6) =
      ∫ c : ℝ, ∫ z, H i (aai f U c z)
        ∂g.awL hf U hreg c := by
    intro i
    let p : tsupport h := i.1
    let e := eAt p p.2
    have htarget : e.target ⊆ U := joj p p.2
    exact g.tyZ hf U hreg e htarget
      (jom p p.2) (jok p p.2) (jol p p.2)
      (biK i) (cZe i) ((eKW i).trans inter_subset_left)
  have hleft : ∀ i : s, Integrable (fun x =>
      H i x * g.cV x (g.gradient f x)) g.e6 := by
    intro i
    exact g.hn6
      ((biK i).mul (g.cqP hf)) (cZe i).mul_right
  have hright : ∀ i : s, Integrable (fun c : ℝ =>
      ∫ z, H i (aai f U c z) ∂g.awL hf U hreg c) := by
    intro i
    let p : tsupport h := i.1
    let e := eAt p p.2
    have htarget : e.target ⊆ U := joj p p.2
    exact (ty0 g hf U hreg
      (eAt p p.2) htarget (jom p p.2) (jok p p.2)
      (jol p p.2) (biK i) (cZe i)
      ((eKW i).trans inter_subset_left))
  have hinner : ∀ (c : ℝ) (i : s), Integrable (fun z => H i (aai f U c z))
      (g.awL hf U hreg c) := fun c i =>
    g.hM8 hf U hreg c
      (biK i) (cZe i) (((eKW i).trans inter_subset_right).trans hs)
  calc
    (∫ x in (U : Set M), h x * g.cV x (g.gradient f x) ∂g.e6) =
        ∫ x, h x * g.cV x (g.gradient f x) ∂g.e6 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), zero_mul]
    _ = ∫ x, ∑ i : s, H i x * g.cV x (g.gradient f x) ∂g.e6 := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.sum_mul, e94]
    _ = ∑ i : s, ∫ x, H i x * g.cV x (g.gradient f x) ∂g.e6 :=
      integral_finsetSum _ (fun i _ => hleft i)
    _ = ∑ i : s, ∫ c : ℝ, ∫ z, H i (aai f U c z)
        ∂g.awL hf U hreg c := Finset.sum_congr rfl (fun i _ => hlocal i)
    _ = ∫ c : ℝ, ∑ i : s, ∫ z, H i (aai f U c z)
        ∂g.awL hf U hreg c :=
      (integral_finsetSum _ (fun i _ => hright i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with c
      rw [← integral_finsetSum _ (fun i _ => hinner c i)]
      apply integral_congr_ae
      filter_upwards [] with z
      exact e94 (aai f U c z)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qe (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
  [T3Space M] [T3Space N] [Qn M] [Qy M]
  [SecondCountableTopology M] [Qn N] [Qy N]
theorem ocr
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qj M N) {V : Set M} (hV : IsOpen V)
    (hVe : V ⊆ e.source)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ V, ∀ v : Qb (𝓡 n) z,
      h.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) ≤ C * g.cV z v)
    {F : N → ℝ≥0∞} (hF : Qq F e.target) :
    (∫⁻ y in e '' V, F y ∂h.e6) ≤
      ENNReal.ofReal C ^ n * ∫⁻ x in V, F (e x) ∂g.e6 := by
  classical
  let μ := (h.e6.restrict e.target).map e.symm
  have hm : AEMeasurable e.symm (h.e6.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hμ (s : Set M) (hs : MeasurableSet s) (hse : s ⊆ e.source) :
      μ s = h.e6 (e '' s) := by
    have hset : e.symm ⁻¹' s ∩ e.target = e '' s := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy.1, e.right_inv hy.2⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by simpa only [mem_preimage, e.left_inv (hse hx)], e.map_source (hse hx)⟩
    dsimp only [μ]
    rw [Measure.map_apply_of_aemeasurable hm hs,
      Measure.restrict_apply' e.open_target.measurableSet, hset]
  have hμV : μ.restrict V ≤ ENNReal.ofReal C ^ n • g.e6.restrict V := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.restrict_apply hs]
    rw [hμ (s ∩ V) (hs.inter hV.measurableSet) (inter_subset_right.trans hVe)]
    exact g.ckW h e hV hVe he hC hbound
      (hs.inter hV.measurableSet) inter_subset_right
  have hcomp : Qq (fun x => F (e x)) V :=
    hF.comp (e.continuousOn.mono hVe) (fun _ hx => e.map_source (hVe hx))
  have hi : Measurable (V.indicator (fun x => F (e x))) :=
    hcomp.measurable_piecewise continuousOn_const hV.measurableSet
  have aeF : (∫⁻ x in V, F (e x) ∂μ) = ∫⁻ y in e '' V, F y ∂h.e6 := by
    rw [← lintegral_indicator hV.measurableSet]
    rw [show μ = (h.e6.restrict e.target).map e.symm from rfl,
      lintegral_map' hi.aemeasurable hm]
    have heV : IsOpen (e '' V) := e.isOpen_image_of_subset_source hV hVe
    rw [← Measure.restrict_restrict_of_subset (show e '' V ⊆ e.target from by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hVe hx))]
    rw [← lintegral_indicator heV.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    by_cases hmem : e.symm y ∈ V
    · have him : y ∈ e '' V := ⟨e.symm y, hmem, e.right_inv hy⟩
      simp only [indicator_of_mem hmem, indicator_of_mem him, e.right_inv hy]
    · have him : y ∉ e '' V := by
        rintro ⟨x, hx, rfl⟩
        exact hmem (by rwa [e.left_inv (hVe hx)])
      simp only [indicator_of_notMem hmem, indicator_of_notMem him]
  rw [← aeF]
  exact (lintegral_mono' hμV le_rfl).trans_eq (by
    rw [lintegral_smul_measure, smul_eq_mul])
omit [SecondCountableTopology M] in
theorem tx0 [SecondCountableTopology N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qj M N) {V : Set M} (hV : IsOpen V)
    (hVe : V ⊆ e.source)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ V, ∀ v : Qb (𝓡 n) z,
      g.cV z v ≤ C * h.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v))
    {F : N → ℝ≥0∞} (hF : Qq F e.target) :
    (∫⁻ x in V, F (e x) ∂g.e6) ≤
      ENNReal.ofReal C ^ n * ∫⁻ y in e '' V, F y ∂h.e6 := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have hinv := g.cGW h e hD hVe hbound
  have wL : e.symm '' (e '' V) = V := by
    rw [image_image]
    exact Set.EqOn.image_eq_self (fun x hx => e.left_inv (hVe hx))
  have h := h.ocr g e.symm
    (e.isOpen_image_of_subset_source hV hVe)
    (by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hVe hx)) hei hC hinv
    (hF.comp e.continuousOn e.mapsTo)
  rw [wL] at h
  refine h.trans_eq (congrArg (fun z => ENNReal.ofReal C ^ n * z) ?_)
  apply setLIntegral_congr_fun (e.isOpen_image_of_subset_source hV hVe).measurableSet
  rintro _ ⟨x, hx, rfl⟩
  dsimp only [Function.comp_apply]
  rw [e.left_inv (hVe hx)]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  [Qe (Qa ℝ (Fin n)) N] [Qf (𝓡 n) ∞ N]
  [T3Space M] [T3Space N] [Qn M] [Qy M]
  [SecondCountableTopology M] [Qn N] [Qy N]
theorem kVj
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) {f : M → N}
    (hf : Qm (𝓡 n) (𝓡 n) ∞ f)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      g.inner x v w = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
    {U s : Set M} (hU : IsOpen U) (hinj : InjOn f U)
    (hs : MeasurableSet s) (hsU : s ⊆ U) :
    h.e6 (f '' s) = g.e6 s := by
  classical
  rcases isEmpty_or_nonempty M with hempty | hnonempty
  · simp only [eq_empty_of_isEmpty s, image_empty, measure_empty]
  have hbij (x : M) : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) :=
    g.aXJ h x (fun v w => (hinner x v w).symm)
  have hlocal := Poincare.cd8 hf hbij
  let e : Qj M N := OpenPartialHomeomorph.ofContinuousOpen
    (hinj.toPartialEquiv f U) hf.continuous.continuousOn hlocal.isOpenMap hU
  have heq : (e : M → N) = f := rfl
  have he : ContMDiffOn (𝓡 n) (𝓡 n) 1 e e.source := hf.of_le (by simp) |>.contMDiffOn
  have hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target := by
    rintro y ⟨x, hx, rfl⟩
    have hleft : ∀ᶠ z in 𝓝 x, e.symm (f z) = z := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact e.left_inv hz
    exact ((Poincare.cxZ (hf x) (hbij x)
      hleft).of_le (by simp)).contMDiffWithinAt
  have hnorm (x : M) (v : Qb (𝓡 n) x) :
      g.cV x v = h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) :=
    congrArg Real.sqrt (hinner x v v)
  have j4 := g.ckW h e hU
    (show U ⊆ e.source from Subset.rfl) he (by norm_num : (0 : ℝ) < 1)
    (fun z _ v => by rw [← hnorm]; simp) hs hsU
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have yQ := g.cGW h e hD
    (show U ⊆ e.source from Subset.rfl)
    (C := 1) (fun z _ v => by rw [hnorm]; simp)
  have dx4 : ∀ z ∈ e.target, ∀ v : Qb (𝓡 n) z,
      g.cV (e.symm z) (mfderiv (𝓡 n) (𝓡 n) e.symm z v) ≤
        1 * h.cV z v := yQ
  have jG := g.joa h e hei
    (by norm_num : (0 : ℝ) < 1) dx4 hs hsU
  exact le_antisymm (by simpa only [heq, ENNReal.ofReal_one, one_pow, one_mul] using j4)
    (by simpa only [heq, ENNReal.ofReal_one, one_pow, one_mul] using jG)
theorem tx5
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) {f : M → N}
    (hf : Qm (𝓡 n) (𝓡 n) ∞ f)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      g.inner x v w = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w))
    (p : M) (r : ℝ) (hinj : InjOn f (g.ball p r)) :
    g.e6 (g.ball p r) ≤ h.e6 (h.ball (f p) r) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hball : IsOpen (g.ball p r) :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  rw [← g.kVj h hf hinner
    hball hinj hball.measurableSet Subset.rfl]
  apply measure_mono
  rintro _ ⟨x, hx, rfl⟩
  exact (g.cN9 h hf hinner p x).trans_lt hx
end PoincareMT.RiemannianMetric
end
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.RiemannianMetric
private theorem sWH
    {E : Type*} [Qi E] [Ql ℝ E]
    [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B v v := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
      let := h
      refine ⟨1, by norm_num, fun v => ?_⟩
      simp [Subsingleton.elim v 0]
  | inr h =>
      let := h
      have hs : (Metric.sphere (0 : E) 1).Nonempty :=
        NormedSpace.sphere_nonempty.mpr (by norm_num)
      have hc : Continuous (fun v : E => B v v) := by fun_prop
      obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hc.continuousOn
      have hwn : ‖w‖ = 1 := by simpa using hw
      have hw0 : w ≠ 0 := by intro hw0; simp [hw0] at hwn
      refine ⟨B w w, hpos w hw0, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, ne_of_gt hn]
      have hl : B w w ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hu
      simp only [map_smul, smul_apply, smul_eq_mul] at hl
      have hm := mul_le_mul_of_nonneg_left hl (sq_nonneg ‖v‖)
      have heq : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) = B v v := by
        field_simp
      rw [heq] at hm
      simpa [mul_comm] using hm
noncomputable def cyF
    {n : ℕ}
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qv ℝ ∞ B)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) :
    RiemannianMetric n (Qa ℝ (Fin n)) where
  inner := B
  symm := hsymm
  pos := hpos
  isVonNBounded x := by
    obtain ⟨c, hc, hbound⟩ := sWH (B x) (hpos x)
    change Bornology.IsVonNBounded ℝ {v : Qa ℝ (Fin n) | B x v v < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ (Qa ℝ (Fin n)) (c⁻¹ + 1)).subset
    intro v hv
    change B x v v < 1 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 < c⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hc]
      nlinarith [hbound v]
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_section]
    convert! hB.contDiffAt.contMDiffAt using 1
    ext y v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
theorem kNV
    {n : ℕ} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Jc ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < B x v v) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n)))
      (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ x ∈ V, g.jd x = B x := by
  obtain ⟨f, _, hf⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.mp (hU.mem_nhds hp)
  let δ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let C : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ :=
    fun x => f x • B x + (1 - f x) • δ
  have hCa (x v w : Qa ℝ (Fin n)) :
      C x v w = f x * B x v w + (1 - f x) * inner ℝ v w := rfl
  have hfs : Qv ℝ ∞ (fun x => f x) := contMDiff_iff_contDiff.mp f.contMDiff
  have hC : Qv ℝ ∞ C := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have fO : Qw ℝ ∞ (fun y => f y • B y) x := by
      by_cases hx : x ∈ tsupport f
      · exact hfs.contDiffAt.smul ((hB x (hf hx)).contDiffAt (hU.mem_nhds (hf hx)))
      · apply (contDiffAt_const (c := (0 : Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) →L[ℝ] ℝ))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
    exact fO.add ((contDiffAt_const.sub hfs.contDiffAt).smul contDiffAt_const)
  have hCs : ∀ x v w, C x v w = C x w v := by
    intro x v w
    rw [hCa, hCa]
    by_cases hx : f x = 0
    · simp [hx, real_inner_comm]
    · have hxU := hf (subset_tsupport f (Function.mem_support.mpr hx))
      rw [hsymm x hxU v w, real_inner_comm v w]
  have hCp : ∀ x v, v ≠ 0 → 0 < C x v v := by
    intro x v hv
    rw [hCa]
    by_cases hx : f x = 0
    · simpa [hx] using real_inner_self_pos.mpr hv
    · have hxU := hf (subset_tsupport f (Function.mem_support.mpr hx))
      have hfp : 0 < f x := lt_of_le_of_ne f.nonneg (Ne.symm hx)
      have hnonneg : 0 ≤ (1 - f x) * inner ℝ v v :=
        mul_nonneg (sub_nonneg.mpr f.le_one) real_inner_self_nonneg
      exact add_pos_of_pos_of_nonneg (mul_pos hfp (hpos x hxU v hv)) hnonneg
  let g := cyF C hC hCs hCp
  have heq : ∀ᶠ x in 𝓝 p, g.jd x = B x := by
    filter_upwards [f.eventuallyEq_one] with x hx
    change C x = B x
    ext v w
    rw [hCa, show f x = 1 from hx]
    ring
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) heq)
  exact ⟨g, V, hVo, hpV, fun x hx => (hV hx).1, fun x hx => (hV hx).2⟩
theorem aIZ
    {n : ℕ} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) {p : Qa ℝ (Fin n)} (hp : p ∈ U)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Jc ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < B x v v) :
    ∃ (g : RiemannianMetric n (Qa ℝ (Fin n)))
      (_D : aO g) (V : Set (Qa ℝ (Fin n))),
      IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        ∀ x ∈ V, g.jd x = B x := by
  obtain ⟨g, V, hV⟩ := kNV hU hp B hB hsymm hpos
  exact ⟨g, g.a6k, V, hV⟩
end PoincareMT.RiemannianMetric
end
section
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
theorem nS7
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (x : M) (hpi : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ f : aZ → M, Qm (𝓡 2) (𝓡 n) ∞ f ∧
      ¬ aFp f := by
  let := hpi
  obtain ⟨f, hf⟩ := q6.sJc 1 x
  let : Jf M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨g, hg, hhom⟩ := q6.sJd
    (E := Qa ℝ (Fin 2)) (F := Qa ℝ (Fin n)) f
  refine ⟨g, hg, ?_⟩
  rintro ⟨_, y, aag⟩
  apply hf
  exact ⟨y, hhom.symm.trans aag⟩
end PoincareMT
end
section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nQT (D : aO g) (x : M)
    (v : Fin 4 → Qb (𝓡 n) x) :
    Qp (fun y => D.wX y
      (fun i => FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) x := by
  choose S hS hsmooth using fun i : Fin 4 =>
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) (v i)
  have hinter : (⋂ i, S i) ∈ 𝓝 x := Filter.iInter_mem.mpr hS
  obtain ⟨U, hUS, hUopen, hxU⟩ := mem_nhds_iff.mp hinter
  have sEV (i : Fin 4) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (FiberBundle.extend (Qa ℝ (Fin n)) (v i))) U :=
    (hsmooth i).mono (hUS.trans (Set.iInter_subset S i))
  exact (D.sEW hUopen _ sEV).continuousOn.continuousAt
    (hUopen.mem_nhds hxU)
theorem sEX (D : aO g) (x : M) :
    ∃ B > 0, ∀ᶠ y in 𝓝 x, ∀ v : Fin 4 → Qb (𝓡 n) y,
      |D.wX y v| ≤ B * ∏ i, g.cV y (v i) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qr (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let b := g.orthonormalBasis x
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let L (y : M) : Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) x :=
    (e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ y)
  let K (y : M) : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) y :=
    (e.symmL ℝ y) ∘L (e.continuousLinearMapAt ℝ x)
  let S (y : M) : ℝ :=
    ∑ p : Fin 4 → Fin (Module.finrank ℝ (Qb (𝓡 n) x)),
      (D.wX y (fun i =>
        FiberBundle.extend (Qa ℝ (Fin n)) (b (p i)) y)) ^ 2
  have hS : Qp S x := by
    dsimp [S]
    apply tendsto_finsetSum
    intro p _
    exact (nQT D x (fun i => b (p i))).pow 2
  let C := Real.sqrt (S x) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have ae3 : ∀ᶠ y in 𝓝 x, Real.sqrt (S y) < C :=
    hS.sqrt.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  have hL : ∀ᶠ y in 𝓝 x, ‖L y‖ < 2 :=
    eventually_norm_symmL_trivializationAt_self_comp_lt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x one_lt_two
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  refine ⟨16 * C, by positivity, ?_⟩
  filter_upwards [ae3, hL, e.open_baseSet.mem_nhds hx] with y hyC hyL hy
  intro v
  have hKL (w : Qb (𝓡 n) y) : K y (L y w) = w := by
    simp only [K, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hy]
  have hK (w : Qb (𝓡 n) x) :
      K y w = FiberBundle.extend (Qa ℝ (Fin n)) w y := by
    simp only [K, ContinuousLinearMap.comp_apply, FiberBundle.extend]
    rw [e.symmL_apply hy, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
  obtain ⟨A, hA⟩ := D.ene y
  let A' := A.compLinearMap (fun _ : Fin 4 => (K y).toLinearMap)
  have hbound := kJo b A' (fun i => L y (v i))
  have heval : A' (fun i => L y (v i)) = D.wX y v := by
    dsimp [A']
    simp only [hKL, ← hA]
  have hcoeff (p : Fin 4 → Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      A' (fun i => b (p i)) = D.wX y (fun i =>
        FiberBundle.extend (Qa ℝ (Fin n)) (b (p i)) y) := by
    dsimp [A']
    simp only [hK, ← hA]
  rw [heval] at hbound
  simp only [hcoeff] at hbound
  change (D.wX y v) ^ 2 ≤ S y * ∏ i, ‖L y (v i)‖ ^ 2 at hbound
  have hSn : 0 ≤ S y := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSC : S y ≤ C ^ 2 := by
    nlinarith [Real.sq_sqrt hSn, Real.sqrt_nonneg (S y)]
  have hnorm (i : Fin 4) : ‖L y (v i)‖ ≤ 2 * ‖v i‖ :=
    ((L y).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hyL.le (norm_nonneg _))
  have hprod : (∏ i, ‖L y (v i)‖ ^ 2) ≤ 256 * (∏ i, ‖v i‖) ^ 2 := by
    calc
      (∏ i, ‖L y (v i)‖ ^ 2) ≤ ∏ i, (2 * ‖v i‖) ^ 2 := by
        apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
        intro i _
        gcongr
        exact hnorm i
      _ = 256 * (∏ i, ‖v i‖) ^ 2 := by
        norm_num [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
  have g76 (i : Fin 4) : g.cV y (v i) = ‖v i‖ := by
    exact (norm_eq_sqrt_real_inner (v i)).symm
  simp only [g76]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  calc
    (D.wX y v) ^ 2 ≤ S y * ∏ i, ‖L y (v i)‖ ^ 2 := hbound
    _ ≤ C ^ 2 * (256 * (∏ i, ‖v i‖) ^ 2) :=
      mul_le_mul hSC hprod (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
    _ = (16 * C * ∏ i, ‖v i‖) ^ 2 := by ring
theorem nQ1 [CompactSpace M] (D : aO g) :
    ∃ B > 0, ∀ x : M, ∀ v : Fin 4 → Qb (𝓡 n) x,
      |D.wX x v| ≤ B * ∏ i, g.cV x (v i) := by
  classical
  choose C hC hbound using sEX D
  choose U hUsub hUopen hUmem using fun x => mem_nhds_iff.mp (hbound x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUmem x⟩)
  have hsum : 0 ≤ ∑ x ∈ s, C x := Finset.sum_nonneg (fun x _ => (hC x).le)
  refine ⟨1 + ∑ x ∈ s, C x, by linarith, ?_⟩
  intro x v
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have hle : C y ≤ 1 + ∑ z ∈ s, C z := by
    have := Finset.single_le_sum (fun z _ => (hC z).le) hy
    linarith
  exact (hUsub y hxy v).trans (mul_le_mul_of_nonneg_right hle
    (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma cq7
    {V W : (x : M) → Qb (𝓡 n) x} {x : M}
    (hV : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) x)
    (hW : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => g.inner y (V y) (W y)) x := by
  have h := ((g.contMDiff x).clm_bundle_apply hV).clm_bundle_apply hW
  simpa using (contMDiffAt_totalSpace.mp h).2
theorem jgJ (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x} {x : M}
    (hV : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% V) x)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (V y) (V y)) x v =
      2 * g.inner x (D.connection V x v) (V x) := by
  have h := D.mvfderiv_inner (FiberBundle.extend (Qa ℝ (Fin n)) v) hV hV
  simp only [aiR, FiberBundle.extend_apply_self] at h
  rw [g.symm x (V x)] at h
  linarith
theorem sHy (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    (X Y : (x : M) → Qb (𝓡 n) x) {x : M}
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) x) :
    D.axg (fun y => g.inner y (V y) (V y)) X Y x =
      2 * g.inner x
        (D.connection (D.aiR Y V) x (X x) -
          D.connection V x (D.connection Y x (X x))) (V x) +
      2 * g.inner x (D.connection V x (Y x)) (D.connection V x (X x)) := by
  have hW := D.aPr hY (hV x)
  have hi := (cq7 (g := g) hW (hV x)).mdifferentiableAt (by simp)
  have hderiv := D.mvfderiv_inner X (hW.mdifferentiableAt (by simp))
    ((hV x).mdifferentiableAt (by simp))
  have hnorm (y : M) (v : Qb (𝓡 n) y) :=
    D.jgJ ((hV y).mdifferentiableAt (by simp)) v
  unfold axg
  simp_rw [hnorm]
  dsimp only [aiR] at hi
  rw [mvfderiv_fun_mul (f := fun _ : M => (2 : ℝ)) mdifferentiableAt_const hi]
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply,
    smul_eq_mul]
  change 2 * mvfderiv (𝓡 n)
    (fun y => g.inner y (D.aiR Y V y) (V y)) x (X x) -
      2 * g.inner x (D.connection V x (D.connection Y x (X x))) (V x) = _
  rw [hderiv]
  simp only [aiR, map_sub, sub_apply]
  ring
theorem sHz (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    (x : M) (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => g.inner y (V y) (V y)) x u v =
      2 * g.inner x
        (D.connection (D.aiR
            (FiberBundle.extend (Qa ℝ (Fin n)) v) V) x u -
          D.connection V x
            (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v) x u)) (V x) +
      2 * g.inner x (D.connection V x v) (D.connection V x u) := by
  unfold k8
  rw [D.sHy hV _ _
    (FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)]
  simp only [FiberBundle.extend_apply_self]
theorem sHA (D : aO g)
    {V : (x : M) → Qb (𝓡 n) x}
    (hV : Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V))
    (x : M) :
    let b := g.orthonormalBasis x
    let E := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    D.laplacian (fun y => g.inner y (V y) (V y)) x =
      2 * ∑ i, g.inner x
        (D.connection (D.aiR (E i) V) x (b i) -
          D.connection V x (D.connection (E i) x (b i))) (V x) +
      2 * ∑ i, g.inner x (D.connection V x (b i)) (D.connection V x (b i)) := by
  dsimp only
  unfold laplacian
  simp_rw [D.sHz hV]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
theorem g8r (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (v : Qb (𝓡 n) x) :
    (∑ j, (D.k8 f x v (g.orthonormalBasis x j)) ^ 2) =
      g.inner x (D.connection (D.gradient f) x v) (D.connection (D.gradient f) x v) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp_rw [D.aHf hf]
  have h := (g.orthonormalBasis x).sum_inner_mul_inner
    (D.connection (D.gradient f) x v) (D.connection (D.gradient f) x v)
  convert h using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro j _
  change (inner ℝ (D.connection (D.gradient f) x v) (g.orthonormalBasis x j)) ^ 2 = _
  rw [real_inner_comm (g.orthonormalBasis x j), pow_two]
theorem sHB (D : aO g)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    let b := g.orthonormalBasis x
    let E := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    D.laplacian (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x =
      2 * ∑ i, g.inner x
        (D.connection (D.aiR (E i) (D.gradient f)) x (b i) -
          D.connection (D.gradient f) x (D.connection (E i) x (b i))) (D.gradient f x) +
      2 * ∑ i, ∑ j, (D.k8 f x (b i) (b j)) ^ 2 := by
  dsimp only
  rw [D.sHA (D.bp1 hf)]
  simp_rw [D.g8r (hf x)]
theorem sHC (D : aO g)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    D.laplacian (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x =
      2 * (∑ i, D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
        ![g.orthonormalBasis x i, g.orthonormalBasis x i, D.gradient f x]) +
      2 * ∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2 := by
  rw [D.sHB hf]
  simp_rw [D.nR3 hf]
theorem sHD (D : aO g)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (∑ i, D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, D.gradient f x]) =
      mvfderiv (𝓡 n) (D.laplacian f) x (D.gradient f x) +
        D.e4 x (D.gradient f x) (D.gradient f x) := by
  have hswap (a b c : Qb (𝓡 n) x) :
      D.curvature x a b c = -D.curvature x b a c := by
    unfold curvature abO
    have hbr := congrArg (fun F => F x) (VectorField.mlieBracket_swap (I := 𝓡 n)
      (V := FiberBundle.extend (Qa ℝ (Fin n)) b)
      (W := FiberBundle.extend (Qa ℝ (Fin n)) a))
    simp only [Pi.neg_apply] at hbr
    rw [hbr]
    simp only [map_neg]
    module
  have hterm (i) :
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
        ![g.orthonormalBasis x i, g.orthonormalBasis x i, D.gradient f x] =
      D.j7 (fun y v => D.k8 f y (v 0) (v 1)) x
        ![D.gradient f x, g.orthonormalBasis x i, g.orthonormalBasis x i] +
      D.jW x (D.gradient f x) (g.orthonormalBasis x i)
        (D.gradient f x) (g.orthonormalBasis x i) := by
    rw [D.nR4 hf]
    have h := D.gmd hf x
      (g.orthonormalBasis x i) (D.gradient f x) (g.orthonormalBasis x i)
    rw [hswap, map_neg, neg_neg, ← D.aha, g.symm] at h
    simpa only [jW, add_comm] using (sub_eq_iff_eq_add).mp h
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, D.nR5 hf]
  rfl
theorem d2w (D : aO g)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    D.laplacian (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x =
      2 * (∑ i, ∑ j, (D.k8 f x
        (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) +
      2 * mvfderiv (𝓡 n) (D.laplacian f) x (D.gradient f x) +
      2 * D.e4 x (D.gradient f x) (D.gradient f x) := by
  rw [D.sHC hf,
    D.sHD hf]
  ring
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kKm (D D' : aO g) (x : M) :
    D.z6 x = D'.z6 x := by
  simp only [z6, D.b86 D']
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
theorem n6x
    {f : (ℝ × ℝ) → ℝ} {f' : (ℝ × ℝ) →L[ℝ] ℝ} {h : ℝ → ℝ} {t : ℝ}
    (hf : HasStrictFDerivAt f f' (t, h t)) (hpos : 0 < f' (0, 1))
    (hh : Qp h t) (hzero : ∀ᶠ s in 𝓝 t, f (s, h s) = 0) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, h t), f q ≤ 0 ↔ q.2 ≤ h q.1 := by
  have hpair : Tendsto (fun q : ℝ × ℝ => (q, (q.1, h q.1)))
      (𝓝 (t, h t)) (𝓝 ((t, h t), (t, h t))) := by
    exact continuousAt_id.prodMk (continuousAt_fst.prodMk (hh.comp continuousAt_fst))
  have hbound := hpair.eventually (hf.isLittleO.bound (half_pos hpos))
  have hz := (continuousAt_fst : Qp Prod.fst (t, h t)).eventually hzero
  filter_upwards [hbound, hz] with q hq ajO
  have hdiff : q - (q.1, h q.1) = (q.2 - h q.1) • (0, 1) := by
    ext <;> simp
  have hn : ‖q - (q.1, h q.1)‖ = |q.2 - h q.1| := by
    simp [hdiff]
  rw [ajO, sub_zero, hn, hdiff, map_smul] at hq
  change |f q - (q.2 - h q.1) * f' (0, 1)| ≤
    f' (0, 1) / 2 * |q.2 - h q.1| at hq
  constructor
  · intro atw
    by_contra hbad
    have hp : 0 < q.2 - h q.1 := sub_pos.mpr (lt_of_not_ge hbad)
    rw [abs_of_pos hp] at hq
    have hb := (abs_le.mp hq).1
    nlinarith [mul_pos hp hpos]
  · intro hle
    by_cases he : q.2 = h q.1
    · have hqeq : q = (q.1, h q.1) := Prod.ext rfl he
      rw [hqeq, ajO]
    · have hn : q.2 - h q.1 < 0 := sub_neg.mpr (lt_of_le_of_ne hle he)
      rw [abs_of_neg hn] at hq
      have hb := (abs_le.mp hq).2
      nlinarith [mul_neg_of_neg_of_pos hn hpos]
end PoincareMT.Topology.Surface
namespace PoincareMT.Topology.Surface.ajc
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 2)) M] [Qf (𝓡 2) ∞ M]
  {F : Qj (Qa ℝ (Fin 2)) M}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
noncomputable def crK (i : Fin B.interface.count)
    (z : Qa ℝ (Fin 2)) : ℝ :=
  (m8 z).2 - B.interface.piece i (m8 z).1
noncomputable def crG (i : Fin B.interface.count) :
    Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  ((LinearMap.snd ℝ ℝ ℝ).toAffineMap -
    (B.interface.piece i).comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap).comp
      m8.toContinuousLinearMap.toLinearMap.toAffineMap
@[simp] theorem hv5 (i : Fin B.interface.count)
    (z : Qa ℝ (Fin 2)) : B.crG i z = B.crK i z := rfl
theorem teH (i : Fin B.interface.count) :
    (B.crG i).linear (m8.symm (0, 1)) = 1 := by
  simp [crG]
theorem n4w (i : Fin B.interface.count) :
    B.crG i (m8.symm
      (B.interface.cut i.castSucc,
        lo (B.interface.cut i.castSucc) + B.interface.height i.castSucc)) = 0 := by
  simp only [hv5, crK, m8.apply_symm_apply,
    (B.interface.ce8 i).1, sub_self]
theorem n4x (i : Fin B.interface.count) :
    B.crG i (m8.symm
      (B.interface.cut i.succ,
        lo (B.interface.cut i.succ) + B.interface.height i.succ)) = 0 := by
  simp only [hv5, crK, m8.apply_symm_apply,
    (B.interface.ce8 i).2, sub_self]
private theorem jmj
    (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ (B.interface.aKJ B.acq B.ajT i).parameter.target) :
    b4Z B.cuts.A B.cuts.B lo (t, B.aur i t) =
      ((B.interface.aKJ B.acq B.ajT i).parameter.symm t,
        B.interface.piece i
          ((B.interface.aKJ B.acq B.ajT i).parameter.symm t)) := by
  let C := B.interface.aKJ B.acq B.ajT i
  have hz : C.aur t ∈ Ioo (-B.cuts.radius) B.cuts.radius :=
    (C.ayI (C.parameter.map_target ht)).2
  have o8 := (sub_pos.mpr (B.cuts.separated _ hz)).ne'
  have u7 := C.parameter.right_inv ht
  rw [C.map_eq] at u7
  change eoW B.cuts.A B.cuts.B (C.parameter.symm t) (C.aur t) = t at u7
  have hx : B.cuts.A (C.aur t) +
      t * (B.cuts.B (C.aur t) - B.cuts.A (C.aur t)) = C.parameter.symm t := by
    have hm := congrArg (fun r => r * (B.cuts.B (C.aur t) - B.cuts.A (C.aur t))) u7
    dsimp [eoW] at hm
    rw [div_mul_cancel₀ _ o8] at hm
    linarith
  change b4Z B.cuts.A B.cuts.B lo (t, C.aur t) = _
  simp only [b4Z, hx]
  dsimp [fbJ.gpP.aur]
  simp [C]
theorem gpQ
    (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, B.aur i t),
      B.crK i (m8.symm
        (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ↔
          q.2 ≤ B.aur i q.1 := by
  let C := B.interface.aKJ B.acq B.ajT i
  let η := B.aur i t
  let x := C.parameter.symm t
  let f : (ℝ × ℝ) → ℝ := fun q =>
    (B.cuts.coordinates B.acq B.ajT q).2 -
      B.interface.piece i (B.cuts.coordinates B.acq B.ajT q).1
  have htC : t ∈ C.parameter.target := C.dk4 ht
  have fbK := C.gpR ht
  have hz : η ∈ Ioo (-B.cuts.radius) B.cuts.radius :=
    (C.ayI (C.parameter.map_target htC)).2
  have eJ5 : x ∈ B.domain := (C.ayI (C.parameter.map_target htC)).1
  have hsource : (t, η) ∈ (B.cuts.coordinates B.acq B.ajT).source :=
    C.fbL B.acq B.ajT
      ⟨ht, (C.c8z ht).1.le, le_rfl⟩
  have aqP : Qv ℝ ∞ (B.interface.piece i) := by
    rw [(B.interface.piece i).decomp]
    exact (B.interface.piece i).linear.toContinuousLinearMap.contDiff.add contDiff_const
  have hc := (B.cuts.eoL B.acq B.ajT).contDiffAt
    ((B.cuts.coordinates B.acq B.ajT).open_source.mem_nhds hsource)
  have hfc : Qw ℝ ∞ f (t, η) := hc.snd.sub (aqP.contDiffAt.comp _ hc.fst)
  have hA := ((B.cuts.dNT η hz).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
    (by simp)
  have hB := ((B.cuts.dk6 η hz).contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt
    (by simp)
  have hlo := ((B.ajT x eJ5).contDiffAt (B.acq.mem_nhds eJ5)).differentiableAt
    (by simp)
  have hmap := B.jmj i htC
  have hx : B.cuts.A η + t * (B.cuts.B η - B.cuts.A η) = x := congrArg Prod.fst hmap
  let v := deriv B.cuts.A η + t * (deriv B.cuts.B η - deriv B.cuts.A η)
  have aPC : Qo
      (fun z => B.cuts.A z + t * (B.cuts.B z - B.cuts.A z)) v η :=
    hA.hasDerivAt.add ((hB.hasDerivAt.sub hA.hasDerivAt).const_mul t)
  have hlo' : Qo lo (deriv lo x)
      (B.cuts.A η + t * (B.cuts.B η - B.cuts.A η)) := hx.symm ▸ hlo.hasDerivAt
  have hd : Qo (fun z => f (t, z))
      ((deriv lo x - (B.interface.piece i).linear 1) * v + 1) η := by
    convert! ((hlo'.comp η aPC).add (hasDerivAt_id η)).sub
      ((B.interface.piece i).hasDerivAt.comp η aPC) using 1
    · funext z
      simp [f, B.cuts.a33, b4Z]
    · ring
  have hfderiv : fderiv ℝ f (t, η) (0, 1) =
      (deriv lo x - (B.interface.piece i).linear 1) * v + 1 := by
    have hd' := (hfc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt η
      ((hasDerivAt_const η t).prodMk (hasDerivAt_id η))
    exact hd'.unique hd
  have mo : 0 < fderiv ℝ f (t, η) (0, 1) := by
    rw [hfderiv]
    have hp := B.interface.jmk i x fbK
    have hg : 0 < B.cuts.B η - B.cuts.A η := sub_pos.mpr (B.cuts.separated η hz)
    change 0 < dyA B.cuts.A B.cuts.B
      (x, (η, (B.interface.piece i).linear 1 - deriv lo x)) at hp
    unfold dyA at hp
    have hn : 0 <
        (1 - deriv B.cuts.A η * ((B.interface.piece i).linear 1 - deriv lo x)) *
            (B.cuts.B η - B.cuts.A η) -
          (x - B.cuts.A η) * ((deriv B.cuts.B η - deriv B.cuts.A η) *
            ((B.interface.piece i).linear 1 - deriv lo x)) :=
      (div_pos_iff_of_pos_right (sq_pos_of_pos hg)).mp hp
    have hid :
        (1 - deriv B.cuts.A η * ((B.interface.piece i).linear 1 - deriv lo x)) *
            (B.cuts.B η - B.cuts.A η) -
          (x - B.cuts.A η) * ((deriv B.cuts.B η - deriv B.cuts.A η) *
            ((B.interface.piece i).linear 1 - deriv lo x)) =
        (B.cuts.B η - B.cuts.A η) *
          ((deriv lo x - (B.interface.piece i).linear 1) * v + 1) := by
      rw [← hx]
      dsimp [v]
      ring
    rw [hid] at hn
    exact (mul_pos_iff_of_pos_left hg).mp hn
  have hh : Qp (B.aur i) t :=
    ((C.cPe B.ajT).continuousOn t htC).continuousAt
      (C.parameter.open_target.mem_nhds htC)
  have hzero : ∀ᶠ s in 𝓝 t, f (s, B.aur i s) = 0 := by
    filter_upwards [C.parameter.open_target.mem_nhds htC] with s hs
    have h := B.jmj i hs
    change (B.cuts.coordinates B.acq B.ajT (s, B.aur i s)).2 -
      B.interface.piece i (B.cuts.coordinates B.acq B.ajT (s, B.aur i s)).1 = 0
    rw [B.cuts.a33, h]
    exact sub_self _
  simpa only [crK, m8.apply_symm_apply] using
    n6x (hfc.hasStrictFDerivAt (by simp)) mo hh hzero
theorem jml
    {q : Qa ℝ (Fin 2)}
    (hq : (m8 q).1 ∈ Icc (0 : ℝ) 1)
    (ju : (m8 q).2 = B.height (m8 q).1) :
    ∀ᶠ z in 𝓝 q, z ∈ B.rE ↔
      ∃ i : Fin B.interface.count,
        (m8 q).1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ) ∧
        (B.cut i.castSucc = (m8 q).1 →
          B.cut i.castSucc ≤ (m8 z).1) ∧
        ((m8 q).1 = B.cut i.succ →
          (m8 z).1 ≤ B.cut i.succ) ∧
        (m8 z).2 ≤ B.aur i (m8 z).1 := by
  have hpos : 0 < (m8 q).2 := ju ▸ B.height_pos hq
  have hsnd := (continuous_snd.comp m8.continuous).continuousAt.eventually
    (Ioi_mem_nhds hpos)
  have hcell : ∀ᶠ z in 𝓝 q, ∀ i : Fin B.interface.count,
      (m8 z).1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ) ↔
        (m8 q).1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ) ∧
        (B.cut i.castSucc = (m8 q).1 →
          B.cut i.castSucc ≤ (m8 z).1) ∧
        ((m8 q).1 = B.cut i.succ →
          (m8 z).1 ≤ B.cut i.succ) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Qp (fun z => (m8 z).1) q :=
      (continuous_fst.comp m8.continuous).continuousAt
    by_cases hi : (m8 q).1 ∈ Icc (B.cut i.castSucc) (B.cut i.succ)
    · have hleft : ∀ᶠ z in 𝓝 q,
          B.cut i.castSucc ≠ (m8 q).1 →
            B.cut i.castSucc < (m8 z).1 := by
        by_cases he : B.cut i.castSucc = (m8 q).1
        · exact Eventually.of_forall (fun _ hn => False.elim (hn he))
        · exact (hc.eventually (Ioi_mem_nhds (lt_of_le_of_ne hi.1 he))).mono
            (fun _ hz _ => hz)
      have hright : ∀ᶠ z in 𝓝 q,
          (m8 q).1 ≠ B.cut i.succ →
            (m8 z).1 < B.cut i.succ := by
        by_cases he : (m8 q).1 = B.cut i.succ
        · exact Eventually.of_forall (fun _ hn => False.elim (hn he))
        · exact (hc.eventually (Iio_mem_nhds (lt_of_le_of_ne hi.2 he))).mono
            (fun _ hz _ => hz)
      filter_upwards [hleft, hright] with z hl hr
      simp only [hi, true_and, mem_Icc]
      constructor
      · exact fun hz => ⟨fun _ => hz.1, fun _ => hz.2⟩
      · rintro ⟨hzl, hzr⟩
        constructor
        · by_cases he : B.cut i.castSucc = (m8 q).1
          · exact hzl he
          · exact (hl he).le
        · by_cases he : (m8 q).1 = B.cut i.succ
          · exact hzr he
          · exact (hr he).le
    · filter_upwards [hc.eventually (isClosed_Icc.isOpen_compl.mem_nhds hi)] with z hz
      simp only [hi, false_and]
      exact iff_false_intro hz
  filter_upwards [hsnd, hcell] with z hz hc
  simp only [rE, mem_iUnion, dNU, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, _, htop⟩
    exact ⟨i, (hc i).mp hi |>.1, (hc i).mp hi |>.2.1, (hc i).mp hi |>.2.2, htop⟩
  · rintro ⟨i, hi, hl, hr, htop⟩
    exact ⟨i, (hc i).mpr ⟨hi, hl, hr⟩, hz.le, htop⟩
theorem teI
    (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, B.aur i t),
      m8.symm q ∈ B.rE ↔
        B.crK i (m8.symm
          (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 := by
  have hti : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ) := ⟨ht.1.le, ht.2.le⟩
  have hI : t ∈ Icc (0 : ℝ) 1 := by
    rw [← B.dkT]
    exact mem_iUnion.mpr ⟨i, hti⟩
  have hg := B.jml
    (q := m8.symm (t, B.aur i t))
    (by simpa using hI) (by simp [B.ce4 hti])
  have hcont : Qp (fun q : ℝ × ℝ => m8.symm q)
      (t, B.aur i t) := m8.symm.continuous.continuousAt
  filter_upwards [hcont.eventually hg, B.gpQ i hti] with q hq hs
  simp only [m8.apply_symm_apply] at hq
  rw [hq, hs]
  have huniq (j : Fin B.interface.count)
      (hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ)) : j = i := by
    apply le_antisymm
    · by_contra hn
      have hij : i.succ ≤ j.castSucc := by
        change (i : ℕ) + 1 ≤ j
        exact lt_of_not_ge hn
      exact (not_lt_of_ge ((B.aof.monotone hij).trans hj.1)) ht.2
    · by_contra hn
      have hji : j.succ ≤ i.castSucc := by
        change (j : ℕ) + 1 ≤ i
        exact lt_of_not_ge hn
      exact (not_lt_of_ge (hj.2.trans (B.aof.monotone hji))) ht.1
  constructor
  · rintro ⟨j, hj, _, _, hh⟩
    rwa [huniq j hj] at hh
  · intro hh
    exact ⟨i, hti, fun h => False.elim (ht.1.ne h),
      fun h => False.elim (ht.2.ne h), hh⟩
theorem kRL :
    F.symm '' B.carrier =
      (fun q : Qa ℝ (Fin 2) => m8.symm
        (B.cuts.coordinates B.acq B.ajT (m8 q))) '' B.rE := by
  rw [B.bOw, image_image]
  apply image_congr
  intro q hq
  have hsource : m8.symm
      (B.cuts.coordinates B.acq B.ajT (m8 q)) ∈ F.source :=
    (B.a2C hq).2
  exact F.left_inv hsource
theorem tex
    (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Ioo (B.cut i.castSucc) (B.cut i.succ)) :
    ∀ᶠ z in 𝓝 (m8.symm
      (B.cuts.coordinates B.acq B.ajT (t, B.aur i t))),
      z ∈ F.symm '' B.carrier ↔ B.crK i z ≤ 0 := by
  let G := B.cuts.coordinates B.acq B.ajT
  let q : ℝ × ℝ := (t, B.aur i t)
  have hti : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ) := ⟨ht.1.le, ht.2.le⟩
  have hq : q ∈ G.source :=
    (B.interface.aKJ B.acq B.ajT i).fbL
      B.acq B.ajT ⟨hti,
        ((B.interface.aKJ B.acq B.ajT i).c8z hti).1.le,
        le_rfl⟩
  have hv6 : Qp (fun z : Qa ℝ (Fin 2) => G.symm (m8 z))
      (m8.symm (G q)) := by
    apply (G.continuousAt_symm (G.map_source hq)).comp_of_eq
      m8.continuous.continuousAt
    exact m8.apply_symm_apply _
  have ae3 := hv6.eventually (by
    simpa only [m8.apply_symm_apply, G.left_inv hq] using
      B.teI i ht)
  have htarget := (G.open_target.preimage m8.continuous).mem_nhds
    (show m8 (m8.symm (G q)) ∈ G.target by
      simpa using G.map_source hq)
  filter_upwards [ae3, htarget] with z hz hzt
  change m8.symm (G.symm (m8 z)) ∈ B.rE ↔
    B.crK i (m8.symm (G (G.symm (m8 z)))) ≤ 0 at hz
  rw [G.right_inv hzt, m8.symm_apply_apply] at hz
  rw [← hz, B.kRL]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwG : m8 w ∈ G.source := (B.a2C hw).1.1.2
    change m8.symm (G.symm (m8
      (m8.symm (G (m8 w))))) ∈ B.rE
    simpa only [m8.apply_symm_apply, G.left_inv hwG,
      m8.symm_apply_apply] using hw
  · intro hw
    refine ⟨m8.symm (G.symm (m8 z)), hw, ?_⟩
    change m8.symm (G (m8
      (m8.symm (G.symm (m8 z))))) = z
    simp only [m8.apply_symm_apply, G.right_inv hzt,
      m8.symm_apply_apply]
private theorem n6y
    (i : Fin B.interface.count) {x : ℝ}
    (hx : x ∈ Icc (B.interface.cut i.castSucc) (B.interface.cut i.succ)) :
    let C := B.interface.aKJ B.acq B.ajT i
    ∀ᶠ t in 𝓝 (C.parameter x),
      (C.parameter.symm t ≤ x ↔ t ≤ C.parameter x) ∧
        (x ≤ C.parameter.symm t ↔ C.parameter x ≤ t) := by
  dsimp only
  let C := B.interface.aKJ B.acq B.ajT i
  have hd : Qo (fun y => B.interface.projection i y - B.interface.projection i x)
      (deriv (B.interface.projection i) x) x :=
    (((B.interface.c8A B.ajT i) x
      (B.interface.gpS i hx)).contDiffAt
        ((B.interface.kRM B.acq B.ajT i).mem_nhds
          (B.interface.gpS i hx))).differentiableAt (by simp)
            |>.hasDerivAt.sub_const _
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := fun y => B.interface.projection i y - B.interface.projection i x) (x₀ := x)
    (by rw [hd.deriv]; exact B.interface.jmm B.acq B.ajT i hx)
    (by exact sub_self _)
  have hinv := C.parameter.continuousAt_symm (C.parameter.map_source (C.eoX hx))
  have d4C := hinv.eventually (by
    simpa only [C.parameter.left_inv (C.eoX hx)] using hsign)
  filter_upwards [d4C, C.parameter.open_target.mem_nhds
    (C.parameter.map_source (C.eoX hx))] with t ht htC
  have htx : B.interface.projection i (C.parameter.symm t) = t := by
    rw [← C.map_eq, C.parameter.right_inv htC]
  rw [htx, ← C.map_eq] at ht
  constructor
  · have he := congrArg (fun z : SignType => z ≤ 0) ht
    simpa only [sign_nonpos_iff, sub_nonpos] using Iff.of_eq he.symm
  · have he := congrArg (fun z : SignType => 0 ≤ z) ht
    simpa only [sign_nonneg_iff, sub_nonneg] using Iff.of_eq he.symm
private theorem n6z
    (i j : Fin B.interface.count) {t : ℝ}
    (hi : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ))
    (hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ)) :
    let C := B.interface.aKJ B.acq B.ajT i
    ∀ᶠ s in 𝓝 t, B.aur i s ≤ B.aur j s ↔
      B.interface.piece i (C.parameter.symm s) ≤ B.interface.piece j (C.parameter.symm s) := by
  dsimp only
  let C := B.interface.aKJ B.acq B.ajT i
  have hti : t ∈ C.parameter.target := C.dk4 hi
  have hh : Qp (fun s => (s, B.aur i s)) t :=
    continuousAt_id.prodMk (((C.cPe B.ajT).continuousOn t hti).continuousAt
      (C.parameter.open_target.mem_nhds hti))
  have ae3 := hh.eventually (by
    simpa only [B.n6A hi hj] using
      B.gpQ j hj)
  filter_upwards [ae3, C.parameter.open_target.mem_nhds hti] with s hs hsC
  change B.crK j (m8.symm
    (B.cuts.coordinates B.acq B.ajT (s, B.aur i s))) ≤ 0 ↔
      B.aur i s ≤ B.aur j s at hs
  rw [crK, m8.apply_symm_apply, B.cuts.a33,
    B.jmj i hsC] at hs
  simpa only [sub_nonpos] using hs.symm
private theorem teJ
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (B.cut i.succ, B.interface.height i.succ),
      m8.symm q ∈ B.rE ↔
        (q.1 ≤ B.cut i.succ ∧ q.2 ≤ B.aur i q.1) ∨
        (B.cut i.succ ≤ q.1 ∧ q.2 ≤ B.aur j q.1) := by
  have hi : B.cut i.succ ∈ Icc (B.cut i.castSucc) (B.cut i.succ) :=
    ⟨(B.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  have hj : B.cut i.succ ∈ Icc (B.cut j.castSucc) (B.cut j.succ) := by
    rw [hij]
    exact ⟨le_rfl, (B.aof Fin.castSucc_lt_succ).le⟩
  have hI : B.cut i.succ ∈ Icc (0 : ℝ) 1 := by
    rw [← B.dkT]
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hg := B.jml
    (q := m8.symm (B.cut i.succ, B.interface.height i.succ))
    (by simpa using hI) (by simp [B.ce4 hi, (B.a1s i).2])
  have hc : Qp (fun q : ℝ × ℝ => m8.symm q)
      (B.cut i.succ, B.interface.height i.succ) := m8.symm.continuous.continuousAt
  filter_upwards [hc.eventually hg] with q hq
  simp only [m8.apply_symm_apply] at hq
  rw [hq]
  have hunique (k : Fin B.interface.count)
      (hk : B.cut i.succ ∈ Icc (B.cut k.castSucc) (B.cut k.succ)) : k = i ∨ k = j := by
    have hk₁ : k.castSucc ≤ i.succ := B.aof.le_iff_le.mp hk.1
    have hk₂ : i.succ ≤ k.succ := B.aof.le_iff_le.mp hk.2
    have he : (i : ℕ) + 1 = j := congrArg Fin.val hij
    have hk₁' : (k : ℕ) ≤ (i : ℕ) + 1 := hk₁
    have hk₂' : (i : ℕ) + 1 ≤ (k : ℕ) + 1 := hk₂
    rcases (show (k : ℕ) = i ∨ (k : ℕ) = j by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  constructor
  · rintro ⟨k, hk, hl, hr, htop⟩
    rcases hunique k hk with rfl | rfl
    · exact Or.inl ⟨hr rfl, htop⟩
    · exact Or.inr ⟨hij.symm ▸ hl (congrArg B.cut hij.symm), htop⟩
  · rintro (⟨kH, htop⟩ | ⟨kH, htop⟩)
    · exact ⟨i, hi, fun h => False.elim ((B.aof Fin.castSucc_lt_succ).ne h),
        fun _ => kH, htop⟩
    · refine ⟨j, hj, fun _ => hij ▸ kH, ?_, htop⟩
      intro h
      exact False.elim ((B.aof (Fin.castSucc_lt_succ (i := j))).ne
        ((congrArg B.cut hij.symm).trans h))
private theorem n6B
    (f g : ℝ →ᵃ[ℝ] ℝ) {x : ℝ} (hx : f x = g x) (y : ℝ) :
    f y - g y = (f.linear 1 - g.linear 1) * (y - x) := by
  have hf : f y - f x = (y - x) * f.linear 1 := by
    have h := f.linearMap_vsub y x
    simp only [vsub_eq_sub] at h
    rw [show y - x = (y - x) • (1 : ℝ) by simp, map_smul] at h
    exact h.symm
  have hg : g y - g x = (y - x) * g.linear 1 := by
    have h := g.linearMap_vsub y x
    simp only [vsub_eq_sub] at h
    rw [show y - x = (y - x) • (1 : ℝ) by simp, map_smul] at h
    exact h.symm
  rw [hx] at hf
  linarith
private theorem teK
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ s in 𝓝 (B.cut i.succ),
      (s ≤ B.cut i.succ →
        (if (B.interface.piece i).linear 1 ≤ (B.interface.piece j).linear 1 then
          B.aur j s ≤ B.aur i s else B.aur i s ≤ B.aur j s)) ∧
      (B.cut i.succ ≤ s →
        (if (B.interface.piece i).linear 1 ≤ (B.interface.piece j).linear 1 then
          B.aur i s ≤ B.aur j s else B.aur j s ≤ B.aur i s)) := by
  let C := B.interface.aKJ B.acq B.ajT i
  let x := B.interface.cut i.succ
  let t := B.cut i.succ
  have hi : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ) :=
    ⟨(B.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  have hj : t ∈ Icc (B.cut j.castSucc) (B.cut j.succ) := by
    dsimp [t]
    rw [hij]
    exact ⟨le_rfl, (B.aof Fin.castSucc_lt_succ).le⟩
  have hx : x ∈ Icc (B.interface.cut i.castSucc) (B.interface.cut i.succ) :=
    ⟨(B.interface.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  have htx : C.parameter x = t := by
    rw [C.map_eq]
    exact (B.interface.d4D i).2
  have hord := B.n6y i hx
  change ∀ᶠ s in 𝓝 (C.parameter x),
    (C.parameter.symm s ≤ x ↔ s ≤ C.parameter x) ∧
      (x ≤ C.parameter.symm s ↔ C.parameter x ≤ s) at hord
  rw [htx] at hord
  have w8 : B.interface.piece i x = B.interface.piece j x := by
    dsimp [x]
    rw [(B.interface.ce8 i).2, hij, ← (B.interface.ce8 j).1]
  let D := B.interface.aKJ B.acq B.ajT j
  have hxj : x ∈ Icc (B.interface.cut j.castSucc) (B.interface.cut j.succ) := by
    dsimp [x]
    rw [hij]
    exact ⟨le_rfl, (B.interface.aof Fin.castSucc_lt_succ).le⟩
  have teL : D.parameter x = t := by
    rw [D.map_eq]
    dsimp [x, t]
    rw [hij]
    exact (B.interface.d4D j).1
  have kRN := B.n6y j hxj
  change ∀ᶠ s in 𝓝 (D.parameter x),
    (D.parameter.symm s ≤ x ↔ s ≤ D.parameter x) ∧
      (x ≤ D.parameter.symm s ↔ D.parameter x ≤ s) at kRN
  rw [teL] at kRN
  filter_upwards [hord, kRN, B.n6z i j hi hj,
    B.n6z j i hj hi] with s hs hs' hc hc'
  have hdiff := n6B (B.interface.piece i) (B.interface.piece j) w8
    (C.parameter.symm s)
  have hdiff' := n6B (B.interface.piece i) (B.interface.piece j) w8
    (D.parameter.symm s)
  constructor <;> intro kH
  · have crL := hs.1.mpr kH
    have kRO := hs'.1.mpr kH
    split_ifs with h
    · apply hc'.mpr
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr kRO)]
    · apply hc.mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge h))
        (sub_nonpos.mpr crL)]
  · have crL := hs.2.mpr kH
    have kRO := hs'.2.mpr kH
    split_ifs with h
    · apply hc.mpr
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr crL)]
    · apply hc'.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr kRO)]
theorem teM
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (B.cut i.succ, B.interface.height i.succ),
      m8.symm q ∈ B.rE ↔
        if (B.interface.piece i).linear 1 ≤ (B.interface.piece j).linear 1 then
          B.crK i (m8.symm
            (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ∨
          B.crK j (m8.symm
            (B.cuts.coordinates B.acq B.ajT q)) ≤ 0
        else
          B.crK i (m8.symm
            (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 ∧
          B.crK j (m8.symm
            (B.cuts.coordinates B.acq B.ajT q)) ≤ 0 := by
  have hi : B.cut i.succ ∈ Icc (B.cut i.castSucc) (B.cut i.succ) :=
    ⟨(B.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  have hj : B.cut i.succ ∈ Icc (B.cut j.castSucc) (B.cut j.succ) := by
    rw [hij]
    exact ⟨le_rfl, (B.aof Fin.castSucc_lt_succ).le⟩
  have heq : B.aur j (B.cut i.succ) = B.interface.height i.succ := by
    rw [hij, (B.a1s j).1]
  have hsi := B.gpQ i hi
  have hsj := B.gpQ j hj
  rw [(B.a1s i).2] at hsi
  rw [heq] at hsj
  have ho := (continuousAt_fst : Qp Prod.fst
    (B.cut i.succ, B.interface.height i.succ)).eventually (B.teK i j hij)
  filter_upwards [B.teJ i j hij, ho, hsi, hsj]
    with q hq horder hiq hjq
  rw [hq]
  split_ifs with hslope
  · rw [hiq, hjq]
    simp only [if_pos hslope] at horder
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · intro h
      rcases le_total q.1 (B.cut i.succ) with hleft | hright
      · exact Or.inl ⟨hleft, h.elim id (fun hh => hh.trans (horder.1 hleft))⟩
      · exact Or.inr ⟨hright, h.elim (fun hh => hh.trans (horder.2 hright)) id⟩
  · rw [hiq, hjq]
    simp only [if_neg hslope] at horder
    constructor
    · rintro (⟨kH, h⟩ | ⟨kH, h⟩)
      · exact ⟨h, h.trans (horder.1 kH)⟩
      · exact ⟨h.trans (horder.2 kH), h⟩
    · intro h
      exact (le_total q.1 (B.cut i.succ)).elim
        (fun hs => Or.inl ⟨hs, h.1⟩) (fun hs => Or.inr ⟨hs, h.2⟩)
noncomputable def cPi (k : Fin (B.interface.count + 1)) :
    Qa ℝ (Fin 2) := m8.symm
      (B.interface.cut k, lo (B.interface.cut k) + B.interface.height k)
theorem teN
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ z in 𝓝 (B.cPi i.succ), z ∈ F.symm '' B.carrier ↔
      if (B.interface.piece i).linear 1 ≤ (B.interface.piece j).linear 1 then
        B.crK i z ≤ 0 ∨ B.crK j z ≤ 0
      else B.crK i z ≤ 0 ∧ B.crK j z ≤ 0 := by
  let G := B.cuts.coordinates B.acq B.ajT
  let q : ℝ × ℝ := (B.cut i.succ, B.interface.height i.succ)
  have hi : B.cut i.succ ∈ Icc (B.cut i.castSucc) (B.cut i.succ) :=
    ⟨(B.aof Fin.castSucc_lt_succ).le, le_rfl⟩
  have hq : q ∈ G.source := by
    have h : (B.cut i.succ, B.aur i (B.cut i.succ)) ∈ G.source :=
      (B.interface.aKJ B.acq B.ajT i).fbL
      B.acq B.ajT ⟨hi,
        ((B.interface.aKJ B.acq B.ajT i).c8z hi).1.le,
        le_rfl⟩
    simpa only [(B.a1s i).2] using h
  have hmap : m8.symm (G q) = B.cPi i.succ := by
    have htC := (B.interface.aKJ B.acq B.ajT i).dk4 hi
    have h := B.jmj i htC
    have apA : (B.interface.aKJ B.acq B.ajT i).parameter.symm
        (B.cut i.succ) = B.interface.cut i.succ := by
      have hp := (B.interface.aKJ B.acq B.ajT i).parameter.left_inv
        ((B.interface.aKJ B.acq B.ajT i).eoX
          ⟨(B.interface.aof Fin.castSucc_lt_succ).le, le_rfl⟩)
      rwa [(B.interface.aKJ B.acq B.ajT i).map_eq,
        (B.interface.d4D i).2] at hp
    rw [(B.a1s i).2, apA, (B.interface.ce8 i).2] at h
    change m8.symm
      (B.cuts.coordinates B.acq B.ajT q) = _
    rw [B.cuts.a33]
    exact congrArg m8.symm h
  rw [← hmap]
  have hv6 : Qp (fun z : Qa ℝ (Fin 2) => G.symm (m8 z))
      (m8.symm (G q)) := by
    apply (G.continuousAt_symm (G.map_source hq)).comp_of_eq
      m8.continuous.continuousAt
    exact m8.apply_symm_apply _
  have ae3 := hv6.eventually (by
    simpa only [m8.apply_symm_apply, G.left_inv hq] using
      B.teM i j hij)
  have htarget := (G.open_target.preimage m8.continuous).mem_nhds
    (show m8 (m8.symm (G q)) ∈ G.target by
      simpa using G.map_source hq)
  filter_upwards [ae3, htarget] with z hz hzt
  have hzG : B.cuts.coordinates B.acq B.ajT (G.symm (m8 z)) =
      m8 z := G.right_inv hzt
  rw [hzG, m8.symm_apply_apply] at hz
  rw [← hz, B.kRL]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwG : m8 w ∈ G.source := (B.a2C hw).1.1.2
    change m8.symm (G.symm (m8
      (m8.symm (G (m8 w))))) ∈ B.rE
    simpa only [m8.apply_symm_apply, G.left_inv hwG,
      m8.symm_apply_apply] using hw
  · intro hw
    refine ⟨m8.symm (G.symm (m8 z)), hw, ?_⟩
    change m8.symm (G (m8
      (m8.symm (G.symm (m8 z))))) = z
    simp only [m8.apply_symm_apply, G.right_inv hzt,
      m8.symm_apply_apply]
end PoincareMT.Topology.Surface.ajc
end
section
open Set
open scoped Manifold ContDiff
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
private theorem taD {I E : Type*} [Fintype I] [Fintype E]
    (slot : I → Fin 3 → E) (hinj : ∀ i, Function.Injective (slot i))
    (adjacent : E → I × I) (aDj : ∀ e, (adjacent e).1 ≠ (adjacent e).2)
    (aJE : ∀ e i, (∃ k, slot i k = e) ↔
      i = (adjacent e).1 ∨ i = (adjacent e).2) :
    3 * Fintype.card I = 2 * Fintype.card E := by
  let f : I × Fin 3 → E := fun p => slot p.1 p.2
  have hcard (e : E) : Fintype.card {p : I × Fin 3 // f p = e} = 2 := by
    obtain ⟨k, hk⟩ := (aJE e (adjacent e).1).mpr (Or.inl rfl)
    obtain ⟨l, hl⟩ := (aJE e (adjacent e).2).mpr (Or.inr rfl)
    let a : {p : I × Fin 3 // f p = e} := ⟨((adjacent e).1, k), hk⟩
    let b : {p : I × Fin 3 // f p = e} := ⟨((adjacent e).2, l), hl⟩
    have hab : a ≠ b := fun h => aDj e (congrArg (fun p => p.1.1) h)
    have huniv : (Finset.univ : Finset {p : I × Fin 3 // f p = e}) = {a, b} := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (aJE e p.1.1).mp ⟨p.1.2, p.2⟩ with hp | hp
      · left
        apply Subtype.ext
        apply Prod.ext hp
        apply hinj (adjacent e).1
        have he : slot p.1.1 p.1.2 = e := p.2
        rw [hp] at he
        exact he.trans hk.symm
      · right
        apply Subtype.ext
        apply Prod.ext hp
        apply hinj (adjacent e).2
        have he : slot p.1.1 p.1.2 = e := p.2
        rw [hp] at he
        exact he.trans hl.symm
    rw [Fintype.card, huniv, Finset.card_pair hab]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [Fintype.card_sigma, hcard, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using h.symm
theorem taE
    {S : Type*} [Qc S] [T2Space S]
    [Qe (Qa ℝ (Fin 2)) S] [Qf (𝓡 2) ∞ S]
    {I : Type*} [Finite I] (face : I → auq S)
    (F : I → Qj (Qa ℝ (Fin 2)) S)
    (b : I → AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (b i w)})
    (cW : ∀ i j, i ≠ j →
      (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (hcover : (⋃ i, (face i).carrier) = univ) :
    3 * Nat.card I = 2 * Nat.card (aSA face) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (aSA face)
  obtain ⟨adjacent, aDj, aJE⟩ := Euler.kQZ
    face F b hsource o7 fq hinj hinter cW hcover
  simpa only [Nat.card_eq_fintype_card] using taD
    (au9 face)
    (Euler.gpo face F b hsource fq)
    adjacent aDj aJE
end PoincareMT.Topology.Surface
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def c8S (D : aO g) {k : ℕ}
    (T : r6 n M k) (x : M)
    (u v : Qb (𝓡 n) x) (w : Fin k → Qb (𝓡 n) x) : ℝ :=
  ∑ i, T x (Function.update w i (D.curvature x u v (w i)))
lemma kPF
    (D : aO g) {T : r6 n M 2}
    (hT : vX T) (x : M)
    (a b c d : Qb (𝓡 n) x) :
    D.j7 (D.j7 T) x ![a, b, c, d] -
      D.j7 (D.j7 T) x ![b, a, c, d] =
      -T x ![D.curvature x a b c, d] - T x ![c, D.curvature x a b d] := by
  have h := D.d40 hT x a b ![c, d]
  have h0 : Function.update ![c, d] 0 (D.curvature x a b c) =
      ![D.curvature x a b c, d] := by ext i; fin_cases i <;> simp
  have h1 : Function.update ![c, d] 1 (D.curvature x a b d) =
      ![c, D.curvature x a b d] := by ext i; fin_cases i <;> simp
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.Fin.cons_vecCons, h0, h1, neg_add_rev, sub_eq_add_neg, add_comm] using h
@[simp]
lemma aeZ8 (D : aO g)
    (T : r6 n M 0) (x : M)
    (u v : Qb (𝓡 n) x) (w : Fin 0 → Qb (𝓡 n) x) :
    D.c8S T x u v w = 0 := by
  simp [c8S]
lemma ocT (D : aO g)
    (T : r6 n M 3) (x : M)
    (u v a b c : Qb (𝓡 n) x) :
    D.c8S T x u v ![a, b, c] =
      T x ![D.curvature x u v a, b, c] +
        T x ![a, D.curvature x u v b, c] +
          T x ![a, b, D.curvature x u v c] := by
  simp only [c8S, Fin.sum_univ_three]
  change T x (Function.update ![a, b, c] 0 (D.curvature x u v a)) +
      T x (Function.update ![a, b, c] 1 (D.curvature x u v b)) +
        T x (Function.update ![a, b, c] 2 (D.curvature x u v c)) = _
  have h0 : Function.update ![a, b, c] 0 (D.curvature x u v a) =
      ![D.curvature x u v a, b, c] := by
    ext i
    fin_cases i <;> simp
  have h1 : Function.update ![a, b, c] 1 (D.curvature x u v b) =
      ![a, D.curvature x u v b, c] := by
    ext i
    fin_cases i <;> simp
  have h2 : Function.update ![a, b, c] 2 (D.curvature x u v c) =
      ![a, b, D.curvature x u v c] := by
    ext i
    fin_cases i <;> simp
  rw [h0, h1, h2]
lemma tzt (D : aO g)
    (T : r6 n M 3) (x : M)
    (u v a b c : Qb (𝓡 n) x) :
    -D.c8S T x u v ![a, b, c] =
      -T x ![D.curvature x u v a, b, c] -
        T x ![a, D.curvature x u v b, c] -
          T x ![a, b, D.curvature x u v c] := by
  rw [D.ocT T x u v a b c]
  ring
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma ocZ
    (D : aO g) {T : r6 n M 2}
    (hT : vX T)
    (hDT : vX (D.j7 T))
    (x : M) (u v : Qb (𝓡 n) x) :
    (∑ i, D.aaC T 2 x
      ![u, v, g.orthonormalBasis x i, g.orthonormalBasis x i]) =
      D.k8
        (fun y => ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i])
        x u v := by
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  let S : r6 n M 3 :=
    fun y w => D.j7 T y (w ∘ σ)
  let f : M → ℝ :=
    fun y => ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i]
  have hperm (y : M) (a b c : Qb (𝓡 n) y) :
      ![a, b, c] ∘ σ = ![c, a, b] := by
    ext i
    fin_cases i <;> simp [σ, Equiv.swap_apply_def]
  have htrace : g.ak7 S = fun y w => mvfderiv (𝓡 n) f y (w 0) := by
    funext y w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw]
    change (∑ i, S y ![g.orthonormalBasis y i, g.orthonormalBasis y i, w 0]) = _
    simp only [S, hperm]
    exact D.kQa hT y (w 0)
  have hderiv (a b : Qb (𝓡 n) x) :
      D.j7 S x ![u, a, b, v] =
        D.aaC T 2 x ![u, v, a, b] := by
    rw [show S = (fun y w => D.j7 T y (w ∘ σ)) from rfl,
      D.bpY]
    change D.j7 (D.j7 T) x
      (Fin.cons u (![a, b, v] ∘ σ)) = _
    rw [hperm]
    rfl
  have h := D.cq1 (hDT.perm σ) x u ![v]
  change D.j7 (g.ak7 S) x ![u, v] =
    ∑ i, D.j7 S x
      ![u, g.orthonormalBasis x i, g.orthonormalBasis x i, v] at h
  rw [htrace] at h
  simp only [hderiv] at h
  rw [← h]
  simp [j7, k8, axg, f]
lemma oc0
    (D : aO g) {T : r6 n M 2}
    (hT : vX T)
    (hDT : vX (D.j7 T)) (x : M) :
    (∑ i, D.agS T x ![g.orthonormalBasis x i, g.orthonormalBasis x i]) =
      D.laplacian
        (fun y => ∑ i, T y ![g.orthonormalBasis y i, g.orthonormalBasis y i]) x := by
  unfold agS laplacian
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact D.ocZ hT hDT x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
lemma oc1
    (D : aO g) (hD : D.adt) (x : M) :
    (∑ i, D.agS D.v9 x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i]) =
      D.laplacian D.aF x := by
  exact D.oc0 hD.2.1 (hD.2.2.1 _ _ hD.2.1) x
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma odo
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (W : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hW : ∀ i, Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W i)) x)
    (a b : Qb (𝓡 n) x) :
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
    let f := fun y => T y (fun i => W i y)
    D.j7 (D.j7 T) x
        (Fin.cons a (Fin.cons b (fun i => W i x))) =
      D.k8 f x a b -
        mvfderiv (𝓡 n) (fun y => ∑ i, T y
          (Function.update (fun j => W j y) i
            (D.aiR Y (W i) y))) x a +
        ∑ i, T x (Function.update (fun j => W j x) i
          (D.connection (W i) x (D.connection Y x a))) -
        ∑ i, D.j7 T x
          (Fin.cons b (Function.update (fun j => W j x) i (D.connection (W i) x a))) := by
  classical
  have hDT := D.a3P hT
  dsimp only
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
  let f := fun y => T y (fun i => W i y)
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) b
  have bCc (i : Fin k) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => T y (Function.update (fun j => W j y) i
        (D.aiR Y (W i) y))) x := by
    have h := hT.ceh (x := x) (X := Function.update W i
      (D.aiR Y (W i))) (fun j => by
        by_cases hj : j = i
        · simpa only [hj, Function.update_self] using
            D.aPr hY (hW i)
        · simpa only [Function.update_of_ne hj] using hW j)
    convert h using 1
    funext y
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  have heq : (fun y => D.j7 T y
      (Fin.cons (Y y) (fun i => W i y))) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 n) f y (Y y) -
        ∑ i, T y (Function.update (fun j => W j y) i
          (D.aiR Y (W i) y))) := by
    filter_upwards [Filter.eventually_all.mpr
      (fun i => bHI (hW i))] with y hy
    exact D.ceT hT W y hy (Y y)
  have hderiv : mvfderiv (𝓡 n) (fun y => D.j7 T y
      (Fin.cons (Y y) (fun i => W i y))) x =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (Y y) -
        ∑ i, T y (Function.update (fun j => W j y) i
          (D.aiR Y (W i) y))) x := by
    unfold mvfderiv
    rw [heq.mfderiv_eq]
    congr 2
  have o9 := D.ceT hDT (Fin.cons Y W) x
    (by intro i; cases i using Fin.cases
        · exact hY.mdifferentiableAt (by simp)
        · exact (hW _).mdifferentiableAt (by simp)) a
  have fO := D.ceT hT W x
    (fun i => (hW i).mdifferentiableAt (by simp)) (D.connection Y x a)
  dsimp only [Y] at fO
  have heval (y : M) : (fun i : Fin (k + 1) =>
      (Fin.cons Y W : Fin (k + 1) → (z : M) → Qb (𝓡 n) z) i y) =
      Fin.cons (Y y) (fun i => W i y) := by
    ext i
    cases i using Fin.cases <;> rfl
  simp only [heval, Y, FiberBundle.extend_apply_self] at o9
  rw [o9, hderiv, mvfderiv_fun_sub
    ((djV (hT.ceh hW) hY).mdifferentiableAt (by simp))
    ((ContMDiffAt.sum (t := Finset.univ) fun i _ => bCc i).mdifferentiableAt (by simp))]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update, fO, sub_apply]
  simp only [k8, axg, FiberBundle.extend_apply_self, Y]
  ring
lemma tAh
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (W : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hW : ∀ i, Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W i)) x)
    (a : Qb (𝓡 n) x)
    (fO : ∀ i v, D.connection (W i) x v = 0)
    (kJ : ∀ i, D.connection
      (D.aiR
        (FiberBundle.extend (Qa ℝ (Fin n)) a) (W i)) x a = 0) :
    D.j7 (D.j7 T) x
        (Fin.cons a (Fin.cons a (fun i => W i x))) =
      D.k8 (fun y => T y (fun i => W i y)) x a a := by
  classical
  have hDT := D.a3P hT
  let X := FiberBundle.extend (Qa ℝ (Fin n)) a
  let Z := fun i => D.aiR X (W i)
  have hX := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n)) (k := ∞) a
  have hZ i := D.aPr hX (hW i)
  obtain ⟨A, hA⟩ := hT.1 x
  obtain ⟨B, hB⟩ := hDT.1 x
  have eKY (i : Fin k) : Z i x = 0 := by
    simpa only [Z, X, aiR, FiberBundle.extend_apply_self] using
      fO i a
  have aFt (i : Fin k) : mvfderiv (𝓡 n)
      (fun y => T y (Function.update (fun j => W j y) i (Z i y))) x a = 0 := by
    have heval (y : M) : (fun j => Function.update W i (Z i) j y) =
        Function.update (fun j => W j y) i (Z i y) := by
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    have h := D.ceT hT (Function.update W i (Z i)) x
      (fun j => by
        by_cases hj : j = i
        · simpa only [hj, Function.update_self] using (hZ i).mdifferentiableAt (by simp)
        · simpa only [Function.update_of_ne hj] using (hW j).mdifferentiableAt (by simp)) a
    have hconn (j : Fin k) : D.connection (Function.update W i (Z i) j) x a = 0 := by
      by_cases hj : j = i
      · simpa only [hj, Function.update_self, Z, X] using kJ i
      · simpa only [Function.update_of_ne hj] using fO j a
    simp only [heval, hconn, hA, A.map_update_zero, Finset.sum_const_zero, sub_zero,
      eKY, Fin.cons_update, hB, B.map_update_zero] at h
    exact h.symm
  have hsum : mvfderiv (𝓡 n)
      (fun y => ∑ i, T y (Function.update (fun j => W j y) i (Z i y))) x a = 0 := by
    rw [dMx]
    · simp only [aFt, Finset.sum_const_zero]
    · intro i
      have h := hT.hN6 (x := x) (X := Function.update W i (Z i))
        (fun j => by
          by_cases hj : j = i
          · simpa only [hj, Function.update_self] using (hZ i).mdifferentiableAt (by simp)
          · simpa only [Function.update_of_ne hj] using (hW j).mdifferentiableAt (by simp))
      convert h using 1
      funext y
      congr 1
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
  rw [D.odo hT W x hW a a]
  change _ - _ + _ - _ = _
  rw [hsum]
  simp only [fO, hA, A.map_update_zero, Finset.sum_const_zero, sub_zero, add_zero,
    Fin.cons_update, hB, B.map_update_zero]
lemma kVQ
    (D : aO g) {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    (W : Fin k → (y : M) → Qb (𝓡 n) y) (x : M)
    (hW : ∀ i, Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W i)) x)
    (fO : ∀ i v, D.connection (W i) x v = 0)
    (kJ : ∀ i v, D.connection
      (D.aiR
        (FiberBundle.extend (Qa ℝ (Fin n)) v) (W i)) x v = 0) :
    D.agS T x (fun i => W i x) =
      D.laplacian (fun y => T y (fun i => W i y)) x := by
  unfold agS laplacian
  apply Finset.sum_congr rfl
  intro j _
  exact D.tAh hT W x hW
    (g.orthonormalBasis x j) fO (fun i => kJ i _)
end PoincareMT.aO
end
section
open scoped InnerProductSpace
namespace PoincareMT
namespace aei
variable {E F : Type*} [Qi E] [Jd ℝ E]
  [FiniteDimensional ℝ E] [Qi F] [Jd ℝ F]
  [FiniteDimensional ℝ F]
noncomputable def bOI (A : E →ₗ[ℝ] E) : aei E 2 :=
  toMultilinear.symm (MultilinearMap.mk'
    (fun v => ⟪v 0, A (v 1)⟫_ℝ)
    (by
      intros m i x y
      fin_cases i <;> simp [Function.update, inner_add_left, inner_add_right])
    (by
      intros m i c x
      fin_cases i <;> simp [Function.update, inner_smul_left, inner_smul_right]))
@[simp] theorem hN7 (A : E →ₗ[ℝ] E) (v w : E) :
    bOI A ![v, w] = ⟪v, A w⟫_ℝ := by
  rfl
noncomputable def odj :
    (E →ₗ[ℝ] E) →ₗ[ℝ] aei E 2 where
  toFun := bOI
  map_add' A B := by
    apply aei.ext
    intro v
    change _ = _
    simp [bOI, LinearMap.add_apply, inner_add_right]
  map_smul' c A := by
    apply aei.ext
    intro v
    change _ = _
    simp [bOI, LinearMap.smul_apply, inner_smul_right]
@[simp] theorem ae0d (A : E →ₗ[ℝ] E) :
    odj A = bOI A := rfl
theorem tz9 : Function.Injective (bOI (E := E)) := by
  intro A B h
  apply LinearMap.ext
  intro w
  apply (InnerProductSpace.toDualMap ℝ E).injective
  ext v
  have hv := congrArg (fun T : aei E 2 => T ![v, w]) h
  simpa only [hN7, InnerProductSpace.toDualMap_apply_apply,
    real_inner_comm] using hv
noncomputable def a7F : (E →L[ℝ] E) ≃L[ℝ] aei E 2 :=
  (LinearMap.toContinuousLinearMap.symm.trans
    (LinearEquiv.ofInjectiveOfFinrankEq odj tz9 (by
      rw [Module.finrank_linearMap, toMultilinear.finrank_eq]
      let b := Basis.multilinearMap (fun _ : Fin 2 => (stdOrthonormalBasis ℝ E).toBasis)
        (Module.Basis.singleton Unit ℝ)
      rw [Module.finrank_eq_card_basis b]
      simp [pow_two]))).toContinuousLinearEquiv
@[simp] theorem fHj (A : E →L[ℝ] E) :
    a7F A = bOI A.toLinearMap := rfl
@[simp] theorem kVO (A : E →L[ℝ] E) :
    a7F.symm (bOI A.toLinearMap) = A := by
  rw [← fHj, ContinuousLinearEquiv.symm_apply_apply]
theorem tAa (e : E ≃ₗᵢ[ℝ] F) (A : E →ₗ[ℝ] E)
    (v w : F) :
    aei.transport e 2 (bOI A) ![v, w] =
      ⟪v, (e.toLinearEquiv.conj A) w⟫_ℝ := by
  rw [aei.jox]
  change ⟪e.symm v, A (e.symm w)⟫_ℝ = _
  rw [← e.inner_map_map (e.symm v) (A (e.symm w))]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, e.apply_symm_apply]
  rfl
theorem joy (e : E ≃ₗᵢ[ℝ] F) (A : E →ₗ[ℝ] E) :
    aei.transport e 2 (bOI A) =
      bOI (e.toLinearEquiv.conj A) := by
  apply aei.ext
  intro v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, tAa, hN7]
end aei
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
private lemma dwW {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y => G y i j) x) :
    Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y => (G y).det) x := by
  simp only [Matrix.det_apply']
  apply ContMDiffAt.sum
  intro σ _
  exact contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hG (σ i) i)
omit [Qf (𝓡 n) ∞ M] in
private lemma d2r {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y => G y i j) x)
    (hx : (G x).det ≠ 0) (i j : ι) :
    Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y => (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((dwW G x hG).inv₀ hx).mul
  apply dwW
  intro a b
  by_cases ha : a = j
  · subst a
    simpa using (contMDiffAt_const (I := 𝓡 n) (x := x) (n := ∞)
      (c := (Pi.single i (1 : ℝ) : ι → ℝ) b))
  · simpa [Matrix.updateRow_apply, ha] using hG a b
private lemma gqD {ι : Type} (x : M)
    (b : Module.Basis ι ℝ (Qb (𝓡 n) x)) :
    ∀ᶠ y in nhds x, ∃ c : Module.Basis ι ℝ (Qb (𝓡 n) y),
      ∀ i, c i = FiberBundle.extend (Qa ℝ (Fin n)) (b i) y := by
  let E := Qa ℝ (Fin n)
  let V := Qb (𝓡 n) (M := M)
  let e := trivializationAt E V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  let L := (e.continuousLinearEquivAt ℝ x hx).trans
    (e.continuousLinearEquivAt ℝ y hy).symm
  refine ⟨b.map L.toLinearEquiv, fun i => ?_⟩
  change (e.continuousLinearEquivAt ℝ y hy).symm
    ((e.continuousLinearEquivAt ℝ x hx) (b i)) = _
  rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq,
    Bundle.Trivialization.symmL_apply _ hy]
  rfl
lemma vX.ak7 {g : RiemannianMetric n M} {k : ℕ}
    {T : r6 n M (k + 2)} (hT : vX T) :
    vX (g.ak7 T) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    refine ⟨∑ i, (A.curryLeft (g.orthonormalBasis x i)).curryLeft
      (g.orthonormalBasis x i), fun v => ?_⟩
    simp only [RiemannianMetric.ak7, sum_apply, hA,
      MultilinearMap.curryLeft_apply]
  · intro U hU V hV x hx
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
    let b := g.orthonormalBasis x
    let X := fun i => FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    let G : M → Matrix _ _ ℝ := fun y i j => g.inner y (X i y) (X j y)
    let A : M → Matrix _ _ ℝ := fun y i j =>
      T y (Fin.cons (X i y) (Fin.cons (X j y) (fun a => V a y)))
    have hX (i) : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) x := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) _ (b i)
    have hG (i j) : Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y => G y i j) x :=
      (hX i).inner_bundle (hX j)
    have hA (i j) : Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun y => A y i j) x := by
      apply hT.ceh
      intro a
      refine Fin.cases (hX i) (fun a => Fin.cases (hX j) (fun a => ?_) a) a
      exact (hV a).contMDiffAt (hU.mem_nhds hx)
    have hGx : G x = 1 := by
      ext i j
      change g.inner x (X i x) (X j x) = _
      simp only [X, FiberBundle.extend_apply_self]
      change inner ℝ (b i) (b j) = _
      exact b.inner_eq_ite i j
    have hinv := d2r G x hG (by simp [hGx])
    have heq : (fun y => g.ak7 T y (fun a => V a y)) =ᶠ[nhds x]
        (fun y => ∑ i, ∑ j, (G y)⁻¹ i j * A y i j) := by
      filter_upwards [gqD x b.toBasis] with y hy
      obtain ⟨c, hc⟩ := hy
      obtain ⟨B, hB⟩ := hT.1 y
      have h := cew
        (fck B (fun a => V a y)) c (g.orthonormalBasis y)
      change (∑ a, B (Fin.cons (g.orthonormalBasis y a)
        (Fin.cons (g.orthonormalBasis y a) (fun a => V a y)))) =
        ∑ i, ∑ j, (Matrix.of (fun i j => g.inner y (c i) (c j)))⁻¹ i j *
          B (Fin.cons (c i) (Fin.cons (c j) (fun a => V a y))) at h
      simp only [← hB, hc, OrthonormalBasis.coe_toBasis] at h
      change g.ak7 T y (fun a => V a y) =
        ∑ i, ∑ j, (G y)⁻¹ i j * A y i j at h
      exact h
    have hs : Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞
        (fun y => ∑ i, ∑ j, (G y)⁻¹ i j * A y i j) x := by
      exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
        (hinv i j).mul (hA i j)
    exact (hs.congr_of_eventuallyEq heq).contMDiffWithinAt
end PoincareMT
end
section
open CategoryTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Topology.a41
open Poincare.Topology
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
theorem ac6f
    (S : dFB (M := M)) (n : Nat) (hn : n ≠ 0) :
    Function.Surjective (cxw (Set.range S.sphere) n) := by
  intro c
  have aJE := (bRw (Set.range S.sphere)).homology_exact₁
    (n + 1) n rfl
  apply (ShortComplex.moduleCat_exact_iff _).mp aJE c
  change (HomologicalComplex.homologyMap
    (ahU (Set.range S.sphere)) n) c = 0
  have hzero : HomologicalComplex.homologyMap
      (ahU (Set.range S.sphere)) n = 0 :=
    ac55
      (C := ModuleCat.{u} Int) akY S n hn
  rw [hzero]
  rfl
end PoincareMT.Topology.a41
end
section
set_option autoImplicit true
namespace PoincareMT
alias afDo := kJo
alias afDp := nQ4
alias afDq :=
  nQ5
alias wD5 := nQ2
end PoincareMT
end
